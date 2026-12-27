import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34904 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 927848736225869854) (lf 134153572876356) (lf 1204363)) (node (lf 1450033) (lf 8043708243428550230044) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 954875279644983372) (lf 6375989323) (lf 6375989323)) (node (lf 9445818463007429755056) (lf 738667307118788620) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 927837191354318991) (lf 927841589735833654) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825639465) (lf 8855220874082240544808) (lf 3825639465) (lf 3825639465)) (node (lf 46734814781461) (lf 10805673996) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727731871803) (lf 7305649321597894688782) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 49481915809819) (lf 131952335110256) (lf 49481915809819) (lf 49481915809819)) (node (lf 12819292335) (lf 9150404811357684154414) (lf 12819292335) (lf 12819292335)) (node (lf 51133398278219) (lf 1157532866440626198) (lf 51133398278219) (lf 51133398278219)) (node (lf 3424553) (lf 115454224252948) (lf 3424553) (lf 3424553))) (node (node (lf 270353) (lf 7379517368183718068248) (lf 270353) (lf 270353)) (node (lf 12101532535098593321028) (lf 918834387998048310) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16577781959) (lf 141300532297778) (lf 16577781959) (lf 16577781959)) (node (lf 3383707) (lf 127553684439066) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11275534480) (lf 963862690173468712) (lf 127557442535506) (lf 11275534480)) (node (lf 11879686289) (lf 6862963501421172195358) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 981897976786665550) (lf 5436465229) (lf 5436465229)) (node (lf 68177573347380) (lf 8559982881516640485388) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 10403111059) (lf 1080966176089964602) (lf 10403111059) (lf 10403111059)) (node (lf 4094124083) (lf 8855419032465845207080) (lf 4094124083) (lf 4094124083)) (node (lf 65426915254355) (lf 1157507577135939598) (lf 65426915254355) (lf 65426915254355)) (node (lf 114852675792889672658419804) (lf 7453367389375915655182) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6862900449933387776138) (lf 756683910691487760) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548473) (lf 900815591442022446) (lf 1548473) (lf 1548473)) (node (lf 137453651968154) (lf 1157533966220705818) (lf 137453651968154) (lf 137453651968154)) (node (lf 3506497) (lf 1098993765584617492) (lf 3506497) (lf 3506497))) (node (node (lf 1333122668064800809) (lf 1116976278928293912) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 50033081294923) (lf 1116992771602710582) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789159081) (lf 1157540566109143108) (lf 132506789159081) (lf 132506789159081)) (node (lf 1080953530431176720) (lf 9224434971037418749978) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 42334217805837) (lf 1116987276527599660) (lf 909834881834975282) (lf 42334217805837)) (node (lf 64324987412517) (lf 8855256897381701435422) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432081) (lf 1080981566769725526) (lf 14027432081) (lf 14027432081)) (node (lf 136905775538359) (lf 127552744914956) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 47282624118807) (lf 954875282128011340) (lf 47282624118807) (lf 47282624118807)) (node (lf 137451705688218) (lf 7527109346167288709164) (lf 137451705688218) (lf 137451705688218)) (node (lf 119311441649815) (lf 1157560353694859278) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105593) (lf 1098960780235292692) (lf 2105593) (lf 2105593))) (node (node (lf 103914386186381) (lf 7822347307946563190800) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734412161093) (lf 954858786970566702) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 882795697723179044) (lf 6376054863) (lf 6376054863)) (node (lf 3424599) (lf 111060741341206) (lf 3424599) (lf 3424599))) (node (node (lf 7315267629) (lf 756690507761254428) (lf 7315267629) (lf 7315267629)) (node (lf 8634058124478159274122) (lf 8855401027962940342330) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68177238007884) (lf 1157552661139882058) (lf 68177238007884) (lf 68177238007884)) (node (lf 954870333587488792) (lf 1107975676205875236) (lf 954870333587488792) (lf 954870333587488792)))) (node (node (node (lf 43432789811215) (lf 95668451377198) (lf 1098993765584617522) (lf 43432789811215)) (node (lf 65424767508531) (lf 7822347315643144585246) (lf 65424767508531) (lf 65424767508531)) (node (lf 133605361377491) (lf 141303619682337) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950943320) (lf 9003074034455920082956) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 48929945346069) (lf 113260637438030) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 981879285223211052) (lf 12685058205) (lf 12685058205)) (node (lf 8120901717) (lf 115454224113684) (lf 8120901717) (lf 8120901717)) (node (lf 3424537) (lf 1062939679260966932) (lf 3424537) (lf 3424537))) (node (node (lf 86441664234464075638292494) (lf 702645113209454616) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 5772001351) (lf 7822257255745224917044) (lf 5772001351) (lf 5772001351)) (node (lf 1777825) (lf 13288874054) (lf 1777825) (lf 1777825)) (node (lf 3539313) (lf 9076680872263355498518) (lf 3539313) (lf 3539313))) (node (node (lf 1062952877965025444) (lf 7896026204447548293148) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 112713566560397) (lf 8855365006862502707272) (lf 112713566560397) (lf 112713566560397)) (node (lf 8456634414) (lf 1157559260491448428) (lf 8456634414) (lf 8456634414)) (node (lf 963859940924637212) (lf 9224471005331995918372) (lf 963859940924637212) (lf 963859940924637212))))) (node (node (node (node (lf 1597587) (lf 963877533244899358) (lf 115462009143366) (lf 1597587)) (node (lf 7583703087) (lf 954848891231698972) (lf 7583703087) (lf 7583703087)) (node (lf 5302181903) (lf 8855419052257054507084) (lf 5302181903) (lf 5302181903)) (node (lf 16846348531) (lf 909804095509004300) (lf 16846348531) (lf 16846348531))) (node (node (lf 44531361898509) (lf 1080963977066709046) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639529) (lf 819747499614322728) (lf 8120639529) (lf 8120639529)) (node (lf 102762974726248130400632852) (lf 1157532865769537548) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69277487677498) (lf 107761669537806) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 102814874558611) (lf 136350381621368) (lf 102814874558611) (lf 102814874558611)) (node (lf 516157) (lf 7600896323561772761134) (lf 516157) (lf 516157)) (node (lf 67626072694859) (lf 1062938032812687382) (lf 67626072694859) (lf 67626072694859)) (node (lf 3391789) (lf 137447141163028) (lf 3391789) (lf 3391789))) (node (node (lf 1319057) (lf 819738703521300504) (lf 1319057) (lf 1319057)) (node (lf 13490512069) (lf 927841587252805686) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642281) (lf 141301337702450) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539327) (lf 137449289236506) (lf 3539327) (lf 3539327)))) (node (node (node (lf 109962438312080) (lf 783720904101576748) (lf 137453047332946) (lf 109962438312080)) (node (lf 16174686353) (lf 6715398556030482104350) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 1080977168723214414) (lf 5436448841) (lf 5436448841)) (node (lf 1117027414004367540) (lf 7231862344203410636812) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1946361877) (lf 918844286085726280) (lf 1946361877) (lf 1946361877)) (node (lf 8254906427) (lf 1080956278002286632) (lf 8254906427) (lf 8254906427)) (node (lf 52232641470487) (lf 10805690382) (lf 52232641470487) (lf 52232641470487)) (node (lf 114852675792886373586534460) (lf 9076689875064563744782) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8043618171440365453450) (lf 7600842263873569800208) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515697) (lf 918829989951537198) (lf 1515697) (lf 1515697)) (node (lf 8389369947) (lf 1157540563290570778) (lf 8389369947) (lf 8389369947)) (node (lf 3408201) (lf 1108019656671526932) (lf 3408201) (lf 3408201))) (node (node (lf 128105521160357) (lf 6715326497336932417564) (lf 128105521160357) (lf 128105521160357)) (node (lf 6040436811) (lf 900822188511789114) (lf 6040436811) (lf 6040436811)) (node (lf 1080992019110232232) (lf 1157559257807093828) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 774708756306296856) (lf 111061680865316) (lf 774708756306296856) (lf 774708756306296856)))) (node (node (node (lf 112711552835723) (lf 819750800632234030) (lf 1126007667169984562) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 7527109338470707314718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855378520966094717072) (lf 9150666044325327929434) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1117028513516142806) (lf 137448349712396) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 100615985504407) (lf 1080976071694614604) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124061) (lf 837764097147093036) (lf 4094124061) (lf 4094124061)) (node (lf 135804116164759) (lf 90162369667092) (lf 135804116164759) (lf 135804116164759)) (node (lf 3482023) (lf 10334978068) (lf 3482023) (lf 3482023))) (node (node (lf 103364831715468) (lf 954842294296150032) (lf 103364831715468) (lf 103364831715468)) (node (lf 46184589230149) (lf 8855419035764380090414) (lf 46184589230149) (lf 46184589230149)) (node (lf 6375989279) (lf 1062939679260966945) (lf 6375989279) (lf 6375989279)) (node (lf 3375457) (lf 134150485868566) (lf 3375457) (lf 3375457))) (node (node (lf 7315365933) (lf 774704906136551452) (lf 7315365933) (lf 7315365933)) (node (lf 42336231399437) (lf 981886981670387770) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 1157562556744679498) (lf 130307900154029) (lf 130307900154029)) (node (lf 89620399226904) (lf 8707745998485074772004) (lf 89620399226904) (lf 89620399226904)))) (node (node (node (lf 96216999387275) (lf 900818892459933748) (lf 1126029657402867762) (lf 96216999387275)) (node (lf 65424633258007) (lf 963857189998084126) (lf 65424633258007) (lf 65424633258007)) (node (lf 8043744303020015894674) (lf 1157503178955145228) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 113643749955257345633878072) (lf 9529622542) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10330573028833030774806) (lf 116559172304980) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4228341807) (lf 1116987274044571692) (lf 4228341807) (lf 4228341807)) (node (lf 8120901657) (lf 141302814277652) (lf 8120901657) (lf 8120901657)) (node (lf 3375389) (lf 409620) (lf 3375389) (lf 3375389))) (node (node (lf 87421577519247) (lf 7379409281792660979736) (lf 87421577519247) (lf 87421577519247)) (node (lf 963883583378350274) (lf 918833288486420532) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1925351) (lf 17248632906) (lf 1925351) (lf 1925351)) (node (lf 3449251) (lf 9002956946363166375958) (lf 3449251) (lf 3449251))) (node (node (lf 8707709976289488437388) (lf 7527109337371195686940) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 8855419050058031251528) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194665) (lf 1157562559563251828) (lf 7584194665) (lf 7584194665)) (node (lf 89620667678748) (lf 13556596786) (lf 89620667678748) (lf 89620667678748))))) (node (node (node (node (lf 565261) (lf 89620801896478) (lf 135253218738246) (lf 565261)) (node (lf 3288670225) (lf 9150566931048665137180) (lf 3288670225) (lf 3288670225)) (node (lf 114912858267791) (lf 1080976069077368908) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 1107962482066096140) (lf 2007157) (lf 2007157))) (node (node (lf 10035389090458612408332) (lf 107214598553654) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12416639129) (lf 7600959370658021179432) (lf 12416639129) (lf 12416639129)) (node (lf 134704470319301) (lf 1157552656979132428) (lf 134704470319301) (lf 134704470319301)) (node (lf 138004951548090) (lf 127552879132686) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 120409073885339) (lf 6420151563962208682000) (lf 120409073885339) (lf 120409073885339)) (node (lf 466993) (lf 9150422825756193669166) (lf 466993) (lf 466993)) (node (lf 104576584825608357357895706) (lf 1157562553255018518) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391797) (lf 1098986069003108372) (lf 3391797) (lf 3391797))) (node (node (lf 3557138469) (lf 918817895189413912) (lf 3557138469) (lf 3557138469)) (node (lf 128107132035269) (lf 963870384137617462) (lf 128107132035269) (lf 128107132035269)) (node (lf 65978214719528) (lf 135247849472033) (lf 65978214719528) (lf 65978214719528)) (node (lf 783715955024183312) (lf 945840589646479386) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 10403045515) (lf 900814494413422636) (lf 137454523727976) (lf 10403045515)) (node (lf 3892740147) (lf 8855220868584682405918) (lf 3892740147) (lf 3892740147)) (node (lf 5436416017) (lf 1080980467123880020) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511255) (lf 8707601870102859120652) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5704491029) (lf 954873083104755784) (lf 5704491029) (lf 5704491029)) (node (lf 8254873627) (lf 8855220876281263800364) (lf 8254873627) (lf 8254873627)) (node (lf 65427317907479) (lf 891801246435426318) (lf 65427317907479) (lf 65427317907479)) (node (lf 8523833407) (lf 693636807732150292) (lf 8523833407) (lf 8523833407))) (node (node (lf 51129237069845) (lf 7822230214356251344912) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105521) (lf 8855364992568851546158) (lf 2105521) (lf 2105521)) (node (lf 6241820701) (lf 1157554856941944858) (lf 6241820701) (lf 6241820701)) (node (lf 3539273) (lf 9076491721079005593622) (lf 3539273) (lf 3539273))) (node (node (lf 1044936280432255140) (lf 7895918118056491204636) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 120410282221707) (lf 918836587021303866) (lf 120410282221707) (lf 120410282221707)) (node (lf 15906726091) (lf 945864784204152902) (lf 15906726091) (lf 15906726091)) (node (lf 810737553325326360) (lf 134151425392676) (lf 810737553325326360) (lf 810737553325326360)))) (node (node (node (lf 112711552966797) (lf 927837191689322542) (lf 1098987168514752562) (lf 112711552966797)) (node (lf 103366442524836) (lf 8855274911780210950174) (lf 103366442524836) (lf 103366442524836)) (node (lf 5772050515) (lf 1117012562812010586) (lf 5772050515) (lf 5772050515)) (node (lf 1117028512710705334) (lf 1098955282677383180) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118208171532435) (lf 112163273293900) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107765) (lf 8855355984270085161004) (lf 8389107765) (lf 8389107765)) (node (lf 1108004270019068054) (lf 1318932) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3375377) (lf 1107970178647539732) (lf 3375377) (lf 3375377))) (node (node (lf 52228882915351) (lf 1116971880747565072) (lf 52228882915351) (lf 52228882915351)) (node (lf 116561655931074) (lf 9150666020136072118318) (lf 116561655931074) (lf 116561655931074)) (node (lf 778321) (lf 1157562554194542628) (lf 778321) (lf 778321)) (node (lf 3490145) (lf 909809593067388950) (lf 3490145) (lf 3490145))) (node (node (lf 97318390243469) (lf 7822203199355556839452) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 1080966173606936634) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218401956012) (lf 1098993768604794962) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 810737553593761820) (lf 8707755005684329529380) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 113811198713999) (lf 963869287243235380) (lf 8560199086184591867974) (lf 113811198713999)) (node (lf 1107989974287310998) (lf 981871588641816606) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1744981) (lf 675616918576742412) (lf 1744981) (lf 1744981)) (node (lf 136905641238745) (lf 84671925010446) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 972878685320454294) (lf 1117010366271782998) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4228309023) (lf 8855247898978539700270) (lf 4228309023) (lf 4228309023)) (node (lf 14564384921) (lf 141303619682324) (lf 14564384921) (lf 14564384921)) (node (lf 3490077) (lf 14093533204) (lf 3490077) (lf 3490077))) (node (node (lf 720663361889681550) (lf 7527028270378879615000) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1646665) (lf 963869284760207412) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 17248911468) (lf 1990891) (lf 1990891)) (node (lf 3375485) (lf 90170288537626) (lf 3375485) (lf 3375485))) (node (node (lf 385039) (lf 837755300919853084) (lf 385039) (lf 385039)) (node (lf 1062963875027697804) (lf 1080973870054113352) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584161841) (lf 78074720927756) (lf 7584161841) (lf 7584161841)) (node (lf 810737553727979550) (lf 16375513138) (lf 810737553727979550) (lf 810737553727979550))))) (node (node (node (node (lf 11342651537) (lf 918826693899681832) (lf 129755928952906) (lf 11342651537)) (node (lf 11879702697) (lf 1080949680932519964) (lf 11879702697) (lf 11879702697)) (node (lf 114363102478478) (lf 9150539936938691559502) (lf 114363102478478) (lf 114363102478478)) (node (lf 68727329169461) (lf 84671790792716) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14026940559) (lf 954865386523361338) (lf 14026940559) (lf 14026940559)) (node (lf 12416524441) (lf 8855364989270316662824) (lf 12416524441) (lf 12416524441)) (node (lf 134154915848402) (lf 1157560353560641548) (lf 134154915848402) (lf 134154915848402)) (node (lf 1130536563082215610) (lf 891790796242960398) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 120407194820747) (lf 8043483056850111528976) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564857) (lf 7896107279136445759534) (lf 1564857) (lf 1564857)) (node (lf 138003407790235) (lf 141297579343898) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375425) (lf 1098987168514752532) (lf 3375425) (lf 3375425))) (node (node (lf 98967322140834) (lf 963853891597418520) (lf 98967322140834) (lf 98967322140834)) (node (lf 15638077641) (lf 981884782781349942) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915977) (lf 1157533969039278148) (lf 136904835915977) (lf 136904835915977)) (node (lf 918823943845543952) (lf 1107970178647736346) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 1155085) (lf 954870334929666092) (lf 135256305746036) (lf 1155085)) (node (lf 33538661834789) (lf 7896017198347805163550) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948559) (lf 116556689277012) (lf 16174948559) (lf 16174948559)) (node (lf 69277286588502) (lf 107761535320076) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 47830836387863) (lf 109962102538312) (lf 47830836387863) (lf 47830836387863)) (node (lf 137451705696443) (lf 7527082324569524437036) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441748167) (lf 1157540562485264398) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056895) (lf 882787994900283412) (lf 1056895) (lf 1056895))) (node (node (lf 85837127537679366701088780) (lf 900799098767605776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 8043735274921919152174) (lf 1630403) (lf 1630403)) (node (lf 6376087639) (lf 11006148641) (lf 6376087639) (lf 6376087639)) (node (lf 3359055) (lf 9076536757075279380502) (lf 3359055) (lf 3359055))) (node (node (lf 475180) (lf 711654511353249820) (lf 475180) (lf 475180)) (node (lf 8634058124478226456770) (lf 927843786276061242) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930637) (lf 1157559257941311558) (lf 68727060930637) (lf 68727060930637)) (node (lf 900809545872900120) (lf 909817289648783396) (lf 900809545872900120) (lf 900809545872900120)))) (node (node (node (lf 918828892453707914) (lf 963865988708352046) (lf 1107996566926999602) (lf 918828892453707914)) (node (lf 134153036538020) (lf 8043699237328807100446) (lf 134153036538020) (lf 134153036538020)) (node (lf 133605092925651) (lf 131949852065904) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528440295513) (lf 8707754992490189996044) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 963870386017198226) (lf 963883583041880142) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685107381) (lf 927836089694666796) (lf 12685107381) (lf 12685107381)) (node (lf 5973401673) (lf 107762944606228) (lf 5973401673) (lf 5973401673)) (node (lf 3490065) (lf 882795691481792532) (lf 3490065) (lf 3490065))) (node (node (lf 34636696838159) (lf 6715317487938654404632) (lf 34636696838159) (lf 34636696838159)) (node (lf 47284235075655) (lf 1116988373556199470) (lf 47284235075655) (lf 47284235075655)) (node (lf 1056849) (lf 13154656324) (lf 1056849) (lf 1056849)) (node (lf 3441009) (lf 1107967979624480790) (lf 3441009) (lf 3441009))) (node (node (lf 130304812884133) (lf 7822230220953321111580) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082885) (lf 7896125307828606435400) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523751471) (lf 1157554862176436328) (lf 8523751471) (lf 8523751471)) (node (lf 918823944650850332) (lf 9076743930354720194596) (lf 918823944650850332) (lf 918823944650850332)))) (node (node (node (lf 113811198828687) (lf 98966986276916) (lf 9076843030437243453514) (lf 113811198828687)) (node (lf 1515577) (lf 86869875327006) (lf 1515577) (lf 1515577)) (node (lf 51132995625029) (lf 738667307118895116) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445854496202495295672) (lf 8559982882616152113166) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 50031738724379) (lf 119857707204698) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341855) (lf 7600878309163263246382) (lf 8523341855) (lf 8523341855)) (node (lf 16711885001) (lf 1157509776696098838) (lf 16711885001) (lf 16711885001)) (node (lf 3473695) (lf 16509747220) (lf 3473695) (lf 3473695))) (node (node (lf 1318945) (lf 6715425574329711493144) (lf 1318945) (lf 1318945)) (node (lf 57729796874311) (lf 8043618185729653817398) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990819) (lf 16778535034) (lf 1990819) (lf 1990819)) (node (lf 3473789) (lf 107762474844186) (lf 3473789) (lf 3473789))) (node (node (lf 11812593806) (lf 8043699236229295472668) (lf 11812593806) (lf 11812593806)) (node (lf 5436465227) (lf 8855365009061525962828) (lf 5436465227) (lf 5436465227)) (node (lf 1153054011597586640) (lf 9002650696090946486284) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 900809546275553310) (lf 111063828348996) (lf 900809546275553310) (lf 900809546275553310)))))) (node (node (node (node (node (lf 1335435) (lf 954852741804097566) (lf 135253084520516) (lf 1335435)) (node (lf 3288719405) (lf 8855364982673246896156) (lf 3288719405) (lf 3288719405)) (node (lf 52232104534031) (lf 8855401037858544992332) (lf 52232104534031) (lf 52232104534031)) (node (lf 16577896691) (lf 9395404812) (lf 16577896691) (lf 16577896691))) (node (node (lf 927837191354310794) (lf 954863187500105782) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825639449) (lf 9150368779262130241576) (lf 3825639449) (lf 3825639449)) (node (lf 64327135158293) (lf 9396297740) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827243499579) (lf 7453223274187839537166) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 87421711769747) (lf 131954482593904) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819292319) (lf 819750798014988334) (lf 12819292319) (lf 12819292319)) (node (lf 67626206978131) (lf 891795194289332246) (lf 67626206978131) (lf 67626206978131)) (node (lf 3457321) (lf 129749620244500) (lf 3457321) (lf 3457321))) (node (node (lf 1319071) (lf 7600878297068635340824) (lf 1319071) (lf 1319071)) (node (lf 114912455614661) (lf 7896134305132256542774) (lf 114912455614661) (lf 114912455614661)) (node (lf 135255501365446) (lf 141300800766002) (lf 135255501365446) (lf 135255501365446)) (node (lf 3408255) (lf 129752707727386) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13423018128) (lf 1080956280485314600) (lf 129756465823826) (lf 13423018128)) (node (lf 16174686381) (lf 7527046288075924013086) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 981897976920883278) (lf 5436465225) (lf 5436465225)) (node (lf 136905641074869) (lf 9224065668171392303116) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14161207443) (lf 1116994973108994106) (lf 14161207443) (lf 14161207443)) (node (lf 4228341811) (lf 9150566937645734903848) (lf 4228341811) (lf 4228341811)) (node (lf 48934106587159) (lf 693632410155433998) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852675792889672658419772) (lf 8707745986390446866446) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8043492070650799079562) (lf 7527046280379342618640) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548465) (lf 7600977388355065577518) (lf 1548465) (lf 1548465)) (node (lf 1126020317460381850) (lf 1157536165243994138) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522881) (lf 1108000964973576212) (lf 3522881) (lf 3522881))) (node (node (lf 10920940896786848227364) (lf 83571340443672) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 49483258363979) (lf 100064014860342) (lf 49483258363979) (lf 49483258363979)) (node (lf 136904835670185) (lf 1157552660737228868) (lf 136904835670185) (lf 136904835670185)) (node (lf 89619862372368) (lf 11006263332) (lf 89619862372368) (lf 89619862372368)))) (node (node (node (lf 95117487743115) (lf 94568939749420) (lf 945863679390810162) (lf 95117487743115)) (node (lf 64324987412501) (lf 819742001921966110) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948553) (lf 1117010363654537302) (lf 16174948553) (lf 16174948553)) (node (lf 136905775308983) (lf 129751768203276) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 87421443301523) (lf 954875284275494988) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548349) (lf 7600896322462261133356) (lf 1548349) (lf 1548349)) (node (lf 135804250415255) (lf 1157562552718147598) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105585) (lf 1107967979624251412) (lf 2105585) (lf 2105585))) (node (node (lf 87971467575436) (lf 8855364976076177129488) (lf 87971467575436) (lf 87971467575436)) (node (lf 5167980613) (lf 8855401021365870575662) (lf 5167980613) (lf 5167980613)) (node (lf 8523604055) (lf 1157533966891794468) (lf 8523604055) (lf 8523604055)) (node (lf 3359067) (lf 115458787917846) (lf 3359067) (lf 3359067))) (node (node (lf 4094009381) (lf 6862963500321660567580) (lf 4094009381) (lf 4094009381)) (node (lf 1679437) (lf 963872583295090746) (lf 1679437) (lf 1679437)) (node (lf 68177238007852) (lf 1157554860163170378) (lf 68177238007852) (lf 68177238007852)) (node (lf 963859940656201752) (lf 1125990074983792676) (lf 963859940656201752) (lf 963859940656201752)))) (node (node (node (lf 43433863553039) (lf 95668451393582) (lf 1126015363751493682) (lf 43433863553039)) (node (lf 65424767508503) (lf 8855364983772758523934) (lf 65424767508503) (lf 65424767508503)) (node (lf 120410953375891) (lf 134151224172660) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950943288) (lf 9076861010750892507148) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10330428900450345598996) (lf 963886879429279828) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12684992669) (lf 9150666019036560490540) (lf 12684992669) (lf 12684992669)) (node (lf 5973385241) (lf 115459526115348) (lf 5973385241) (lf 5973385241)) (node (lf 3473689) (lf 1098968476816801812) (lf 3473689) (lf 3473689))) (node (node (lf 86441664369572614550798358) (lf 6420178589958019465240) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 118211393167559) (lf 8043618184630142189620) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105553) (lf 13288611910) (lf 2105553) (lf 2105553)) (node (lf 3375481) (lf 8560181045397803286550) (lf 3375481) (lf 3375481))) (node (node (lf 1062946280693858444) (lf 8043600157037493141532) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871693) (lf 9150512912042392404040) (lf 130305886871693) (lf 130305886871693)) (node (lf 7516831790) (lf 1157560360003092588) (lf 7516831790) (lf 7516831790)) (node (lf 1080953531236483100) (lf 9224480012531250675748) (lf 1080953531236483100) (lf 1080953531236483100))))) (node (node (node (node (lf 106663500726410) (lf 1080953531370700830) (lf 127556637229126) (lf 106663500726410)) (node (lf 3288703017) (lf 8855401011470265925660) (lf 3288703017) (lf 3288703017)) (node (lf 100948774286038799349235726) (lf 981896877275037772) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880275) (lf 1044912086343385100) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389081661512728588) (lf 1116992774085738550) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8120639513) (lf 8043618178033072422952) (lf 8120639513) (lf 8120639513)) (node (lf 102762974726248130400518164) (lf 1157533965281181708) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 138005018534075) (lf 108861181181966) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 120407060603027) (lf 10939777148) (lf 120407060603027) (lf 120407060603027)) (node (lf 516153) (lf 7822257252446690033710) (lf 516153) (lf 516153)) (node (lf 50033349713947) (lf 1157554856673509398) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457325) (lf 891820483057057812) (lf 3457325) (lf 3457325))) (node (node (lf 1351843) (lf 8043618169236979400728) (lf 1351843) (lf 1351843)) (node (lf 14027399367) (lf 8855392018564662329398) (lf 14027399367) (lf 14027399367)) (node (lf 62129453998121) (lf 141302814277682) (lf 62129453998121) (lf 62129453998121)) (node (lf 734172510832263184) (lf 882790193923768346) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 9597722763) (lf 810742501865848876) (lf 129757942218856) (lf 9597722763)) (node (lf 32439284441139) (lf 6862972508620426952734) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965261) (lf 1117005965742243918) (lf 7583965261) (lf 7583965261)) (node (lf 134706416484532) (lf 7305649320498383061004) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 29139004497941) (lf 918844288233209928) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959840795) (lf 92367433465896) (lf 3959840795) (lf 3959840795)) (node (lf 65426781003847) (lf 17248141326) (lf 65426781003847) (lf 65426781003847)) (node (lf 8523833463) (lf 9224263827654508593166) (lf 8523833463) (lf 8523833463))) (node (node (lf 8043618172539877081226) (lf 7822203192758487072784) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515681) (lf 7822347324439237607470) (lf 1515681) (lf 1515681)) (node (lf 6241869853) (lf 1044923634571608090) (lf 6241869853) (lf 6241869853)) (node (lf 3424585) (lf 1126034055449444372) (lf 3424585) (lf 3424585))) (node (node (lf 15637749925) (lf 6862900449926877265948) (lf 15637749925) (lf 15637749925)) (node (lf 120410416455883) (lf 8043699252721969889338) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117020816129196200) (lf 1157560357318737988) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 878296495538143256) (lf 115459727441956) (lf 878296495538143256) (lf 878296495538143256)))) (node (node (node (lf 95118293082253) (lf 837765199141748782) (lf 909835981346619442) (lf 95118293082253)) (node (lf 93091568025198314593222676) (lf 7822257243650597011486) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 1080983765658763354) (lf 1728595) (lf 1728595)) (node (lf 1117028513516142774) (lf 882782497342373900) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 118208171548823) (lf 1117004868713644108) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107771) (lf 7600977387255553949740) (lf 8389107771) (lf 8389107771)) (node (lf 135804116066455) (lf 90170758299668) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 84665750994964) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 9150666003643397701648) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 9150566940944269787182) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 1157554857613033508) (lf 8523603999) (lf 8523603999)) (node (lf 3408225) (lf 135249997512726) (lf 3408225) (lf 3408225))) (node (node (lf 7315234829) (lf 774704906270769180) (lf 7315234829) (lf 7315234829)) (node (lf 59929625469003) (lf 981886981804605498) (lf 59929625469003) (lf 59929625469003)) (node (lf 132507057627309) (lf 1157552661676752978) (lf 132507057627309) (lf 132507057627309)) (node (lf 89620399243288) (lf 9002893903664964468772) (lf 89620399243288) (lf 89620399243288)))) (node (node (node (lf 113809185431691) (lf 918833290969448500) (lf 1108019656671526962) (lf 113809185431691)) (node (lf 11437512784544570728470) (lf 8855419026968287068190) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 8929188018558074372242) (lf 88520081440780) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775554793) (lf 78068681179150) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330573028833030774804) (lf 116559172321364) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4228341791) (lf 94566456721452) (lf 4228341791) (lf 4228341791)) (node (lf 14564384981) (lf 129753177489428) (lf 14564384981) (lf 14564384981)) (node (lf 3391773) (lf 13153894420) (lf 3391773) (lf 3391773))) (node (node (lf 105014032031895) (lf 7600770210677578252312) (lf 105014032031895) (lf 105014032031895)) (node (lf 1035941177416278210) (lf 8855364995867386429492) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1990887) (lf 14094180434) (lf 1990887) (lf 1990887)) (node (lf 3473785) (lf 9076743922658138800150) (lf 3473785) (lf 3473785))) (node (node (lf 1433647) (lf 8043618171436002656284) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 981894678251782216) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194641) (lf 1157562559697469558) (lf 7584194641) (lf 7584194641)) (node (lf 756694358199435294) (lf 14093533234) (lf 756694358199435294) (lf 756694358199435294))))) (node (node (node (node (lf 303125) (lf 783718705078321192) (lf 137452242026566) (lf 303125)) (node (lf 7583703081) (lf 981870488995971100) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 1080976069211586636) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 82472767504396) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956877) (lf 900822190994817082) (lf 9731956877) (lf 9731956877)) (node (lf 12416622761) (lf 8043681228427855724584) (lf 12416622761) (lf 12416622761)) (node (lf 134704738771141) (lf 1062926485121409036) (lf 134704738771141) (lf 134704738771141)) (node (lf 138004951417018) (lf 129751902421006) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 102815008776339) (lf 7600743184681767469072) (lf 102815008776339) (lf 102815008776339)) (node (lf 1056825) (lf 837765196524503086) (lf 1056825) (lf 1056825)) (node (lf 138003407855819) (lf 1157515274522755098) (lf 138003407855819) (lf 138003407855819)) (node (lf 3359031) (lf 1107993268392067092) (lf 3359031) (lf 3359031))) (node (node (lf 99517413531813) (lf 918817895323631640) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 963870384271835190) (lf 14027399365) (lf 14027399365)) (node (lf 61579698176040) (lf 141303753916466) (lf 61579698176040) (lf 61579698176040)) (node (lf 810737552788455440) (lf 1044919782925025306) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 13624270987) (lf 918828892922937388) (lf 134156257230956) (lf 13624270987)) (node (lf 3892756531) (lf 6715425577628246376478) (lf 3892756531) (lf 3892756531)) (node (lf 7583965201) (lf 1080980467258097748) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511223) (lf 9002749775282748817420) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 46732801187861) (lf 963880282359513160) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393243) (lf 783720901484331052) (lf 138001394393243) (lf 138001394393243)) (node (lf 65426780905495) (lf 1157533965415399438) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800639) (lf 738672804676943892) (lf 8523800639) (lf 8523800639))) (node (node (lf 33537051025421) (lf 819734305474789392) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105505) (lf 9150512897748741242926) (lf 2105505) (lf 2105505)) (node (lf 8389369933) (lf 1157559254988521498) (lf 8389369933) (lf 8389369933)) (node (lf 3391821) (lf 9224065673668950442006) (lf 3391821) (lf 3391821))) (node (node (lf 3959808045) (lf 8043492070646436053020) (lf 3959808045) (lf 3959808045)) (node (lf 129206375243915) (lf 8043708259921224646714) (lf 129206375243915) (lf 129206375243915)) (node (lf 16846250187) (lf 1157540566243360838) (lf 16846250187) (lf 16846250187)) (node (lf 819744752580083736) (lf 135250937036836) (lf 819744752580083736) (lf 819744752580083736)))) (node (node (node (lf 774704907479523466) (lf 927848737299611694) (lf 1107994367903711282) (lf 774704907479523466)) (node (lf 1098981675520925860) (lf 9150422816960100646942) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6040485971) (lf 119855224160346) (lf 6040485971) (lf 6040485971)) (node (lf 1112522164304265398) (lf 1107962482066341900) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782210711) (lf 954876381639639118) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 918828890305691692) (lf 4094009373) (lf 4094009373)) (node (lf 1108004270018969750) (lf 2105364) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3408145) (lf 1125984577425457172) (lf 3408145) (lf 3408145))) (node (node (lf 34636696870927) (lf 1116971880881782800) (lf 34636696870927) (lf 34636696870927)) (node (lf 116561924366530) (lf 1080959576402952238) (lf 116561924366530) (lf 116561924366530)) (node (lf 761945) (lf 1318962) (lf 761945) (lf 761945)) (node (lf 3514795) (lf 945838390623223830) (lf 3514795) (lf 3514795))) (node (node (lf 130304007577765) (lf 8855220867485170778140) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344237589254090412032012) (lf 1116994970491748410) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307833036972) (lf 1157559258746617938) (lf 130307833036972) (lf 130307833036972)) (node (lf 819744752848519196) (lf 9002902910864219226148) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 96217938911371) (lf 1080962877555081268) (lf 8707773038774536716358) (lf 96217938911371)) (node (lf 135252279746710) (lf 9150666011339979096094) (lf 135252279746710) (lf 135252279746710)) (node (lf 48933972369477) (lf 1157507577001721868) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445854497302812360888) (lf 693632411296284686) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269787) (lf 117658683932758) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 9150395804158429397038) (lf 8523341879) (lf 8523341879)) (node (lf 14564368585) (lf 141303753916436) (lf 14564368585) (lf 14564368585)) (node (lf 3359007) (lf 15570108436) (lf 3359007) (lf 3359007))) (node (node (lf 855771900802187414) (lf 7527046284777389129752) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 44535120453701) (lf 8855419039062914973748) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925315) (lf 16375881844) (lf 1925315) (lf 1925315)) (node (lf 3391869) (lf 738675004639838234) (lf 3391869) (lf 3391869))) (node (node (lf 4228243471) (lf 837755301054070812) (lf 4228243471) (lf 4228243471)) (node (lf 1062962225558880396) (lf 1080973870188331080) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722695729) (lf 639588116256112652) (lf 62129722695729) (lf 62129722695729)) (node (lf 819744752982736926) (lf 16509747250) (lf 819744752982736926) (lf 819744752982736926))))) (node (node (node (node (lf 13490135185) (lf 927833893154439208) (lf 134153975529546) (lf 13490135185)) (node (lf 11879702673) (lf 1116978477951549468) (lf 11879702673) (lf 11879702673)) (node (lf 114363102445710) (lf 8855401038958056620110) (lf 114363102445710) (lf 114363102445710)) (node (lf 68177774944340) (lf 693631311784656908) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 14026940557) (lf 954870335869190202) (lf 14026940557) (lf 14026940557)) (node (lf 16711622825) (lf 9150512894450206359592) (lf 16711622825) (lf 16711622825)) (node (lf 134154714497220) (lf 1125988426924900364) (lf 134154714497220) (lf 134154714497220)) (node (lf 68727732084845) (lf 909805195020877838) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 120409073901723) (lf 702640715162943504) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564849) (lf 8855337970971087274030) (lf 1564849) (lf 1564849)) (node (lf 137453652033738) (lf 882794047985975322) (lf 137453652033738) (lf 137453652033738)) (node (lf 3408193) (lf 1107994367903711252) (lf 3408193) (lf 3408193))) (node (node (lf 98967590576290) (lf 9150666008041444212760) (lf 98967590576290) (lf 98967590576290)) (node (lf 15638143177) (lf 9150666024534118629430) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915945) (lf 1157536168062566468) (lf 136904835915945) (lf 136904835915945)) (node (lf 927831143100301328) (lf 9224254827052323602458) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 24740957921293) (lf 963864889196724268) (lf 137455329034356) (lf 24740957921293)) (node (lf 33538661834773) (lf 6863008537417445982238) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027448465) (lf 8855419057754612645974) (lf 14027448465) (lf 14027448465)) (node (lf 65978684325942) (lf 108861046964236) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 47832447000599) (lf 109962102554696) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004373065261210) (lf 7822230229749414133804) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804250415315) (lf 1157552657113350158) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056893) (lf 891795194289242132) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736280084) (lf 7896125277042280857616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 8855392014166615818286) (lf 1663171) (lf 1663171)) (node (lf 6376087631) (lf 11007172644) (lf 6376087631) (lf 6376087631)) (node (lf 3391829) (lf 10066739222) (lf 3391829) (lf 3391829))) (node (node (lf 475182) (lf 711654511487467548) (lf 475182) (lf 475182)) (node (lf 8043708269824413548682) (lf 8043735281518988918842) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930605) (lf 1157560357452955718) (lf 68727060930605) (lf 68727060930605)) (node (lf 918823944382414872) (lf 1044925280483164196) (lf 918823944382414872) (lf 918823944382414872)))) (node (node (node (lf 918828892453732493) (lf 981880387217866798) (lf 1126010965704917042) (lf 918828892453732493)) (node (lf 1098981675520925860) (lf 8855355976573503766558) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 118211795902611) (lf 136347898577016) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528440295481) (lf 9224263826554996965388) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 963870386419859607) (lf 1080977171206242382) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107373) (lf 963864886713696300) (lf 12685107373) (lf 12685107373)) (node (lf 8120901719) (lf 141300398063636) (lf 8120901719) (lf 8120901719)) (node (lf 3522833) (lf 891802890870751252) (lf 3522833) (lf 3522833))) (node (node (lf 52228882882575) (lf 6862891440528599253016) (lf 52228882882575) (lf 52228882882575)) (node (lf 47284235075655) (lf 95665968349230) (lf 47284235075655) (lf 47284235075655)) (node (lf 106390194915959185433296928) (lf 13154394180) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457393) (lf 7748515298953851863062) (lf 3457393) (lf 3457393))) (node (node (lf 130303739076749) (lf 8043591149838238384156) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 8855355999663247949896) (lf 130306155323595) (lf 130306155323595)) (node (lf 7583948847) (lf 1157559260223012968) (lf 7583948847) (lf 7583948847)) (node (lf 927831143905607708) (lf 9076843009546522525732) (lf 927831143905607708) (lf 927831143905607708)))) (node (node (node (lf 783713206245908618) (lf 837769597188259894) (lf 9076861061328427384936) (lf 783713206245908618)) (node (lf 3825655861) (lf 7379481348182792060968) (lf 3825655861) (lf 3825655861)) (node (lf 64327672045651) (lf 738678858970333196) (lf 64327672045651) (lf 64327672045651)) (node (lf 2056315) (lf 9076491716680959082510) (lf 2056315) (lf 2056315))) (node (node (lf 50031738740763) (lf 1117024659922944112) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325111) (lf 7822239238048180518958) (lf 12819325111) (lf 12819325111)) (node (lf 14564270233) (lf 10805755926) (lf 14564270233) (lf 14564270233)) (node (lf 3490079) (lf 16778215444) (lf 3490079) (lf 3490079))) (node (node (lf 270367) (lf 6862999526919656341528) (lf 270367) (lf 270367)) (node (lf 57730333745221) (lf 837769594571014198) (lf 57730333745221) (lf 57730333745221)) (node (lf 1089999768120737954) (lf 17249026170) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3506557) (lf 108861986488346) (lf 3506557) (lf 3506557))) (node (node (lf 104465417232526) (lf 8855355975473992138780) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436465223) (lf 927853681746493516) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011597586608) (lf 9076437672385918910476) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 900827138461597726) (lf 115461874925636) (lf 900827138461597726) (lf 900827138461597726)))))) (node (node (node (node (node (lf 1597579) (lf 954870333990141982) (lf 137452107808836) (lf 1597579)) (node (lf 3288719401) (lf 927827293601644572) (lf 3288719401) (lf 3288719401)) (node (lf 5302214671) (lf 9150548943038434689100) (lf 5302214671) (lf 5302214671)) (node (lf 16846332147) (lf 76969169551372) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 963870386754863158) (lf 1187857) (lf 1187857)) (node (lf 8120639541) (lf 783718702461075496) (lf 8120639541) (lf 8120639541)) (node (lf 51132995510293) (lf 17248124940) (lf 51132995510293) (lf 51132995510293)) (node (lf 69277555056698) (lf 8707601871202370748430) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 102815008792731) (lf 136350381604984) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819226783) (lf 819750798149206062) (lf 12819226783) (lf 12819226783)) (node (lf 52232909905995) (lf 909815645481811990) (lf 52232909905995) (lf 52232909905995)) (node (lf 3506473) (lf 134148203626516) (lf 3506473) (lf 3506473))) (node (node (lf 1319069) (lf 7896026202248525037592) (lf 1319069) (lf 1319069)) (node (lf 119310502125765) (lf 8855364996966898057270) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 115454224252961) (lf 1908841) (lf 1908841)) (node (lf 3441023) (lf 134150754304026) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13423149200) (lf 1116985077504344104) (lf 134154512400466) (lf 13423149200)) (node (lf 11879653521) (lf 8043555122140730982430) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 9150666037728258162766) (lf 7583965263) (lf 7583965263)) (node (lf 136355885498580) (lf 90169349013516) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 14161240211) (lf 102265521143866) (lf 14161240211) (lf 14161240211)) (node (lf 34638576115739) (lf 981877086065737768) (lf 34638576115739) (lf 34638576115739)) (node (lf 48934106488855) (lf 693632416597884942) (lf 48934106488855) (lf 48934106488855)) (node (lf 114852675792889672658288700) (lf 8560181040999756775438) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043618172539944263826) (lf 774698309201002512) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1548449) (lf 8855355985369596788782) (lf 1548449) (lf 1548449)) (node (lf 6241869909) (lf 945840589646340122) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 1108013059601661972) (lf 3547567) (lf 3547567))) (node (node (lf 11879653541) (lf 6198817663272125448220) (lf 11879653541) (lf 11879653541)) (node (lf 5235114059) (lf 8043681238323460374586) (lf 5235114059) (lf 5235114059)) (node (lf 1117024664621465800) (lf 1157554859760517188) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 734172511369134104) (lf 107763145932836) (lf 734172511369134104) (lf 734172511369134104)))) (node (node (node (lf 112709673787531) (lf 94568939765804) (lf 1098986069003108402) (lf 112709673787531)) (node (lf 33538661720085) (lf 819742002056183838) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027399313) (lf 1117010363788755030) (lf 14027399313) (lf 14027399313)) (node (lf 135805995245751) (lf 134149814779916) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615582834835) (lf 963882481382768716) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094124085) (lf 8043618180232095678508) (lf 4094124085) (lf 4094124085)) (node (lf 135804116164807) (lf 88520752545812) (lf 135804116164807) (lf 135804116164807)) (node (lf 3416479) (lf 1125982378402168852) (lf 3416479) (lf 3416479))) (node (node (lf 103364831715482) (lf 927820696531877904) (lf 103364831715482) (lf 103364831715482)) (node (lf 5704851525) (lf 9150548926545760272430) (lf 5704851525) (lf 5704851525)) (node (lf 6376054815) (lf 1157536165915082788) (lf 6376054815) (lf 6376054815)) (node (lf 3391835) (lf 127553416003606) (lf 3391835) (lf 3391835))) (node (node (lf 3020201997) (lf 7527046286976412385308) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162635) (lf 8855419042361449857082) (lf 59928820162635) (lf 59928820162635)) (node (lf 61579966644268) (lf 1157559258209747018) (lf 61579966644268) (lf 61579966644268)) (node (lf 963877532842246168) (lf 7305793448880598712356) (lf 963877532842246168) (lf 963877532842246168)))) (node (node (node (lf 43433863667727) (lf 819754099167117364) (lf 1108013059601662002) (lf 43433863667727)) (node (lf 34638307680279) (lf 927828393113272350) (lf 34638307680279) (lf 34638307680279)) (node (lf 133605092909203) (lf 141303753916449) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955258445950812216) (lf 9224434963340837355532) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10330573015638421454868) (lf 1117009266760155220) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1564735) (lf 1080958477025542188) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 141301337702420) (lf 8120901705) (lf 8120901705)) (node (lf 3490073) (lf 1107975676205760532) (lf 3490073) (lf 3490073))) (node (node (lf 86441664369572614550798350) (lf 6641539518842936737816) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 127007486189767) (lf 9150422829054728552500) (lf 127007486189767) (lf 127007486189767)) (node (lf 1712289) (lf 17248600134) (lf 1712289) (lf 1712289)) (node (lf 3408249) (lf 9076689879462610255894) (lf 3408249) (lf 3408249))) (node (node (lf 1062952877965025420) (lf 819740902544556060) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306155323589) (lf 927851482857455688) (lf 130306155323589) (lf 130306155323589)) (node (lf 8456355886) (lf 1157562559026380908) (lf 8456355886) (lf 8456355886)) (node (lf 1116982328255512604) (lf 13153894450) (lf 1116982328255512604) (lf 1116982328255512604))))) (node (node (node (node (lf 172045) (lf 1116982328389730334) (lf 129755660517446) (lf 172045)) (node (lf 3288702993) (lf 963856090620674076) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300615) (lf 981896877409255500) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315731) (lf 1062926485121302540) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072140) (lf 100066497888310) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 837761897989619752) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530437) (lf 1157536164304470028) (lf 119311307530437) (lf 119311307530437)) (node (lf 138004481663163) (lf 111060204470286) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 102814874558603) (lf 13087260796) (lf 102814874558603) (lf 102814874558603)) (node (lf 516145) (lf 8043618181331607306286) (lf 516145) (lf 516145)) (node (lf 67626072694811) (lf 1157560354231730198) (lf 67626072694811) (lf 67626072694811)) (node (lf 3506477) (lf 945863679390810132) (lf 3506477) (lf 3506477))) (node (node (lf 1351717) (lf 837753102030815256) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 954863185017077814) (lf 14564270279) (lf 14564270279)) (node (lf 66527500509225) (lf 141303082745906) (lf 66527500509225) (lf 66527500509225)) (node (lf 734173610343907344) (lf 891797393312727066) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 10403029131) (lf 819749701120606252) (lf 134155988795496) (lf 10403029131)) (node (lf 31889461510195) (lf 7600842271570151194654) (lf 31889461510195) (lf 31889461510195)) (node (lf 5436448785) (lf 113258154393678) (lf 5436448785) (lf 5436448785)) (node (lf 136355885252788) (lf 7453223273088327909388) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 46731190542357) (lf 927851485340483656) (lf 46731190542357) (lf 46731190542357)) (node (lf 8254873651) (lf 6862972516317008347180) (lf 8254873651) (lf 8254873651)) (node (lf 47834326425623) (lf 882794047180668942) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243728991) (lf 8560199055398266290190) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1286173) (lf 8855220860888101011472) (lf 1286173) (lf 1286173)) (node (lf 2105529) (lf 7896134300734210031662) (lf 2105529) (lf 2105529)) (node (lf 6241820749) (lf 1157552657918656538) (lf 6241820749) (lf 6241820749)) (node (lf 3457353) (lf 1126035154961088532) (lf 3457353) (lf 3457353))) (node (node (lf 15637815465) (lf 7379409283991684235292) (lf 15637815465) (lf 15637815465)) (node (lf 129206509478091) (lf 8855355991966666555450) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117024664621220008) (lf 1157562556342026308) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 783715955561054232) (lf 127554355527716) (lf 783715955561054232) (lf 783715955561054232)))) (node (node (node (lf 112710479126669) (lf 900815593925050414) (lf 945864778902454322) (lf 112710479126669)) (node (lf 134702591025317) (lf 7896044219945569435678) (lf 134702591025317) (lf 134702591025317)) (node (lf 50033618231379) (lf 1080983765792981082) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117028513516011702) (lf 945832893065084940) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 118209782161559) (lf 112161125793868) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 7896125292435443646508) (lf 4094074925) (lf 4094074925)) (node (lf 1108004270019068102) (lf 90168610816020) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3547567) (lf 909811792090447892) (lf 3547567) (lf 3547567))) (node (node (lf 17044242358287) (lf 1080943083728535568) (lf 17044242358287) (lf 17044242358287)) (node (lf 954875284611965122) (lf 981880384600621102) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 778333) (lf 1157559255659610148) (lf 778333) (lf 778333)) (node (lf 3440993) (lf 137449020801046) (lf 3440993) (lf 3440993))) (node (node (lf 59926403915789) (lf 6862972507520915324956) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 9150666026733141884986) (lf 59928551710733) (lf 59928551710733)) (node (lf 131957302051020) (lf 1157554860700041298) (lf 131957302051020) (lf 131957302051020)) (node (lf 734173611149213724) (lf 9076680879959936892964) (lf 734173611149213724) (lf 734173611149213724)))) (node (node (node (lf 96217938927759) (lf 927840490224205876) (lf 9076689904751377694788) (lf 96217938927759)) (node (lf 104465954168982) (lf 9150566932148176764958) (lf 104465954168982) (lf 104465954168982)) (node (lf 8929206032956583854226) (lf 141296639574028) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775554777) (lf 1098956382188765198) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12416393367) (lf 981902377450422358) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 6862999539014284247086) (lf 8523341883) (lf 8523341883)) (node (lf 14564384969) (lf 141303082745876) (lf 14564384969) (lf 14564384969)) (node (lf 3440925) (lf 13288128532) (lf 3440925) (lf 3440925))) (node (node (lf 105014032031887) (lf 711652312329994264) (lf 105014032031887) (lf 105014032031887)) (node (lf 1035945575462789314) (lf 8855392017465150701620) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892547) (lf 17248698450) (lf 1892547) (lf 1892547)) (node (lf 3506553) (lf 9076897045045469675542) (lf 3506553) (lf 3506553))) (node (node (lf 401455) (lf 8855274910680699322396) (lf 401455) (lf 401455)) (node (lf 1062963875027697860) (lf 981894678385999944) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584194609) (lf 5682236762817187397644) (lf 7584194609) (lf 7584194609)) (node (lf 774708756708950046) (lf 15570108466) (lf 774708756708950046) (lf 774708756708950046))))) (node (node (node (node (lf 565269) (lf 837761900606865448) (lf 115462277578826) (lf 565269)) (node (lf 7583703057) (lf 981870489130188828) (lf 7583703057) (lf 7583703057)) (node (lf 114363102478534) (lf 1117004866230616140) (lf 114363102478534) (lf 114363102478534)) (node (lf 68727597867061) (lf 7231799293808627335180) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697059469) (lf 918836589504331834) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622745) (lf 900812292907139112) (lf 12416622745) (lf 12416622745)) (node (lf 1098997070630109380) (lf 1157554856002420748) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 138004414546106) (lf 134149948997646) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 120407194820755) (lf 5829873768000938803216) (lf 120407194820755) (lf 120407194820755)) (node (lf 96718788214909369626001440) (lf 837765196658720814) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 120410684874907) (lf 10805788698) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424567) (lf 1126007667169984532) (lf 3424567) (lf 3424567))) (node (node (lf 810742502202319010) (lf 927825094578389016) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14564270277) (lf 8855419040162426601526) (lf 14564270277) (lf 14564270277)) (node (lf 65977744687144) (lf 137449758998578) (lf 65977744687144) (lf 65977744687144)) (node (lf 819744752043212816) (lf 1062934181702942746) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 13624369291) (lf 927836092177694764) (lf 135255768875116) (lf 13624369291)) (node (lf 1482805) (lf 6862999530218191224862) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 1117009264142909524) (lf 14027448525) (lf 14027448525)) (node (lf 66528440148023) (lf 9076536751577721241612) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1237015) (lf 1080973872671359048) (lf 1237015) (lf 1237015)) (node (lf 138001528610971) (lf 783720901618548780) (lf 138001528610971) (lf 138001528610971)) (node (lf 103367511432038939215151126) (lf 909815644944941070) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 115457138711704186634616894) (lf 10066509844) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 51129237069837) (lf 8043618164838932889616) (lf 51129237069837) (lf 51129237069837)) (node (lf 9445588753034933305504) (lf 927837189072076846) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241755165) (lf 1157560354500165658) (lf 6241755165) (lf 6241755165)) (node (lf 3457357) (lf 90170020102166) (lf 3457357) (lf 3457357))) (node (node (lf 3892690988) (lf 8855148809891132719132) (lf 3892690988) (lf 3892690988)) (node (lf 129207314800843) (lf 8855364999165921312826) (lf 129207314800843) (lf 129207314800843)) (node (lf 137454793089226) (lf 1157552660871446598) (lf 137454793089226) (lf 137454793089226)) (node (lf 837759151089598488) (lf 137449960325156) (lf 837759151089598488) (lf 837759151089598488)))) (node (node (node (lf 918820095555379338) (lf 954858789453594670) (lf 1126008766681628722) (lf 918820095555379338)) (node (lf 134153036562613) (lf 837756400431480862) (lf 134153036562613) (lf 134153036562613)) (node (lf 6040502355) (lf 1117024657305698416) (lf 6040502355) (lf 6040502355)) (node (lf 2039929) (lf 1125976880844259340) (lf 2039929) (lf 2039929))) (node (node (lf 819742003801809042) (lf 954876383787122766) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8389107757) (lf 918828890439909420) (lf 8389107757) (lf 8389107757)) (node (lf 1108003719927611542) (lf 17247387668) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3440913) (lf 11006148628) (lf 3440913) (lf 3440913))) (node (node (lf 52228882915343) (lf 79173293932560) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630279) (lf 1080959576537169966) (lf 1630279) (lf 1630279)) (node (lf 761937) (lf 2105394) (lf 761937) (lf 761937)) (node (lf 3539297) (lf 1044917583901769750) (lf 3539297) (lf 3539297))) (node (node (lf 130304007577741) (lf 783712105525526556) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947084) (lf 1116994970625966138) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957301805228) (lf 1157560358258262098) (lf 131957301805228) (lf 131957301805228)) (node (lf 837759151358033948) (lf 9076689887159191650340) (lf 837759151358033948) (lf 837759151358033948)))) (node (node (node (lf 113810124955787) (lf 1116991674574110772) (lf 9224281872839343685702) (lf 113810124955787)) (node (lf 1107989974287310998) (lf 1080950780444147742) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 64327403610195) (lf 693631310643806220) (lf 64327403610195) (lf 64327403610195)) (node (lf 9445854497302812229816) (lf 7305604285601620901902) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 32437673631771) (lf 117658683949142) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 810743598894448686) (lf 4228243487) (lf 4228243487)) (node (lf 16711885013) (lf 137449758998548) (lf 16711885013) (lf 16711885013)) (node (lf 3408159) (lf 15838576660) (lf 3408159) (lf 3408159))) (node (node (lf 855771900802187406) (lf 774702707247513624) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 48933166964805) (lf 1080962875072053300) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925283) (lf 17248977012) (lf 1925283) (lf 1925283)) (node (lf 3416479) (lf 9224110711864247484442) (lf 3416479) (lf 3416479))) (node (node (lf 104465417232526) (lf 900805695837372444) (lf 104465417232526) (lf 104465417232526)) (node (lf 1062963875027648652) (lf 109959619510344) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 111225898279994892218925104) (lf 8559928838321111941132) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 837759151492251678) (lf 16778215474) (lf 837759151492251678) (lf 837759151492251678))))) (node (node (node (node (lf 13490266257) (lf 954855490918711336) (lf 135253487173706) (lf 13490266257)) (node (lf 16174686383) (lf 85770363699228) (lf 16174686383) (lf 16174686383)) (node (lf 113813011087502) (lf 9150548944137946316878) (lf 113813011087502) (lf 113813011087502)) (node (lf 68177774944308) (lf 7305604284502109274124) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 14027202705) (lf 963872585778118714) (lf 14027202705) (lf 14027202705)) (node (lf 16711622809) (lf 927833890671411240) (lf 16711622809) (lf 16711622809)) (node (lf 134154915848388) (lf 1157562552583929868) (lf 134154915848388) (lf 134154915848388)) (node (lf 68727732019293) (lf 945833992576712718) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 120409073868947) (lf 6198817656675055681552) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564833) (lf 9150485876150976970798) (lf 1564833) (lf 1564833)) (node (lf 120410617757850) (lf 1157532866709061658) (lf 120410617757850) (lf 120410617757850)) (node (lf 3440961) (lf 945866977925742612) (lf 3440961) (lf 3440961))) (node (node (lf 1384489) (lf 1080947481909264408) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769540) (lf 1080963974583681078) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 945863679390810145) (lf 136905372803273) (lf 136905372803273)) (node (lf 927848735286345744) (lf 9224263834251578359834) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 42333143965709) (lf 981879287706239020) (lf 137455463252086) (lf 42333143965709)) (node (lf 64325524299827) (lf 7379517371482252951582) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027432137) (lf 9150666042126304673878) (lf 14027432137) (lf 14027432137)) (node (lf 69277219209270) (lf 111060070252556) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 47832447049751) (lf 927853684363739212) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004373065261210) (lf 8855247897879028072492) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 119311441748119) (lf 1157554856136638478) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056889) (lf 909809593067159572) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736280076) (lf 8043699229632225706000) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 9150539919346505515054) (lf 1728707) (lf 1728707)) (node (lf 8523604059) (lf 11006910500) (lf 8523604059) (lf 8523604059)) (node (lf 3424597) (lf 107762206408726) (lf 3424597) (lf 3424597))) (node (node (lf 1417261) (lf 6862945485923151052828) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 8855392020763685584954) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129722466349) (lf 1157562556476244038) (lf 62129722466349) (lf 62129722466349)) (node (lf 927831143637172248) (lf 1062939679261081636) (lf 927831143637172248) (lf 927831143637172248)))) (node (node (node (lf 1171471) (lf 1080959579020197934) (lf 1044950569250865202) (lf 1171471)) (node (lf 1499191) (lf 918821193724297246) (lf 1499191) (lf 1499191)) (node (lf 133605361361107) (lf 141300398063649) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528306077785) (lf 8707773006888699510796) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 963870386419851410) (lf 1117005968225271886) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107357) (lf 8855419034664868462636) (lf 12685107357) (lf 12685107357)) (node (lf 5973401625) (lf 141300532297748) (lf 5973401625) (lf 5973401625)) (node (lf 3375385) (lf 909817289648668692) (lf 3375385) (lf 3375385))) (node (node (lf 52231030431767) (lf 7895909108658213191704) (lf 52231030431767) (lf 52231030431767)) (node (lf 5235081287) (lf 7896026217641687826484) (lf 5235081287) (lf 5235081287)) (node (lf 1777873) (lf 17248583748) (lf 1777873) (lf 1777873)) (node (lf 3482023) (lf 8560172038198548529174) (lf 3482023) (lf 3482023))) (node (node (lf 130304812884109) (lf 810733703155580956) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082829) (lf 918844283468480584) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523472943) (lf 1157560359734657128) (lf 8523472943) (lf 8523472943)) (node (lf 954852741669879836) (lf 9003074047650059616292) (lf 954852741669879836) (lf 954852741669879836)))) (node (node (node (lf 927828394321764490) (lf 900819991971561526) (lf 9224480056511715786868) (lf 927828394321764490)) (node (lf 3825655833) (lf 7600842277067709333544) (lf 3825655833) (lf 3825655833)) (node (lf 51132995624981) (lf 1157515273583230988) (lf 51132995624981) (lf 51132995624981)) (node (lf 69827377979483) (lf 90169483231246) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 31887850700827) (lf 131952335093872) (lf 31887850700827) (lf 31887850700827)) (node (lf 12819325103) (lf 7896026214343152943150) (lf 12819325103) (lf 12819325103)) (node (lf 16711884953) (lf 17248206870) (lf 16711884953) (lf 16711884953)) (node (lf 3522847) (lf 107756703334420) (lf 3522847) (lf 3522847))) (node (node (lf 270365) (lf 7527082313574408159256) (lf 270365) (lf 270365)) (node (lf 12101460473106039095364) (lf 837769594705231926) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577798375) (lf 141300398063666) (lf 16577798375) (lf 16577798375)) (node (lf 3539325) (lf 111061009776666) (lf 3539325) (lf 3539325))) (node (node (lf 104465417232526) (lf 918820094212669468) (lf 104465417232526) (lf 104465417232526)) (node (lf 5302214727) (lf 927853681880711244) (lf 5302214727) (lf 5302214727)) (node (lf 1153054011597390000) (lf 675616911396077580) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 918823944785068062) (lf 127556503011396) (lf 918823944785068062) (lf 918823944785068062)))))) (node (node (node (node (node (lf 1335443) (lf 963859941058854942) (lf 111063962566726) (lf 1335443)) (node (lf 3288719377) (lf 8043735265026314502172) (lf 3288719377) (lf 3288719377)) (node (lf 6375989319) (lf 963882478765523020) (lf 6375989319) (lf 6375989319)) (node (lf 16443662547) (lf 882782497342128140) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175854093) (lf 963877534855512118) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825541145) (lf 783718702595293224) (lf 3825541145) (lf 3825541145)) (node (lf 64327135043605) (lf 882794047046451212) (lf 64327135043605) (lf 64327135043605)) (node (lf 68177976049722) (lf 9529868302) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 120407194837147) (lf 136352529088632) (lf 120407194837147) (lf 120407194837147)) (node (lf 860289795624386718) (lf 7379535394676855488558) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 52232909905947) (lf 1157552657650221078) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522857) (lf 135247849472020) (lf 3522857) (lf 3522857))) (node (node (lf 1319065) (lf 819738703387082776) (lf 1319065) (lf 1319065)) (node (lf 128106595147973) (lf 9150512902146787754038) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 115457378631730) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506559) (lf 135250265948186) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13423149208) (lf 92369916510248) (lf 135254024044626) (lf 13423149208)) (node (lf 16174686377) (lf 774706005782396958) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 1080977168588996686) (lf 5436465169) (lf 5436465169)) (node (lf 136355885498548) (lf 738667308058443788) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 115459056910483) (lf 102265521160250) (lf 115459056910483) (lf 115459056910483)) (node (lf 67624193450035) (lf 981877086199955496) (lf 67624193450035) (lf 67624193450035)) (node (lf 65427317907539) (lf 1157509776159227918) (lf 65427317907539) (lf 65427317907539)) (node (lf 114852675792889672121417788) (lf 8707754993589701623822) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618172539944263818) (lf 6862972500923845558288) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2105533) (lf 918829989817319470) (lf 2105533) (lf 2105533)) (node (lf 6241869901) (lf 945844442769276954) (lf 6241869901) (lf 6241869901)) (node (lf 3375433) (lf 1099008059235991572) (lf 3375433) (lf 3375433))) (node (node (lf 12416524453) (lf 6346391615862070296604) (lf 12416524453) (lf 12416524453)) (node (lf 6040420427) (lf 900822188377571386) (lf 6040420427) (lf 6040420427)) (node (lf 1117024664621465768) (lf 1098986069003108385) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 734173610880778264) (lf 108862657576996) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 112710479093899) (lf 810743601377476654) (lf 1107993268392067122) (lf 112710479093899)) (node (lf 64324987297813) (lf 7379535385880762466334) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 117656200904790) (lf 16174948497) (lf 16174948497)) (node (lf 135805189939383) (lf 135249326424076) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118207768879251) (lf 981896879892283468) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124077) (lf 837764097012875308) (lf 4094124077) (lf 4094124077)) (node (lf 118211661586583) (lf 141297579147284) (lf 118211661586583) (lf 118211661586583)) (node (lf 3449251) (lf 738675003700232212) (lf 3449251) (lf 3449251))) (node (node (lf 846764701413228684) (lf 8855391997673941401616) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5704884293) (lf 963865986225324078) (lf 5704884293) (lf 5704884293)) (node (lf 8523604047) (lf 1157552658589745188) (lf 8523604047) (lf 8523604047)) (node (lf 3490139) (lf 129752439291926) (lf 3490139) (lf 3490139))) (node (node (lf 7315234853) (lf 8043555121041219354652) (lf 7315234853) (lf 7315234853)) (node (lf 59928551710789) (lf 9150566947541339553850) (lf 59928551710789) (lf 59928551710789)) (node (lf 68177036410924) (lf 1157560357721391178) (lf 68177036410924) (lf 68177036410924)) (node (lf 1116982327987077144) (lf 7748515306650433257508) (lf 1116982327987077144) (lf 1116982327987077144)))) (node (node (node (lf 42884040736783) (lf 837768497676632116) (lf 1099008059235991602) (lf 42884040736783)) (node (lf 65425170161715) (lf 8855401012569777553438) (lf 65425170161715) (lf 65425170161715)) (node (lf 133605361344659) (lf 141304022384673) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445145505848) (lf 738668406630416398) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210772) (lf 1117009268907638868) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341815) (lf 1116987273910353964) (lf 4228341815) (lf 4228341815)) (node (lf 5973286937) (lf 127554154201108) (lf 5973286937) (lf 5973286937)) (node (lf 3522841) (lf 1125990074983677972) (lf 3522841) (lf 3522841))) (node (node (lf 86441664369572614550765582) (lf 6862900447727854010392) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 127008023109831) (lf 8855355988668131672116) (lf 127008023109831) (lf 127008023109831)) (node (lf 140751985574048) (lf 13557309514) (lf 140751985574048) (lf 140751985574048)) (node (lf 3424633) (lf 9076707893861119770646) (lf 3424633) (lf 3424633))) (node (node (lf 1062952877763625100) (lf 7379535384781250838556) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724033677) (lf 963880279876485192) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 1157560360539963508) (lf 1974385) (lf 1974385)) (node (lf 89620667662364) (lf 13288128562) (lf 89620667662364) (lf 89620667662364))))) (node (node (node (node (lf 303117) (lf 89620801880094) (lf 134153707094086) (lf 303117)) (node (lf 7583703085) (lf 8855419025868775440412) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300559) (lf 9150666036628746534988) (lf 114912858300559) (lf 114912858300559)) (node (lf 1126035163149394130) (lf 1098955282677137420) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 10035389090458612408334) (lf 100066497904694) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416639145) (lf 837761898123837480) (lf 12416639145) (lf 12416639145)) (node (lf 134704738771155) (lf 1157540562351046668) (lf 134704738771155) (lf 134704738771155)) (node (lf 138004951548122) (lf 115458251046926) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 120407060603019) (lf 5829855753602429288464) (lf 120407060603019) (lf 120407060603019)) (node (lf 499761) (lf 8855274920576303972398) (lf 499761) (lf 499761)) (node (lf 67626072629275) (lf 1125988427595989014) (lf 67626072629275) (lf 67626072629275)) (node (lf 3375413) (lf 1062957271447273492) (lf 3375413) (lf 3375413))) (node (node (lf 29140078370853) (lf 8855355973274968883224) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012103) (lf 8855401025763917086774) (lf 15638012103) (lf 15638012103)) (node (lf 65978214719560) (lf 141303619682354) (lf 65978214719560) (lf 65978214719560)) (node (lf 774708755769425936) (lf 909811792090644506) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 13624254603) (lf 837764099630121004) (lf 135255500439656) (lf 13624254603)) (node (lf 3624304691) (lf 7822203200455068467230) (lf 3624304691) (lf 3624304691)) (node (lf 7583965257) (lf 963886876946251860) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 7748371178268217606156) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 927851487487967304) (lf 46732801155093) (lf 46732801155093)) (node (lf 67623924949019) (lf 7600842279266732589100) (lf 67623924949019) (lf 67623924949019)) (node (lf 65426781003799) (lf 1157532865903755278) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243728959) (lf 8707773007988211138574) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 15944730714125) (lf 783705508455759888) (lf 15944730714125) (lf 15944730714125)) (node (lf 1450145) (lf 8043708253324154880046) (lf 1450145) (lf 1450145)) (node (lf 8389369941) (lf 1062938033081122842) (lf 8389369941) (lf 8389369941)) (node (lf 3490121) (lf 84672461881366) (lf 3490121) (lf 3490121))) (node (node (lf 15637881001) (lf 7526983236581629083676) (lf 15637881001) (lf 15637881001)) (node (lf 113813212455051) (lf 918836586887086138) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846266603) (lf 1157536168196784198) (lf 16846266603) (lf 16846266603)) (node (lf 878297595049787416) (lf 129753378816036) (lf 878297595049787416) (lf 878297595049787416)))) (node (node (node (lf 112711552868493) (lf 918829992434565166) (lf 1044943972181000242) (lf 112711552868493)) (node (lf 134702859460773) (lf 8043618172535514284062) (lf 134702859460773) (lf 134702859460773)) (node (lf 49483795300435) (lf 1117012562677792858) (lf 49483795300435) (lf 49483795300435)) (node (lf 9150697582724241866934) (lf 1062926485121548300) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 100615985488019) (lf 112161125810252) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074909) (lf 8043699245025388494892) (lf 4094074909) (lf 4094074909)) (node (lf 972895731106496662) (lf 141298250317844) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3383707) (lf 945840589646282772) (lf 3383707) (lf 3383707))) (node (node (lf 34636696870935) (lf 1080943083862753296) (lf 34636696870935) (lf 34636696870935)) (node (lf 112163609419970) (lf 981880384734838830) (lf 112163609419970) (lf 112163609419970)) (node (lf 778329) (lf 1125990077601628196) (lf 778329) (lf 778329)) (node (lf 3473761) (lf 882787994900512790) (lf 3473761) (lf 3473761))) (node (node (lf 90673421238059478307602444) (lf 7600842270470639566876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 1080966173472718906) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957302050988) (lf 1098993765584617505) (lf 131957302050988) (lf 131957302050988)) (node (lf 774708756574732316) (lf 9224254832549881741348) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 113810124972175) (lf 954862087988478004) (lf 9076743947946906239044) (lf 113810124972175)) (node (lf 135252682408119) (lf 981871588507598878) (lf 135252682408119) (lf 135252682408119)) (node (lf 8929206034056095482002) (lf 725162012774154252) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456473) (lf 82472901722126) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563877015) (lf 1080981569252753494) (lf 14563877015) (lf 14563877015)) (node (lf 4228309039) (lf 7822230230848925761582) (lf 4228309039) (lf 4228309039)) (node (lf 16711885015) (lf 134148203487252) (lf 16711885015) (lf 16711885015)) (node (lf 3473693) (lf 13556596756) (lf 3473693) (lf 3473693))) (node (node (lf 105014031999119) (lf 711652312464211992) (lf 105014031999119) (lf 105014031999119)) (node (lf 1035945575865442498) (lf 963869284625989684) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892515) (lf 17248878696) (lf 1892515) (lf 1892515)) (node (lf 3539321) (lf 9224480004834669281302) (lf 3539321) (lf 3539321))) (node (node (lf 516143) (lf 9150422815860589019164) (lf 516143) (lf 516143)) (node (lf 936861435992506508) (lf 9150666034429723279432) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584161873) (lf 6051171644292049518604) (lf 7584161873) (lf 7584161873)) (node (lf 783715955963707422) (lf 15838576690) (lf 783715955963707422) (lf 783715955963707422))))) (node (node (node (node (lf 565285) (lf 900812295390167080) (lf 127556905664586) (lf 565285)) (node (lf 11879702701) (lf 1080949680798302236) (lf 11879702701) (lf 11879702701)) (node (lf 936862535504150670) (lf 112158642765900) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 66528305913909) (lf 9076473701182937939980) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11879456911) (lf 927843788759089210) (lf 11879456911) (lf 11879456911)) (node (lf 16711622837) (lf 918826691416653864) (lf 16711622837) (lf 16711622837)) (node (lf 118761551708356) (lf 1157559254048997388) (lf 118761551708356) (lf 118761551708356)) (node (lf 1130536563082215610) (lf 137448483930126) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 102815008776331) (lf 6862891436130552741904) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564861) (lf 7600959373956556062766) (lf 1564861) (lf 1564861)) (node (lf 138003407855771) (lf 17248239642) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522871) (lf 945864778902454292) (lf 3522871) (lf 3522871))) (node (node (lf 94569275629730) (lf 963853891463200792) (lf 94569275629730) (lf 94569275629730)) (node (lf 15638012101) (lf 981884782647132214) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803303) (lf 141304022384690) (lf 136905372803303) (lf 136905372803303)) (node (lf 837759150552727568) (lf 1098962979258777626) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 909811796654784651) (lf 954857689941966892) (lf 137454792163436) (lf 909811796654784651)) (node (lf 31339638579221) (lf 7822230222052832739358) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027448521) (lf 1117009264277127252) (lf 14027448521) (lf 14027448521)) (node (lf 69826975031351) (lf 9395650572) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238650343447) (lf 1117002669690388552) (lf 30238650343447) (lf 30238650343447)) (node (lf 104466222637210) (lf 6862999537914772619308) (lf 104466222637210) (lf 104466222637210)) (node (lf 103367511432038939215052822) (lf 1157536164438687758) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105473) (lf 82466727706644) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 837748703984304144) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 927837189206294574) (lf 1614019) (lf 1614019)) (node (lf 8389369885) (lf 1157562553523453978) (lf 8389369885) (lf 8389369885)) (node (lf 3490125) (lf 738672805616582678) (lf 3490125) (lf 3490125))) (node (node (lf 376876) (lf 9150296715071022415900) (lf 376876) (lf 376876)) (node (lf 120410416439435) (lf 927843786141843514) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 1157554859894734918) (lf 1941613) (lf 1941613)) (node (lf 878304192119652376) (lf 891802890870865956) (lf 878304192119652376) (lf 878304192119652376)))) (node (node (node (lf 918828891648401546) (lf 954870335063883822) (lf 945866977925742642) (lf 918828891648401546)) (node (lf 134152768102564) (lf 837756400565698590) (lf 134152768102564) (lf 134152768102564)) (node (lf 120410953392339) (lf 1117024657439916144) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440393833) (lf 8707745985290935238668) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 963857191877664914) (lf 963883580894396494) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8389107741) (lf 8855364991469339918380) (lf 8389107741) (lf 8389107741)) (node (lf 1777753) (lf 107756703195156) (lf 1777753) (lf 1777753)) (node (lf 3457297) (lf 90163309215764) (lf 3457297) (lf 3457297))) (node (node (lf 52231030431771) (lf 5829873772398985314328) (lf 52231030431771) (lf 52231030431771)) (node (lf 47834058006599) (lf 1116988373421981742) (lf 47834058006599) (lf 47834058006599)) (node (lf 729169) (lf 13153894433) (lf 729169) (lf 729169)) (node (lf 3408241) (lf 1098960780235522070) (lf 3408241) (lf 3408241))) (node (node (lf 103915460010125) (lf 6862999529118679597084) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114897932) (lf 102263038115898) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523751503) (lf 1157562557281550418) (lf 8523751503) (lf 8523751503)) (node (lf 900809546141335580) (lf 8707773020082839044132) (lf 900809546141335580) (lf 900809546141335580)))) (node (node (node (lf 113811198697611) (lf 98966986260532) (lf 9224434995226674561094) (lf 113811198697611)) (node (lf 135252682399894) (lf 1116979577328959518) (lf 135252682399894) (lf 135252682399894)) (node (lf 48933972369429) (lf 1157509776025010188) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445854497302006923448) (lf 7748326143371455447054) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 50029859676187) (lf 119857707188314) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341871) (lf 6863008546213539004462) (lf 8523341871) (lf 8523341871)) (node (lf 14564368537) (lf 141304022384660) (lf 14564368537) (lf 14564368537)) (node (lf 3440927) (lf 16375513108) (lf 3440927) (lf 3440927))) (node (node (lf 855771900802154638) (lf 7600842268271616311320) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 57729259987013) (lf 98964503232564) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 17248993398) (lf 1990851) (lf 1990851)) (node (lf 3441021) (lf 10335174682) (lf 3441021) (lf 3441021))) (node (node (lf 12752126127) (lf 7822338307344378200092) (lf 12752126127) (lf 12752126127)) (node (lf 1695823) (lf 8043708269816829296716) (lf 1695823) (lf 1695823)) (node (lf 132507057856721) (lf 8707502790911056789516) (lf 132507057856721) (lf 132507057856721)) (node (lf 878304192522305566) (lf 108864805060676) (lf 878304192522305566) (lf 878304192522305566))))) (node (node (node (node (lf 13490266265) (lf 954870334661230632) (lf 137452510462026) (lf 13490266265)) (node (lf 11879686313) (lf 6862945487022662680606) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 963883578411368526) (lf 1712209) (lf 1712209)) (node (lf 65978550091828) (lf 7748326142271943819276) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 7674638256168252850316) (lf 981886984287633466) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1531963) (lf 963862687690440744) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 725162012908371982) (lf 1761367) (lf 1761367)) (node (lf 68727732019261) (lf 1098956382189010958) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 120409073868939) (lf 6862900443329807499280) (lf 120409073868939) (lf 120409073868939)) (node (lf 2105535) (lf 900815591307804718) (lf 2105535) (lf 2105535)) (node (lf 137453652033690) (lf 891797393312587802) (lf 137453652033690) (lf 137453652033690)) (node (lf 3473729) (lf 1062964968028782612) (lf 3473729) (lf 3473729))) (node (node (lf 1333096279248805924) (lf 1116976278794076184) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 1663051) (lf 1116992771468492854) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 945863684692525124) (lf 136905372803241) (lf 136905372803241)) (node (lf 963859940119330832) (lf 8560235090792355086362) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 42334217707533) (lf 1080958479508570156) (lf 891820483057057842) (lf 42334217707533)) (node (lf 29140480991253) (lf 7600878300367170224158) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948557) (lf 1080981566635507798) (lf 16174948557) (lf 16174948557)) (node (lf 136905775538391) (lf 115458116829196) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 47281013456919) (lf 927853686511222860) (lf 47281013456919) (lf 47281013456919)) (node (lf 137451571470490) (lf 819749698637578284) (lf 137451571470490) (lf 137451571470490)) (node (lf 135804250415303) (lf 1157559254183215118) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056881) (lf 945838390622994452) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736230924) (lf 918813497277120528) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 954858786836348974) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 17248321572) (lf 6376087583) (lf 6376087583)) (node (lf 3359063) (lf 108861718052886) (lf 3359063) (lf 3359063))) (node (node (lf 3288703013) (lf 8043537106642709839900) (lf 3288703013) (lf 3288703013)) (node (lf 8634058123378647646346) (lf 954865384040333370) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68726792233005) (lf 1157540566511796298) (lf 68726792233005) (lf 68726792233005)) (node (lf 954852741401444376) (lf 1098968476816916516) (lf 954852741401444376) (lf 954852741401444376)))) (node (node (node (lf 25840603766799) (lf 1116988376039227438) (lf 1062964968028782642) (lf 25840603766799)) (node (lf 31339772796951) (lf 918821193858514974) (lf 31339772796951) (lf 31339772796951)) (node (lf 120410819158163) (lf 141300800765985) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528306077753) (lf 9076842996352382992396) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1253401) (lf 113260637421646) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 981879285088993324) (lf 12685058221) (lf 12685058221)) (node (lf 5973385289) (lf 141300800765972) (lf 5973385289) (lf 5973385289)) (node (lf 3408153) (lf 945846087204503572) (lf 3408153) (lf 3408153))) (node (node (lf 86440483642843358226989070) (lf 8043483061248158040088) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 5771952199) (lf 819754096684089396) (lf 5771952199) (lf 5771952199)) (node (lf 2105561) (lf 13288128545) (lf 2105561) (lf 2105561)) (node (lf 3506545) (lf 9002893895968383074326) (lf 3506545) (lf 3506545))) (node (node (lf 846773498580074636) (lf 810733703289798684) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130305886871749) (lf 918844283602698312) (lf 130305886871749) (lf 130305886871749)) (node (lf 8456634446) (lf 1157562558757945448) (lf 8456634446) (lf 8456634446)) (node (lf 954870333855924252) (lf 9224434976534976888868) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 927837190414786698) (lf 918834390481076278) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639543) (lf 8043564134837543878696) (lf 8120639543) (lf 8120639543)) (node (lf 64327135158341) (lf 9395511308) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827377979451) (lf 738668407570071566) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 49481915793435) (lf 131954482577520) (lf 49481915793435) (lf 49481915793435)) (node (lf 12819325087) (lf 8855256906177794457646) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 882794047717539862) (lf 1794139) (lf 1794139)) (node (lf 3408169) (lf 108856349179924) (lf 3408169) (lf 3408169))) (node (node (lf 270361) (lf 7896017195049270280216) (lf 270361) (lf 270361)) (node (lf 12101532535098593321030) (lf 900819989488533558) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 15638257863) (lf 108856349179937) (lf 15638257863) (lf 15638257863)) (node (lf 3359103) (lf 115459056353306) (lf 3359103) (lf 3359103))) (node (node (lf 12752117902) (lf 918820094346887196) (lf 12752117902) (lf 12752117902)) (node (lf 43435743043599) (lf 954875279510765644) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153054011328954544) (lf 693631310173995020) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 927831144039825438) (lf 129755526299716) (lf 927831144039825438) (lf 927831144039825438)))))))
set_option maxRecDepth 524288 in
private def p34904 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e8c35b8333064e46245448289042646642ab86690eca1d9c36286c70ee61d642fa855508661aa449982d7009e45aa2abc557031a1b0c38585cd0b9e1b045d0888f1122158c2af8333065a136c27084e509d22e4c5c68b7f1312116c1a580f1098e002c1ce804922d1155e8cc86c3173a462454482130d822e8414491830b6e1adc8cb86690aae17d43ac86c70e02068a8ccc6c117422e8c19683270c22185412a8b5ea32f1b0c5ce82130d822e8414491830ed61b2438181a2a21f184c270852f0cd212248878764a3131b0c38585cf0d820cb419391890c0e45d431351959a8e004c67451898d861c2c2e7832d064e46248c9d18d16bd46263608ba123222e8a8c1c70b0d822e843618b9d0b0a162454491832326181c8c485cea3271b045d08ba30d862e742c48a89065a1c2c2e790f916be464630a8d74a31701740fd51838d862e743608ba10b0e2dfc38591830b9e17348c583eb0696463e5d186c117422e34309916ea3171b0c5ce86c117421624544832d064e462c8c6c19304b51b9e36686e6a3171b045d08ba316be18546e9855f092a36a45c69185890233c28c1c6c30e16173c8c29182a3131b04198832d0c4e461e0c981b0a307157c24b86c117421b0c5ce858915120cb41939182a30b1b0c38585cd0b9e2e743608ba10b0e2dfc2c48a89065a0c9c1a591838c5a45d60c982508e171b0419683270ae21c2c8559174a2ef37046ef851b1b9614245cc470b865a0c9c8bb870b2303184412a4b0599e6195c674470ba30245dc0c685b10b6e1b0c5ce8ba30d6e00e40ed8abf041e0b540e7870b0d921de435485370a5227945cc8b052286423a8c0d1770b5e16c42b885690b6e1b045d086c3173a2e8c35b856306660c9c0a489e50a6e0b5c35487730d8a1d5c8b78625230244cc2ea8b81032610ac54482130b1217d28bbc5710d822e845d18b5f0c4e18548bb916ea3030c7c19382b916fa1b045d086c3173a2dfc2d2858722ff362c1568ddea2fb03e48bdc6811a6d45e66f482ad1b1d45de01c85b70d822e843618b9d17461adc2af9175031a076c55f85d5041e0b540e783eb0e1612743648b8d0ef2184c29786a8a2eb1b045d08ba3065a0c9c12d8b5f0c2a45ce6a68cf1047e363a8b4c6c117422e8c361856306620c9c0ef85cf0baa15a42b885b10b4a0fbc1a58625171a184c8b45171992a07146a54b058d862e742b18331063e07ec20c8b050bb62e228b7ccf1001a325a8b6c333064e05228b5c14913c945a664b8331064e35340ef81c5157d459e052800aa2cb0ff46de5163806204aa8b0c4c706dd457e052915d8062002a8adc1bd036d45660878146822f0bfc08b81749393167c33c42c7a2b20b2c16389c8a2b3270c16a89f0a2af1af426d85390ab5455618a866722a7445c38e436f86720dba8a8c31f02e9453e0868109001545360168056a2970b848a4c185028944462ad91110915451e35c85250d0645162ad86b522161d228a1c2e1228306140858144a27f06142b3513d867a133a886c2850d7a44323bfc77f0f021dc2886c2c50d06443289dc18505ba0bec19a513986520c640fa496380c601844b151378c0a15ea093c4f30931049609380010249449619b8437224a159c1d584f306a532261348e36990f321c6448334a26b1824138513386960fba300c6c30c0144c61d58416a25f25ac02f8976a25b1c6c18a512b8bd2178a892c437224a159a894c33706a1443635a910d0629449e891841aa24b0e1420b51238672002a328c5b50af51936326856b0ca144860168052a23f1824324511d8d721af44d0511b855a08ca88cc6cd0ea9445e3638766a22b156c37587750e95444e0c28051028d44463a5910f8eea1cea3a8c6cb0ea2156a39bc2d50a6616fc0e783d70e1a1d4c39b510d8e32442e3c0877ea2130eac28e51078eea1c42882c4f90ced440e2d785d2a203168c33c50ff8b5e174263dcc7d18f60cd287ec21f05be064c0ef4d4f9a9e354419a50fb8c1215ea87cc19305be094a87bc5af0af543d61ff835ca1e71b2c39050f199a2334c19a50ef85f60ada254c4a90946156a876c7750dd543ae18a875b0eba1c7a874c6bb0d7e170a873c7750ead4396002836e8e7f1e0439f50e38d8630b42ec8c26964f2acc59350e186660c7c08a851f014605ca86fc6c316b62d542dc8b28a1bb0cc418f81f6a1b7158c1998331009e027a858c60b216143661fb83a8a1af0ffc1d450d58d861b042d290d386e20d72868c6050c49433e051800aa19b12ac1b050cb89322e32864c47f08a542de36190b6a18f0cec1f08352a18b0cb41938254a18704bc07f4b858bba17645c250c1893e115285fc4ab08a942f630a8230a177186422950b9870e169285bc3df0b9942d615b8690a1670ff46dd50b18d820cb418f86490c96132413650afa1461732856c45f001542ae1288626a153090411850a7848608c2852c02b00fd428e1e183a6a14318dc5ac509f8c6a30aa849c3fd07512ace3619093156542761e383a6a1371b042628648a1330aac11950978056024c03f50958ac6028c263836f01ba106403a800aa1271b0c2de85bf16a52ace55985b915614246193831f056d423e2ba8573211b00ac005508b83960f3456750898ae615c4843c4c708dd42162de85bf1895420e011809307e142061fe8360a0ff158c2af83630739) (ReplayFast.packedGroup 6 0x32524efc6c30d82169c00f85a492671b0c3608ddb1a9a06ac2d6472d8cd20e043b5870b8eba1cb20aec0af015a277a023c6c30d821adc2af8ba3173a2e840238b7f085e13942c38b7d171a057455f820f0b7617d43ac86c70e56155e385838082bb2e343618b9d0d822e840238b7f0b0e155c5d1832d064e291430a8b5f02ba2e042dc8dd904b6224636186c1032616b2385c33f093905763608ba111222624145817f008e2dfc27286c3173a10bc544803900a2013c4f28933042a1c2c36986d50dae1b1436386c90dd61b8438f874f02ba03a2544c6c117422e8c522861516be22444c4828b0d862e740238b7f0b0e139421785570ac60cc419383f503d20cfc0c6819307022a24398821303461c1e3668706948b1b045d0889113120a2c5c686c3173a011c5bf858709ca10bc2ab8ba30d6e158c6f086690b721dac5c086c90e5a0e04522833f07e922463618b9d17462e342ab91991bc216e45c08b9316fa223c448855f06660cb424c80f10146002c024916e97272e343618b9d0d822e840238b7f0b0e155c5d1888f065a0c9c55f85bb1bb2378430a8b5f04b606ac0cb4b8d8d862e743608ba1008e2dfc2c3842f1746223c44886b706660c9c3088b8d0b4a15ac3138b93157e083c2dd82d50bea1d5c36287730d5214dc29489e5173205148a1810f00152e4e5c686c10d86011c2d2856b0c4e16b42ab8331064e064c0f04a4580721b0c5ce86c11742011c5bf858709ca10bc35b828b0cd21d9c3638a4502fe1b544f2804b126608540484a4580721b0c5ce86c11742011c5bf858709ca2e8c35b9189148a16e4499804f17012e3630886c3173a1b045d0804716fe161c27285571746158c6ec85bb0b722afc5c08b8d07ea00e40278051126627945228289050a2a245af819323292e363618b9d1746155c3608ba1008e2dfc2c38dd90b722e042dd8abf0c222df4272832d064e12445c6803907c2013c0289177126627943028a450c4e0a248ba8a88971b1b0c5ce86c11742011c5bf85871746155c6ec85bb157e0cc419381e496fb011c448835117461b045d08b8d0c261b0c5ce804716fe161c2ab8563065a0c9c5c98b8107ea00e4865907f1bc216ec55f804f00a224cc4f28b7d05120a148c98a88a197158c2ab8ba30d862e740238b7f17262e041fa80390d822e842c3832d064e37642dd8abf009e014449989e516fa0a241428a8922ea2d7a83fc6c30d8218942b585a4972716e41a08da4971302840054a4597460b5c29b86c3173a10cc10a81810d822e8435b833314892df65d182d70a6e1b0c5ce8433042a06043608ba10d6e0ccc30984e1148b19a43b287670d8a1b1c37586d50e9a04f4046855b01e6055402e91511489011e3618b9d0d822e848cf8589151216142ab8ba30d6e468c8d4801f003a2624499817f09d210cc0238b810a6616e45be803901221b4c36a86d70d8a1b1c36487330dc21d3c1eb83d501d2156c19f8401171241fc5c9864d0962378a5bec6c3173a2e8c2dc8557192a00f48d040478d862e743608ba1233e1624544801d1266007c4c491a92346155c2b1804707ea0d2c5be90cb157e00ec8d0d16d13c9463e01a800aa1971b0c5ce86c117421624544855706620c9c0f4918f032618b25becba30d822e845c686130aae1b0c5ce8331064e325464b85bb0c5a2afc0c981e8808f1b0c5ce84330d822e84274817f0aae2e8c44788910d6e0ccc193803901221b4c36a86d70d8a1b1c36486eb0ee61b8438f874f01d205744f28051008e051455f800b014a04242dd82d5219636345be82ad0d45057605a8ba30d6e0ccc18f853705ae156c09e831502ba03cc0b98a44a33f155c3608ba10d862e745d1888f1122158c2af91a50b7616e455f8b81235a469c8d083ed07ea00bc01c804f00a224cc4f28181042a14dc16b870b0da61b14375813d027e467c24b84db1726116c00551ad8d8246a45d051ab8092002a8d3c6c117422e342708ba30c261adc334876b0d921c0c3b386c70daa1b0c5ce91a50b722e042dd8abf0aae158c198832723461c2c1fa81e9072e06346ed81a30c5a064c544470b8072013c49981810e1546962ab86c117421b0c5ce8ba30d6e37641c78397234646943ac86c70ece46a48d38b8d0c26138433451a78d822e842ab91a91bb20e3c1cb86c3173a468c8d287590d8e1c046d291a709d2262400f8a89002e068a8d4c28905162a2400f8988a34f155c6ec838f072e1b0c5ce91a3234a1d6436387670d822e8435b855f0cd2184424e51a58aae1b0c5ce86b70ac617d4215842508662e045c4893307ea024c20d51a384260854544801d126546862ab86c3173a2e8c1a58b810b720e5c6ec519f81e6155c3608ba10d862e745d186b70ac6157c1998327093a051430889e50cd2462409787670b7616e43638abf17021b541fa804f1266460e10a870b886602422abc70b0d822e84361855f0b9a155c8c184e109ca2e345bf834b092d46762878dbea337085421985f4a32f0b4435451838aae1b0c38585cd0b9e0ccc19390cb230627940288148a307460c2db86c117421b0c5ce8ba30d6e14dc16b86a923121dcc188828905161b1454489890eae17d400f842f16fd432e3608ba11746157c30886132195462616b85370cd21aa48b5c76522d31dd43b945578d861c2c2e685cf230616dc3608ba1173a)) (q (ReplayFast.packedGroup 6 0xc9c67e9197233e002c8c882550d861b042af832d063e1dbc1368625008e02ec620845b099e2ec426851918d861b045ba91a30d863164360919118ad468e313876f8d86157c196831f0c06181c13a84d10edd467e0158caaa32f33f436182a7133a0ccc196831f00ba05dc8cb8a74a3330e3c2d25153a2a60c528cbc0b704da011a8c9c6e10ed21b523b7cc410176011a153d17f054e1c5e05a86c318b21b0462b86b70186464c06380c5014229d450c8c41008e193426d863504fe0bc469a8d9301ea42f4332876f04d61b3438b42a7a2fe02d401c86c31202240c1998327063e002c015802d005e0a9c8a88a1914ea465c8cf8047019a31042a291990d86316416b853702fa1adc193831f027a1ba437886cf0d961bcc3bd81630d4a0bac33d91a1857a2f428cfc6c318b20b5c29b817d0d6e0bc48cf813d0dd21bc436786cb0de61dec0b186a50a7e19ec2908c4ca33f1b0c193831f23311c4e3c08712a33303d415b8bd0a32f1b0c62c86c118ae0cb419391958c22185412a8b74a3270ccc193917f01420512153c333064e0a9a8bfc333065a157c0785115a22a04f28bbc6c30ac60ccc198832707de0ec40198035075e313404f814722a230a44a78a1914ea018407b8ca6a2df0a2c33280eb0eda441e3a986e4a1cf35746b283771add432e6da83fd1b8141fe16b813e96d318548cb4a958d862a542c38b68952b1b0c54a8bf29a97156c04686c90e9d31866068748982b156c609c6e10ed21d32364c6c90dad30363c086f296ff03ac5bf813e98031b04301864917fb127c2284b998d822e625efcd0b1b1a0cb418f82711bc609a40234bb18d8216043254ba1805a45425cec6c1065a0c7c136826f0c0616045ccc4cb0c912e3636085790c4d2e06021800a94bf36dc6e684ab1bc50aa636182a914be31625b4c58d155106660c58198965336ac1e38dc6952b162454a4ad5934218d44cc4a978d82316c31a8c4686eb0c7c199817714f21b0462d86b70ac6157c1ce8cbb1b4636d46838bf502b60dd42ad8669222e1d3252fc5bd15d527fe3618331064e077c2ea42a98d8616e42df8ae482b3056415486c31826305c4ff85bb148a2b524ffc2a902b2352c0098cec93270e5c1a748d182b20aa43618c13182e0c9c19881e915aa16ec8b8476b8d9a1b6a1acc14d197505660ac86c1182a1b0c6098331065a0c7c3b585ad0b4e0dc42bf857d03ee09bc59480471aee35942ed863506b11dae3608c150d86304c0ac8a970dff16246b741f38d220a7c0dc415983e600e40c688d10d82305460b86c318261adc0ac8bdf085e161c37f8ad503262da41a786151aea1c26360855f0c4e18b430384968dff083c2dd82d5039e17d4873870882b307cc01c818d182e1b0c609801d127e060410a843301221b4c362870902b22da40c98ad50b760b540e74159803e264c00e893f0d82305460b861502b10a9e016814482b31b0460a8285182e0b443618c13042a06040f9818d11a2233c35b8333065a0c9c18f84e902b202ac4ff8145005a1bfc36287110ee6092415383150e3a1b1c3b386650c5e453c0058bb1014208ac1388046854f305c35b876b14be04140838bb1181a0a9c29486a48ed7234446782eb17311bfe3608c15050a305c16886c3182608540c088d1119e1adc38d8315229e002c5d8810305d6297a0acc6c1182a13a41428c1705a21b0c6098433042a06040f98039031a1adc199831f04961c4436286d30dbe1c6c04680e7062a017405a815902ee297a0f9c18d0d82305460b86c318260ccc19381f30b0e16245ef8a97003a24fc3b581810dfe064c5b482d1029227fc142801f132613a405580eb0496441c36f46ff8d8230543618c1303e6161c5ef8589152e007449f82a9182e0ccc1938ad50b76325401d86fe8ed71b0460a86c3182607cc2c38bdf0b122a5c00e893f0552305c19983270c2a2da40c98ad513ca1bfa0f9cb8d03e51bfe0a489fe83e71bfc5c086c1182a305c361855f0b5a07cc3098c01072e12720f9cb810d861b0460a8a97051216b40c681f28dff2e040c686c1182a1b0c3088b8d152e16b414481f3982e0c9c199814913fe0b5c29b817d0ed624fc3618c130866084c60b86b706620c7c0d186ff0e021b1436387730daa1c74354808f062a01740f981fd21bd1dae3618c1304261b0460a86b70036068c4c9870309d21b243b58668971b06ac5c0cc91001a33a25bec4db0cd10aa63608c150d86304c193831f0baa0aa45be85cd0ad216bc87e85a7152e0ae42c4917f17612df63608c15182e2da45c9919085531b0c2ea85b711a2233c3608c15182e304c35b8333064e00e40ed8b8116fa2e345b482d1050a2e4c6ed8c610b0e16245ef8a97003a24fc10a843301221b4c36b86c50d921dcc38f86a90d460c5429b82a913fe05145ccd14f17612e4e36186c10c4e15c42e64b8d8d8617540ed832d064e09425c0c6c1182a305c19683270c22185412d8b6896ff1bac3ba86de96fb1b0c2ea80390b6e304c35b856306620c7c2c285cd0b5e16c45be89ff009624fc0c08215086617d43af86cb0db2023402e81fb08322ca40318bfc96fb305c35b8327063e05f429b82d70d521dec36586f1027a03cc15e8521176203e4606475b8d921d6a5afc32d064e2afe308825a951313a48c44a4586620c9c0f049e5825a06f42dd803b00b6) (ReplayFast.packedGroup 6 0x21c05a833302e629d448089030abe02e405b8c41008e115c26886470115122e16b85370d4a0f3e8b5866484931b0c62c82d70a6e05f40ae86c118ae1adc30984e10d4a1dcc3bb877b0d8a1b1c36586df0e961cf4378855b091641fc1e788d1075630a42138423129e2fcc00e801b1552267414480ea818b0c9c18f85b30579022e322857a810f1b0c62c82d70a6e1b0462b86b7065a0c9c04386c50ee6022c06285b716d21aa455f8b74818b022c0ae86c306620cb4193831f03d22b9412480c5038e31ea062c2490d8605741938331011607a406242498d86022c04386c50ee6316416b85370d82315c35b8b690d522d7c5ba416180823252045c0870d8a1dcc3618c5905ae14dc3608c570d6e0cb4193808b0b6e2da4354918116e9022e04580870d8a1cec3618c590a6e057448086c118ae158c198832702c20fd419f834b1866184c270848b015a267400f81e5032d05860ac815d06620c9c1248161192909260ae86c306620c9c020871682c30794154408b810e1b143b9873b0d86316416b853702ba240c3608c570d6e158c5f984e5011630cc30986a90b6e0d441fa815906820aa46d4848b0c5a064c2a741198b6e158c1988327006a07941f882a902b1022e0c680870d8a1dcc38886c318b20b5c29b815d1202240c3608c570d6e0cc4193808b0a9e05845ba8615050a2da405586a5049216dc4ce866700161bd401881190e2f079457246f58cf61b0c193831f05760ab45e8466786660cb42af871701e1153e0ae86c31202240c3608c570ac60ccc1988a950b5a341c648812f004a34b404f82e780622e220b0c0870d8a1dcc3618c5905ae14dc0ae86b70ac6064c57290c50c221a9435485b7055223441fa84910cf6021c36286eb0d86316416b853702fa0c9c18f82b917a21a04626851f01e6072c09e41198d8605742b183330662027c4a7803b1909022e0c680870d8a1c443618c5905ae1b0462b808b16ea046430890c482331b0c62c80870d8a1b0462b82d70e2206340458b75023222440c98a9519d104663618c5905ae021c36287730a6e1adc354817d0dd641fc062c1cb15c9022e30a8285049502260c98024810f1b0c0be86c118ae1b7c043899d09d20a2c07440878abe0ccc19680f10eca057436086c318ae1adc0458c4109b6021c4a781610032006c55485ad051232446748667025e0222043c6c10d86315c0458c41010e2dd42a780c50512046455440c58d86021c5ba808b18821c6c0be86c318b20b5c35b87650a9e0c543a58119065a021436086c318ae136c48089030d6e0c9c01282e70016031412a86110cc90b9e36086c318ae136c62c853702fa057435b856305ce29d42a282f50ab62d54216842711a230a48bb8077075e0e2420b42e78d860ccc064804705ce0bbc5e88b5500e6045a08cc3330d821b0c62b84db0e961b4c62c853702fa240448186b7003e2fcc218855b22ae023c2a28c4d00ba29d406191510232002a045c6c30e36316416b817d0d82315c35b80cb019a29d4023827f05e20c54361808716ea1bd40be815d0d82315c2b183330662022c2a7894f0032027c0b085ad00ba33a4648812f02bd153e0ae86c30422083455490fd15c9022e361801b003e253c1088aa8810f1c6c37a86df0d86316416b817d02ba1b0462b86b70ac60ccc1988285235e2674043854f09b613946208bf322fe032c0668a75008e0bc418a816700ba027c4a786c30422007c55440878d861b0462b86df235e26741428c590c2a1d94369817d1202240c35b855f06660cb433286690e5202cc0788c33018a002c0438161129e31b4045809098db0574361842d086223445f9834b22ed022e3618331063e08441038aa916aa007c5f984312316022a0b0c01900362a52043c333065a1b0c3608c570dbe46bc4ce855f0e5203c41428c590c2a1adc3b286650e361bd416b817d02ba158c198812f0112310406580cd14ea011c178815f062a01740438c6c81131d2c37a86c318b214dc0be815d0d82315c35b856306660cc431a8047019229d42a2855b02c201740448c6d813e253a062c6c10d86031462b47298d821b0c62b828518b2185435b87650cca19a436f91af133a08d4636872919e1031606380c5188218d402347298d8218b42af862f0e961ca43618c590a6e05f462b86b70e120cfc2488ce523620d2c5f98a950032253c218855b06fa129c1aa84cd188146c6361890302b20d3c01e801b129d31b60ae8c6ca35f0a140be84e90156039a8d6c17f0a6e02ac83f517b81ee45ea582cb0519e11c0e0cf86e30eba1c0a5bfc17f16fd46a62628270a34f1b0424891a58c0e18928d1c0a1233f00b4005471d862a03a438e91978ed21b825d0c71d06291dbe199802b17410a9e1998327020605120aec6c31202240c3608c570ede465c005815d14ea033c06880471882193431a8d7682bb1b0c3b782a7133a02d43608c57051613a40bf815d0d8a1b7c074415d8d863164193876f120624048cb800b01420ccc0a28a1905ae14dc153899d02ba1844051817f00721adc3758773027a1a9407b867b0a3e31328cbc6c306660cc418f802b005a467c0fa915116aa29d402f894f008a010c0ac85d523230aa46b8415d8d8631643608c570abe0ccc19683270146028412a8499028a2dd4619815d0c2a33c23b7c6c3054e26744808903065a))) (q (q (ReplayFast.packedGroup 6 0x240c52b80f71795141e2f48d2c88173244696812f19d1022601b83390d820224205851f00ee181c45390ad0c49102e044803706721b0430286910aea16cc31290ad0a39022604486050d2502261938333028e158c198831f011201dc5e5840b013e454449b8a5701ee329c02f81fb0dd5102e03b8bcb064e0ccc0a38089006e157c196831f081634dc2838d230a1234a436380f102e633e44c68a57016e02e402391a91785141e19c86c10ac6104c1dd83c10ad215c42d8836b0c4a0d2c1fa440b80ba2f5c16b8537179618441aa80870d6e0ccc18f80f714ae05cc36386f51bae1a9428585070ee2372436784130e722ee4212840a8deb1434647812f19c91b1e19c80a30c0e421a03bc71b056201da044ca1d142a27cc340871b00ef0aac6cb40378c220ccc1988327063e02240a3803700661b1c0f282b71236122403b88910dea1bac0398939064e0cc40f2831f056e246c24487571796295c38b80f7234e34b439e89208deb0c9c18f82b7010e1bd42ed8bb88deb0c9c19981470dea021c38d80f90bb6308a03bc327063e0adc019891b0912017403a80770dd61bf449cca1d137628544f98681125f03ec69b491b8a4214742d7860d0d211bf6193831f056e16dc37e84890ead1bf60be86b717ae2f2c52b853705ae1aa429f82f501ee1df40b286cd8d9a1bf23abc9030e3734dc1568d188e2f2f2c52b80f71a4634a42848d368d8f00dc019805d064e0ccc04481470c220ce436186c10ac60c7c36385690ae218943ab85b70baa16bc1f791330a420af48d3836b06da01ac03a80770dd61c6c48d8717191a31dc64781b30a162f2a48dcaeb144e2b848bd8ac88e2f05f404382090d821adc2af8333065a008c07880cd008e246c219803b011e2bac57486d905ae43cc38b491b810e1b0435b895312aa24e413f858709ca46223abc0330672158c1f881590c8e0aa40358dc3192a0dac1e483891b491b1e01983270666051c2b183b307e2056432382a90eae01ac03486c68deb021c2ed8a0487671b0c2e74037864e0ccc04481470d86158c198831f013e1bd401b8647075e0ecc0fd892f0b9e246a497c3270666051c043892f143a16ec4e5492f8666158c198809f010e24bc2dd895516b630b401d806318d124be0438ad90bb62ad248dc331063e07ec2b18333013e325465e81f1125e275401d8ab48c8f1b0c0ac85d50552191a3abcd31192a04bc676471b810e1b0435b8a1b143a246c4e589f313760b1c0c08433042a16ec175894f138226743b986c50e361d5c18a85f50516161c4b0801f13e9267650e86b70d521a8c294867b0a4228524a7c5890512249687585f49243021c3608bd50b122a3a481c0f901ea29c2468c6031761224619c86c30d8215fc2d3836b070e1cf62b183ef0e7a064c384473d86620c9c4ff81e88dd71bac4ea46ff856206e237ac331064e079404480370b621b0c2e683af064e0ccc0a38331065a0c7c0fd86c7190a345c09790f08dd72d6c5a7917d1629199e07c8d3681131b0c360856306660cc4193831f023200d4018809f029202240ac86471726175487e85cd0ad210640fd85a70cce1b1c01e8c848d8f021c50285db13a9199e04386c112a61bfc490464786620c9c64a81e50a9f153c48d80411249153e01e803f139502261938333006a05242b183310062027c19c86c30d82157c18f83f107de469c2a791330c8e173c04486270ad61814301836d0a360ae426881250196008a323c3390ac615a420c836a81130cc4193808903bd153e2b183ef02bb0ce41c48350810f1b0c199832702ba021c0a48a188a730e2401144898b5e1a52062c5d505523252043c6c3018a30cc37a899d18b214dc16b80870d82315c274828b01520922045cd23079a31da043c08b010e02d4361855f06660cb418f80f302e629d407a80f717a23134290868d0c8d03160458087016a1b0c62c82d70a6e1b0462b86b70abe0ccc196831f0c26138406280f302e629d407b8c4d0a42147433d844b0d4a1ddc363873d091202b42a740c58d821b0c62b8c59010e02d416b85370abe0ccc196854f09c205f414580ad0189022e04586c30a72313401a80870cce1b0c48089030015199e28c80b50d86157c199832d21c203c453a899d016e1c440234539811600d404380b50d862404481855f06660c7c333853b0a7e14e46148a75188205dc2099167099d199e3618c590cce2f4434086ea8ccf199c394473b83be173a394c327063e0ae238bc27f05de0c52388c32d063e09b2375c08b01e60e7c3618c5905ae14dc3608c570d6e0cb419385110e861b3c3b891950d49199e27f8087016a1b0c2af8333065a0c7c2d9868f0c12183413884d1008e310405d854e8117021c05a86c306660cb418f817314ea022c62680f70dea267405b80470cce34dc2d991350d1d199e3618c59064e0c7c33d8681234109260be80c582761bac36286df01d5022e04380b50d86157c199832d0a9e0924361831f010e02d4199817314ea157c05c80b71882011c04586671866115c28f84d10b661914348408b8d860924062808b1866199e0568cc684931b0c18f8087016a0ccc0b98a75064e054407a8bd10cce30cc37a899d015a092433d82bc8deb021c05a917e8ccf1b0c18f8087016a0ccc0b98a7501ea2f44062855f065a191e045854f81e22672045c6c3063e) (ReplayFast.packedGroup 6 0x316c04380390962268c00d801f12aa2aac0c0821508660a2404886d90ea61c140d044b1807204dc2c286110d82316c04386b702fe0a2c27486690ece1da436a84b123062552258c6c118b613a4145817f0c2204dc2c286b70cd21db43a986e501d202d4254838f0d860ccc2af831f012600740bb85a714f215f405c84d3188d12a609b86c10d860cb419385ad0b4a06ac2b590aa86eb00ec2db81e915d50d664d1890b121a0ccc2af83272346051450e80ad1872125c05184c700161dbc06b42a98c061922152c32d063e1b2a09bc327066604dc0a48145005a03cc30886c118b6242c48680870d6e157c196800b229e0294153810b01422f5c53c8c5301e20aa4175817b0a7e268c3178603051613a433286250ec6125c3c0833f0de61b840b18bf501720e2438b413789520a945bb8a1d02fa18443608c5b1216243404386b70ac6157c196831f0cc60a2c27481370b0e16245fa8aab073a007401b89550072085421980910db21b5c3a9875d0eda1b8c33280e90c5e02d41ac800b0ede29e405b827517450d661968327000245d402941378d82316c33184e9051612a450e817d0c22242c48686b706660c7c67484b10cd202b43b68c390ea61b9407480b5026e0d6400580a508be05cc6968c5301ee29e21acc76f005a00ac53c83591a5904de3608c5b0cc613a41458a1d02fa184435b86690eda1d4c37280e9016a12a42588da319d2242c48685630abe00dc2058c91073a36d4052813717ea0dcc8ae83748cc712a450e817d0c221b0462d80870d6e0ccc2b1855f065a268c0788663073a006c00f803712aa2aac01c821508661624144809109621b642638753188e1db45be466389521b0462d808717ea161c330cce9002a368a258c55f092e1c6c61c44a9943a05f430886c118b6021c35b83330abe0cb419f91a709522fd4217858709ca33a46e586e107020c2c188827f05120a2c393872f0e562e8c55589a30f021d4c3b4801901e21bcc3b686d512aa02d406680c90cc202446238a79025e129c0b144a9943a1b0462d84a905120a2c555801f134512a61c491a70c221b0462d80870d6e157c33189a309d212a42c48aab003a255410a84330e5a199431784cd188e12c460b834b187202b4672868519b912c60be8535007a024436d86d70e4a1d743aa86e30ab612c4074472d810e10cc10a86c118b613a40be87670eda1da43a986d50dca0244075803d015a305c1a58c3889531b0462d8663134613a41c491a702fa184404386b70abe33a46e58669015a1d9c3b68c390ed21d4c1a5874d0dca305c074842b0a6a02d42548717899e311a331c389234e05f430886c118b6021c35b801b003e25545558215086616246e58db50d0a377433186030ece18943b4834b0daa305c01e80908d0b157c31784ab099a311a152ca1d0c221b0462d80870d6e08d414287090c5a0cfc15289a30dc22fd41a58b930d091b86217858709ca1cb2342c7090d8218b450e834b0036007c60b8955033200f4522805b01890a9636082350c4e180c3028709234e18b41678c5b050a05f404386b709d202ac6748cd519ee161c5fa834b182e2e4c29a871719da02d42f980e70dca1b843a987690e421bb418a813b054a1a12365c2710d951c6e6748da30902372a365c6cb17451bf61998327063e00cc1d88035056e05d40a38bd70d2a1d5c50e46f18c0615f42bd43cf8ac61062154c6c118b6157c196831f09a209c462380470c6a02f468640898a6e41fc4a786a8806f022401b8339055202841e7800a8d8b131c06b40c58d8603140ac43cf865a0c9c0c5825117190aa61548b9d008d0ece19c8389069d0aa64ce825d11a20f3c8d383b302b20aa436283b38ac60fbc1fa85b107651b1636185d517bd0f3e12e88d106660cb42af80f1064e05244ce8611010e1b0426883cf0d961bf42dd86c514361bc450646fd8d822ba456d86f18c6a1bf2362c25d11a2157c2688611133a0c9c1998149065a03c41e786cb02fe022407983390d861b0435b86c512a6311405680bb186e342c24b85d507660d2c2b4836c8d972a5c37e8c468d8b13a413e817f010e1adc2af89530a6e0b5c48180ad0d5216242c387730ef61b1436587650de2199409e863515b630bc54f8be70076010424b801d069624fa1e7c0870d821adc4ba89611342268c4cc871b05aa14dc13f85bb09b60f3c354499d811200dc30883390d821adc2af833306620cb419381e503be16dc0c581490016028405289c101e226ec4b089a1134614dc16b86a90ee61b143b2899d008e234413f84d113321c6c26d8664933b0ccc1968339006e0224193833103be157c0c5800b014203c4052899c9383022401b8339064e0cc40ef818b0016028467e49bb81be0c9c19881df067200dc044818b001602840528cd3066605240f285b70c22021c36086b70abe267402388d1017613446238c45141a240c055858916e243f454f499d8d82157c196831f04e2180c313862521fa1ce424b498d8c063004238862492a714dc16b86a90276253e3bd89398ea61bc2481c28b15112246301857a8e7b1b0c360857f0b4d1ce61c480268e371b0456a4717810e157c199832d063e13445ef80f104e216e40238a97188e268c37ec0bb1a191bd636185690afe173c37a4089a122022237acd6f0bd235c2367c6cf142a27cc07d89ba8d9f)) (q (ReplayFast.packedGroup 6 0xc40a385690d86173c2b1839f07e20c7c15e8521128605644aa87670cce1774034807312791d9e2b486c30b9e158c1cf83f102b21d9c468495582b21b0c60485d717ed250e1cf85210d8624344a182b10a1e2ecc5e285d7179524f61cf83270666051c215856307e20c7c15e852112aa25844ba893d0cfa1a0c5d7493d8d8630244fc8c0b13ca24f24bacac10d062b3a4b0c39f0a42158c1f88c9d1a6e379484581cb158203ec5114955873e14841938333028e158c1f886c3121a06dc4a182b10a1e2f144f58bc913ca24d24a1c08b1a6124fe562867f15bd243664e83cd1bc9240e2b58569064e0c7c486802d216a2434015802d194e0e7c193831f057a148466189030562143c5d9490d837a15ac2b48cab03e606f44868031064e0c7c15e8333028e1b0c2b4833103ca17341e1839f0a420e9c1d286678cce24ce2ee85db010d199e36186eb0bae2c3c4e986830ccd24360f581b692070cc418f8ca719860ff42878cb30b0207f466086ab010e176c5a748d1993a15a436185630b9e0fc46f283cd0ead1dce3618a6514c6176451647678cfa2fea3b2c56b0ad21a4408f868e8ec7143c1d34759981630242dd8ace8eaf05643618bf90e63175c56585bb17f5010e3b786c31662298c613805f128601140218bf90b7e2b5a396c3eb0b991c9e58b8be50bb22f8238dc17d015a0a1c07547178442027a382cb0121422d1237ec43522611bce0b286f30f021b44374808d061e04f2372c43d0acd05260c281488dc708840f246db85ae1a9a36bcc0d0db91b2e066829102151a1627684370acd12c62ce859f004912a61a0842907ad10860bd842100ca102e2ad8c6102cd0dfe12082471dfd0a9e14584e90ab6304c0734145805e0eea085c4f101e1031604b81a5004902161bf808500560174485890d010e0ccc1938093001625540628181042a10cc0478a1d0da205148a782a702161e040798bd714f2314c37982eb0a7e05921bfd16d018a2872152c6090d21031615280c50abe0cb4193849d18720dfc059870486ff03142af82a5093a30e43608c5b065a0c9c38b8cf0854b021448686c30d82158c198832706fe0a940158033081510ae2b18331064e07941f8864688170e5c2d6834f0b4a06ac1f885690e750a96485890d00160dfc1cb837f018a243436186c10666157c19683510b4a12642be845b01460a9407889a286ff021402e80c50d82316c043832d064e0dfc61c84e10816161c2c48bf51556007400f84a912aa268c0c08433011e0a2c36b875d0dc603ac057870488170dfc61c86c118b6031438d8dda86ff102c67480c51bb60cb4193837e8817102c042805d018a1b0462d890b121a021c2af85870b122fd4555834b003a12a460b800b12aa10ac0c0808f0db61c943aa849908b6117c6238c530a4e455a205c08500ba1b0462d808706660c9c0158031028e28740be840b0b0e16245fa8aab003a12a400f8955134610cc14584e9011e1b5c3ae86e301d602b4055868518722ddc1a581930c8d102e042802b064e0ccc018814708162872242c91b09110dfe12a8d8b04862dda1bac6c30d8215fc85c43598b021b9209bc1df07de1752042c375026e0e3c09b808506ea03143608c5b010e157c196832704b60d645bb858915560e2400f86cb093a268c0578c38826f02143608c5b010e2fd42c3813706b303146ed8d47065a0c9c25841378d820dd43618358823332fc65d8657198102160c68375018a1b0462d890b121a021c199856306620cb4193808512aa027c08c8bf50b0e24cc09b872686b315fc2d24137869e013c12a819a823303143608c5b010e0e241c7801d0e4e2aac2c48dda810b0dd406286c118b6021c199855f064e04dc0a48a1d010a0e241c7849d0e4e30e46ed8cf1192e02cc2c4803b16ee2aac0c98aea810b0c9c1998137029228740438433010a0dd41aa86c118b6242c48686b70abe0cb45fa8023004a161c27280f10356102c1bf80a10e5e002c3a981190ebe466a09bc087086608540c0837506aa1b0462d803901221b6c36b87250eba1d5439886e3026e2fd42c384e506fd04de1ba80c50d82316c04386b70666157c18f8389071e127461c84e10dfa1c9c65f8ddb1b5216242428aab0ab6007c4d18359051604dc07447278d82316c062855f093a30e438dc32d064e1c5e30b870584aa2dda37eccf119b62c1423f858119ca1b96305909a8dc30f8401780548db302948cf46cb818a0cb41938cf104b6333c5bb824119a91a160628333065a0c9c0a4825b143a02ac5bb4663815a14c45bf44b199d2096c1238b768953021c1098215155600744aa43758ac60cc418f841b03fa30b404385db16b50a263af81a18ea61b620adc2150866023209bc17702b629e2062c1370b0a18443608c5b0d861adc199855f065a0c9c18f84a9071e06840a48a1d02fa03144d1828b09d219a43b3876d0ed21d4c36a87590dca03a405a8289003a169c2be84d30d950a260be8585010e1adc198832712aa008410a8433233606ac1ba8090818b0c9c19981a1029228740be813709520e5c2c286c118b6242c48685630abe0cb407889df0036007c2b4856b12aa2aac3128289092e028c00580c5007a305c37e9132818b021c21982150d6e158c198832701221b643a987050ebe068c8cd818d0b6e07a41fa80c4834304dc25485850d82) (q (ReplayFast.packedGroup 6 0x28346bd8331063e07dc19382bd00d215bc2b686c100ee27d45898b150cfa2c3428f800b08c6028c388864c93eb01dc4fa825d046635524faca0d0b0201dc4fa8d7b064e0c7c15e81610d861b043268a1b0bb22f3c33e8bc50a3e118c4964a1b8b0a1b042b1855f010e2f544f285e90b0e35c45d48a1987be0e7250ac9330d862ed42ec8bb8941b0cc418f81f713ea16140b08583195601a42b7856d0ad2280e20983c10106438400549ff84ba08ca4fac9f50afa35ba4fac31f064e0af4034856f0ada1b042af832d04de01dc6b7857f1af635dc6aa86ab17aa011c31a8269178633f486784cc93cb021c04285690d8617340ac85b91ae1277e4ea8d770d5624cc5dc49d58d862c244e7cb151347175c58747318ade002a0b0cd6902c21cc44d18caa93972cdc59a89c18cfa0ea24d1c06906620c7c0fb85630b02105449386c10abe268a4ddca991536161c54849a38e22193426780a51259268635585e4933b028449647058d821c124ccc6c30d822ccc5988587162d25d660f85d918351cc60b08cab00d21b042b1855f06620cb418f81f71af61cc42bf8415124e134c13a89751aee1c1638289990c6618c457e49998d821c140238635168d25d66bb8327063e0ae449986ab1aaa0ab45dc492782d2020a398cd7b124e1cc4198831f03ee01a42b7856d064e0ae435589750a9d1cc6198831f03ee35ec4938d6f0d860c9c18f82b91b260ab458a8b0f0bae17a43988d70924f0c7c6bd83270572355449982ad124d25d68b3851a92c3379c6ea91a71b55250e24f8360925b01a42b7856d0015249e39889271ae11cc62b486c30e61249e36183a5037216fc2de8bce9207011c5bc867d16f51d9634186810109141e27f83a887630154081807a82c30ec40b0442b879e308c33f8c2082c31484193831f057a10ac6e48d23056243740b0854e885715a436183b70eca1484193831f057a1b0c19885070afe16040fb854f0d56378c6ee8d350bd20ac421545078eca148428381ba8ecf0ff46db4507864e0c7c15e8331056234c469083fd0bc6141c2be81f71a6a1aac2a747658ad21b0c3b283b71bc91d960dd8d370a421b0c360833306620c7c3b2857f0b02377c0fb8deb0bd22d240438b5101f618c43198a3116862bfc06981728ecb1b042b1855f06620c7c20a91650bc617a46ef857d03ee37ac5998b37165e18c431980fb165a2be451680d309a51bd615881ba876f456c2e743b19ad21484193831f057a1b0c2b183b11af60edc49983cf082a1bd468b842b8a1e2f121e7cbb3177219f45db43b78562345a1d8c1bd00ee06e208fc159175e19f45d54117878e3472034c56b0ad21b0c199856306620c9c18f806900ba07ec08f86910d1e1d9408b8927005e0edc1d8809f028e17340f28902823f0cc4034805d063e07ec08f85690d86158c215802d006a32341e781f10ece173c1f88dc321be072c3b9476780d2191e0f8915a8a9f02145a78681162910ae198806900ba0c7c0fd85690d860ccc2b18327057a153c2e78927005e027c0a3892d075e0edc323842b03e201dc3b3492d864e0ccc017814700ba0cc42b1809f063e0af40fd86c3125a0ec40f889610dd61dcc49489cf1612266401d8c9c925b0c9c199814700ba0cc42b1809f063e45440fd86c31207191c0f8877311a22cc459a892913ca273a468c5d7125a018451847739562175c557454f80d201742b486c306620c9c2a783cf005e0ebc468454f92060c9c18f82bd066601a402e9151066207ec493802f028e250c37589610ee62cd4597854f1611258637586c30cce25562eb8b48928707c40344927823e35a2481c5690d860cc41938521076200bc468c5cd03c91d9e58789cd16262794493442b9af6240c68b411f80d20174198831f073e1d9c0fd8943005a1d9408f842b12c207c44688b37166a19f4597493d92ea2b62215c943005a15a43618331064e07942e683c312c20e9208fc06900ba0cc41998563128600b404f8765063e0e7c0fd87670ad21b0c1939159023e25542e7842b12c225d4468893d133306cc33f8b3492eb1b0c56b85d9155d2586202806892ab250c27f802d0ad21b0c1988327215e07924a1c0690ece15ac2b4892f0d1e13fc49fc405075124be198805d063e07ec19382bd125e101449ec1f1161124be1cf8521066601748a881f1080a1dcc59b8b35165e153e33f892e80d301a43b3854f00d21d9c2b585690d860ccc2b18331064e0c7c65b802f006a0ebc1db809f18d2051c65385cd0d1e079465e8cc3057a191c0e58903856224fc33e8ac68ecf0fdc2b685690d86158c1cf83cf005610541b287670b9e0fc41a78d5d190a35c437a83c903962b423b3c5690d860cc419381e50e631734039c3c3074901a603480730a9f00cc6b44161961a19f4589407380d215ac2b486c30666158c1988327063e07ec65b802f006a027c634814700e6173c65e81cb02c2153c34783b10c8e1cc4568454f994e0c9c18f8cc3057a0ac45568ac90bba2b0a0b0c6c30a9e2acc2ee85d915ad01ce193802f18d215a4361833103ca17341ef8011195d01a62b58569120632ac015803100d21a44347829f09fe0e9c1938333028e0cc418f81f70ad21b0c2e781b900e605841d48ab30bae325402089d282c31b0c2ee85d921c6280c2df816080e715a436185cf232101a619383330056) (ReplayFast.packedGroup 6 0x2dc619c91a296d30f341d24b5f80263bb25adc50b08a92d3e1ff8360968f004c77a46f382fa1bca5a2c33d2129199e27f866696870bb48a34aa785da4432468c5dd11a1122e35d848a854f05fc153408982fa022250ec6bb2311272635e916e8cc7138c331495382fa254a4b1c6bb221d1e064b1912e8e232bfc3884775806a2a9a38dc4e30e351da650e8086895314b425446db8d761b6a3aec6bd16d11d5636089c88ea70a3c136474f8d824402334c6bd0cd104f60be813c827705f409d413982fa04e209fc17d027d1ad635c86b48ccb1af433246a38d761a8a048c181012102360c0808c8beb1afc2fa40eb82fe03aa072c17f01c9039e0bf80e681c705fc07140e982fe03a2352c6bb0d491aa635d86a88d431aec35046a78d761a9a3a3c7530e8d1cbe3a9872e8df71d4c37d47358eba1cd23a0c7690e811cae3b4872a8e2b1da438a47458eea1d12399c7750e651d0e3c087428ab71d542ad474d8e9e156a3a5c74d0ab51d263a5855a8e431d242ad43158e420c5238fc71f06292cbe19b908c82c705ec0b1416582f605920afc17b02bd023e0c0808e82cf05ec0b3492d8b6624b2596c6c122091c5e0c487168217061c0854145867605120adc18102b52c7635f919a963301a45cc4b17852643e2582c93321c50d3e19b834e813f062404f4143830a050a0a3c185028d2bfe03490b0877b0cec1de4177830605da0b9c18302e517fe36185fe8bfb1b0c2fe45fb8d8617ea2fcc6c30bf10d4e19b835288d70cf42354469867a11a21a6c33706990db619c836c86d30ce41b4436b86720daa236c33d08d911be19e846e87730cec1dc43c186760f02078c18701e10eee19d83ba877f0cec1df4afd8b6242da33cc6c10cf119de36086768ceb1b0433a46738d8219ca0cbc18b032d2bae0519088832b062c0ca419b8316066a0b8c18302e105d60c1817493270cdc4c946cb830e1b2a574c2e322251c063b487008e470c542ad91190e452b9628583a88e331c6418a4725862a1c943914ae182d201f256dc02b0126015a56ac0a102d2458a565c09300f9249e018892683ff402c2f4900c83f307e418d81fe933b26744998704958f10241b04ac3895a0d824cecaad0d82267254dc6c1010e30ac2c38be488572a6c1fe8cb6879f0f3c3b2842a9563021c3618ab0957f1a6c6ed4ab1976a19fc6134aab9b7636d46de8aa915071aac043492d8a32182434741fd9a86005c6cc416180d2435208ec4b306c101a6198832d064e0c7c2b6856f00d2058402e811d150616040fe892d04de286400580a5155607c415b807715ed2a0e0b0805d0ac60cc4193831f03ea2aac15c841b03e22a0c557cb09166e2cd433f8d7a925b0474051892c955b1b04556909f008d2ab63188637170d2aae08e856b0ad20c9c18f86910d1e145c15b4aa98bd236da4ddc6c313762aa42c6858917c12aa636186c1184a162c5f14aa78a2a0f0254fc5130d1d0d9e00b8d5c823b058402e8331063e04742c081fd06ce127c0f88a9f023a160454ec32d063e09ba53ec6c30d8229f45998589166129ee0438c2b0b122a721b3c16100ba047418f833103fa1604034856f0ada15ac2b4855f064e07c40058a7b06ce134405082b70d222a8e03b89d494f705840f8805d063e0cc40fe8aa314f50cce199831f02ea02840bb4aa382c2017418f833103fa07c43608b450d862d0c2bf83651632289e2c38d6e933b289c60f411d8ad615a4193831f133a1a4434782b7023a24b24cecaa30e222674193831f057205840f8805d066207f42b1841b00d215b42b480770a3e2c241e08a9a93bf1b044ef49bb8d861b044dd4aa382c201742af8331065a0c7c266826f03fa07c454fc7051aed2a666de8a991bd52a4e54f8d7694eb1b0453a4a838812359253dc6c3165a2d0c2eb8b46941b16246ef49df93be2834541858714f529d653a8aa30b0e2a4a550c6c3166216ec59a4a9f9aca12ac6b64a9b880a10246d74a998956375a54bca97233a34a254bc50d0a12348a54ac6c1010e31442c48aa695231484052851a9207240c3b28047120619fc5cb4a8f8d86021c625867f17892a2627f8454950f1a6c34347278d861c9a542c6ab0d112a066968dc114ff143c1d44a798a1a115253ac6c30d822fa4624858d15411c46360855f0e21277e36186c113bd27fe24f89ff0c9929966158b330bb230924bac6c312ea2cb2531cb85008d1c4638884cf0c99289e5c186331839287636186c1187a18cc5c74a1b892e18920b0c56b0ad205843478691063e01a42b7856d064e0adc08e800a943333f46bb82691aa928362c4858b163927d65438a850cfa29fa4efcb511502163458d416182c201a42b7856d0ad20cc418f89df03ee280c65549e5814205a406e49df93ea277c4ce871093bf05844fa8327063e0ae419881f71af6277c2be8d6f00d215bc2b686c10abe19344f28a0d162a2c4c33e8b0d0a2a2e242674a0d8ad21b0c3b282ad141a19fc5a98b4d0bae17a459a8d8d07561732506c5690d861b042b1855f010e2d642f48587141a36324f2c6c113be19340b089f5064e0c7c15c8d7b0afa35bc361855f1aaa0ab450d85d9179e19f45e28515133a133a4efcd7b063e0cb4137833103ee0c9c15c89f502c201a46bb86ab195635544f28047055a09a44ef8cfd075602840b4812a941b2c8450c85cc93eb))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c1e6835308e2329470f8e2118ea335422884ab094230a2652c1b719760f348c580311be1328e08e8b97231619ec016802b1cee328c6528e7919aa17a48c881b90b8a170c15083c307960f145c183530d4a11c43bd845109421d428c8c1bd1816066c66d8235036608c28c5c405231307c48c1c263036d46060d5838f04ee065c1b582231a8d45fe0e581b8a2fb2cbc20c517b85fe0ada8b3c60d22cd45de28b80a52111304e0de8c12832b06548b7c323065209528b3c33d22bf062c2bd46d9867a1b628acc33d22bd455e00a8ef0a2a306f48a7c1ab032d451e3028696a27f15940c2818907da015289ac47f1ded44ce1e683c71c7144c627b80f0a25f088c2fe5119a12e38fa889c1ab03312f7e2558bdea21f3de400a8ec8a21b3f941348f3ca20b3a24880c0151cd143e62208024a1d714a439150e3837a06e286fc1bd032d4276285909ca16312ac1af40c58afe0e3c13b80c50bfa10e41b55087874a11441fb849f06d133c66788ff6835306a469dc24d033133c600a8eec99a7110438b4c3783160f341e38e39211a3a2213bc1ab071e16a2131c3a50b7a178a08ec27704c604747d390b121f12dde1fb85dd06de127c31e4277823a09dc66d83a5080a0fdc0f58cbb1cfa072c84b8e2484ef09dc08e83c71f4909de5bb8cdb16ee06dc2de85e3080a098c08e8e7d216209da5bbc2630c1a04740f581f11cfa34fc69d90b104ee0e941d38cbb07ee13fc0e5846d1c4a123485280950acd09de69d8d3f079a3894597827716ee12348754263823a098c7d545078afe421a08eccf121c6071c0db8cbb079a0f0c0f881eb0372437c2838007014a028c61b8cd307fa0472669ccd305563f9a283c1c7036e06e414f8506a1f30ff41d484ff2112127c84045078c1a071c65d83cd03e207ac28383fd075243ce27f86928a0f3a2c71d9097211e0fdc2838696a137426c7c050eb8706159a845d00907fa04747a180a12115438e0e381b719760f1c1318ffb038e06dc0f881b904c6437c870c29f1d1e40241fe811d07523fac7a184ff05562b547bf50df838e06dc65f8cbaa1ab0c040fd50c5a18a0152867c3ff16f53c360098f0c84ef1834003912906a611ac27686e484e709dc18c827296f72dec1ae50c585c60782858c0a5014642c47b850b984d208ca85bc49f06bd42c679a8fa3213309a484c50af892244a2856c0131cd142ae2d485a5053619d2850c3c306a5427e0098ef0a1370aac7f6509589220d4a845cf7f05563faa844c60d08dd421e1c7836aa0ff0dc41b54f638396389a76bc235045d376e1fe83a49b6b10fc2fe4d47887217f269ac2350c5934b60ce8d1d8bd2164a68bd13f0245343611f82309a1709a46204cf9872e44a25c4c57f06fb0e3c1b6434986e20d22131c37d0cf633e469c8d3d1f4a0f1c62c840107f22e241d38f350a0212bc228847308fe1d2c3a891170ef6342c2f485d70c7a18e413186689a1717142e081c90d4933e61be8cf1838e06dc65d83c719d3004c7754cdd843607da66dc3a7037632de27f829f0d251a561c1836a8d271a542b88692985b00c4493816900f6305e21d841497e707c40db437d982e0df47d384ab07fa2dec667437d982e30b41aa833f06fa3eb42bf8bf286fb335469e8d390bd2178465b8c290e1607040e483a5074e0fe4280837c99ab141420083a8996f19642c784df08a130b61aa8d3d1a720cfc24f84a1095e129c79a8c2d1f5a1c2c5c44c2d8afe30b2385c5e9185217840e081c90e152e261d283a707ee101427f850b1cfa2e247b8470b87961c2a2f0c1ef0d661782614c5e9037206dc2e185c505d207b429982cb0e170f141bec7230e9a196c385837d0b1d305e6148575182e32da210c1b70956128425784a703e23a2c79f8337084132de0e381b703d607c465b8b5b19760f0c1e6908119a73a2c7bd8e3b0062024c1d88b2e996f12ac5af4c17985215a465b8c16999f0ff41ad4c299852305a5f9c38706d60fdc5f94c17838e06dc60b8cbb874a176c2e24c29838e0cdc25584a1095e129c65d856b0ade06dc6148cbf1e7e07c4745842185ce10847f34cbf87860eca614c1c7185132ee2558b5f196f127c64bc38906d9321600a8ed498f7005c7fb4c6d8df60c52616c38706d92f7e5ef8c2c98c30e8422a4c59878e0e9262bd12909d6159a629c4ef0ce92fce1d283c317e60d32626cb5f1f4d311e0078e3a988b142c7bc4c41848208ba61cc26f0522035a61bcf3b05563cba619c371185f11c48944c2d97e644a2614cc2909fe0e9a614c1b9053e1a5a611c50b18430e9c2298c1f878611c41a94c1d87120daa60bc3c317e60d4a605c1bd1816304e0ce819698170f0c2de834f06e2164a5c1c3c306a60d3c238837117052fee32b861e97ef0ffc1d24bf597be0d3a5f9c47108a12fa628583a697c70acc5f14be787ee0e925f2c243045d2f8e15a833497bf0dc41af4bd788e22f4611a86289787005476b4bb9895612bc7b14bb78752127c1fb836e976b120c2284ba3805a0cdc0054b99866e44da5cbc2ab170d2e4e16d81e4971f17cc0e085c488433dec6b1850b05560e9c1d4810103760f2c17a8420971b1d443c34b89924e2b540f5829f03752e1e11881b9046a06f40cd4b85802a3fda5c1c6570c3616e42c74b7d8672062c8d14b7b874a2de61b88b7787860d3a5bac18b226d) (ReplayFast.packedGroup 6 0x1cee3618331064e062c2ba873a8be31b0c193831f152227d415c8d810b120ab458745ef95fa0c9c18f80311a420edc8b28521057a143c1588b0c87af158c2af8afd082a277c19b80690d860cc419383d70b5e17342e783eb03be062c2bd860d0c121334549897487af17bc2b18afd082a2c144cc872713be1b041eb8d6f1af6270453d43d783e207b40f7856315fa1054582833f0b6e007400f8d7b1382021c4a285f1086600e41f5808f02b21b4c299873307ad17c636086b7064e021c6158945132a0604219808f0516068418a82d7029228122f7c56315fa10544cc87270d861b0435b8b3716622cd459989bb14fa17bc2f8801d003e24a44bb8181051613a41db872916120b2c17683150342441c048800d01d526ee2b18afd082a272a4cccafd0ac610541b88d6507fa26ec4cc89cb93960edc6ef49bb9ade158c57e8415160a35941fe837113be26ec54d85d916d627046bd4b6b8d821b0c61288db066e01a42af85af0b9a173c5cc857b07d6183430490fd099a2dac60d86150c62379a1dbc6c30b5e0eda5bbc9330d861b045a885d716b12dd62d78b74964b37046d783771b352c6e6de8dad06ee377a55ac5d71649277e2af8563073a2bf420a89de826f1b0c2b18331064e04da3b9cad70ee62ad256cc331065a0c9c18f8c9119160ddc6434ad792661b0c56b85d915b12bf65c18b770abe158c57e839d13bf439c39349bb93be24cc4dd47278d861c9c4998b1b0bae2c825c1c5b100d21b0c3608331064e173c2e685a707c606ac0ef4b7795fa0fdc6b290e706b91ac62d883bc8cbf085421982d70a6e05f43bd875f0d4e1aa42fa865f0d620c5249dc0390d86300c3608c05180e1754566803b0b7624ec00e8bd90b0e37640d5917094bb00cc005492785c60792385c21d0bf91c0652e80f513f91786182817488430e1489442638bd217120cfccad195e159a08ec60d0a2e029423640fd852209ba062c11d033e462c13180fd18b20ff42db8e8f018a402207ec26301fa3fea200c57f04ed098e1318c5907fa00540cf8eed07ee141a131c0fd080206dc13183fd1fee10040db826307ee067c2bf836f093e06dc13181bb053e318487983a68803462c0cf80fd023a07ac744840107ee0ff47fb857f16ee0dbc24f8b5b1ef2249c8864401880243347fb44018b6e0e1e2bf9180833f03f40cf918b1ff60f1c62c83f719b60f1c0f58cbb1d1e072c88c437b802a38120cfc0fd033e0dec1fe910f19aa142c5ad83a709420f1c6ab8d5b0e163ff21bdcc59188a0ea20cfc19f01fa07fe7f281c9802a3ba20cfc0fd033e33542db8421033a0e1c1fe83f920163fdc6af8d6303fe100468e8591078e17042f081c103920dec32d90eb074d0e1e66a90cd070d10868c5811d073e065c0cc81bd046a06dc11781eb19760f1c7448c2d2219067e07e819f033a0ce41aa8cd5231604741c38401037a066c11a822f046209a40d984210142443432cc0151d69108661b8cda880333540db90e919760f1c1d08d571ffa1154250870a870f31641d28d571ab63ff42f48d1d0b221394385419f8672462c07e811d032e06640de8235036e08bc65d83c7186e028488640fd823a03f40cf9151031606e40db8cbb07860d4c1a78471070e422c2108450833f03f48c5811d066e062c005819f0802072c32c8e3f00563a3a32ccc231c3200ac738440183160cdc005819f231606e40db8cbb07860d3c1b8838721c210846118ccf1ef5067e8c5802d0062067c0e58df0833f06dc65d83cd1be103f608e8bb918ea067c0de81c10392065c0ce8701170640842f48c0b0b22336c2f085c1074a0e9c35e865b0cb206cc294840107f21c8c0bd817d01fa34925c1c3371846335465183a5074e0ff41fc85011f2617a468e85910bc20dc435e865b0cb20d443918471210e347a380c1bd032e06740e481c101421c046c3905d1b0a17a460585910bc217041d283a70cb61964294840107f21c8a380c1bd032e06740e481c1066e335438085e91a3a302c2c885e10b820dc41d283a70d7a196c32c852906a20ff41fc84710e46421c6bf4701866e3d54257845108e20d441b88ccf0712413a0cfcc75177204740c6867b037206dc0f781ed19760f0c1e5834f06e23294651905d0bd234745c1858f0b86196c16586a50eee1c040cf4ca387860d3c1b8835308e2308c22884530742328c7c94ca587860d3c1b8835308e20f2c87480a1194a41746c285e91706163c2e1865b059637d2652c45108a612bc1d08ca31ea931d65dc918b023a0cdc0c5800b18ea072c6528d031ce6308c74e4ca5805a00c46f94c75823a062c19b800b177206dc65d83cd18ea3294681c02b1c36308c7264ca5836e32ec8c58e9d07860d3c1b8835308e2462c611845108a639e41d08ca298eb00b46524bb9823a31d45dc81bd2322066c11a8231045e09a484d818b066e002c0508f44977304740c5833718ea002c33d8d0301422ee2681c1b719760f0c1a7837106a611c41e581ed03720a8c15090e9172e340c7cf8d250bd22e0c2c785c30cb637d635291692259340e22884530742328c84d4c29895e11425dcc1b719760f0c1a9847103720cfc1d9908b21d2335422884ab094212bc5dc8d031851328e2f4858f0c62177a63acc75194604745cb918b039646446fa80311c4131d6651811d172e0cfc87481b71976)) (q (ReplayFast.packedGroup 6 0x208c41385d910250f5e43185d710b900de01b85af06661a3c27f84591ad100de01b83d71b5a197c00b8d508cbf04dc01b83390666062c034874688b31b0c1d483a7126611622f8c1bb0bdf24cc1d4454f8126014a22cc1b7037a17ba1dbc3390ac60cc48cf809e851345a43a44047963a0a240ad4037866604dc01b868b1aed00de33d8327063e0ae41eb813700d2158c196862f0d5600dc1db854f04a62a740238a1908b22d148b084c7114e10644f2807688b3021433d8327063e0ae436085630abe125428d845912660f3c20c8ad50be1153e317832d063e09bc2a745f180ee2a5c5e5454f826e0ce41998069031615ec33d8327063e0ae431786ab008e28645a2851b0cbe153a01bc333026e1b043128b9d008e286401b89950abe2df448d86c7092d0ede355867b064e0c7c15c8dc522f20eda1ebc6eb0ee6199c09b8339066601a42f8857b0d56197c1eb4773826e0ce419980690be21d1e2bd85af1af51bae09b8339066601a42f8857b0b5e0cb418f86eb1bd62ec439ecb1904d91bae6bb8333026e1a2e5d8825d0d16446c6c1468b866604dc5d880690d82192424f825d06b2122488d8d888ccf04dc19c833300d217c42bd85af064e0c7c15c83750d8237046ef86671bba0d643248dcb093e1222333c13706ea362c6ef82ad1b821aac1dbcb1512660eda32fc5af126635ec1db8d688c1f2ddc36186c114c91226284845488cb175c5a943b78d860e941d483c30eca438c2ea43338666357436185710b9a0f7c1db893307860e946b4445988b2266459e44598c26186457943d78d822d641eb8086876f1b041db8b59010e0ccc09b8d5d06ea35bc1ebc58707122c821dbc3b7066604dc034832d063e11645ce83d704de09b41ac836f06da11946ae86c30ae217342bc81370672158c193831f07be106428d82e705762a5c586867f169911961c48dac88b311642328137066601a436087050c9a0db41c48daa88cb0ccc36185710b9a04dc24f84cb098e25546bd86ab08ca36ac1ef8dc70a3614245a6446592aa19f422a445986661b0c2b885cd026e1b0422c83590c0619346ba8d7b08ca2d4c5a8867d12522d246be83df0a3511966bd849f00d21b0c36085d708ca2d5c59a83630b4a289c58f44658bae1b0433e846516962ccc242c3ab0a35119633e86131252113c6c444598d861b042af8a1916022c0c6bb86ab0e0a36b42688459234e1dcc5c585d915f50cce4ba833f0d8615c42e785cd026e16dc36086b70abe0c9c18f8485073e0f8c39e83330cf6183424a84650756104c34990db056e03cc0a4848916822cec59e8b3f13a22ce4495852b0cbe14f43a38510891312248c28dd2891311fc2438ce488cb0ccc306873d090a25d42b88327063e119415b868b006a0f02232c33f0abe125430784890a322754232847f1b120aac694460f8d862d0459d85d7165511966c782ab1a650cce39e86c30ae2173424283e312ea0cfc2e78579026e0ce42db80690abe0c9c18f82b913462c5c4dd90db08ca18bc1ac84950c1e0ccc1b784cb02ee2abc3338b7709fe1bac8bc8775010a185457a47758d8623442eb8cb916a642ec57846eb8d86273a199c327063e0ae436083ab075e002c8b68333024a1bac03b8b0d15da2c2c5898b11139a0a1430b84e10c8b19f4245460f864e0c7c15c80690d861b041b6836b0c8a132c1d5817722da049403b8b0715da2c2c5878b131622273457b827b0c2e137c2c38a1c88cb15e42b8833900d2183c3ba836d06d611944a24775864e0c7c15c8339065a09bc3ba83ab075e0d8c0058705014637ac50c89028eeb0c9c18f82b90eea2a8a4d1c327134625d419682550331199e2b8832706c60f045578035028e199a4d1c6c30ae2173424283e31346173a1ebc64507ae131c307473d826e121439e842b137701a4019841300fe00741b5473d926612144ba81370e7a26ec306860903e20cfc2af84950d8235bc6bb8d751ada32ac32b847f082630624ddc4850ae215e409b8339085600cc50149a386620c9c0ef49998c2a2bba4aacdd50d56375a333c6c31266199c4aa86ea890b04dc19f86c30ae217342b183ef0b9e013c02489bb067215e4005805103b60f0c193831f090a182428d82b91332272c20c8177024a01dc50a8aaf13461baa4e5d0a507ee0e946a2801319bd266603486c10ac6132c326836f019e2662242c137067e1b0c2b885cd0ac60fbc2e7804f009226ec19c8579001625d4193831f0c1e272c05082b70909272e09b86c30ae217342b183ef0b9e013c02489bb03b601a42af8331065a13441b6838f036203c401049bb867215e400580690ac60c7c36c8465014626ea4bac33f0d8615c42e785cd0ac625d41f781db132926ee0b9836f133301ec20c4995865a0c9c128870892eb1b0c2b885cd07c6180c3028137006e005467b86ab19e525161d7800a925319fc85e43d7865a0c7c13841fd87fa0d7209bc3d70d8601a436085a515fa07f41cb8136885707c465541378d821b0c03485a7035604da0fec6c10d8601a41eb85a70b4a2bf42b1841503560e5c21581fc8ee7184c6f4472d925e330a215c161212e10aa393c6c30ee50f5e57e83d71ad117c636185750e5a1cea2f7c3c30ba90f5e4ef833715fa158c20a89990e4e0f5c20290cb12660ff45bb8cb3212e17bc03f801d0e760edc00585f122c9) (q (ReplayFast.packedGroup 6 0x18bc35a47118c1213422e0d171038e072c63e4573864e00ac0188146845b070427f85850b0e16340f98327063e08b42e086930c121a3c2b982b70e2200dc2b1873b23460fc239dc371069e439a359c49922511abe0f88b308b8308b42c285870b1a07cc22e8371006e01a436085631b922c6c6de8337225211c41a783c307e21704305857b0c92116c5fb908f198517066de8dd7074a0d5c228422d8b0e021c22e83710b0a08b458d8deb2252195c31884711bd2469c2288dd6845b070427f8587010e1a4c14f822d0c0a1abc32b863306f308cc6c7422d838213fc349829f0b0e021c36086af0cae18cc1bc8db90c4e08d41168d8086f31abc1bc83770b0e021c318865b0ac610540e084ff0d260a7c27283710b0a157c2e087670d662d3c0dc81bb069e072c0f5819f212e2b62359c371069e2c922e0c0870a7a00dc35b83c31bb6370c62f85c1171e1714359852905aa1c8a357c563082a161c04381c10a7a139422e86c30d6e31946e38dbb21660de461385290bc61d4417b87870d691ab60a4812083e71b0c198832d031606c441141c1806e07046e1837103e6268c1d4444f806e18143048de10cae378a0f9c0371b6e428c3b341c18b0e021c272845d06e21b0c35b85630abe0cc41968327063e07cc2e085c3078610a41a789950ca207040e5844f078e0f2c64383a907ee151c2ad876b0b6a366486b8091033e024c4a645b580d20daa227c58506e20f0c1a786c3189601a45928d9b068230c41b6849f08ae16d46df41f388ba0dc42c280690ac6113c1e185bf069e19440f986ad0bde366c1e88c8d002e0db41b58d45093e062c2da8dbf0c1a0d642bd8b290cae10646e28903211d17be2f781b68d5b2c941e390931b3107ce2b9857703e519466e483c71b59113e1d3845d1b92161c1b880370ac619441f6912908e2113c6e291a708a636fa227c47100d21b0430886570c2a371c3048649093e1ab42278dbe8d5b1b0c196832708ae09545b9465188ba37242c383710b0a01a436186c118120d3c5928d9b06da127c2da8dbf0c1a0d6422b86250ee6371a2dac6c1089e197c23890d11b8911761b880370d861b042b1867b0e76021c49685b50cfa1a6c32886ad0d5e0fb4604851b08ba0e9c8d28dc488bb1b0c2b1803707da302428d808700d21b0422e87750c92300c31883a71b8d1abe89489bb0d5e11c419f91a712c2127c22783a71b7d258604380690d861b0461d86310552114c4b049bb8cf6146c8d386af874e3712356c0370d861b042b18c4911f6303c548852107e22e8c1f646518b6a1cec043867f0cf61b0c36086510e522f32328c5b50e76021c33e867b064e0c7c32880f30a420af4547465186e21cec1e185b5069e021c32885470d5a021c4e08d9a8d5b24b42c283710e760f0c2da834f010e19443568b290d361b042af83c7164a37141ac8603143519464968371078616d41a78117132a1394214869d0d6e1d2432890ed0d5d265662e83c718bd045e08b8d228d5f19ec1b8873b125a021c2da867d0d3a1a7c357851b0d36161403486c1132a0f1c5928dc50c0e18943ba836c932b146c04380690d861b046cd8da9079a181c312813d0eea1924505863116511abe1e186c3141e0d3c09e83d1079a366a328c92d0b6a1a7427286b708521c8460687510b1a16fc1e1869b0e76021c33e867f0cf60dc4361855f0ca2265428d8a8f069e04145948a6b0d5e18c40b18c3b016a13424cac5b5125a0f0c39d80870cfa0dc4361832d063e2654082811114d60be40b1834f016a2ca43198275172926561e1892d0b6a1a6c39d80870cfa19fc33d83710d861b04547834f165218c45e084610eea18945de83411b5119463b6867b006e01a4361862f0cca0a144ca851b02220cf430588a10ca12656361832d064e29d456e917516e516d639d867b0d860c9c18f85b50a36312c3b2897585722f3a4a2c17d05a6010488a48ffa1da04f22dac6c10d861cec62a88ff06e223f44968069128a16d42bd86070b820f0c1a78b290cae37141e38da88b6b15c4361873b11fe23f4034857b0cf600dc2da49458d8623fc47e8994925b1cec33d803700d21b0c6e1892d11fa23fc4a28c4b0a12373454189751bc5251636086c30e7624b462a80870cf600dc28d89451bc6195c3188de1187e181c3ba8624928b146c1b8803700d21b041ac860b1b6e19241bb877522523692496c0371b861cec04389078cfa19fc2f8473b925a0dc42c389070bd21cea3b3c371006e0ddc4a2473b806e158c39d8767082a270454d473b8cf60c9c18f89a313820ea427f82b90e75268e03483f706d5241e2c38907125925161a78da4920f1b04483890518b600dc2f48945132a26663558de2932b19ec01b806912eb182c32849458cf600dc3608dcd0a361424627492d806e17a46e1492981e2008a490c1b10049246e0348c1c92071b042af862508b6125a468c6c10d8601a48cc477588ae146a3b9c6571b891d1e3a389210eca2a523a3c6c30d821d1c3b2867d179e2f4c2c48a8c8e8f2a3c3a38589154a19fc54547478d82313c33f8bc68e771b04628876517a91b1e3b286c68dd72e945f6867f17d51b1e5d4867d174d1a2e193831f054a24b415b433386ee0d7209bc60d153d00de86e80370b620ccc09b833900d21b0c2bd85cd07c61cea333c47f08a1197e23f844e88b3) (ReplayFast.packedGroup 6 0xc9c49789070eb245643a38dd704aa047c31d492f8316045c1548339193a246e3a3800a920f35a40f983cd031602d418f817302ee00c408b82a90672157c1968327001645640cb87471bae095408f84d11bd612bc49d4747822a044c3494709816a0c7c0b9812d006e158c1f8853701e607cc08b8331065a0c9c0f487470d4a1dec49c813d04a20aa448383b30e11241e6b481f3079a35340e6917315711d1e361832d064e184430a825b0e8e2af42df8b668e8f16e42dd8ab8825b14dc09680b5063e05cc0798117007204f437789390d921dec35286110c26185405a831f02e605dc01881f3055200dc03486c30ac60cb4193874700b20fb4029806f06d60d2c12a89df16d91d1e05a831f02e605dc3a389068eb30aa419c80370eb2002a483c0b5063e05cc0bb803111a3024c02a474780720174361855f065a0c9c0278775014a1d1c12a849902b62db23bac563006e0fb45978759831629123a3c55f065a0c9c0528255093224c2363c13d02b61a1e36486ee88b7116c24c466183e6021c2f482a90ac600dc0f9815907da0dd46b745ef851613a42454159939605621d1c6c307462b3c56f85b915b90e8e0de86c3210a1d6208bc2a911a2045a116c5e91505067e34383a2823f01a4360898c822f19840cf81c10cf60aa408b872907121b1a08bc19f1ad200dc361856307da045c4ea81590cfa273c60841178ac600dc1f68661033e13fc11687651ad2143c284867b0e52047c2f786d9022e34c22f7c0371b9a0f1c6d0422d8cf60cc41968327063e062c15c81b10e8d067e6b4867b055201a4361819f0a42146c1ac890707520fdc1b791610bde275436c90dd045a286453188488bdf067c33d82a900d235a448383a907ee0dbc3ba90a0833f35a41d38d69006e067c2f78dcd1ad20aa403486eb87521a1e1fb90c106dd17be48d85ef053e26ea0cfc6610cf635a451389d503821ca43a386eb0ac60074547803707da067c0c586d9149a17a46b48037125e1a1a526c03713962f2c497c2b11a61067e01b89d50cf60cc419381e115b645340cf83a907ee24ba513c2a9197e241e1d38d688d0f241c343491b837216fc3434661944e0fdc330891b0551289e01b8dd91ad219ec193831f074a0ea454089cb079a14243b2867d1922372c36c82b911490d9e165872285530aa46b786c10d8601a42d381ab0d8601a436085a51a7e0e5c1b34a1b8d862cd41d285b91661282e0188ae0940b132c1374a03979203d450949f5855a06ea4f2c4c708dd067e01b85630abe32f41e3819e8ca300dc3288de493bf16ec55d47598d861d624eac331065a0c9c18f89d5079a321c1e389d5806e36941e48c9493a3158c198831f083207ec39349cf8bae0e923a5d1170e9527368a0800a88cb021436184651669272e04385b90109265604380850bd22afa31cc0370d821aac042863908aa1144309876508e2378469a823092c307c40dd494d806a14541df493d949a28ec05d8966925b19f452b4903805e002a3abc02f07c20ef239ec5bd0b762eba357c03706620c9c0f2893d03e22a82154c2a9129a240c01b8563082a1abc1f8873d132a0f34645473d86620c9c01b81e507fa24b43ab46af8ac61054481894d006e1b0c198831f12c224b4554873d196607ec20286ae8e7b0cc418f873c925b1b0c4964995806e1b0c5548c1117f21a6c4998cdb22c92586198831f1bb60e94202873d19650aa648182a912c2158c48182a91b7225343618415125b17a41fe8c270b7e24b489549619bb636e24a6c037055237840e08d8d129a33b424f80370d82090c117823104ba0a7c15682ab0c9a37946988a5f0a2e1a4a4a6c03706be36da154c903006e25346db8961234e26544e5803700d21b0424f82a914bd272e01b91a71b9a1b045fa834b08aa189428486051bc926564a68961234e44a423880371b9a01a46008a5f08a1258601b894d1b4a0054676494d8382161401b86c30ac6157c4a68961234e0fb41ce89950b7a16fc5f849958d862f6c2dd8bdc92c31b040e0890312c218942388069132a192424f806918020d7c6d949958382240c4a689610d82265431249c1895611424cac5850d86158c2af8415132a17a44e08c2717c216fc1ce834b17f127060e3855f07fa36046a19191092d265601b899507fa2aaa4ddc5bd151d26562af84cd0d860c9c18f82b9074a16f42df83a9187e2f3c3b28a9892c30c9c18f86030c0a181c15c8585006e158c20a8aab0bd20ff46678ab1153125362b18415036e24b601b8331064e07ac56b81e5212e10aa481cdaf1206371c01b8dc3038217a4043858f0c620d7a481cdaf006e370c0e08327063e240c304860b1b920ae428d8d2d0e8d240e03486c1216e192239ec1f7212d18ee22884af1bd516d612a819a838335a40f981c106e20cc418f81f716ee0e9462c83c3069e357222ec26d0c95113e134863a845b0cb418f8359098e09c20f9c0371ae1070622e8371006e01a4360832d063e161c2c681c109fe08b439e8de5089e1a4c2da81f28e7b08b42c381c10b1a11741b8873d1b9201a43b98be706d51cf627f80690d820cb418f869303e618242dac73d0c9507ce2c28327063e0adc0f980690ac6157c48185b508320db48ac84d092070ce4034856306d60b9c20c477387860ecc3284767806e0cc41968327063e37940e38d4e8e77)))) (q (q (ReplayFast.packedGroup 6 0x319c632812d80d21b0488f411f823e35a409683a4821f0c9c18f811908c6043a22ec55f0c1a1c421d1c0490ac60cc418f841903f6183a039c40500e504b62b1803707da0aa41c489a2823f012436186c1181e07cc0ac89cf1ad1044e2b1917c8213000c00381928093044c33080b505521b040848049025a064c08f835907461834087845f08c61894196832704aa0c7c13883311aee28646aa8d7521e218c4245419385520ce403486c1065a0c7c0c9800b0af209b4446864b1431047e05a866102260424024812d1ad207cc03486c1065a0c7c2da80f3018a047c304845c823f157c19680b501e2198408981090092047c0968039022e0c7c268870904e2319467985eb05e609fc2f787590bda265c05b8a688eb326c405b895c8bdb07cc08b86c30d6e0b5c29b813d0dd224e488583150d6a152c2f68a668bdf0bcc2a180bd01761ad44b689570f060b5c29b88fe8bd7047c01c81090226198408b85ef09b6150c39685eb148602e44c3472d935202e44ac45eb83e6045c36186b705ae14dc09e86e921da442c3a486b505f217ac52045ef972227844c28bb50bdd1ca624f8bb48b6b02d433081130212012439e812d822e04b43948a91024a34dc2da81171bae35a415480690eb2127c396475996b635a2396c36f07ee2b922dac11705520d646f586330b6904b60c9812c8b6b045c05280770466365a245c24316b90af64fc8a5901ea2eaa0f4c1170eb233da08fc0b50212012401b856307e207a4089811f15221ca409282bc823f0cc4193803703ca02d408480490ac60fc40f48113022e0cb4396811f09161f9c2e086050b69047e01b856307e207cc6b483cd13aa323c1a9834f018a049c08f8c988fcf0aa405a8109009200dc2b183f103d2044c3968331064e079408b86c10abe0cb424585c10336095431283b3092d122e2af832d016a03c419389c515a6288c4b9828b09d202e456684d10c5e122c30886130c2a126412a8aba8e7b0c9c18f81188e5b18341d1872d021d07a60c981e88e5b0cc4193803703ca158c1f881f31ad21b04196831f08be0adc312835304aa27540cd87011a2617046638d19047e2ae2087c327063e043a1d1c0a50a2e048a024c113021201241d1808b00621abe1988327006e07940f98563063e10640fd86af18d2072c4e846af83e635a420286ae81170cc4193803703ca158c1f881f321221a4c27f808b0e5a1c0636187e70e021cf45d647018d861c042dd8a5b01ea27ea3f3cac1138a03d4511408b83e635a404583a68e5b00dc2b183f1055235a4393c3b313a91c266b481f3018a37521d1c709057b045c64e80371ad224342908d370ac60fc40f98331064e0c7c0f282bd0746072c2f880fb1581012608480488be3269c51280f9144104363068118809300ac016810d00920434193831f0896046628e810e821b158c20c81170e5a35a2024c2a900d2158c015841906de0c7c01686c1064e01243028625021a043e15b8692821b115c28e404980560cc418f81fb0ac6106401681130cc207cc6b4810d0092043c65580430bb2286a087cd690d8624cc20285d71246329c51889d3074203d42f8410d86620c7c0fd8563083207cc1548d69006e1c9c0868931080a0fb465c837506b20462086c331063e07ec2b184191ad207cc5508b050b7e0e92084c3270fce0424086810f229124c64998ab3124504361938693021a4522491c6c312662ad2084c7e705520ce44918693125e0424005492f8aea15e43474109864e04248a4492385520ce419389cd12370c9c18f85750af21a4408882b68fcf157c19680b501e2045c67b916d055200dc2b1875907da013429c477383e6045c3b982a88eb3045c1548015076636b2384c1f3022e35a401b856306620c9c016803103ca0fc404f890d193a330c328c1cb1446248c03083a4825b045c15483390ca1044e05a811705520ce418f817702e600c409681130206041408386930ca3002c3ac818b0ece210a2f9c5750af21a3c08d86908227044c15480b5063e05dc2af832d01e20e2401b8563210617ca31dc093004517ce15483b30227044c09680b5063e05cc0bb8031022e00dc2b1855f065a0fb40f480a50e8e03c467b84970ca226440568bfe83d30aa419c803700161d640c5884300b21702089c12d016a0c7c0b981770062045c1548339006e158c3f3811307da27f448d8650822704b43618a17016a0c7c0b98177006219840f9811705520cb4193837503d2045408980a50e8e284c4f8863b18ce377c6eb853d0c5e047c2f98aa704aa27720f4c7e722460aa2096c12d05ae1c22096c0b5063e05cc0bb8031022e04b40f44907806e158c1f88b2f07d91c2605a831f02e605dc018811703d3064c05a831f02e60cb41938103014a1d1c6eb863b023e09540f4463b9b2e375c05a855f065a0c7c13884d11bd609a425789e083d3157c24c8de90c2618544ec419383e60aa419c80690d861b04196831f00161d642bc826d0c96286441685bb111104b605a855f065a03c429b80b5063e05cc0798177006207cc08b8d69006e01a436186c10ac60cc4193812d07e218ec30986a50ef624e409d813d015a02cc1e6898f12fa16ec4b981e903261d642d389710e8e283231dc12d0e1218ec01b8331064e07940cd463b8e12062c05a831f02e605dc018812d006e158c1f88117065a) (ReplayFast.packedGroup 6 0x35ec01b812d00ee021404380e103261a7434f85bb02b20c9c18f82b906622b2434481e5009e014428681f1007224dc36389f281c303840868603006e05820c9c0e1021a180c01b819302c305846f1419380ee021404385bb036d0586193831f057201dc0968d7b006e1b046c682ad0c7208cc31a8bd4821b0c9c18f82b91aea35ec03b8085021a00dc34d82ad1b1904366ba86c100ee2f54042812d0896157c3098499177d01de0968d7b006e03843608327063e064c30182b900ee36346f082ad036a00dc03b8d7b01c2064c6c682ad025a180c6f08327063e0ae4360832d0cfa42f485d825516c901de09680e10326180c6bd80770d36363c33e867f0d8227fc22a407780ee127c0b08d7b0eca1154096407783261b04326804301c2058403b8035063e15e42b18331065a07dc136810d0142449c021833b05cd06d65e986c1046609743268231093e185c22841939af61aac6bb4161864e0c7c15c8192825b03846bd8037036a0584303860b038204b44cc41c18d56379a096c1b501c205843058d7b025a0ab434d8327063e0ae40da81938d860cc45e781f70bb22c4a0b0c1b51af600dc07080430d860cc4193831f1b9a25543018dd30572362434d82ad150e2f3c27f85d90bae064c1e78b131b9607ec20981611b6506d60708d7b006e02140da86030c16374c34d8dcc836b06d46b680371ae20c9c18f80e10572181c36180690d82169c04280871af600dc19885bb0d3645e456481ab03c106d60708d7b006e06d46ec8dcb0c0e26520dac327063e0ae404380e11af600dc36081930c0e06d46c68de11bc60ab432b8bd4836b17a40434193806e17a46e6412d8d56364a08fca0314dd045e07b89f081c303840f9411396262c5433e8b0c81c335ec021833b006e01a43618331064e0c7c0708765022615ec0c581e1057220bc45085bb1149044e6bd80e10eca010c193831f022619f404381590b760eb415c8a150369044e6bd80e10eca010c198831f022607dc08683ad164e06f40da41139af6021407087650d860c9c18f85d912e90436582846481c335ec0708a87021335ec1568d5481c335ec03486c101c219240848627046a04346c9810f855a08c2086c0690d821924021833b06620cb418f86ab02b209bc0fb899d075a0eac47c857a81c31b0407081090c4a189c23882351af6044c08782ad0219043e2af8d931afa08b48d3810f1b15044e6bd80690d861b0408682ad1b2608b43558d8b13960d242d2410f86ea1332086cd7b150a08c46c941099af6379c8bc8a8481c301a4360864b04ba03848bc837881c31b04312847115fe01a46008d6c811717a403ac59318261712039c1cb04c501261f08992808707cc02181170552158c01b807507da0dd46ef83c300921d9c13140499ad2010c08b82a90ac600dc03a83ed07e20f0c0248d1100d22df403983a480eb010c0f440739a6e0fdc61191611bad010e0f982a91ad200dc1988327063e010c0398075031615d40018579125e078458c869112360adc02c85170b8220cc1e6810880eb01cc07082a9067235a4005808b00561c9c154833900d20384005808b006204342bd8331064e00dc01581e50ae607cc0398159008635a4361811322c22bac03a868d0e0231dc0e5810e8227010c15480e10672002c0458031021a2c641988327006e00ac0f281f300e605646b486c3021e072c084410f939e2b42086c327063e0432084cd6903e6031464c408b8086022c1548b710d5d022e15480690086158c20c91610e7901ce2b1803707e2010c0708073120e1dd4015892f1236153a039c2a90ac635a40f98069083201cc1b7916109960314660407380e635a2021c0e1009235a408481930086022c48380731941010e02481f3055235a4198831f079a0f1c6398d0100560dd40898ca103f6341c20285e90085022e02480e1032635a42b18331063e022c0158ca1083207ec20281f11645022e18f80e10212064c0878173064e051c045410f809207cc1548d69006e158c1988327063e00b401883f118e607940bb83b719420f3432840e181c2043a08cc48308a5043e0248cfc81c30c9c18f80a301420462024c1f3022e35a401b80690d861b0435b855f06620cb419380b50092047c4e583c5079604b41ac81c11886315448285bd15ce079413b8a7702f60d8c0c9810f0db21344078862f04e2117c27180e1186a3394600849886c701240e086c106620c9c01b81f3023e1b0c62a85bd15ce079401583a284ef02d41ac86c1009207041988327006e07cc08f86c318aa16f457381e5063e05cc3b78747032507061ac812d1ad207cc08f83c70786012405a82a9067200dc03486c30d820cc419385b90b7e23ec61e8ae308ba07940f0857b04ee0ecc6d181c107462fbc0158093211e0d8c02a810f020601f222fc54b05f245121acc773023d09c636186c1133616e44cf412d83e6047c4e5812d0c6e18bc02480b50d820cb418f83590b7209c45cf435983e6047c4e5812d0c6e18bc02480b50d861b04196831f04e22e6a096c49f023e0f0c0f981170552117c251812d06b20ecc594412d9bae04b46ea445f822e127c22f82a900d20dbc0f9811f1396150c6b483cb079a0f1402486c10d6e158c3a8874d0f0e1b2435a830d05f20bdc20c805d011a118c2dc8b5700e22542231c6c30d8229cc037894a88bf)) (q (ReplayFast.packedGroup 6 0x184c5dd861516c6061c4c5828b07aa062449a8157158a00ec106861112fa049408985b70ac20cac192825b093a06341a581cf174a248c386460f8c22062449a8157158a08340998bc50d7625f40c3898b024a158419581790cf224bc3aa859d15162e94143892306290f563088189126a055c562820d02662f142b0832b17560f543b786790eaa16743078a8a87ab062449a842d02ae2b1401d820d0c22158419583250c2a184c5b18bbb04b612740c6833f0e6d055e3088189126a15841958325023e055c108821515162f143aa876f0c2a46345b14157823e14dc0c489350306293c08985b70aca04cc5e285cb175610b401e81570d921cd404683d500ba01844c24157831224d4089811f02662f142e58bab007a061c4c5832b064a1bbc8d6825516c504ce29b86bb031224d40c3898b0306293c09281130b6e15841958179030a055c219876f0cf224bc2c28b1d0ebe1d843ad81a102662a2c1388ba50d9e139c2a5874c930b0e7c20c8bb292fb0b5c5e4495d8d5210b41444925842a10cc49246a1824a25d408986110b6e060c0c286cf030606144d582f90a7e062448b85610656061c08b87690a521a843b8877922161d6c35a862f0cee161458e895d13d925d60898611024a16dc2b0832b0312060c0c2818701f203ec48a86cf0d0614f417689b905961a8c3b8877922161d6c35a862f0cee161458e895d136925ce0c18185141e03d4535497192b225c2099c287012204cc39249718ac20cac33b8189030e25762cf895b8b3a00a24acc565065e19ac2ff476f824a1dbc5e3411f824a060c0c2811e8edf060c0c2876e92ab00bc1df4125830606140928d1492a31aac31e494f8b6200bc1f183be92970ab40dc41138306061409281131a2924ee29486810a2124de33585a4926714241d349318506198a496c4050749246e14584e922a91dd63ba86810cfe29c23bac92d149d044e08986931af117b6373876b12350a9e29e86ce82a307dc515413582a6053c2f6413182a210cc10a8723062a04c409a81a1220e056c0a680e682a308540a84157842a13a414582d7054e05460ab815502a20c540d091070ee90a9e16b853708660854274828b0e46156c0a9814f0ed6056c09782a6925f060c527818505f21b3a491d1070342139c218891b81d604bc048490d8c46281a483c1890306247c10a8a5091ff060c0c28a5301ee27ba08bc183030a045a3f3c183030a061c4ad80f712cd1dd60ad812f01cd1dbe50880f514d9044e0c181850d9e1dbc3b48565065e17f45e285d902260cbc18e81f68ee702dc13e8c6d02cd1dbe0c181850d0619fc08f47698306061433e8117822e29523b3c4ab17691d960ec80e08e9f15bc2b6915c8e8f0ddc1af473d83e2178a393c0d302e5014602881488e23124c070470987be0efa382c36d086e0dba380c2df04a11b961df843507811b1e2d791468d8b10e42ff46c383c620ca1a8d129087a0d42360c57108dd1ade1f083ba8d6316cc34746af886a1834844832d08d91a7e869834e8d3b0cac0c1831d030e035450280d68d1712bc22a4689895a2ed2343c189030e0082342c1890306199e209807c8cc3060c0c380a30d89197e33586268b8f1a6c2e346518a960be40b2463985ae1a9209ec13d0d0e0232307c189030e0674014455f8876157a2fcc57105be174a0f3c1db0335078e0f1832303cd17be013802109da111407045ed851613a40749193011d17ae286845283b313cc275836c83af07640e9808683a307440eb80868b8300cc20983bc8b6b0fb42ff84470049169e25684508b2708840cb4573887217e22b3c3e303b6015a2b1c563080a102482545639d320ff474d455f843601c404f435181c213b4275835089470d4c1a784f3086e0382245c36b06ea0dba232c69b0c41118e284845288bb069c0cb442b834e06621f6c4430bfd0f3e0cb82df03310f2e16c819a876f10d420c43ad8c96194c2778678874714241d443798a2642221bac4ed026d0d8e16e811122910d6e1c280e086b3087c16d808683d316040f44349887e17fa19ac4430bf10cc62b48389076644a41b6836b086a0cb627580e0864f144c1df431f85fe046c0b942c18056024c56d82bf80aa0b8c8a442a989de19da13bc0a30992182c235427185361d3a12cc0ab09ba039a12bc537008216fc09e894f0d4d08ce1ef86b0845b13b427d80d883f713f407841f3932612720f4c4cb06dd07062b785a6836b0fac1a741939ea611fc7a74037806e315a0b0c0371a2d056601b8be2826f00dc372412d806e1a12086c0372249042601b913a81c300dc2b34087806e0cd2042c2ad05623b2a034c2bf062e0b02021c2590642095a01bc037010a18146ba8043006e16cc345832d063e09bc03480870212195c0f986c30d8243742f48b50810f042432b81eb008610ac04384130c1d021e04381f3008600dc2d981370d16157c2668d65095617a43b44069808600dc2d981370d1601a436186c101c235bc2d28371126604346b28a9306b504360438043006e16cc2158109126600cc1ba84131aba0f0455684ff0cbd042602180370b661a2c6bb40e1808600dc2d9868b1aee010c01b85b3026e1a2c2af90dd0e0a127c2668d6f010e0dd43338d5c810f010c01b85b3026e35b2042c043006e16cc193831f0d1e1a4428c82b680ef013c01240378212) (q (ReplayFast.packedGroup 6 0xa2c27486bd031205e40c281330a7e03dc48b809113da0854219824502a902460c28089024a04cc07b853f01c61f9c27486bd0226060c0bc8245026a26f408f855b0ea21dac3bd825b138602444f481a3029e045a12dc245030a16dc1958325022e1d748c689d6812306240c28917041a00fc04841a3848a16dc0c285cb058e1a9c08b411f8112049409980f7030a04d44de8189122e10c44f385a1023d04d608981250112061407187e7051613a435e8183022e04d40a7c67d0d9d04d607b81850312245c0bc87e70a7e09140d1842d13d2045c2e582c7042216dc0a986a7029e04d43bb42458a52045a0d1c21102ab05542ad876b011d054e0c48185122e16dc0bc8555085a27a42e582c7022e1c943be86a68267038c09280890fce0a2c08985610312060c0c2891f13561b3c0998769085a10cc5248a510b9617c434982d30076326c33183eb093a292a099c1250112060c0c286cf0ed214f44d5852b01c61f9c27486bd022616dc0bc87510ef61b6c08b4131886617b42ad411f8aca0cbc2ff40e38112049408985b70ac20cac0c4818302f206140c380e301ee14ac07c891f12ce294c098813304e219e43aa8a470b0a047c52884e70d7e2c743af82a70ea104ce0988089024a038c07b818301f2294c2b2832f0266241c0a8c59f0bfd04ce30880e3024a022407c80f70306294c08b82d70a56044c2db86a90ef21d6c3b8910b030a1b3c3b4853d0262062448f8561065604cc18586b50c5e19dc2c2859f023e17d452841338c22038c092808901f203dc0c1811705ae14ac08985b70d521df40c286cf0d72060c0bc832f063a1c9417b81508263022409280e301ee060c07c8a53030e259c29581130b6e061450f81310c221b1c36781170ed20b5c3548777232e1c6c5258623146a02ac67a4131824a022407180f9030e060c07b8189123e084452987f70fea044c2db85610656061433a86790afa047c0988091007600f42f88a490b9215ec08b86410c7e18243ba893d01b6343a098c1830312247c19585610cf2047c2c2818712ce084436a81a1232e1cac3af871b0bea292c528859d148e139c2ab411f886610c4528859d148d038e0448125022616dc2b0832b0312061409886a10cf2047c09987e7122e038c0a98433086227b42ce89e682a706240c28917137a084415e808e81c706240c28917137a0844143818313560cac2b086790b0a16dc0bc8325029a054c18889ed0d7e2c74492875f0ec2441c38380e303460634122825b13ad0c460c4818712b50af60c48185122e26f4108832b0ac219e42c2818703421d7c2fa895b13d904ce195856101121a8433c8585024a06240c18185030e03ec4d2813312b626d2099c183030e0614092808901f6255c0c4891504220a1c08985b708662c743af876103421c1c048800f0345047e092808902620cac2b086a10cf2161408985b7023e09c415e8189030a1f9c48b89ed0266279a15ec32b0ac2022435086790b0a049408985b70312060c0c2818701f624544ab89b5135a04ce10a8433163a139c3af81a10e5e024400883808263060c0c288ff01f626da08fc0890ac20cac0c2811f13de1a843aa411f811204942b0832b0306061407d89b712ea1d52044c1250ac20cac0c48185011227ac48c8133042208544df8973023e1dbc3aa859f12b219da08fc089026606140c48919042226fc18881831366061c4af831d09d2047c07480b5016e1d4c4f1411f811204cc08f81850312246410689c7022604944f5821512e6172c4fc8533061e16dc36f916902621a9a0aac14d02aa3054074415789d20a2c38e4135a32e03a2099c133030a02244f58125030626cc1758189123204d42a681310d9e055c04786d1057a442c39d42bd8262061404489eb023e0b2c35d818313660bac0c3895f022616dc2b0832b02f21b4c0d09169062a1a8c14586110cea1dba0abc6930306061409281350262022408f852f140e14cc15e89b30312246408985610aca01740a680611a1e280420d84190cc20f7c24b4135823e04d4098c183030a049408f8089026227aa09ac185011227ac16586bb0266060c4d982eb030e257c09281130b6e158419581790d4e1dc43bd877d22161c9414582830ede276c367854b0d6a1d4431784e3121a19d2099c185011227ac0c189b305d6061c4af81891232049408985b702f20cbc2ac8555085a10cc21382bd12e628042e5811f058e04cc353877d0e4a0a1c14589bf0ede167c3624133824a060c0c281318cfe1b3a044c183024a022407a811f0d261dd41558d948113061c4c581330ede13a435e808912fa062449a8183149e04940bc8157178a085421981350261073e30490f682af061c4c581330ede13a404481570226159419781cf069716142ff41cf8b6e28745e441338112055c4be8189126a061c09281130b6e15841958179125e04cc63186790b0a24945e2875512b504ce092892f0112055c4be8189126a061c4c58183149e044c2db8179030a1b3c35c8971178a085409887250aa61df43548bc88113055c4be8189126a061c4c58183149e049408985b702f20614189828b05061dbc5b186cf0a9604cc311811f177614dc27180ad0d5202243bd803b007a1d4456282bd0866172c5e24133830e262c145876f050e2a2c188856106561d545e28133023d055e5e4860f0ede) (ReplayFast.packedGroup 6 0x277e5fe836e93bb16040038009039e15ec301913493931604000852b06d604dc1de452b881a03820e7c58112fa073c77d85b11dde1424295497d80ea3bd24bcc5810c910ed600b8015076a25e44afcb9712bd0ed61da80070b0200242bd86090c0600544928ef708fe17ac77d43b59392005449280f300ea27740f483f7076a25f24eec015130a24924e4c017002a249403a85af172e3b824cdc73f096d14ae5db8488839f002400381ce876b104c2d883b5206e3a4c03481f9055607c42868b0c85770c7419282bb0a552666285901e92fb005477d8eef0a1a0ea2373d1530cc901d600b807488e709a47c3444d84d2409a1fcc2b115090e1e15790b880eb005476a80151dd22e5c00a89c900ea16042b589251dd23be42578c2908e211fc134844f1dee08bc05fc65517a101d664289c900ea02fa0cfc5b3078101d600a80750b6e0e1c7794075800217a403a83f708261cf4734407586d60dbc1b8849f00ea277422a40bf939202fc06083c7033e427449284811335067e00a80c1016a27441e38ef30bd231641fb907f00e9030600a8eee817f02fc00a8edd01820f1c4cc89c8817f005476e83c7017e24b473340bf93920f1c0cf899b0a0214142268473000233246668c5907ee0fe42ad86e7002202fc4be8e0093ab180c4ea47898b462cb2366c6cd0f11277627f83c30775276e2d990fa93ab19ac31449d38cd619224e8c1ab071e1c340a985aa939f0ab47c449cd848611924e5c0111c7d272600a8ed512fe271e5cb8ee8938b0044701424f849e066a4e1c29705511c6e2d9871a937f09a488d49bd846a18aa4ddc2431fa5055e35e8156936f0aac4db49b9802e25e24dbc1bb03e239f24dac2d904a926ce0088e2e93630aac4b049af802a3bd21f4c3e901c126b60e381b693572b6c70149a9898a0dba4d3c41101c1269628c894e826b04d401249a3863607824cfc519077d267622580c49337114424f8be706dd2666285819e932f12fc4cac38d06d9122e32b84af089d05562e0841302aa122a4a8c26912a1264625f836c931f00544ac476f81e61dba4c6c2ff02e502c605880fe93173ad40518ef0924b249475a498581e6029a4bfcef1014a3b224bec14b159525e675980a31dbd257e4bc895f01463ac24bcc0f3014a257a4bacecd01423af24b9c015002237fa4b8c015002238224b3c01712692596008837a92bf3afc0508ece92870fdc4a1495d801a3bf24adc00f002638124a9c00f12a52566714893d801e24f24a9c0131c0d25161239066927b003476c4131844a04c249bc9370022003475c49379c2a00546fe493580220054700492f890211fc793492581423b223bec6e70ef9248e11f8e0e923f1d0c288491b855a429a48cc4f309ee18ea48bc2430acd245678880131f95243600b8bc2920f005c64248ff802e005477147e7802a3c023bdcf0d1f8d1de628c83c08eef005c0098efc8eeb071c3b447739f360aac8244771812600823b7c0b5014d1da615581b881833acc0508ec6817f02fc060827d01d51d8615790a88ea7024c3a9475b862e0c6c3aac1e10e391d4e31d8133826600923a8c72b00411cee10d80868e6f0c140b9472f895a0d7a395c0f109f60092393c4eb092d1c768a480528e3700bc35b80e1081a0ef2389c2230452015a386c38f004d1c260c2818900a51276275849c8e0f0b6412946efa286016236dc09b00ad1b3e1cc80248d870bec04346b787ba0382357c657089d1aa618c81768d470b748a446a1855642a2349c6e501c11a162ae849c8ccf2d7451980b912f1198e29987508c83190451c80b712fd190605e80bb12c918fe02a82e300ad18e624e846a8c1f0ff475745f1860a05da2f6c5ed1cda08fc74f41dd83ba075404345ed8482091c73545c989e2009a2b3c2ab04610afe15f80568ab30fdc54483c08aaf144c0fd86af07811556265836c8aa70ab4854453f8cde1922295c51f011114a615782308947144c358445f82fe1dca0abc17f02ad0f560bf891a83e713dc0f9438182f6117a1adc53512890586016816086a314f45a1434b866e0d42193c38306b50c4625183bc85ab05fc4e4411f886a047a141c18b0d850966141825884af0b5412b430b8d76254a176c57d126d0b1e29b8638857b16c438442a78066199a138c0a313c9096e01786b6848b00bc2b341fb8b660c9a0d1c5370db505e6181872680a30b8c028415580661a120a9c29d03f5053e27f849f08dd04d60058023014204ce14c80f0826310ec04f412587be0eca08fc437069d045e18d832904d9044e10b81f481f7076c0cb40f99d4a0ff475640e386520c8c128409181d209ac38986dc8113060c0c281250d9e038c0928089012203e40c18187030a03ec4ab828b09d2062448a86bd022616dc0bc86830a7a0bb44dc852905961a9c3bd877d0ea21c942168433041a26bc4da85cb0be102460448125023e03dc0c1818502260244367853d0a56184407187e7051613a435e85b70aca0cbc098811706962872098c1830312247c0bc8a51120e04c208fc183030a049408980910d9e02244d5853f0312245c30880e30fce0a2c27486bd0b6e05e408f813313da04d4187820d1386172c4f4895d022d04d60c281790fce062448b8183135614fc09989ed05f205543b48152826708542198154823f049412280888123038c09280890fce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27be2b0832b03060c740c384cd04de036a34ec5610cc20d540c48565030e0e740114275800e09d2330cd610cc21a740c481870a721c346ac469d8d3a35824ecc183030a2a24091497792ee0aea4ebc29f04611ca60c181870e52035a4d0c183030a276451b80f5046119863308db092f7349c0c28325063a061c15b82ab12f62d8405689d68d1b1a3489b46618cc2061c0c4853892ef2e642d981e884eb276c13a466199c600546cf446783e22682230ca6b1a0905860b081bd17e606240c18565082a0cbc18e81f7010232a213ac0a312ed09166ed8cb083d30c9418e824482c30c740f48161065e07dc0c48183030e32a413a808083d311840b081e9006232a20f4c32f063a07dc0c4818303d111860b0832f063a07dc19c89ef0312060c19282b70112148428e860d13e20794654802b00f509d61b2802283d301ec65441618aca017420c827503d216041958325063a09b40b082b908c2194c04484c50a3505862b2805d083209d42c0833913de0c94197860908ce1314330816113e207920b0c001005a0582330c2750b020ce43048189064a0cbc0c386610b5e079429c913e8cc3457c4f744678b020dba13ac66104e911860c18185064a0c7415c80890a361484233846121ca0482330c6610d3a25de192831d0142091213ac31d03e2159402e8419065e07dc1958183030e09d45388977145a2be405b8cfa93df0c9419781e103be29bc4f74a71880a359a537c189036a0cac1978187072e06c401041618a3a05824f7c9ef1a82004c66c4245856e09124f7c01713dd29b600a832b064a0cbc18e90f094d724b464f41618ac2060c1928565063a02240b082b688cf0c9418e80a508ce0adc0444a698532042a2c9c1a50b2600a2154c6770552299e27a846a8bcb10242f24a6589e213dc2354a639d1a0ff47454a5f8b3a0fb252ec2b1055a3dca3bfc30301b205c2352c5430cfe1ad43bf86a48e930d3c24b47458676463a288c7490e8a144252dc30103ed1ebe18180c902ed1eae3db87ab0f5e002a528ca511a9207146494a59843207da3d7c7a903661eb23d5c7ab03661eba3dbc7b50f6e002a52bc2e303bd1cee180873a94ab11041f74a538442077a402c8051006002a3fdc7f90ff6002a528c1c7039631e23fbc7f50fee002a527c2dd056d1c5e0258716949b01340a34a4ba2d619a2510c447144129265248d9d19c2121c6e74a499492335c2418da6949311fc2408cee948f06940cb4a4585c20942520c2e3010e087c5204927843e249a520c221004128e617081488d870bd40b24667851a1b0a320c6410ccd1d963b2841a933326648148f7f0a1e40524ccc9990a1a14247be499993323e2251ac3ab0a4128c65158ffb2002120c7754a2b945644d47784a2b890e120481244d189aa1344276836a944f05cc03d4a25888e17fa140c2810e31288e1919148944308a404f4a1f8c0e11b250dc6050c56189427c82970ced28662b5856908da11bc50bc4eb0d2516ee46682830b76232250ac30304dd284e03482b905fe048a508c2d904a1283e434886d06ae21c2506c1cd1061281e2b790aa940b0f841a7491590ba20a42dd886087eb1b941fa445f85e2117a1c0c6b90701031e2bf80c691ff23fc48a45578b66155a251c60d09450d2e1a58352932f16044cb493d802224f24cfc035133d1de601a87788aab16042aa4a0381260092500c33b14b91cc619d80330e6127fe14a8252936f00547794345868a0d1c4db80c093d70ce484649b793fe26dc0c589eb06721c3448149ff802227fc1a38e3c93ff00444f583390e1a26dc0c5800b006626c46f849b7802e27ac0088e250e1a26dc1a38fa8936f0ce4017800b0ade15d40aa89b693f7005470149eb802e27aa4edc33b13b522460c5889093f30b6c15b47318e6205524f9c5b3226d27c60c590f693df005466549ed88260dba32fc6030cbd24961fe83328e1b00543868ee88ddf0004377470d802a005c38689251da9267e2d9899e8ef316cc3bc49eb972e3e9a4f4ced70c55279e2be90fa93cb0ab45c3470d802a1c341a28eec93c713ac32749df887e27224eec3710e5d27462d589c9844e17f24dec4ad14f126e65cb8ed48de316c43784985802a3bfa4afc6030cd6189248fc9bd04610d162568451068a1cba07dc1ab01f51c3e25690808e1b112c38646ef929e0f8c0ed86ef03cd1c360e481cf802a073c38680b5130a25fa386c1cf1372073c4af465b851e09ba31ec027004608940d841cf802a073c00b8ed4876b16bc89b424b837a17420e7c015139218f42bf83b5073e073c05a818d130a3bcc1258ef88c7b005438689c8849712bc1348c29091642e4117911b089e11e4150865b08aa18f4125853d123e1c3a4e4c015124925f668480a11a5d24965cb8924876b073c1da897d0ad615fc00a8ef91de612bc1348c29091608bc2278471046a19543148ef692fb005438683b492eb0f24721470d839e01d477c8ef50e1a031c779470d84d20024245911b1dee2dd477d43b5802a0ed21becf7d01423d02063c9d106fa06ac063870c876b0ed449283478a162fa41a38452876b2e5c4ba42458a3a02220e7c015076a02d44c281cf12fd007600081db01f6007402b41cf8b02005c4be8011039e27744cb89c9031231ac1228cca93bb16040038009039e15ec30489dd1df6277c1fb83a31ddd) (ReplayFast.packedGroup 6 0x77a142c61705092b16178854902cd1b564528eb48b43004c7d3431385f60d62074c6d50d92465c3a6831301d1068e0be85370512068a1f6c2270b420fb2334c4df06824442142c2850cd11d2622b874885d70bac0b24665816e138613e80e888171384332430d8a92102a184c2ff02ed04f6186830902792b0627e829d0ce925de31b86b4886710cc4bb4abf957e3f440e58e2a957f071c0e28e58957b13c40704abb878616fc1a085d5069a395a55cc2d905fa021a55bc233057a043413a4ab5891a038235bc3e1062111a635b86e5098e104c34e8468956713e4558c43701c12ab614d829d155a2abc07048a584d23be23d5c85111b6176447042d1800e000c3d542c5858a0b444524aaf804211140134aad85360a7427c802695573d6479c82411ed924ee45684450f350e861d0893a955328942e64aa79026063c4144aa5906a0d5c41d4aa39546221405b8806954702e405d87f28fb71f5c3f083570fb52a8605780ab0fb91b3679f8f4b09563d0a167c82d00961f4a164c2c905a60b3c55b42a38546152c15582ad02c7058c36686b4953f1afc1098718953b15142a588f48ccb185c14286649537062c1284a9981ba035c17d80fc9153001c001806905fa22a2548ca911e712a4e2bc800715252a5e2b7836d0982198254ac88506ae21f2549c4f309da11aa548c0171ec11b4e2168533011a1a9c8b486d2951f062c0018019053203bc0d880e1043e2a3621a805694eb02cc05787a4920b29d441548e9920a23a430b8876951715e40c5862500852a262b7843d087e1692412c18b1da9208e41188250b0e205a3bfc77f02e92a1e7de8fdd04863b82541c8a70bba212a535c18b14d529760c58a5d03163f0c1558f7494e3000c0c581e305b629c2540c2ab055a29fe0098ed294fb091c7024a7b8b6e07341e6828294ef143c5394a75906e02cc3e74a738562227a538c0550442078250ec00306a6016472b8e61090e3832271c4e30516184c50e4a6d8316087c5364a6f831629b616d81de9497000c00c80548ebb0a143ae8615149529ae11181e0925f3c3c4978f1e928b29ac11f894494d73c0c1208f269427001c0018a12948b085c0fb4a41838a390a51bc5790c563bda516c00700060b645094a19943239541558e2294330ac41568e1a942f062c0e38e29078e38b249cc18b13c207147ef43158316291209dc315127204ea4f7c8a50b7e22524f0ce65055a393a4ecc8a51146184c44c49a78fba0d043ec49a1906e0104460403d807600f4419497d8aea062c0f185cd0446077a4bdc18b038a3f241e48fd69083062c3d4ce57002e38c2071c18b01c505562bc818b0ade076441b897b09de13b427884c1097e21041b587a904e605544168375004608940d88319052605dc41586290fda185c05780b71d8125ee2b7899482ab1044070856f03b2108441b857502aa04b427784f1098212fc41888410f5209cc4168375004618ec112806f07de17fc3f68833107e02dc1a085871eb925de10a808e915705a406b48a982460b7415c4391886a0e441a74765869e10d401b47598a4211ba39dc60709221c22394c3390316453c0d580c717020e3e1c780248e3713ac26647118b660552384c34b08d51b8645488ab0af50226044873a8daf022450b469381121a4a35bc08914310cb6044832c8ccf0224333469d81121d92343c08914810fa604483e88a57022429546618112269a2f7c0890e35155e04485568acb022435b41dd8112077229cc0890e21074604481d083af02240eb4375811217ba1b2c08906e90d2e044834a86b302241ac433181120cc2193c089064d0c460448310806f022401b41598112056209bc089026d04b6044812c821b022408640878112021a197c38307b20d3a18ec089065a0da2070c08901c1092e11183ec848b065c0cc834f2252172c2d485ad0afa13d431182970ce907a620481f10e7a06dc2f3824a831302241c484c706d20db40c49129086a1234070418986ca0d3a0c3c75913c106162d983790a2600041e0418387fa29fa0b0c3df0b621732044c6870cc206140c486e103d20f0c0c381610e1200ac0448cb50a720912044c6870cc206140c486e102c21c2401591210aca0cbc18e81f5083202240c18d671a2a10140a681f114591a1e640800d19a119865368d5883d306240c281e888c316c42e9408983120614044868718de1984017816100b60f0c015808908c119860448189030a29b4384866119fd1a1e044800d1989198637081608ac31b5c0af432b8c12193a192c40515c902260448d52857707140dc41e982c2016a044c08901460cac0c1831d030e03540f480d684eb0f7c1a741e9899209ba044c1e9011237442b0832b064a126412a8ce3048619844bd41e992ee09d404480b50ac20cac1928565065e1ca400380a10e1a126412a82bb0afa17fc3438483048626845b68d1b1a5617a41a981e912f91a1e2b0849919b244a41a9837119ce1a1c0ce8d1d19d607a61ef81e885771a7415d472992ee1ca466849779ae6022604486618cc235ac0c181870142035c24f89d9006a42046b3408981120cac0c4832f030e008401183970362062c4bb856905761814192831d216909d6330835513dd02260c38183057609d406b849f064a0c7415b808909fe11546b5469d93b607a213ac66106aa1a744f7857d04e9)) (q (ReplayFast.packedGroup 6 0x68e17782f316a902062d785cd0c0a189404086710e0218b40a8829d03aa15ec2cc81a300490a7622080e083ab181431287010c5a054416f82970ade27d20e9c18b009e294a0d1c2df052e166c4fa418782f6060448e40db85f609ba040c6050c4a18b414b81d30cee157450d85af0b9a054458781d5125602041d59109215e0fba040c6050c4a05440e98a1b053a1cb404086050c5a189414b81510b5e17340e989c30cee1a445878a1b03aa24ac3c084ff053a0b7c2db867b010e199c17f80db225225240c289370346061c4b4896d08aa39340978f0092db1a2c7c8496984d227a2040c6050c5a189414b81510b5e17340e989c30cee1a445878a1b03aa1e0414e82df037a020439680870cce0bfc06d8f310ed23d620eacb0f0b5e1814348862d02a2189414b851902b244a40ea89488f03044457440818b5e1814312862d052e074c33b8a1b13860a742e6815101021cb610f8221005102062d786050d222c3c05a831f0aba18b40a88625052e05643338187225224ac4a48a6f0102061404f80a7140102062d786050d2218b4312829715722c3c18f808102b225240c289f70e5a37ec0978e7a83a716bc2e6862d02a20b7c3028625052e19b41ed81d3010e1a4458782b5230e147409b80e104ee11040a9802887b70f6c070472d8e5a02b43c041d382a2074c30286250c5a0b7c14b825089bf137c1c0495782a21c0431682df0c0a25a20a5c14b093e2a8c05e87b2929315741f74941844617fa495c2df03b60942334c54b0cd11c06380833d0676147458747018b5e1814312862d052e054434882b503ae1c02489c2fb04d9244627780e0921f13bc267439d89f20e721a2ce711d0e39bc1a28e888f031e044878a6100be2caa487c06100c628ba3c0c941129224aa396c7811226243c0328910830f061c39680bd0176255a4b5cebb21263af24b4c625052e27d22a0c01720d905462d7860502a21a420d1c4d709f2068a0a8c62d0c0a189416c829702a209420d1c1a3017a02ec4b5896912ae15044b641a38e5a28f42a280b912de26044c189870d72108c0d14a3d947e28f452185418a82108c35d81a282a3440c30286250b5e173c21f8151032d2bde78b90931e3927d65ba82508beb083c21785f488cf102423349a9872a44a427b8022912316044d443b98b66144c1dc469f9bde072c742465987be09d427983528ae3248c12182411c01116e01b836c87630f34131431183e227d20fec60b08dd06d64c98cf9072e453c88981ab009e00a4022c295226100760c58b3d003a423473786591e7a06d47a080451e7e07f41e18bf683fb2cf400e818b0cb23cf40228f3f211a39bc0da8f4107fe1a7a0dac18b167a00748468e6f0cb23cf40228f3f005e2adc1f08f4713263d1403bc1f115ed007659d80451e7e00748948371218e07f47a0401d88e200747a380771e8a3cfc00083b11e8206d41f08a051e860c441b885e90ad215c4228849f0d9a163c32a8648876300747a381b507623d0a0dac18b0db22d0203bc993072e453c0d58076803b06d41f5801c876300041fe918b074a460c7378c23078607ac04983b11e5d011659e83890766057419881b5140a0f0c7a38f41008a2cfc7a58581132e224422d8c96967f062c59f8f2f0db23d0c06289331e9901160ae83b30712062c00591ab008a1174898802296833cbc59fcb971e751bbe017818b0dde002a59ec3371677196479e4b39920e2cde6748fa494b700ac0498a2693fb086452d424583560e5c12249898a2a00d44a683bb0ae21034236832d08dd07a62d883df03d1092e1a791030496173239bc07d0e6e01fa4b7c989017a25ba3a0cebb13fa3b0a243c4871d823d7c2408f68890f282475f84871eb512de3c28741096d2826241847f1d7127f62558ebe93ef3c4c7918f071d860d14768453187720ef401a851e86171864059830a8a5b14b44fb852f0a6227f24fbc52d13ee14dc5ff452d8a5a14cc29a8a08966b0ce419d806f082d178603685e0966708fc1238f56815702ac056886e9663089c0d84b2988461ae42a38b24964f0c8c0a44669885214b4334429d89fa0a7433b429b8536066c0d84b258a5a137c3a68735095125262ee894896473c04782847f1df92c8676f8f2104823c02491ce331246394258fce5d038e38b258ec2f90d692c6e22382290bf92c6621f80e0962f10441c18368962b0ff45bd4b1387b20382588c5b30eae281486384370a7118b6302862a8bf318942fc862c961f18142d7868e943f124450f4b0d806614e42078232961700cc2ab4ad9823a2b644cf4b09886e111403e4b07a2520bb421f8538960b103c1de4b0381de0362580c72f06e230bc2d34aff88820eca57ec56f06da1c1411680e095f712e40704af987fe462257bc40922552bd62ae841695e71604262846b03b31c140ec80e095e308fc830848120892bbe17e83588ccf0b643334aed886a0382573c4f90ce90e465c48cf90a0e13ac1c880e095c700bc2ab49e389ea278a4e9c57d13a52b861f083b295bf0c5c19181f495bb182c23584bb01c12b661ec8ab495af04ac09182dd02912b4e28a874507b215e42378327006d2b4627980e08b2b195c2ca4acf804e44c48944acd82460c240944acb86460ca4129499589822652564c6d708d927c6289846c92ef150c4bb4151844e05420efc1e513e2) (ReplayFast.packedGroup 6 0x1c532818b095a3f6400b906e8a9b1b342a69011095a409a2a6c4af096640222a3c4fb01c114de00181f703f2086c03e44df89f212960c5863c8297052c55187a6892b1fbc05c87ac88f303bc07042d783e23a1a0efc00303bd0b1e0fc885883bf026403d4193a262238a059cf3716663ada022c5790aea02cc022819303be0b5c16389d70d210b1e139888504d2125212cc8a70c62228a0efc193008a077c05982d7096e09cc18681f3094a18dc26f823508f2184455685790aea19ec347862b111a13d4078836302961ecc3e982c70efa096226fc637061a07cc556818b14222192252c273061a07cc5568579000e223c134849510f21664311846b04ae1b3224ac18b094a3cd223ccaad04e615e40038ac10cea2b9c0a584f5225211ac243888287cb0f9411f82411e310f964dd8eda86c321e4318887484ef0e4c1f2834e832702cc022819306c209dc259818b06e73cdc0098eb686c3064c02280b30ade0b5c1398fe706da0dbc1868ab303e50c363188635111d07ce48486371115064e02280b3000e064c18680d703e63f9a186c8f50ade09cc44286331fce23c41b68aad17122cb212bc56f06da13e424a419383be23d402280b30af2001c2ba830d06f2064c12b88f504e6221431988f1155a14dc05b8f3a83270d8413988850c6623c427a84fd09f2238c3e188b3225202dc7a7819306ee3d5c3388f5486c3001c1b9430d91ea01140ef80b3000e0d84186837381de035a186c4d705f21ae40bd8579000e09cc442863311e213d427e84f908d6238c3e188b3225202dc7a78f511ea60d0423c837317ee0c341d2436186c207e426f453781e21f0a26fc3611d0e077c1b0885906aa019420e88d686c3038447a800306c20fdc03e84470bae23ba022c0b3008a137a270c18b1f82005c0079047140a394a26fc18b1f82004c78341f38ade137a022c0b3008a07ca26fc36d09f612520f9c18b09be3b940c5801503e63f3226fc01700263c4c0f9c35322520e5409b40458af215d434880b3000e2a640598f4b03e602cc13981df110a052c022886503163ecc11f8ef883e7077c059800704ba03747a5818b016e02f43e18fb3008a129443841df816619ec403881105ae09cc3f982f312ee1e148cb81df0f4e2a8c26e84e083bf02cc40881df10060b5c0f980450fe2201c13987f30c6e062c7d984a5847e1b520f9c8070cf609cc3f982f312ee1e1c31b86b90a86001c6c88f5915461e9c27b849520a612b425281f306f24224070905909fe107c1d38663101d12de2bc85750d2112562b784238e0a038216bc0b304ef15e4003857504af037406b829101b61a420f9c8070fe618dc81341df9022201c05985790aea1a4440781df155a036c3f9863703e6184430c85990fe107ce2388579031640e4508862a83bf203c23888070af2189440686130c6240e20c3c1b30fd9058e20781f882130db420d40b38ade447c55685790ca618bc00385750cf61a4434782fb04da02d406b84fd01662bb40c3817d026e058c0ef8109117223cc40788df09b20d5c25b8b1c83bf1f343f081630fb61f5c58e84d9096d05f60888a4e82c715340b14109830e15bc2ba8579223e001c3298aad0d220bec13680d709fa02cc576862f0cf614dc09b810902c715442a1854704ee22ca084c56f223e15d42bc86910ca60bec0038aad04da035c27e80b315da04dc29b82d702fa061c35c80b50c5e19ec0b1810905f22c743c1878722d21bec16386a702ce184433c80f3056e27e4191805d0b6e15bc86a8db5122a16a42ee805f00321e6a0b1c8070ffe058c3fc41878ade15d42bc868f223e001c3298aad0d220bec13680d709fa02cc57680b50c5e23d4408890b11c215140bd86bb03be0adc16e818682c713641ab842302c5077e35d8aed11c204440c3c13701c21fa445d841f0a6e13641ab816393361c82059c56f0af2194c88f8aad0aea1a4417d826d016a1a3c317867b03ba02cc19182b701e604440b18597021221143f482571215058e3fe88cf02132a7417c8162816715d42b7911f155a15e4348868f0ca60bec0ee85d3000e09b406b84fd0c5e000c33d81090cce07dc02c81f309be0e040708ab3083e10ec1a7859b0cd6125429680b3030e077c37041878c5a17ec43788770fa221a40c3882a8c5b24542df85d9107d16fe2de85bf11f917ee0c58945150d02ce2ba85d311d6233c42287e910f2242c05985bf125d166e0c5892083e715bc2bc86530aea1a4417d81f7223e2ab434781dd0ba6001c13680d709fa062c07081f3036217ec1c0843707af10ec01243818f560f5c2ee85db120109de46b87ff070223820f9c277000e035c33581f2870313641c0459983161c1a2cbc7ed101e095c3e644df800615d40ac8d47077a14720eec9f905b604444be81dd14e1077e46087fd09be233a0c3c041157505465458628810318143168625052e054416f87010102088c0c389f50b2e1b120c3c62d02a2020411186050c4a0a5c16f80870b360bfc0ef8187088e255c2cb85fe83bf054430286250102088c52f41878c0a18b40a88625052e02041118599030e461c01241878c5a054416f86050c4a020411187010b362c3c2e585b70b2e167c34681df030e206440d881d102e209c01c8b288b3716bc302869085fb0bf43484599833a00921a2c3451d1d075617f811b02e9))) (q (q (ReplayFast.packedGroup 6 0x2ac2bc86290a5a0b141a7818b027e03d476c8efd04823c4209fc7b90fae24c445840f5934e04fc37486ed181a445c142880310aa234c44c80650a9203d4175428586820a1446541dd916a176c4564047807a077402343e98b12208a0d1c58b0e0222ea023c2ff0006062c0708047087e1c4c221805505c607842fb81a30b7216d20d1c04705fe000c070843f00aa0b8c0c5871303c217dc0d885b4808f038417f83e9008e1b7c34c8707155a068c012470783162a24012821f0b7206c236fc2ff07d2011c001805502fb15e42ba868f02fa1a421f4c57507d2173234cc365007917fe21a85f3883612fc07045cb806e0fba17fc5cb05fe04dc2f980250af215d453686908be70a7417f45cb8316078c17f85cb007a15bc27784f109da16940c584a500460c8452942ff8af215d417f822314de1a42254c2411ded0bfe0c5870703c5077627881d589da008a09cc7f50f2e017c425406380c607c442840fd8dbe441c876876d02721f443f282850fb9039629680ab0f06039436f90ed0e6604e43eb87d909521f7204bc09701fa075425b41758982106a0a3c0e109e2051a07ec5f301f9051e04f822506e903f604b85790aea05d417f8698812f03f4037806d070203f404b8093007a1f1c278806f0aea13b42ae803709de13ac24f8579000e000c0c585ff0bfa16142db80810086051c05581dd14aa27c41e0878509fe115459041dd807a1f1c278837501fa15d42ae80970bfe06bc2fe85790d221a3c2e982ff03b91f1e07e809901c103f601e80fd0f8e032c53480248f8f03f401147bd887210fc1de472d807a15d404091030b9e13ac58c40fd807a04b407e40ab8e5a02ac3e8478d860a07da26fc28f06e90f96001844100a60fca1bfc3e520a20dfc7db430d8316010c3e187c70f621ee43e487bd0c2a0d5c1f29050808b20ac0d98866807b0114186803d01c21e343e785790ade194c88f80c909bd1f6e33784a48f9f001c50a8b028f1b1e3402285790aea263434847cd910221242ee888e8f5705a420d46178c2e3bda3c6c78d008a05a42bc8575096e0c7c347413b840604ea3d2c5a509491e362b7803d01c20c343c6911f09fa137e33784de81571cb405587b08f1b011401e80e1061a15e42ba8a150f160c24348478b800e2c0a186c30d00891e1e5188899106e06cc42a478590ea1ec443b886f09c61f423c1c7b10f7e1e9418587c88f03001c06c856f0af2193c3c087830f8e1ec43df86170e5a3bda3c1c783111621944418617015e3ca23c1c0bb1e951e0647888e310e2185c53a8ef68efb3d945558a0e8e8315bc1b7854c8e5b29d455087be8d5313cc013462d8ae2248c53e8e26807b00f421c844701fa0112186c321063215e42ba86910d1e046c15b41c1831627fa07ec5790aea1a4417f81c0807b0114354804501fa2ab42ae85790ade00f42c286770ca60c0c13680c9038210dc25241c18af2000c2ba86910d1e046c0ea917b00fe0c8c0fb41a38af215d41ac8690808f062c18b89a2807b011401e8435087a1cb201ec04501fa2ab42ae85790ade19ec0e086530cee1c1c3a08147031615bc38281e3007600f455f841f008e0e0421b8e43061a240447787a1116a232444481a30fc61ae42a1818109b225dc29a8b8c861b16f446785d9109d011e0018575031607e4390805d077a2c7c1fe879b11b622f42de8046807b211441f830d0bae1c8441a403b807600f441941478af215d4316814705ba1a423a0c003031615bc02b805505c618b40f0831b043e085c0ba85a9086e01fa383c5750b991aee2e681e2838303f45568045060609b42bc80030aea070435d807f02d207dc19190ef0d211aee0e0839983f20e020e0c04501fa2ab4181826d01921aea07ec0450ade15e4324839901fa07cc001857503161aa43838381060a291437081c10e8210f41de80570ba20e4c3be8fdb1cbe41e453d907a8efb15d42e8800300ae40d42f487a1119220fc01f8a168e8301141cc86a90e0e1cb61c086e100491c1e2b785790c9203f43828435086e1c1c390c07903f11c1e2b785a5069e07cc2bc8649205e400c8088377117622d4380c5d910990c36422883f0bb220a207ec30301f907ce18681f311e11aa621d86cd07010e662b785790c9201141cc84450b4a1aa455746cd860a3372354c00703161bec11280d90362026435443998ade15e43248045000e062c55786fb01b2008c1cc86e10d9a05dc18c831b03610c3618688f50c66221237dc3030cb51b861828a588b13162447d858b116d16262c4858d11691b36001807f0d7710dc01146a7886e1a3621d80228cf30e4c1a7403d807600f43e745bf9d5e3a8c1e48df6807719e401d85be8cf31e2c01f87d88ceb062c528466b887a008a316c5790aea041c31645bf807a1e62299c5bf0a6500f601e80410f1d198e21e90f8844f089c2cd463d8886008a10ec21d03ed18b608286968b730a640114533907e16e442142898a661afc2dc82890d4d018e31687ef00c61e32316c06500c21e422cfcaad0316167a258c447155a062c2cd84b11661167e2cf8b308c23162c0f88e908b37111c22180248b2f14bc29988c08aa315d421a84390b9915062b7857909fa193c0038a6506da13dc894818b0a823d6479c8f6b1ec21d045458481047e21ba2a0c4f72252062c2a885411fa9154627b91290af2) (ReplayFast.packedGroup 6 0x77c0018575077a10ec21c8057107e1e84464803f030d08060208047012e00f400380030aea0804168855701c21cb417e87bd10b90bf6070800310520bf4428812d15da10ec1a7884f0f22015c2de803f10810bf607087ef000615d42b783f7077a10f4220836b0f22018c26780b5004610cc36586d11092303456242d1808e08044148041012e15bc070872d03be0b442228441088e10ec427885d10a20dac2de82eb85d61024202907285d7062c1698e8485a3077c414818b0ade0b441db843d10a2018c1b582d31d060ff474042d385a6071c75342d3838e183a168c7911052000c02b884f0cf20ade01f82798316285c3d442018af215d410c820082fb004c4c740f582f605fc3d34045808a23a43098874819b11b426840458c3223a2020c04500820a4414783750079011601e8041008a127c2bc857501ea0c6c191811704de033426184c9099612dc15b817d0d1e13fc28c84990156115457b40f581ea15d42bc8041010e0bec348420d8b4a2482105c54b02cd03d6020831704de00f413684c301c2132406685790aea1a3c34882b30a3a03d4220866a81eb0104137803d04da130c07080cd000615d41de812d0d1901162bc857503162b2c33386908083011c001804501ea010402b80590876082c20c899f22920c5c0be420b807a0114023800301ea010402b843b01c213c4096863a8387091c57841bf906e215440188830f7e239447582cd04060bc431986bd07a9059600380d50fe2219443787b1016e121a038c07103f1010633d803d008e011407a8165008207e402e855f007604b41a785750316010c0df849d015613c407081c30872058c43785d1143a21ac50b89048387062c2b88923048e389a0dfc18b008600ec1a78e051c1e3804703857110561e4c43487d110d60b4c0e381bf06821b4c310404182ca00f4022812d01ea011c04b818b0386038427584ef09e2008c0218147015626ac1a78eeb041626841068341008220c2106c18b008621ac30b88ca8417269c3eb41c38aea062c21d843903be00ec2e881871052217442785bd0bf6138a0c3c1f11be105960b285790aea070c0d6818704030bf40fb4187807a0594022812d0ade062c2ba804701ea061c21d8023053210e40e1855d140e025c001807b021600f4265841d133e050a0e1c165007a0114096856f031615d402380f5030e10ec0118299164e06c20e0c8290f2200fc4274187825a038427784f1004608940c381b1064205220c3c5a50ba617f20b2c03d008a04b40acc02506ea10ec55e413f81c212fc20a40f5807a01140968097000e000c21a803701ea04fc0a183ef07562b5a09fc0f5007a011421a80e109e204b4026802281eb00f4022812d086a0384003809709e2035427780370af2000c2b780f507de155c01181470e22192c26a40f5808e000c02980930af20edc1d586b0808b025c2bc8575008a0bf429b4045808e025c001808305d603cc07a813f008a20a43f7885110921e441788549084e08340b286f90d9202340e2820e808b03d41758097008e011414f80030106117c10740458006020c107820b1d2a001c0908159008a070416880d51cde080405b818683830b840e0413f81ea0bac3bc8003012e020c01e8007027e04ac27f856f04420dac53183a91d19056641681b310f504fe001809701060bac07a80f3053e0acc09f8279155a158c0ac81c1041e070c22fce950403000c04190a905ad070e00180970106083c02388290fde2144424820110be1eb42a486bd0386117a2b1c003012e020c07a820f027e2ab407a82eb0006025c0418047041620a43f788511092080442f8aa7059a152435e829908be1eb2105c2d704823a520acc003012e020c023884710da1fc4432882b10ea083c0bd82f10a92080c35e86c3181a070c38c413f81ea0bac0798003012e020c023859902b20894114813f04163a54107824110e6176c436420f831639f2105c8290fde21444248847102621740bd82f10a9209ec1668a9f181a059209fc18b1cfe0b5c553884681eb0bac3bc8003012e020c01e856f00c603d4142822106d503d604b813f0316258411580f48403011c41482010416083c0ac881310ba06bc51244e38086211a175c2eb096d03d602180f48627172407042eb812e011c17583810006020c0c586a300b22884031803b1be637e46f786a11bd90bae1758003012e020c01e8579000e15bc17f80e109d613bc27884ed01aa0dac14287cd0c96138c15b83190b32452418944e385b20b74189c0ab0da90bfe21f838085d7025c01e8579000e000c2ba856f0aae0ef41678b1907010b3e27784f10c96035426840f5908e21b403287f0808f00f402380f5044313b422280e0827f1fcc4408065109103d609f80f5094a062c02382210642078417f804f0aea2aa209fc2ff008e026c55e803c81eb0bfc023809b007a15bc07a89110b4903d62c282ff008e024c04d804f069e012c11081bd007a15e42b780e109d613bc2788a8b0c5202ac2d581af03f217f42db878501ea106c25c84c1097e209413985ed027e07c436a8b2310a903d601e82ff008e026c07084f109d613bc0258a8b0f0a02ac26b8093009e00e40de80970af2001c00185750ade0dac1de80f50626192c06a868f09fe25ac09f88a5050b158c16b8850827f222c16788830f66138c44640f59516)) (q (ReplayFast.packedGroup 6 0xac412380848d4b00f452e40b38316010c003800310ce1fdc44e87b7017202ca123c2471f2d1a8e0c58043007a01a423a837f10cd1a7e28e803d00d2062c7b98a771f711a5601e8579000e000c0c5856f0a4212743848a1f08de1234196869507260d3c21f8441004a008c14c8a690196132403e8a0703620864142449d807a148428e80690d3e3e3c24e8a728d3f062c34f8f7300263b2a34fc51d007a01a453b451d807a062c28e8fc28d33000c2ba86b68cef1dfc06b46758c1611b436b81fc8cd319a415682ab1f4119a683482b11f29195e3868075039e417a1f9c3f31e15186e1318b791a39085e10b81f7062e07822e0c493218d165601782be8a570294360894c84eb110c13a44a7881e0382201c1f11d190d36201848d070a0d3223dc47b0b8112862b584a10cee0a5c31544a18ad6189223dc56913d911d623a82ab0562415223acf8d055a3e7216fd16f03cb0b7c0f2442f80de008a212c19b08ba26d2111c2230b590e0e25c8b1315f60e0c1a74403865e03821f3c21f17250ee60968a0486cf0f9c1a74289870644a2133cb1307722ac41a7426187b616c401a852b077908f60198b0484271a643348e3f1c6e391432b8c7f0cea084c2288bfb0c36270424f84a1094e08d411e8e3b033206742ca859106e210bc1b4828917cd084e34c86691c7e38dc722848b1c26062c32b8337190631fc238847508f60d4c89483c306e22fa42ca858f1c32067410982e7033237c411a83a5045e187411884250806098413383668ceb391434c86691c7e38dc231867508e2067489483710b291a66712867b8026380a334ce451c6e19a47248675033a16541b8912908e22fec1218e028ceb065c0de894a8cd3391471b86691c060664121819d17f630cc2ca466b87260382334ce45046a380c5fd8471023a386448b8e368ccf09c4263856b06dd198e204835c8bcf179c87f4659802e26ca30cc1cb0ed1185e3b9861385620ab47c5460f801a38fa2facdfd001e3aca2f6ced5001e380a24cc3df0cb20d4c58684988323064411845dda00a14247fd45db86ee42c22abc035014a155a2eac4ef0539172619c913c8b7b006406a45b5809e334a2ccc33b120516268638ad1140915ce76a8571801a38920bfc17f096f12dc0704563856225822afc009000e27ca2a4c5b3173114ee1c284b906d914760098f0889c7004c77444cf80263bba265c0131ded12de1c28990893b1274831850f20ad1276285850d20b511ce1078024866b0cd42b9836a88d30f844cf445f838e252a22cc00d1c71109e0098fa487e7004c7e243ef838e2fca1f6c1cb07610f96285811887ab0f0c5f443a18b56277c2d2431d93a2169217ec1f11d11086e10b821b0e3900de64b8389006e05fe08f869481d305fc074427d814611a2048c27d01210b2e16586a4850b107414242f988e63cba17ac0a513110bb629d83a085d7104c18e404588e20112169c0a515a5082e17c820a85a30cec37742cd8c06274a15bc60d13e10aa605088aa84f713cc09b413d827a1bca110c0a101ad08261f581db0411083e0f1821f218908260cb834f07da1752100cb07069d01c61349002808f194c487864a808301c4011403d808215e401e804709de13ac31240f581ea1e9c3dc87bf223a1f2c33487ba834709f4145888a830f0aac0dd4061917a1ff40308798811b1fb441a80610f1d011e046803d008e04b404bc3d701c1011e0d18187011a0104023809701c21cb433180030402026403e42018aea000c1de856f03f220a4428884f10ba16f421382ea834702342cd80e083431a7c0e281c71bed061e0708003012e07ac0c3808303e2023402080470e5a198c0018575077a1b6c33c80e2830f07c40f5808d0082011c04b803d000615bc09680e10e5a077c21d8439086a015c2d4834f1d22038c16881a308b1023610081eb012e00f424f8007000615d407081df011a155c34984ff03e21154747408d812e08040f580e103be0104023872d007a000c046812d087610d402b834f02bf07c4071c20f030e071441985bf079a0f44750408d856e025c10081eb01c2077c023803d000602341b88221087a015c0c385db106a24ec01f88bc811b0adc04b820103d603840ef8041008e1cb42b7836b05fa023417585bd07aa07ac031806508821ff2046c20103e2025c02380410402038439682b705fa07ac0ef808d088222f42de8e92811b025c10081eb01c2077c10787ff05ea15bc1b5803d0082011c39682b705fa038c10485e7083e11243cd83e507e600e404686d1034230343af815f04f622b42c281c70be909ee4568579000e16e474880230b0e29a446e84c90551057e0c584cd099e0bb405a85b902be06c40798a2281c715bc1b582090d7e179c0f580e103be062c1a783e7225242bc220871b00c60bb433a820f0b720b4c01181b10ffe1e6c21986cb01c60bd4364888110da09ec166871e85fb176c41a42b7812e08040f580e103be0104023872d007a000c2b782fd07de117c1f68439088e0d3c1b5806300ae083c15b8a6310690ade16988bd056e1e6a22fc1eb03be000c405883f1192117c096843b069e015c15b87a088bf15bc46d8065041e0b4c213c38b06d50fbe0f581df0ade0edc21f843d0882236c41f836b00c60f56169820e85fb011c0708201012e0b4421f8aed11b6177448042d183d6) (q (ReplayFast.packedGroup 6 0xa2c27588990fee05ec45382f70d7201ec0ef8575031612ec09f851f077e227c52681d30a4a1f54417825101ee02b4164813a827313c409c84df04d904e627884c30cb60dd2084c03d00d204243da84f10271058e0ef80e0821300f4034887b05de042445380910273058c0704091816a00f403484d709de228c3198090821300f4034887b010a062c08482690272058c07084eb09760d2c80180171f65058e01e8069114e07ac54185d9112e10e44504139817215e400385750ade095c398804709a90426042823103163cd4042823f1d6902e601e8069000e000c084817502e209ec3db87f7017221ec05b81f902c502e613d803d00d205d414e884b04e60f6c05c812d112604e400185750bfe0efc1a788950a3e115c17e83411131058e42581f11cdd02e60ba813902120f6c01e80690af2001c3bf8345093a11ac51a8669069e02e444a816311260d0c79e40b982720f6c0038579068a11ac334803d093a28d41a781090efe000c30b836501721ff41a187fa817300f41ed8139093a28d41a7861702ea0e7408480b90f760d0c3dc4365800e04e41ed8579068a11ac334803d093a28d41a78617118a0d0c4594163800e000c0b187b6868b0f6c1a28139092a106a0a5caa302961f0a1a2c00702121dfc0ba813907b600f40348579000615bc206836d0d3a0384559842108d625e413981f3068a0d943db8aa31e950d960fc817502120e740f8836482eb0424003867707b604b4084868d07b605d40704163913a02e43fb413987b6106408486a707b504260fc810902c604e401e806903e2212a0b1c1091ce104e6042803d139d042601e8069010a0aac08483db0d7e227c270843b02c600f40fc884b0272100c2878e9682c70f6c084800702e21ebc0658afd0839042604282ab07b600f40348579000e042453280e10872058c450884b0bb2229a084c3db0ade125407084f109f60422270c56f01c2105c27884fb06d9125601e80030aea147c37243e9807a15e4003851f14ca03821edc03d00d207e413d83ab9506225a1cec0850556021401e82ad1e650d9624a8858853b045c86a427b810a00f415582ad14fe297212bc03d0a4602140348999113e0aac4e742478c9209ca0ecca951101050e2b78a9306d615d400183c1010a00f403480070316224c3db88970286010c351886706ae227422b84bb113209cc05786d510f5050e2bc8007091e11ac2778624816702b43ea408584ae0b5c3608247007a15e4003851f03b2129c53281430d8200f428f81d9000e15e42358669085e062c0a186c1007a147c12381d9094e001c2bc846b091e010c27a856f0c9201a406b8273016607cc04286411eb107660a180070af21b0401e825703d6147c23582470aea1cc40348003077a01fc0ec827b0882224c44b889d01c20d5c24786a28287095c0f586c1048e00f4001818b0a3e115c0a183ab06ca020c03f8441053a2af425e8173062e0c64526825107b50d9616b82568563226405788668287091c360803d0a3e115c0038257073a2b7407084bd04e612e42bc8a65000615d41de812d06ca07ac034818b0ade106c15883e90d8a17f42d5802300de0c1c52d81af0286021c2fc804307b50fa6001831b0452289a158c2470d8200f428f8457000e095c1ce8add000615d41de80e10972106c25e82730af22994096836503d601a42b785a5004601bc18382b107d2296c252814305260f6e0558ee88563147401e80690562419435588a6873b15d41ce43658aea13bc0708365073b08f416b436583d6000c1d585d500fe0b5a12bc247007a01a400185750316184c12b839d077a0d9427783db0aca1b2a1b2c613007a01a412b8003048e15d41ce83bd06ca224c0c588a309c20f6c0708565087e2a240f188a1105e161c3648fba89c30e7436082570006091c2ba83bd06ca00f428f80690c2612ec25e8273114e21ec31984e0873b00f403486130d82095c28f8457113215e40038709146a04b444a889306823f9212bc03d00d2184c42586c1048e15e4003867f04ae058c28f8a6701c1095e01e80690c26229c33f8257048e000c2ba83bd112e1a9421e86d3073a16742eb88a08da7062c1f083df0d97078c41786c91ec63ef2364c1c7038a393a352c613007a01a444b889d0cfe095c28e889306ae1bd47c6467f807a01a4309889d0a3a15e42b7864904b21bd47cc4613848e000c2ba86130cfe07641de467f8c26147435288630cfe2182352c03d0d82091c00385790a3e11ac334816301c229940204613807a1b04352851d0af2147c00384570e12184a334c43715a1184e00b861283b300f42b786c10a3e001c2bc846b03b211d4352824703160eac13d86cb07b6159436486691432078c0e68aa48d9700f42b780070af211ac0ec84750316123c0218085141d1b2601e818b07b615943348a1903c62832361c85110b20d5c42646c1807a01a4360889f0a3a23dc33f88f88d83091c24e851d1eee14347f5469f8a1a227a24ec579000e000c2ba8ac908dd091e28e803d00d215e400382470d3e3fa435f849d0eb21b0453b8f8c8d8315e4003846d09d6198416b81f910c6216c341884a8d3f091c2bc8007007a12744a18758848f1afc12380170d3d1afe01e8520856314741588f928d2b225c470867f11bd091e34a851d007a01a47c590410a4229da042c6a50a3a) (ReplayFast.packedGroup 6 0x3a4139814b031613d433891290086039a05cc22502ee04c40fa80b881d315e42b7853e81af008c21d856f009a0db403782730082035a073c165090e2aac47188830c6e23aa06bc30702da106a048c04d004e02bc2b7836d0122106a057c43b0b710246059832100de001c00180f6811f001c026857908de01bc28a856f06da305c011404d809a0c4c1eb804d94d2013202cc5750ba214cc2dd404d811e13ac27784d70aba02bc048876500de03cc01e80070006062c2b7804d094a008c02085850b4a051c01c80e7061205dc18b825101ea2b3405580d700b214b453580fd0b6e03a43c140f58af218a40378007020e1c5c236878681cf13bc02684a5012215740118147007206b42c2804109d602bc3b28579000e062c05c80e7062e094431480f506c61c5c2368165037e011447f40f589d613bc26b806f01e600f40038003024602ac06b852d01ea03f4074c1a301d5039e037803d000e000c043835905ba048c02c80d78dfa12e424240b980de001c0018121060e02e2026c0af01220c640bb832109d613bc2bc82930c52000c003806f016604840a49139065215743b28575004606bc38b804d0ba6180420d84b902aa05942fd89150a6627bc16b822b10fd02be048818b0ade09cc08b8643051e06c42d284390be502460378007000602bc13981170c86037c04880d7051e09b4217863b01cd035e05782730c86045c0488026815f056405785790ade035c2cf864a81cf0c5c35640d781d215bc06b80e109de13c43d240d781d2157421d89288173050404340af81ce038427880e9085e02e418b80e109e212942c2863b0316094407084eb09e213bc26b805d00de03cc00380030292048c055810b089614542e580f5034603ac05786dd01ae3034328888e8173039c07084f1004e03a425281ad0b0a18ec21784eb09de135c02e806f000e000c04382c301720b6416e81230156042c22585150b9614b409c80f58f7e011407a413980de03cc0d180af0492035c3e940b981ce0384278842f00de001c8b1810b0172145420a40af800e000c40687f1100a203c0578962821700f4003857509aa1cc428d40e980de001c0018321155a02cc07480e701c213c407bc42f0c761ab2074c5790ade192a073c55d0822134a06fc0b31225035e17880b70ac2199205cc4b90cc102ce01e831906420ae2048c18b0ade13c414880e1013210e4106408f8d1a0382042c4f1004501be01e806f14ba2a04042406f817200f403480070006062c2b78091113a03dc037889706de023c45380b30212020c43d80dd0c6e3ce47b285d707fa0d5c00b88a11ece224c7b0844304661c2a059c03d00de01a444b80b9016605bc4538a830bae087445040b3807a01a4037889702e60c14541408f80de024405c85790ade194c084810b0192023c2f089fd0041023e01e8069075601be04885790ade023c329803d00d2024444e808f10f6229c31b80b300de02e406b84a701cd035e01e806910f603dc04880850af2001c27e84f501b211ac17c8f6f1ed6147c34f40b385e6229a037c03d00d2023c45180b30f6a024444e887b0c6a09fc26d80b9010a001c06b80dd00f201bc4258797030203a4073820701be129c43384f7151503a60c58fb281bf1af412082390dcd035e01e806901222274047887b0c6a03dc7a540b3807a01a4048889d10f618d407b800701be03647a5408f812202e4059806f0606042c064808f0cb60082047c03d00d2024444e8003000e02cc08580c90f6e137405c80791096229c17b854300de1e5c10380f700ba15e42b7862f0c922acc4498431011e1b44074910b0e7e1ad425a844b0a06147c44f40b3807a024405c8579000e15bc09c813b0c922ab413680d709fa129c059413b800e30e41394139807a01a4048889d000e000c3fb854501ee02e402e857905ca0c5c18c831b0602059c42581df181a04e413980d707d211bc07780b9094e095a09cc8a70d7205ec2bc818b0ade19242ec88a10d8a167c166881504a6081443382c50501042e13985790ade0c0c3248aad04d904260018083060214da07bc0b5012202e42bc8007000615d407380f708de04241de8737088203841f48142821302440038579016a039c07b846b007a01a444e80b9000615bc2538a6509ea1edc32480bb04e621ea07bc0b9012200f4034889d000e15d439885790ade153424a80e10c9213d433684f9113244a451840e7807a02442bc800701671d6412b4091817202440708099007a01a407380b3109602e4001873700fa1b84065837481cf0244070841f007a01a4059884b114e1ae405c805d000e000c253812d087610e421a87210a42224c3cb88a1112a1fdc44f8181042a149c2a580e70f6a03dc6a5815b09ca1b444518c0d155a082c05a810a81ef22542ba818b007e173410b882e81cf0604273855b0ed610ca048c03d00d202cc42584f109da010401e80690006001c27887b7114e039c43d82f3012215e4277856f0c9613ac268846d02861482073c03d00d202cc4258301027102ce05c805d007a01a400380030aea07ac0848179114e020c0ef807b0fee058c09684d709e213ac27787b71132228c1458139062e03dc13980b5152e12f410584150a3e1bdc1df9197149a02cc07340f7821202e40f5800302f2020c0b1813906320c5c01e8069000e13c43db84ef1146))))) (q (q (q (ReplayFast.packedGroup 6 0x285204bc055007e1a3202acab3008100fe02084fd01c21544001801f015e032c0378007007e048402084fd01c210d421d8a710076000c07084350876015421c8765012d00fe02084fd015e038421d84350872007c065806f0af2001c001857501b604ac072814105c60b8402c87490ba218ac06b85fb007d039602084fd01c210ec21a8003031603940a4847300ad039602084fd0aa2038206dc04109fa02bc070801f01961d94556806f007a15e4001857505ba044454d86931152077c20e8555098e314c393862a815f010427e80e1003e010427e8aad00de15e40038003031610e421a843b069e00940578551041e453451c814900b20c5c19182dd0536035c01f85fb0c56197c24b826f08de041c06e403f8f2620ac01f886a81af00f40c58e311c9e2784706823f10cd02be2a88003086a10ec02a834f0872062c0f1803b012f062c0f180590f5102160b4807a808303c40748085045202bc26b855d012e007c05a806f01e6001c2b78027132a01041478293035e035406c860102d213ac0a385b715ea00e41f1894f020e0392020c0af003e15bc4ca855d00de1eac0204045808a035c4374041810a007c04b8027008202bc0378579000e000c11080d50eca13ac26184bd0cb6036c18b8121153618a40a4804b0f0d02160578097010a02bc2ae8097003e01bc2b7836d01e20aa420d40f1815e03bc00f40e9812e03a4057801f01de009a074c56f012e1694057855d003e01bc00380ef132a129414787ab01a902be04b80e10876008c0128299003e15bc04b806f015e038421c85a502d210ec0118435019615e4064864f03e60094547818b01e206c42ba818b043e00ec2e88e631bf60fbc71a40af812e03a4070843b015e0092074c09700de001c001856f01d2048407084390876169401280f1812e007c0c581b1094a0c8c547814881d3025c01e818b0ade038421c843b0b4a00940d8831b06460ae204bc43701c213cc545812d000e007c116806f09f60aa4110816b01d215e42b780970166192406d40e98af215bc89c864904dd025e279812d09f60136026809701af0114474861511c9025e2bc8629012e15bc2bc86490c52227412c87b505623ca204bcff1007a062c1568fe100263caa047c03d20d60ab483e404d90e2219c437884706c221e443b804505d214bc165401f8af215bc026812d003e09cc5598648803f013409685790ade007c559864e803f007c026843701c22a4c1c6854c803f013409688f5009a04b400f8ab303e5007e026812d003e208404785790ade194c21b80970a8e02f204bc8ed00de00f40038003031604a45168a1310e20b6c41d88f3031e19f47f1401f811e15e4026812d0ade194c04b80d703e6007c05e40d7955a1e2205ec8ed0af215bc329803d017a2274341903c817b15e42b7865300de0414056c14b1e95025e21b806f007a001c001818b0252284c059832303620e6c070408f8af20134096856f0ca610dc55980e103e613ec27987c311c6023c3f080ad1df1023e2bc856f0ca601bc0888107113a052c40382a31eb1013603780f3009a023c04b801901ae03a407a8a6d01e20d3c05e88b30f3e23d4462883b085a00fc07b811b0222201c3f08a9d0a6a04f402e805f058d03de14c80190f3e231401f86b9085a06040018575077e23b450b853d164a064a05eca6d0af215bc329801906da001c07b888f119e22ec3d188450852136401f80fd00de03cc08d811110221fa42a280bd18e20d6a07bca6d0af215bc329829900320db403780f70c6e042c088803b1c8d042e2bc800701fb11bc2a640f78a861ae41a7806f01e6000c2ba887d0f2a21fc41684d90852060401f835b0fa603dc0888b25077e285a078c097011e0a6407840f5811e025c14c80f501e303c406b808f012e0064026803d0af2001c26b84fd14ca13dc0f9848515161504459879f11ea23c4471887111da10c40c086b90816149429e874a81eb03a40478097053200642b7804d06da01bc001857514964534082811115de01ec1df8af501e103a606b808f012e0a6400c804d00de000c0c580f501d218fc8a68a9b043e083c078913102a606c42db84d703e616142a088f311e221c42cb875c81eb035c04780970032013401e8579000e10d407084d709fa299427b81f3090a44a4545854111da18a4459879f11ea22744718a4908620d42074c579009a15bc06b865306da001c07480f508e211ac2a640f5811e025c14c80f5226223aa07ac0d7011e025c14c80f501ef44c444140f581d2013406b808f012e0a6431b854101e103a6026808f012e0a6400c81930f3e22cc462834f00de03cc001818b068203a441d821f041e43f452b85b710e21f8418588f281d300fc71c40d7811e15bc0268579017309cc0a98648812f013404780970af2001c0c5856f09fa299427b85ab0c9244a413981f30a82208447888b311c62a2c2c6862910e23f6c0e18f2481231574078408f8172037c2bc804d0ade194c04880270316008c11281b10876023c1b680e101ae0c2420b81310296039c34c81f31521035e05c80df0af201342b786530122009c0c58023044a06c4047863b085e052c07381f31e72003c70b40b98122009c0c58023044a06c421d808f009a01bc01e8007000615d42b780e101d209cc06b80b9085e04ac09084850d0e039c2e9831c81cf) (ReplayFast.packedGroup 6 0xa24070404580060cec37840418006280201fc0030b3100f61ca866a804713dc27980228077183435883f0803f390471e82131c8d001e337839b0b49000e01f8003087a110401180070aba04ca001c03d007600fc00f80030aea01040fc809900fa0c1452280570ba201647214041809a00f6001801f0aea0ef401d8045007e062c22184470b36018c2fb8065069e083c427805704f220a201dc045007e062c01c803d008200ec22385f700ca078c0e04041807e00f4020801f00061104030807f0f1a01f2030c1f9003e0bfc01f403d807e007c0c58063007610f42208023004a0a640d88219070100ee0418045007e15d4036884f0b9a00ec04c81f8807700e4141818b03c6007c037803d000600ec466806100fa04140838895118e1a0449c4061850601144278007003e062c2f880610341020e01c857503160f0c35d83c300da000c00f8575077a00e401f806f01e61744041844900760e4c4bd8843106a1e3c41f808d00ba01f42198105020e1b44417883d0e860bb2046c0451052000c00f857507860ef400385bf0be20232041c575078617440368003003e0ef4022803f088a02641a7897b03f220a2036c039031616dc0f1805880cb00fc223801f00de000c0fc821d02da01f2022c03f003e000c0f58045013201fa022c01f007e019403780030aea062c0228447087e166c2fb83bd1326083c8a6815e80cb0114031c03f0316110c223859b00460a6459840558266008a022c1eb0099001e01f8007088e011431e4007803e0e0402a8045003e001c0fc86cd0212035202ac01f00de282c1cc4045807e01542208045003e000c03e81f905fd015601f8679008a03b402a8003003e00fc0318b090731018e001801f0aea0ef401f8449013200642b785a9003e01b417e806311b622b4308881a80c701b42b785a9003e0dac0318083102e1fac1bb80651d15020e2b7801f06d607741bb858b1d160194405406d83f215bc2d4801f06d6214442e884d1026162c031c0f90812101483840558006007c2ba83bd007e01bc0c584430b36111c1a78b3100fa17dc0fc820f00c645340364045803e15bc065806f02d603240b4803f0af203b4329804503ea021c02a81f309620e0202ac01f0ade0dbc01f800303160e04221859b088e10fc598863f132617dc02a81f10d86404202ac18b03c6000c00f8575077a15bc1b78ea901c61b0a022c03f003e089c1cc4041807e02740d686ce807f010423c8055010601040a981f301c201542b78579010601040a9864f09ee00fc54580452071020e02a80410af215bc05c8479008101b60d080e31051015655e8040809b007c1c0404180822ab4488804d01c213e402a80af0f150156026804101c213e402a85f100da008a02ac04101c213e400f80270b3e0e02026c041122201bc1108aad01c213e427a804d01ce1292026c579000e2444235404180820154181804d01be09cc136828f051a038404186a90089020e26b85790c4e18bc04786a90105023e01e8f051e560ab445182d50f69020e07b8013007a062c7df82ad1fc1013602080550ade15e4069864900de0104070805501a605a437d8a1503f202cc14686a900990156020801f00de00f42bc8007000615d40c5805502d2036407084eb0982189402181f9008a020c083810507820a1477b80f7055a40ea041c18b0af218940218045015628da02ac04100de15e42b7805509fe041c07080830c4e023c32789e30976127c02280ab08aa3c82047c08300820154070806f020e0c7c047832d015603c2047c5790c4e007c2b7836f03e61e04279830d01ea035c05d889d11e223cc4388615011d020e020805501c20c7c2bc818b0ade010c545848f065a278c0f980da80ab01bc01e8579000e000c0c580550086189407084f3010628b4094408381ca0c5202ac5790c4e062c2b7808301c2015432789e3008a0d2c47f405589ae15e4313801f000e15bc066836f08de07cc3c08127061a01540d188f111e623d43f0887111da185432240838af215bc070864b0af2001c066846f03e602f402ac01f0e810106037803d0af2001c001856f01d2048c09588a905ba0ae417d864b01aa010407080cd0159010600f80030106010402a81f1012d03a6074832d0af218940c5834b0086011447f40f785621ed2078c5790c4a00f477b8ee91df60ab44ec40e980de08842b78579048e03a40378221003e15bc1b78579000e000c0c5814b0c9e03c409080b303e603847b28ec31eb23ce4279823f1422283a078c0e900de044407840f5803e15bc1b7818b0ef903c62b785790c9e052c0378221003e0dbc01e81f301c23d947b78f5909e60ab434a889306ae2272074c06f044200f42bc8007031615bc312846b008603a4078814b0c9e07cc28d8f6b15563db48638a0910dd03c62bc856f048d03a603782210af215bc123806f044215e42b7814b0c9e03c40a4811105c603a2078c18b008607cc3c040e983e603a2066c01f0af2001c2b784eb019903a601e818b1ede3d6479c8e17055a071441740e58526009a05ec0bd11e9036e00f856f06de00f42a68ff3207a0ab444e40d7803e15bc1b7818b10ca076478d9053047e3f5204bce8704d239ba02ac01f0f990106431885f0c66212201fc57909ee054200fc09700aa00fc0208aad003e01bc00380e109de088406c80af8fb6)) (q (ReplayFast.packedGroup 6 0x4bc28780fe80d7041c02680590146131c306846b02820ce40058639071a01aa083c04d00b2028c263860d08d6123c070866107160da207ed13312e9016602680591122265c33040f5a0022f9477540f1832a3ea205fc269045e02fc2274059809a02cc02c80f102b203d47f98f771fd205247fa40f580b203c430681591fd200dc1d9856907860e9c27f868e80b3013405980f100b23cbc15580f51e92181c248891e81eb0aac8548b971e690166078805901ea3e1c81c86a1172e3eca07ac05904d242641178f8504863b22078c1ff1676013405981512132443a034cd3b0ea1016e083805a80a30f243b1404d81e201a402880f5009903e61568a8480a301a4028804d9ce201a47438b97009901a6078815900d101d607c836880d301d4034812701e203f407a8f7701e203d41888f8881fb014479740f58a2a00d4575816480eb049c4d885631fe901a607a8151016a03c4028804d01fa01a403a801500223bd41688e0280d3049c07880b500a205c407e8273007e25cc0a6801100d228646448a3a80a303c4026851505ea029401a81af08de181c566805108ba066c1708254835f03c401a80a505ea145402684b904c215945668a3902f503f605a827302e203f2093c4a301e103f60fc82fd0c5e03f47f240f1824e06bc0c480f11e81049e0d7812701e206fc80e41c38412070671e800d1ddd06fe07881af00b206fc1348eef17ca406a0dfc0f11fd106be07881ad81823fe20acc32f07122ad4894404d809a2ce40ac834d07c215ca0acc04d01e23ea2026cb39009a05641a683e102ea05a6197816882eb003c7234159809a2ce407881272039013659c81ad02b20e0c1a683c307c20f7c0d781bf072218bc02681751fda38dc7f781cd04c505d60ba8f4d1e5e1d847a441bf869a0e0c19780a3037e15ac55a846a837f028c1b783af013901360268491215e0e1425041758c5e342c0ba8f84835f04441bc41ad81e2133a0d2c011007e38920d0c1c50dfd065611f8eee81e303c407ac4c50b02265c21140f181ea03c40ca81a11dd2004c7d1419581ea03c40ca818903423ad40098f34832b03c40ca818907120574246805515fe06240d1c09f065208948988738832b03c407a819503430624306805907120cc40ae83b3091a01542da84250d210656078818904e6016405c804302e2023c0ca8269114a004c7d94195832a39a40098e7c832b0534519818b8316004c1218fb0831712a476a40f181e207247f280f181e20404078817788b23baa078c0f10172005473489b11d9103c607a80b902ee2cec05c860d098e028c13880f109fe03841c590d906d105de05a827303f20bf40b88e8901fb3de4038814d145103d607a84c50b020e7c1b78705083103d607a80fd0312062c0bb8eeb001a38e45be8191972e3de20c5c01502022df44e38ec881fb03f407a417d82fa259c49e8e0681fb062459c40f58316441407e80f5003a03d407e8191126d064e709817f801a3ad207ec17f032602e47fa80fd1eed064e0bf80f5031e064602c838902ba0ecc24680550882027c2da81a50329063e4b2895d1c9505fe0bf818b871205741d9848d00aa110455a417f82fe060680280151df505fe4df8151a006005477c4101802227ea07ac0f506e63cd40098ec500263b0c00985f50172023c157850f150903d607a8fa301ea004c78480f512b602e404780fd8a1e24fa07ac0f506223ed207ac0f5002603f40a88f2c81fb004c00781011c2201641c8815d08e2383c3168bfb1c1503d607a80fd1f9e005477340fd820203f207ac01700263c5407a81018172023c0a682af0a1e04020bdc199124e066a0bcc24117f505de0c48fe4818f18d430e4063818e018a0bad039070e40ea031c33900c6002a0b9c48d04cd05a62c084b682cf0c8c10d416584fa199a06fc0a301bd00ee1f0803a800f15f400341638c162bca0afc5150a55056e1ef846082b30b4c17a415588762cd20a9c5af04950546134822f047e3bea0a5c23f1dd5052628783f8828f0f245f4406b804601ac1b44143867202ba0a0c4c7162e2ad208fc11f082904f60498750806300c4098413b92321d4a09cc5e3078606f42f34137a09a034c726413597fa2e22099c397040102ee30480ba82130cdc0844131866e002a095c3fd15c9037e30680de824f13142c08c9682470aac07141218a16435a08dc3d51325045e1ea83b28223000401d81fa821b0cec055410b821a2812084c0a1001504164cf8779064e10d428c845b0ad61ac207ec93512b103e61c6813681ef160406540f5802e254a01dc3d907be144c01d40f1898203bc33b40ed87c208f42c440e9807a2812073c3e10eae2554086834e81cb12b424440e3832206e206fc277156a1c2206dc66f0d65009e1cb80268007000c2a440d98006467a06bc0030e89034e00189ea819b000c4f340cb8006276a064c003026902f6001908c8177000c87b40b980061b62059c00322b102be00182e6815b000c5b840ab8006468a04ec003224502660018b2e8017000c0054097800615ea047cf71011b004c76440839266307c2314057810633e2026c04d00ad020e238846280df000c73a908d1c3901b600183b480cb16040bf4027804e03bc35940638356141c3948401071e01ac5104061807a42ba02cc49102b9015e84a853b15da0dba026c4b90922) (q (ReplayFast.packedGroup 6 0xc6410ec1b10279086619482190279086e049802b067a02cc05e80a3042e1d6c52d421782ce07dc18b8754842b3d14561902084273d1c5619022839b07341d842119c820ccc71c420f80263bea106cdf116d23a4a105c18d002617b2103c18d16710576197853902b90816180864a840300a40e8824f03c907f60e88a4703ed047e08f90968053069c69d40278356444c1cb8027052e0a542d68b1b005100961cb81ab229e264c2da8024812b431c0af83e1156a02542ca41f3867a07ca0fac2e103d907ce05180bc83df02947be41ed8056153a0ebc5af22cd009e01381a4813f067430d4097865e0e2404b815d0d6626a427b8593013d021e04381d7148d00f6070803d06cd079604381d1148d076612281ab229e444c1cb8cf905be0794311822282f706ac8a79113079e076437182950e5505ce11a810e822304440b982b6825300d428a817b05be28e4212812883c7142408c407f88260a9c03f83051489035e05080d683bf0f2449941dd805e0f7436d41d9832e0f3c371802083a711c42f541cf87fe0e941a190f4839300fc01b41c583a2065a0dfc5e90b22195431341bb8b661ada0d7c0ab1ef905ee0cd819902f60f9c09441a583560e5c56741a3855a45fa013c1ab004d008e04b802281fb0cfc07e410b80562342076c0ed0215050e01a81428313013432b4179809a073a0b8cae1006d053e1ff8b4f029e0ea20b2d081029e424a0b1c491218d057e1f0851502be0ee412d4161895e25420adc39f006d05661ef899e82a316cc28c899f006a0fd2085c0010eae0f8408583be829b0aac6864149801e396a0a3c3fd16d10496256855915850426092804d021104ee051813a824b042401b81251f463e940e781a4824b042401b8097004600dc57081251f463ebc71286191ee104260198fa6812f0e240ae832f05d5008e01a833b065e04241c48ae122520d3c0118097013e1acc11284f70e71050e05285150ce9002e19e80a30015050628682af150904ce19e80ae806704cc59c400b8066002a09dc4c903f904ce58a81331f5102ee2be80ba82731a6c2e141339daa3e8c09981391f6a2c442b84139855a446c118823b046e34f469c81bb03de07b45d08715001a38941f08a05212a0dc47d590b10e5e09aa099c1331f463ec476a8337214e0ab41558fb51ee216cc56c80cd1f561d9c7d94133826604d60b082751282056a099c1331f463b547d58fb11f5e3eb48538bb5023217a414f82ab095a13fc7b880f51e6a2b5473e41339f463b547d890a7055a0aac7da8ad91ee1041e24189cc81ff277450240db8afa0e5c4c9813301b60e8207cc035021103d6204873c81e7000424c8ab681931c3402040738786171a034c3df04ee2ad41a94059873e01a201bc0371fd200dc0268059015a3faa02cc03700e60164045c70d1fc9016601b805906723f947bb80d912c901ce083803780e60e24894805900d211c40268065202a407401b8c2906f900de034807307120d3c89480591efa00dc026901508e21d3c1db8bfd06d101ce02c80691efa0ce403980d912e23fe2035c48300d501ce02681cf1ff1008e01180c880d301a41c4808b00e502b61c4808b869e44a4238808a812f0e2424980550882068a045c3c3210d01ce034839107120164026833901160d3c03283c3012e01cc81180ad015e3bc407f804d074e446c5f284ff20522c3c81240ad809a0f0c079409787120d3c1e1804d225202b409d80f2811701347bf406980d2022c0088339009a073c06c89fa81170164887406980b203e4775808b00d23ff40318426811701347fd9005055a013423184711462180c48f40698b0a3de477589970b0201347fd8d571ab60ce43048135012e3a242d781431ffe0cd479e85e900263e9437585010a0a0fb471c8753012601a41b89001093628c407a8d1d0b1e022c853894704be099432e83c50542084439140698ea6024c1b88d1d033a01a209ac609012e462c2d78ffe81f301347fd80591ef20ce480181350afe3ff40a381390bba03e48024139a00626747ff808108e230a479e80af1d120bf42028bf302720e9209ad003009a3fec02c8f79067204d47d280631ffa051c0a085dd0d163cf40558176828f3bac8008a3100d504d6775823f026a043c8024135a00601347fd8339028240045188179026a3ff20a0c99d00da3ffa09bc48108c501ae1218bfa80b301640358fe8825f133c7d4406b80b2048c035411784863bba035cb971f510166035811700b101ae0358107809a3faa035cb9700d503ce4968e8e80d701347d5804d05563434778405980b201ac08380f3028e1c34069837a81e70164026812f020e01ac07981370cae05040088e4c8283000404981db03ce452c0294137809a0164083806b06aa004409b412f820e016448641079fca01665cb8059068e2cda02ccb9700b101ce81080731c7d0166035804d00b2073c069804d0cb101ae083834700d6041e083804d208601343f34127801a3922083cb97167103fe2268f4280eb10141d1406b864a3a2202cc77b009b03fc0268059067202bc03a8f7d01fe01d403580f1972e3fa2035c06b01fe01d480f8fe9055e03c4118407580b2131c026841300ea11ea07fc0590146013406980ff02c601ac0088e491c8e05240598e1881ff0164051804d01a6062403580b3200a38e477586171ef2) (ReplayFast.packedGroup 6 0x40e481d8f49137e3fc202ac055204a01d4002804b00bd01d6026900f00ea433c8004075802a3bda02ad03b00ea0154800870d00f240cc5f981cb007e391203cc44b0c8e16c48a78a470b9e0d24362853080ab40ec225802b00aa01d603a800480ab40b40f88135206644ac5f9840900aa2b84807405f9dee0054800404f801a3912025c04f1c8a057c02540559c8a072c819404b80960f84029ce45009f003477b404b9dee0034722810b058240ec7f880478622030a013c4cb1f6100860e38a40800b03047fc8eef0206001480a802103864062002c005004e04ba002c0c11ff2011c002901a808f405c7778fe9048601ac08c8be509062ed430f86210462407427f825d093e195414f8681203e182434b85690655009e0e081ad000a082480c8021004d00160e084cf1f52011c80a8fe9006e001480340478042425480c83eb038100160028b01172e06bc7a04039800a02aa015c245004d00a62b180c28043008480e860b1fd2006c80f8eef005200ac80d8465214e11c415781ef0e1100ae00d8fe9004240743058eef0052407c39d80a50a523df2014c2350486406c248862a80433fa401480211f5100a600d901f1fd2065408740218042406c30384910e76028c4b48f4080430134803801b203e0084238811708c9008634d912906a60dc41e185c7037a066c11a835f018e08ba00dceef00263ea400d80a501e23df200dc1c10c1a1c24246803c803302f4002c039066e0cf4075818d000a069c08f845d005210ac010804b009e126c51882970fbe1f04461881f11ce14d427480a901cd001619e83390676006400284d50a9a006c061841d06720cec0b188d880370ce400c833d01d600142a684d5003a024c00d8111110e00ac1828809016e1f1403e833b01221052015c055212d001600d8019000a0554049802b00f605b4023402b82aa024c00d8111003203ac2bb856d005601f432981ab025a280a00dc0eb067a0cdc10081d103ca059c09f8adf093628c442b889b036620e200cc0eb067a0cdc00280b500f2006c10081c503a207940b3813f0356066c1618adf05c219cc24d8a3100a6215c44d883911ce0064174820302ae1f0200dc07906720cec09580c3003605ac18280850225006e04d805f01d60cf403c812b0186002419b857706720cec2b6808901ba16f406a82cf032e006c027849702a6058c45788bf06822352044c33b01860c5c19c80890225026e02f809b00f204ac19c833b082d017e03c812b0186002419c833b01de0374180841d06720cec02f40ef80f205bc07781d482df0cf419c84cc80bf058c429879d00be2002095c009012605bc08880dd025613c406a413f81d607440f281f5033501e60aa807d00aa0cec0aa807d012600240f580790312044406e813f086a456c56d418983fa03aa0b3c0eb03a20f2c0f2415581860ce419d841d03f2044e0b181f110a5021619c80050676105c21d8435057d01e619c800506760c140aa807902262a3420b405586720cec20e8093000a10542ae8435086e0b04042805480fb0014049909700fa0c140fb8167141608620b1c409080a401a0a9c1f906720cec20e80c3066e3fe417e840510a504ae19e80090672133406e4047867a15dc19c856d0126296c0238111800a0c04181807a81d70cdc59c40e7850e2dfc075830f0e05030e88280ad81863a3c0568e9701ce020c74640ad81ce00dc0568e8b066e039c74680c31d1e298c387812b041a39bc0558e70815b3a2c05680e71d1a030c747808108e2298c2d381111cdd02b60738e9502a63a2c0618e8f015a3a32073d10501d2039a0a9ce6901863a3c1aa8e8d07ca078c3448e711d2e39bc53181528223030c7478111025639c2088c0c31d1e04440a9c33701560e941e1820d0253264c0a9411187463a5a01ac515006a029439d82bd02be04a2073c0e71cd1030e01d8e9701863a1c0528e71055e39a400a8e890312429c0068e9502c637c2061d1050e763a54734803b1d2e246c743403b81860004734818903f600ec08841899d1a39a4088804d162a3a2a088c0151d11039e0068df081870134745860d0312030c2d980e702210626744804d1d1618340088df115c6030a09ec471010228c208fc29505320662085c0e90221040e0098fa881c3003471d40db8c1a11b4196908881a3155c0ac8ffa819f049c77d40b9801a3bb203fd0111e7e1534134844f091630a4117865517ae403a024c1931d6a004c00e8f34800f001c024405b805a16044f68413097e0dac0708565088a2c241dd807f00b5001e0c68037132e07240038ae10bde06247448311200902363ba808c8093081c02483370156004c77a87751d9101260c682070172012485640b98436001c06d8221023d0126103804901720634091808e80932d7c0678cf9009211c406885a720462be480a40d1a19e3d02067c40903e2178c10985e90429030e0b28e8c805715dc2b68319060208141d686530cda1722003c09300560cec02080070156085c03d80d10186033c3b8863b0216040c2d1864c82170c8c10f871c820706c41908754800f010410d80930056029c10e813d212e01ec207810303da042c8978006827b087410c81f7062e0c640f0813d15b607744e48007800e159210ec041012600ac110807b020607b410e8329043e04f210ec1e106420872110c21903ee)))) (q (q (ReplayFast.packedGroup 6 0x22c0838eec8013006c225876f00f9000600d870d014a002403e84ad000211544de8ac309fe142c80283f7033e0012004c01b010a0024002807d003612b4003808b0e1a00046ab8d5b1ffa3bac2d38ac3024a11dc23e83fb080e16c43a6855b08aa14447ff8735021e446c0d183d3047608dc1328b8f0e49002603e870f0035001e022801b00fa2c0402b804519f211c402183910116006c03e80091f4e30a480880bb000e311a02bc04500fa02d40da824502f5010e02283910036112c0318095008600ac7d34043812a009c0488063008a022c00d844b00fa12b402b800501e60e5c67c802b0d663ebc0c5804309d61a6c5b740578122011402b801a812b018c084804500fa02d40d481a48123018c022801b089601f405a8fb522260694126802a80c701141c88b5f041e018c002809101160ab415d867a8123011400d80ff00f9018e00d807d01ca083a022c01b0e1a01140318ff8808b006c022807d01161c340489005137e400c2d3801b089611c44af8a308123006c022807d0002026a038c01d1ef1018e00d807d0e1e011600d870d1fee00dc00d870d00e24014045809520060ab40318fa52152009c022809080c7006c38680631fed025600d870d00e24014045816100f901c600d870d1fee15fc045807d012a03dc2af8071004e31040318fa4812b006c38680371fed022e04a808b0035029603e8b010035025600d8085012a3f9c002801b089601f405a8023014d02560ad8fe6810b2c0403e401b812a021400d89b912fd02363a38333093e0fdc1fe81850009006e04a801b010a023408440a180c20282046c08d172e029488780a300c2009c052810b12363e2204ac01b014a3ddc7748015001a3f9471b8075000a042c04a80291fe902360268fe7014a01347d38b971ef50216271818d00360294047801b031a2ce403086a1004d006e7f58085003640240bc80651ff5021684f80ab00fa3fac05a801b014e042480481791ff640840468235033606640de819d0c36408c04289e5205102ae7f5801b015605e480440aba0120e447fd401b8036427c7d5401b9de23fac055807d016a029c06080ad0146006c121810f205211a430740c18412183a056c07d016a029c00080a30c1e06ec81482ad016e258405640b7a18e0f842e08a050002129c29c8145022a2c22051cb15000902868538026811b01f4226822e80fb0124051807d011a3eac7f580a101632e5c7bf408d80fa004c4c5407d811a01f40b8808d006e02c4024808d00fa028c084809782ba025a058c07d011a05c4105407d8e1a02c47d28049014601f4050819081630124051807d0e1a3bac050814d1ef10236058818d011a0124050808e811b02c40c6808d000a308c59c408d816202dc10380ed218e16cc238808d0bd63fd2046c0b7009202c410380ed0b66028c07980a1000e023481b8141206902de058818d1672012405180f3004202dc3b48fee816f1dd40648ee88163031c05880330e1a012405080a3018203347bc80f31f0602dc7c480e901a1034e33180c281a30ab402480a122fe386205bc049014203343868f791d9200040dd80b6819b2e5c060c0490142028c03e8f7701e63fbc0668ff50bd611c486380c11c6d033602480a300fa3ba400081bb0193003471b40b18162001402480a11eee028c611807c8163031c002804901421c340588b151ef102c638682ab0a16308c77580b108a5031e064870d018e401c6118ff68193031c77680e10e1a3fdc00081bb218e074c80940c7809202847bd40c183961bfa05bc00d1c3102ae00a8ffa813716cc09240919ffe117c80240879fce31340f382350ace3dec048810f202500f6052860b0e121234776803d01c1007600e85af0156026c043833b019a02dc01380c1010a400c255844b027a1142060c47f002a270477c40b7803a146458740ab803a155c4d289cb01a1021e04383550135021e04385570039021e0488085003a1de41fb80871ff6035c054cac31e79021e00e89a5010a1de41fb8011042101f60458fea803b001403e801d010a026c00a8b3901f62494779401d810a02ac042807d0136021c36380b7023a04f47fd8b390072169c00e4087810a01f415982b51672076c22e808680fb021403e80a8816f126c34280a501b502ae28b813d09fe114c7fd407d801a01f2054c08513f638e204dc09b0202026c0428176813702444d28036812700447fb409199e202160428159000a024402c809316bd02460ac8093006e3f9a042c10901220214049c129078605646ed80048123056401b408984d22f92042ceed170a3bb410480e080fb0044775407b89661aba03cd0cf000901d60268b151fcd017e15582ba80a73bb42d080151fee308465b8b86809f029401890cf0185009e013805f00a6403c027803680a73fc400d820900a5006e19b903300364094015902d172e2c042f48f851e9202bc025c0f50185006e025810b162a006a027cef701d2013a02ad18b0185012e81d8055018601d4812805f00960014026900f0166060c7c2407580aa030c81d8075000a01e4800870d03be0e8c72283fd01a6403a03cc075000a020c81d407580ea0154061807b1e9201e40b48b01201d01ee77b8055018640ec03c80d71fe23e14156850d0bd6430c23890c71c8901d681d903900ea035c7f881411f0901e6064900080eb) (ReplayFast.packedGroup 6 0x13c02b800500ea3f9400880191c6d00d600f803301420002004c001003e013c0048fef004600f4019914f037a00d47f280111c6e0064024403d803e0004027802300123fbc0e38777006b01844c98073004d008606180191c31007e0108005003e00240268029a01a462c0424021803e014c0118097007a0c440f980c2803f007c1cf804d0012403471d81cb17e606e4061809b055a025a00fc009009a40340028e3b03960f34005ccbb036d0006004804d00024034026800100160cf404b803d003e2e5c7bd8035015e0154002401f8002025c084803d009a0cf43ba81c7001e2fcc02c81330185002e000804d001640fc02689848017002c01e800100120134805900d1fee17a40f98e3b0086072c2e2400b8002002c01d8009009a07c40c3900d1ef6462c2ab8004801700040238009009a41dc7558bf32316072c83a803f1cb5000600580011fca007c58a805e803f000400580c3081207c400485e306ba2fcc1b88fef15f2072c2f480051ffa28147204001803e002c004803d016a00040618ac712c207c42048311093e0aac03385e5004645dc1518f791f0600a47c0401f809600040048033168e008400280330026012c0198ef3039a007a010c009008a012c019839f0136014401080131fda3bd42f4813880a30064025c0330186012c0f88009135a3fba025c31101c62b1c01182ab093e45dc04740458016002401380611ffa3ffc2f4804b00c2002c0008fe4805310243318ac70bd2177c1b88631069e16441e1819d21be098a005c9b70052002c0088e3700ee0004880402980320ddc069400b801240ac0048fef00160234011400b80020c44880400980120134014809700162794809400b8052002c026890707e500a601480450066002404f4029808a002c7d18fe5005201a400240298012008c0058fe50052014406140298012008c01484671fe5014600c80b31c6e01447bb406985a22592014c009004601f400285b1028601040148f76808b002c3bb80090046005c0a5810e803f0064701400b8012008c0058069000a007c0c68045219e030c00c80311c6e0684047404580c2009c00485530045007e02680610016063404b837f00120cf41188475055a01140a4400b801201340058097004627947d3400b80d2028a004c0090216001403a80df00790026004860d003a002c1688019000a00ec026806f1ef62e5c7f3400b8012002c00e818f172e25ca005c009003a02647bc4009927a241c71c8053000a01347fb860d012a01bc01d400181160cf400080a7001238e47ff81a3028e026a004c03d014a0cf400480330002013c053806113ca002c057809b003e051c04440a7809e029402685830012029c019408b809e02940268583001200cc02080051bb6022c053c1d7013d002602780a5007a0634007809500160184004801e814b00f409d84ff2126017e0208004809f013c061805f00660286323914e809f013c19e80010201017e00b804f809e00cc02f80c3014201e401f820a8143013c59c405f809e00cc02f899300820f0c6ed84ce80bf00640278033007a38e402f81331ef1013e01e833d229e06f40278001015e07643b48f78809f453c0de804997e6030a01ec049009e00f204ecb971c3102265cb8f82809f02741cf809b0046030c0858557009e00444d88e18809f26c47bc4049807a014c0118019008d00f6050804f009a012477680151fee0184013803d01124042050c04f009a3dec1558eed002a02847fb407d8c1601f2027c005009e2794011860d00f9013e00280330246023c0278b38813f2794011409d8082011a04dc00500ae008a04ccb971fc9025e0268fe6812b00640be409198463dea045c01901f9021600c80c280ff00647234001800202f203ec00102c901be000814e8063000401840638002027202dc00102610166000806e80af0004585405380022b8a022c00101b101060008040808738ec1e8900c8047010c00280230301010e77d8127007f000401f401980020062011c02302b6404a011c001219e030c00c80ce8037013404b400980020262003c1c90003001c00d870d0012400c0008023000a03dc802808b089601f405a80a702ee016c023402382b60002003c00100ca002400d844b000e40d407980050106308c81e801d1f0d001e00080370012010c0038023008a40f2021c0090002022c0218fb300b200145708174808701940004009800e022c00d807d0916009c134870d0012446c029860520090026003808b003601f424580270002057401b40078036001c000870d1ffa0024032902e80130024000800700361c347fe9031006e008e000801b089601f405a8105014d00260008037000e006c03e84af14f23e043868ffd0002112c011400180120004003900a8013000400d808b089601f405a80090c5e122c02180270c0a01fa029c07d003612bc045845108e202fa004c009008700040219012801300240008c4c801300040298009201a000400e8f7a80a70004808808b00c6015c11a8231053e014c2b482a480a70004045801b0196014c00240638002006c3868ff6808b022c0b980568087000400d870d08963fdc02280270086403407980830009015e0cd8199037a027a022c01b089601f405a80010e1a3fdc053808b055a020c00280f3201a45fc1888e3b016e030a021c0010036)) (q (ReplayFast.packedGroup 4 0x30a003c109000e00447f2817703ce08d411882ad055601c48024011800e00440028fff1fca00fc71c81a30c32005c8024011800e3ffc0ad800d002244cc6ed4011810a00047fd83ff02423de401c80a8800f001c0028011002a00fc701400b813a38da003c109003e008c003801d005a00440ad800b001a2e5c0e78020801700747bb850b08a643242388028800f26bc1e380150016072c7018007003200340e780c2803f00b40848035000a00ec2f58101005e0054764810d00c6007c75a403b8002042401a800508e2120451589c505a23bd47748b97021e446c7648235021a066436a819d0c0627540df8ef2806b00b409b89e51dd100b6000915680530204013401f8b4e003200bc01f1ef1004e10584e3002e06340098123011e00b402d8eea801b003405c8e3a801b0034002808700510036776800d007e38ea007c00f006a0104002803b1fe600f42ed8fe4807b00c46118f76807701040028035003200ec0188090801f003c00c8035008200140ff803103b2308c7c0403b812638ea007c035008200140078fa7201631ec018811b011d003e0208005006a0254018808f0a1642fc7d9800f00fd00d60008fea800f00440038e02803f00740a8400981123fba000c0090002007c02784e28013002401e8035007500f600f80090002) (q (ReplayFast.packedGroup 3 0x6003800300ca001c006803f000201040f480c28003001400080070082030c00480f90016003c81140098082030c004800f83962fca004c0090211002e0068007160205fa002c0010212001c0068e3f1602002c07c8e1280070424001800d000e00dc570801a8007001c019800317be003c7f980030186433c0028b9716023e1c07c8f4a801f00040018355066e003c0188041003200140ec8c230106160c7c38f81004603147c1806d004e01ac764400380023fac00180c3006202c2001c001204e3fac008835500ba00942c190cf000a000c18880228023000419b80270056408403d8b971e863dfc05780f900f2) (ReplayFast.packedGroup 0 0x4c003800100060032000c0070002028a001c0650005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34904 : (runProg 6 (evenMask 217) (s34904,get4 s34904 0) p34904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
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
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h19 h21 h50 h51 h55 h57 h67 h68 h74 h83 h85 h89 h110 h111 h114 h119 h126 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u19 := negOk (f:=f) (i:=19) (fun eq => h19 ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s34904 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4224,(R (R Z7594 u19 19) u83 83),(R u65 Z28 65)⟩,⟨Z1201,Z5167,Z1201,Z1201⟩,⟨(R u55 Z1991 55),(R Z5801 u127 127),(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2892,(R Z6903 u74 74),Z2892,Z2892⟩⟩,⟨⟨(R Z351 u67 67),Z4482,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1424 32),Z5336,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2145,(R (R Z6050 u19 19) u83 83),Z2145,Z2145⟩,⟨Z3115,Z7086,Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z4718 u127 127),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1603 96),Z5529,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2300,Z6256,Z2300,Z2300⟩,⟨Z3510,(R (R Z7241 u74 74) u89 89),Z3510,Z3510⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4992,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1844 u4 4),(R Z5679 u127 127),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2615 113),(R Z6500 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3881,(R (R Z7417 u19 19) u83 83),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4290,(R (R Z7612 u19 19) u83 83),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u96 Z1241 96),Z5211,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2032 48),(R Z5830 u126 126),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z6940,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u65 Z443 65),Z4538,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1471 21),Z5408,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2192,Z6108,Z2192,Z2192⟩,⟨Z3179,Z7129,Z3179,Z3179⟩⟩,⟨⟨Z665,(R Z4798 u127 127),Z665,Z665⟩,⟨(R u96 Z1648 96),(R Z5550 u127 127),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6316,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3618,(R Z7275 u74 74),Z3618,Z3618⟩⟩,⟨⟨(R (R Z1014 u4 4) u19 19),(R Z5055 u127 127),(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨Z1873,(R Z5706 u127 127),Z1873,Z1873⟩,⟨Z2673,Z6544,Z2673,Z2673⟩,⟨Z4034,Z7482,Z4034,Z4034⟩⟩⟩,⟨⟨⟨Z267,Z4358,(R Z7689 u89 89),Z267⟩,⟨Z1316,Z5254,Z1316,Z1316⟩,⟨(R u112 Z2071 112),(R Z5859 u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3029,(R (R Z6965 u19 19) u83 83),Z3029,Z3029⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4594,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5455,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2224,Z6164,Z2224,Z2224⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7185 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z705,Z4876,Z705,Z705⟩,⟨Z1723,(R Z5571 u127 127),Z1723,Z1723⟩,⟨(R u48 Z2406 48),Z6362,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3719,(R (R Z7324 u19 19) u83 83),Z3719,Z3719⟩⟩,⟨⟨(R u21 Z1099 21),(R Z5087 u127 127),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1923,Z5739,Z1923,Z1923⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z6608,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨Z4096,(R Z7520 u89 89),Z4096,Z4096⟩⟩⟩,⟨⟨⟨Z309,(R Z4414 u126 126),(R Z7715 u89 89),Z309⟩,⟨Z1364,Z5285,Z1364,Z1364⟩,⟨Z2121,Z5942,Z2121,Z2121⟩,⟨Z3073,Z7028,Z3073,Z3073⟩⟩,⟨⟨Z569,(R Z4646 u127 127),Z569,Z569⟩,⟨(R u96 Z1557 96),(R Z5502 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2254 48),(R Z6205 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3434,(R Z7210 u74 74),Z3434,Z3434⟩⟩,⟨⟨Z746,(R Z4920 u127 127),Z746,Z746⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5601,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2483 112),(R (R Z6414 u19 19) u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3832,Z7360,Z3832,Z3832⟩⟩,⟨⟨(R Z1143 u85 85),Z5132,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1957,Z5764,Z1957,Z1957⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),Z6680,(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183)⟩,⟨Z4166,Z7565,Z4166,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4232,(R (R Z7598 u19 19) u83 83),(R u65 Z32 65)⟩,⟨(R u32 Z1210 32),(R Z5176 u126 126),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u55 Z1996 55),Z5807,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u113 Z2930 113),(R Z6909 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z357,Z4498,Z357,Z357⟩,⟨(R u32 Z1431 32),(R Z5362 u127 127),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2159,Z6064,Z2159,Z2159⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R Z7097 u19 19) u83 83),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z650,(R Z4726 u127 127),Z650,Z650⟩,⟨(R u32 Z1627 32),Z5534,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2312,Z6274,Z2312,Z2312⟩,⟨Z3528,(R (R Z7247 u74 74) u89 89),Z3528,Z3528⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5001 u127 127),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u68 Z1848 68),(R Z5686 u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2646,(R Z6508 u89 89),Z2646,Z2646⟩,⟨Z3886,(R (R Z7422 u19 19) u83 83),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z4314,(R (R Z7617 u19 19) u83 83),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u96 Z1247 96),Z5223,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),(R Z5834 u127 127),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2996 u114 114),Z6949,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u2 Z470 2),Z4554,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u21 Z1481 21),(R Z5414 u127 127),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2202,(R (R Z6118 u19 19) u83 83),Z2202,Z2202⟩,⟨Z3184,Z7143,Z3184,Z3184⟩⟩,⟨⟨Z669,Z4818,Z669,Z669⟩,⟨(R u96 Z1652 96),(R Z5558 u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2351 48),Z6324,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3653,(R Z7290 u74 74),Z3653,Z3653⟩⟩,⟨⟨Z1030,Z5061,Z1030,Z1030⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z5716 u127 127),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2677 u114 114),Z6560,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z4062,(R (R Z7493 u19 19) u83 83),Z4062,Z4062⟩⟩⟩,⟨⟨⟨Z283,Z4374,(R Z7696 u89 89),Z283⟩,⟨Z1329,Z5259,Z1329,Z1329⟩,⟨Z2079,Z5863,Z2079,Z2079⟩,⟨(R Z3046 u127 127),(R (R Z6970 u19 19) u83 83),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z544,Z4606,Z544,Z544⟩,⟨(R u32 Z1522 32),(R Z5463 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2231,(R Z6177 u74 74),Z2231,Z2231⟩,⟨Z3335,(R (R (R Z7189 u19 19) u74 74) u83 83),Z3335,Z3335⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R Z4888 u127 127),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5577,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2410 48),Z6381,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3758,(R (R Z7329 u19 19) u83 83),Z3758,Z3758⟩⟩,⟨⟨(R u21 Z1104 21),(R Z5100 u126 126),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1931,(R Z5745 u126 126),Z1931,Z1931⟩,⟨Z2770,Z6628,Z2770,Z2770⟩,⟨(R Z4114 u126 126),Z7526,(R Z4114 u126 126),(R Z4114 u126 126)⟩⟩⟩,⟨⟨⟨Z329,Z4430,(R Z7726 u89 89),Z329⟩,⟨Z1376,(R Z5301 u126 126),Z1376,Z1376⟩,⟨Z2131,Z6032,Z2131,Z2131⟩,⟨Z3078,(R (R (R Z7040 u19 19) u74 74) u83 83),Z3078,Z3078⟩⟩,⟨⟨(R Z590 u4 4),(R Z4666 u126 126),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1574 32),(R Z5507 u127 127),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2261 48),(R Z6212 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3451,(R (R (R (R Z7216 u19 19) u74 74) u83 83) u89 89),Z3451,Z3451⟩⟩,⟨⟨Z761,Z4927,Z761,Z761⟩,⟨(R Z1813 u67 67),(R Z5624 u127 127),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u113 Z2511 113),(R (R Z6420 u19 19) u83 83),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3861,Z7380,Z3861,Z3861⟩⟩,⟨⟨Z1147,Z5139,Z1147,Z1147⟩,⟨Z1966,Z5779,Z1966,Z1966⟩,⟨(R u55 Z2841 55),Z6708,(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨(R Z4186 u127 127),(R (R (R Z7580 u19 19) u83 83) u89 89),(R Z4186 u127 127),(R Z4186 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R Z4250 u127 127),(R (R Z7603 u19 19) u83 83),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1218 32),Z5184,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2010,(R Z5812 u126 126),Z2010,Z2010⟩,⟨Z2946,(R Z6915 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R Z379 u4 4),(R Z4512 u127 127),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1445 96),Z5374,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2170,Z6080,Z2170,Z2170⟩,⟨(R (R Z3153 u126 126) u127 127),(R (R Z7101 u19 19) u83 83),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z654,Z4737,Z654,Z654⟩,⟨(R u32 Z1636 32),Z5539,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2319,Z6292,Z2319,Z2319⟩,⟨Z3564,(R Z7254 u74 74),Z3564,Z3564⟩⟩,⟨⟨(R u2 Z900 2),(R Z5027 u126 126),(R u2 Z900 2),(R u2 Z900 2)⟩,⟨Z1856,(R Z5696 u126 126),Z1856,Z1856⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6525 u89 89),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3994,(R Z7437 u89 89),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4330,(R (R Z7622 u19 19) u83 83),(R u65 Z231 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5231,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2048 48),(R Z5848 u126 126),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3005,Z6954,Z3005,Z3005⟩⟩,⟨⟨(R u2 Z477 2),Z4562,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u21 Z1486 21),Z5427,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2208,Z6134,Z2208,Z2208⟩,⟨(R u55 Z3226 55),(R Z7173 u74 74),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z678,Z4831,Z678,Z678⟩,⟨(R u96 Z1656 96),Z5562,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2361 48),Z6332,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3660,Z7305,Z3660,Z3660⟩⟩,⟨⟨(R Z1037 u83 83),Z5067,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1906,(R Z5724 u127 127),Z1906,Z1906⟩,⟨(R u113 Z2713 113),Z6574,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z4070,(R (R Z7498 u19 19) u83 83),Z4070,Z4070⟩⟩⟩,⟨⟨⟨Z293,Z4390,(R Z7702 u89 89),Z293⟩,⟨(R (R Z1354 u74 74) u89 89),Z5264,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z5867 u127 127),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z3050 u127 127),(R Z6989 u89 89),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z551,(R Z4620 u127 127),Z551,Z551⟩,⟨(R u32 Z1532 32),Z5477,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2238 u111 111),(R (R (R Z6182 u19 19) u74 74) u83 83),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3392,(R Z7200 u74 74),Z3392,Z3392⟩⟩,⟨⟨Z737,(R Z4901 u126 126),Z737,Z737⟩,⟨(R (R Z1762 u66 66) u114 114),Z5581,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2458 48),Z6400,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3762,(R Z7345 u89 89),Z3762,Z3762⟩⟩,⟨⟨Z1133,Z5108,Z1133,Z1133⟩,⟨Z1943,(R Z5749 u127 127),Z1943,Z1943⟩,⟨(R Z2783 u114 114),Z6642,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z4138,Z7534,Z4138,Z4138⟩⟩⟩,⟨⟨⟨Z336,Z4446,Z7770,Z336⟩,⟨(R Z1409 u89 89),(R Z5306 u127 127),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2136,Z6039,Z2136,Z2136⟩,⟨Z3092,(R (R Z7069 u19 19) u83 83),Z3092,Z3092⟩⟩,⟨⟨(R Z614 u74 74),Z4682,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1578 32),Z5517,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2275 112),(R Z6224 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3456,(R (R (R Z7220 u19 19) u74 74) u83 83),Z3456,Z3456⟩⟩,⟨⟨(R Z772 u111 111),Z4943,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1818,(R Z5642 u127 127),Z1818,Z1818⟩,⟨(R u113 Z2515 113),(R (R Z6432 u19 19) u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3873,(R (R Z7398 u19 19) u83 83),Z3873,Z3873⟩⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),(R Z5146 u126 126),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R Z1974 u110 110),(R Z5784 u126 126),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u55 Z2847 55),(R (R Z6888 u19 19) u83 83),(R u55 Z2847 55),(R u55 Z2847 55)⟩,⟨Z4202,(R (R (R Z7585 u19 19) u83 83) u89 89),Z4202,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4278,(R (R Z7607 u19 19) u83 83),(R u68 Z184 68)⟩,⟨(R u96 Z1232 96),(R Z5189 u127 127),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2027 u111 111) u119 119),Z5820,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z2965,(R (R Z6933 u19 19) u83 83),Z2965,Z2965⟩⟩,⟨⟨(R u68 Z386 68),Z4526,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1456 96),Z5393,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6096,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R Z3157 u127 127),(R Z7119 u89 89),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨Z659,Z4763,Z659,Z659⟩,⟨(R u96 Z1644 96),Z5545,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2341,(R Z6308 u89 89),Z2341,Z2341⟩,⟨Z3614,(R Z7262 u74 74),Z3614,Z3614⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R Z5046 u127 127),(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u68 Z1863 68),(R Z5701 u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2662,Z6536,Z2662,Z2662⟩,⟨Z4014,(R Z7442 u89 89),Z4014,Z4014⟩⟩⟩,⟨⟨⟨Z247,Z4344,(R (R Z7630 u19 19) u83 83),Z247⟩,⟨Z1312,Z5241,Z1312,Z1312⟩,⟨(R u112 Z2064 112),(R (R Z5852 u126 126) u127 127),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R Z6961 u19 19) u83 83),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z519,(R Z4582 u126 126),Z519,Z519⟩,⟨(R (R Z1514 u85 85) u89 89),Z5434,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2217,Z6144,Z2217,Z2217⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7178 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z693,(R Z4867 u127 127),Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5567,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2402 48),(R (R Z6349 u19 19) u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3680,Z7318,Z3680,Z3680⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z5071 u126 126),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1918,(R Z5731 u127 127),Z1918,Z1918⟩,⟨Z2748,Z6592,Z2748,Z2748⟩,⟨Z4082,(R Z7514 u89 89),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4398,(R Z7710 u89 89),(R Z298 u66 66)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5280,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2112,(R (R Z5871 u126 126) u127 127),Z2112,Z2112⟩,⟨Z3060,Z7004,Z3060,Z3060⟩⟩,⟨⟨(R Z562 u67 67),Z4628,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1546 96),(R Z5487 u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2247 48),(R Z6194 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3397,(R Z7205 u74 74),Z3397,Z3397⟩⟩,⟨⟨Z741,Z4909,Z741,Z741⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z5585 u127 127),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2468 48),(R (R Z6410 u19 19) u83 83),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3828,(R Z7351 u89 89),Z3828,Z3828⟩⟩,⟨⟨Z1139,Z5120,Z1139,Z1139⟩,⟨Z1951,Z5755,Z1951,Z1951⟩,⟨(R u55 Z2796 55),Z6656,(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z4154,Z7550,Z4154,Z4154⟩⟩⟩,⟨⟨⟨Z346,(R Z4466 u127 127),Z7806,Z346⟩,⟨Z1413,(R (R Z5312 u126 126) u127 127),Z1413,Z1413⟩,⟨Z2141,Z6045,Z2141,Z2141⟩,⟨Z3104,Z7076,Z3104,Z3104⟩⟩,⟨⟨Z628,(R Z4706 u127 127),Z628,Z628⟩,⟨(R u32 Z1582 32),Z5524,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2285 112),Z6236,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3464,(R (R (R Z7225 u19 19) u74 74) u83 83),Z3464,Z3464⟩⟩,⟨⟨Z777,Z4979,Z777,Z777⟩,⟨Z1824,Z5658,Z1824,Z1824⟩,⟨(R u113 Z2519 113),(R (R Z6446 u19 19) u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3877,(R (R Z7413 u19 19) u83 83),Z3877,Z3877⟩⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5160,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u55 Z1980 55),Z5792,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R Z2887 u119 119),Z6898,(R Z2887 u119 119),(R Z2887 u119 119)⟩,⟨Z4214,(R (R Z7589 u19 19) u83 83),Z4214,Z4214⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4226,(R (R Z7595 u19 19) u83 83),(R u65 Z29 65)⟩,⟨(R u32 Z1203 32),Z5168,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1992,Z5803,Z1992,Z1992⟩,⟨(R u113 Z2921 113),(R (R (R Z6904 u19 19) u74 74) u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z352 u67 67),Z4486,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1425 32),Z5337,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2146,(R (R Z6051 u19 19) u83 83),Z2146,Z2146⟩,⟨Z3121,Z7087,Z3121,Z3121⟩⟩,⟨⟨Z645,(R Z4720 u127 127),Z645,Z645⟩,⟨(R u96 Z1604 96),(R Z5530 u126 126),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2301,Z6257,Z2301,Z2301⟩,⟨Z3512,(R (R Z7243 u74 74) u89 89),Z3512,Z3512⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4994,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1845,Z5681,Z1845,Z1845⟩,⟨(R (R Z2626 u83 83) u119 119),(R Z6504 u89 89),(R (R Z2626 u83 83) u119 119),(R (R Z2626 u83 83) u119 119)⟩,⟨Z3882,(R (R Z7418 u19 19) u83 83),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4298,(R (R Z7613 u19 19) u83 83),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1242 96),Z5213,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),(R Z5831 u127 127),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2988,Z6945,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z447 65),Z4542,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1477 21),Z5409,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2193,Z6109,Z2193,Z2193⟩,⟨Z3180,Z7132,Z3180,Z3180⟩⟩,⟨⟨Z666,Z4804,Z666,Z666⟩,⟨(R u96 Z1649 96),Z5551,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2346 u110 110),Z6320,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3619,(R Z7276 u74 74),Z3619,Z3619⟩⟩,⟨⟨(R Z1015 u4 4),(R (R Z5056 u126 126) u127 127),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R Z5707 u126 126) u127 127),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2674,Z6548,Z2674,Z2674⟩,⟨(R Z4046 u127 127),(R (R (R Z7490 u19 19) u83 83) u89 89),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨Z276,(R Z4362 u126 126),(R Z7690 u89 89),Z276⟩,⟨Z1317,(R Z5256 u126 126),Z1317,Z1317⟩,⟨(R u112 Z2073 112),(R Z5860 u126 126),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3035,(R (R Z6966 u19 19) u83 83),Z3035,Z3035⟩⟩,⟨⟨Z539,Z4596,Z539,Z539⟩,⟨Z1519,Z5456,Z1519,Z1519⟩,⟨Z2225,Z6168,Z2225,Z2225⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7186 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4879,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u2 Z1725 2),Z5573,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2407 48),Z6368,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3733,(R (R Z7325 u19 19) u83 83),Z3733,Z3733⟩⟩,⟨⟨(R u21 Z1100 21),Z5091,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1924,(R Z5742 u127 127),Z1924,Z1924⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z6612,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨Z4098,(R Z7521 u89 89),Z4098,Z4098⟩⟩⟩,⟨⟨⟨Z310,(R Z4418 u127 127),(R Z7717 u89 89),Z310⟩,⟨Z1370,Z5288,Z1370,Z1370⟩,⟨Z2122,Z5943,Z2122,Z2122⟩,⟨Z3074,Z7029,Z3074,Z3074⟩⟩,⟨⟨(R Z586 u4 4),Z4650,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u96 Z1559 96),Z5503,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2255 48),(R Z6206 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3436,(R Z7212 u74 74),Z3436,Z3436⟩⟩,⟨⟨Z747,Z4923,Z747,Z747⟩,⟨Z1796,Z5603,Z1796,Z1796⟩,⟨(R u112 Z2484 112),(R (R Z6415 u19 19) u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3858,Z7364,Z3858,Z3858⟩⟩,⟨⟨(R Z1144 u85 85),Z5133,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1960,Z5765,Z1960,Z1960⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),Z6684,(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩,⟨Z4174,Z7566,Z4174,Z4174⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4238,(R (R Z7599 u19 19) u83 83),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u32 Z1212 32),Z5179,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1999,(R Z5809 u126 126),Z1999,Z1999⟩,⟨(R u113 Z2933 113),(R Z6911 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z375 u4 4),Z4502,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u32 Z1432 32),Z5368,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2162,Z6068,Z2162,Z2162⟩,⟨Z3150,(R (R Z7098 u19 19) u83 83),Z3150,Z3150⟩⟩,⟨⟨Z651,(R (R Z4730 u126 126) u127 127),Z651,Z651⟩,⟨(R u32 Z1628 32),Z5535,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2313,Z6276,Z2313,Z2313⟩,⟨Z3531,(R Z7248 u74 74),Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5007,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u68 Z1851 68),Z5689,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2647,(R Z6512 u89 89),Z2647,Z2647⟩,⟨Z3978,(R Z7434 u89 89),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4318,(R (R Z7618 u19 19) u83 83),(R u65 Z221 65)⟩,⟨Z1255,Z5224,Z1255,Z1255⟩,⟨(R u48 Z2044 48),(R Z5836 u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2997 u114 114) u126 126),Z6950,(R (R Z2997 u114 114) u126 126),(R (R Z2997 u114 114) u126 126)⟩⟩,⟨⟨Z471,Z4556,Z471,Z471⟩,⟨(R u21 Z1483 21),(R (R Z5417 u126 126) u127 127),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2203,(R (R Z6120 u19 19) u83 83),Z2203,Z2203⟩,⟨(R u55 Z3222 55),Z7144,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z670,Z4819,Z670,Z670⟩,⟨(R u96 Z1653 96),Z5559,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2352 48),Z6326,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3654,(R Z7291 u74 74),Z3654,Z3654⟩⟩,⟨⟨(R u68 Z1031 68),Z5062,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1899,Z5720,Z1899,Z1899⟩,⟨(R Z2678 u114 114),Z6564,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z4064,(R (R Z7494 u19 19) u83 83),Z4064,Z4064⟩⟩⟩,⟨⟨⟨Z287,Z4378,(R Z7697 u89 89),Z287⟩,⟨Z1333,Z5261,Z1333,Z1333⟩,⟨Z2083,(R Z5864 u126 126),Z2083,Z2083⟩,⟨(R Z3047 u127 127),(R Z6982 u89 89),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z545,Z4610,Z545,Z545⟩,⟨(R u32 Z1523 32),Z5473,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2235,(R Z6178 u74 74),Z2235,Z2235⟩,⟨Z3337,(R (R Z7191 u74 74) u89 89),Z3337,Z3337⟩⟩,⟨⟨Z724,Z4898,Z724,Z724⟩,⟨Z1749,Z5578,Z1749,Z1749⟩,⟨(R u48 Z2411 48),Z6384,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3759,(R (R Z7330 u19 19) u83 83),Z3759,Z3759⟩⟩,⟨⟨(R u21 Z1105 21),(R Z5101 u127 127),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1932,(R Z5746 u127 127),Z1932,Z1932⟩,⟨Z2776,Z6632,Z2776,Z2776⟩,⟨(R Z4118 u127 127),Z7528,(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩⟩,⟨⟨⟨Z330,Z4434,(R Z7730 u89 89),Z330⟩,⟨(R Z1385 u19 19),Z5303,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2133,(R Z6034 u74 74),Z2133,Z2133⟩,⟨Z3080,(R (R Z7042 u74 74) u89 89),Z3080,Z3080⟩⟩,⟨⟨(R Z591 u4 4),(R Z4670 u127 127),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1575 32),(R (R Z5508 u126 126) u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2269 112),(R Z6214 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3452,(R (R (R Z7217 u19 19) u74 74) u83 83),Z3452,Z3452⟩⟩,⟨⟨Z762,Z4929,Z762,Z762⟩,⟨(R Z1814 u67 67),Z5628,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u113 Z2512 113),(R (R Z6422 u19 19) u83 83),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3862,Z7381,Z3862,Z3862⟩⟩,⟨⟨Z1148,Z5143,Z1148,Z1148⟩,⟨Z1969,(R Z5781 u126 126),Z1969,Z1969⟩,⟨(R u55 Z2843 55),Z6712,(R u55 Z2843 55),(R u55 Z2843 55)⟩,⟨Z4190,(R (R (R Z7581 u19 19) u83 83) u89 89),Z4190,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4258,(R (R Z7604 u19 19) u83 83),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u32 Z1219 32),(R Z5185 u126 126),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,(R Z5813 u127 127),Z2016,Z2016⟩,⟨Z2958,(R (R Z6919 u19 19) u83 83),Z2958,Z2958⟩⟩,⟨⟨(R u68 Z380 68),Z4514,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1450 96),Z5377,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2176,Z6081,Z2176,Z2176⟩,⟨(R (R Z3154 u126 126) u127 127),(R (R Z7102 u19 19) u83 83),(R (R Z3154 u126 126) u127 127),(R (R Z3154 u126 126) u127 127)⟩⟩,⟨⟨Z656,Z4743,Z656,Z656⟩,⟨(R u32 Z1638 32),(R Z5540 u126 126),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2338,Z6296,Z2338,Z2338⟩,⟨Z3572,(R Z7255 u74 74),Z3572,Z3572⟩⟩,⟨⟨Z920,(R Z5028 u127 127),Z920,Z920⟩,⟨(R u68 Z1857 68),(R Z5697 u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6528 u89 89),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3998,(R Z7438 u89 89),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4334,(R (R Z7624 u19 19) u83 83),(R u65 Z233 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5235,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2050 48),(R Z5849 u127 127),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3006,Z6956,Z3006,Z3006⟩⟩,⟨⟨Z478,Z4566,Z478,Z478⟩,⟨Z1502,(R Z5429 u126 126),Z1502,Z1502⟩,⟨Z2209,Z6136,Z2209,Z2209⟩,⟨(R u55 Z3229 55),(R Z7174 u74 74),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z679,(R Z4848 u127 127),Z679,Z679⟩,⟨(R u96 Z1657 96),Z5563,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2362 48),Z6340,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3672,Z7306,Z3672,Z3672⟩⟩,⟨⟨(R u21 Z1044 21),Z5068,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1907,Z5727,Z1907,Z1907⟩,⟨(R u113 Z2724 113),Z6576,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z4074,(R (R Z7499 u19 19) u83 83),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4392,(R Z7703 u89 89),(R Z294 u66 66)⟩,⟨(R Z1355 u89 89),Z5265,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z5868 u126 126) u127 127),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z3051 u127 127),(R Z6990 u89 89),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z557,Z4622,Z557,Z557⟩,⟨(R u32 Z1533 32),(R Z5479 u126 126),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2240 u111 111),(R (R (R Z6184 u19 19) u74 74) u83 83),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3393,(R Z7201 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z738,(R Z4902 u127 127),Z738,Z738⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z5582 u126 126),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2461 48),(R (R (R Z6406 u19 19) u83 83) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3763,(R Z7346 u89 89),Z3763,Z3763⟩⟩,⟨⟨Z1134,Z5111,Z1134,Z1134⟩,⟨Z1946,(R Z5750 u126 126),Z1946,Z1946⟩,⟨(R (R Z2785 u114 114) u126 126),Z6644,(R (R Z2785 u114 114) u126 126),(R (R Z2785 u114 114) u126 126)⟩,⟨Z4142,Z7536,Z4142,Z4142⟩⟩⟩,⟨⟨⟨Z340,Z4454,Z7771,Z340⟩,⟨(R (R Z1410 u83 83) u89 89),Z5307,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2138,Z6040,Z2138,Z2138⟩,⟨Z3100,(R Z7071 u89 89),Z3100,Z3100⟩⟩,⟨⟨Z618,(R Z4686 u126 126),Z618,Z618⟩,⟨(R u32 Z1579 32),Z5518,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2279 112),(R Z6228 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3460,(R (R (R Z7221 u19 19) u74 74) u83 83),Z3460,Z3460⟩⟩,⟨⟨(R Z773 u111 111),Z4957,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1819,Z5643,Z1819,Z1819⟩,⟨(R u113 Z2516 113),(R (R Z6438 u19 19) u83 83),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3874,(R Z7400 u89 89),Z3874,Z3874⟩⟩,⟨⟨(R u55 Z1168 55),(R Z5147 u127 127),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R Z1975 u110 110),(R Z5785 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2853,(R Z6890 u89 89),Z2853,Z2853⟩,⟨Z4206,(R (R (R Z7586 u19 19) u83 83) u89 89),Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4282,(R (R Z7609 u19 19) u83 83),(R u68 Z185 68)⟩,⟨(R u96 Z1235 96),(R Z5191 u127 127),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2028 u111 111) u119 119),Z5824,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z6935 u89 89),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u68 Z392 68),Z4528,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1457 96),Z5394,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2187 u74 74) u110 110),Z6098,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3163,(R Z7120 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z660,(R Z4767 u127 127),Z660,Z660⟩,⟨(R u96 Z1645 96),Z5547,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6310,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3615,(R Z7263 u74 74),Z3615,Z3615⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z5051,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u68 Z1864 68),Z5702,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2663,Z6540,Z2663,Z2663⟩,⟨Z4018,Z7452,Z4018,Z4018⟩⟩⟩,⟨⟨⟨Z261,Z4346,(R (R Z7631 u19 19) u83 83),Z261⟩,⟨Z1313,Z5247,Z1313,Z1313⟩,⟨(R u112 Z2065 112),Z5853,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z6962 u19 19) u83 83),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z522,(R Z4586 u127 127),Z522,Z522⟩,⟨(R Z1515 u89 89),Z5436,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2218,Z6148,Z2218,Z2218⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7179 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z694,Z4870,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5568,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2403 48),(R (R Z6350 u19 19) u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3708,(R (R (R Z7321 u19 19) u83 83) u89 89),Z3708,Z3708⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R Z5072 u127 127),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1919,Z5733,Z1919,Z1919⟩,⟨Z2749,Z6596,Z2749,Z2749⟩,⟨Z4086,(R Z7516 u89 89),Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4402,(R Z7711 u89 89),(R Z299 u66 66)⟩,⟨(R Z1359 u74 74),Z5281,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2113,(R (R Z5872 u126 126) u127 127),Z2113,Z2113⟩,⟨Z3061,Z7008,Z3061,Z3061⟩⟩,⟨⟨(R Z563 u67 67),Z4634,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1547 96),(R Z5498 u127 127),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2248 48),(R Z6196 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3399,(R Z7206 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z742,Z4910,Z742,Z742⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R Z5586 u126 126) u127 127),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2471 48),(R (R Z6411 u19 19) u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3829,Z7355,Z3829,Z3829⟩⟩,⟨⟨Z1140,Z5122,Z1140,Z1140⟩,⟨Z1953,Z5757,Z1953,Z1953⟩,⟨(R u55 Z2797 55),Z6664,(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z4158,Z7555,Z4158,Z4158⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4470,Z7835,(R Z347 u67 67)⟩,⟨(R u32 Z1414 32),Z5330,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2142,Z6046,Z2142,Z2142⟩,⟨Z3105,Z7080,Z3105,Z3105⟩⟩,⟨⟨Z634,Z4710,Z634,Z634⟩,⟨(R u96 Z1599 96),Z5525,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2286 112),(R (R Z6242 u19 19) u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3465,(R (R (R Z7226 u19 19) u74 74) u83 83),Z3465,Z3465⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4980,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1832,(R Z5661 u126 126),Z1832,Z1832⟩,⟨(R (R u113 Z2521 113) u114 114),(R (R Z6448 u19 19) u83 83),(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,⟨Z3878,(R (R Z7414 u19 19) u83 83),Z3878,Z3878⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5161,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u55 Z1983 55),(R Z5794 u126 126),(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R Z2888 u119 119),Z6899,(R Z2888 u119 119),(R Z2888 u119 119)⟩,⟨Z4216,(R (R Z7590 u19 19) u83 83),Z4216,Z4216⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4228,(R (R Z7596 u19 19) u83 83),(R u65 Z30 65)⟩,⟨(R u32 Z1206 32),(R Z5171 u127 127),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u55 Z1993 55),Z5804,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u113 Z2924 113),(R (R Z6906 u74 74) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z353,Z4490,Z353,Z353⟩,⟨(R u32 Z1426 32),(R Z5338 u126 126),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2154,(R (R Z6052 u19 19) u83 83),Z2154,Z2154⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7090,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z647,(R Z4722 u126 126),Z647,Z647⟩,⟨(R u96 Z1606 96),(R Z5531 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2306,Z6262,Z2306,Z2306⟩,⟨Z3514,(R (R Z7245 u74 74) u89 89),Z3514,Z3514⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4996,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1846,Z5683,Z1846,Z1846⟩,⟨Z2628,(R Z6505 u89 89),Z2628,Z2628⟩,⟨Z3883,(R (R Z7420 u19 19) u83 83),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4302,(R (R Z7615 u19 19) u83 83),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1244 96),Z5217,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),Z5832,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2993 u114 114) u126 126),(R (R Z6946 u19 19) u83 83),(R (R Z2993 u114 114) u126 126),(R (R Z2993 u114 114) u126 126)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4546 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1478,(R Z5410 u126 126),Z1478,Z1478⟩,⟨Z2198,Z6111,Z2198,Z2198⟩,⟨Z3181,Z7139,Z3181,Z3181⟩⟩,⟨⟨Z667,(R Z4812 u127 127),Z667,Z667⟩,⟨(R u96 Z1650 96),Z5555,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2349 48),Z6321,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3620,(R Z7281 u74 74),Z3620,Z3620⟩⟩,⟨⟨(R u68 Z1027 68),Z5057,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5712,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2675 u114 114),Z6552,(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z4050,(R (R Z7491 u19 19) u83 83),Z4050,Z4050⟩⟩⟩,⟨⟨⟨Z277,(R Z4366 u127 127),(R Z7694 u89 89),Z277⟩,⟨Z1324,(R Z5257 u127 127),Z1324,Z1324⟩,⟨(R u112 Z2074 112),(R Z5861 u127 127),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3041,(R (R Z6968 u19 19) u83 83),Z3041,Z3041⟩⟩,⟨⟨Z541,Z4598,Z541,Z541⟩,⟨(R u32 Z1520 32),Z5459,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2229,(R Z6170 u74 74),Z2229,Z2229⟩,⟨Z3331,(R Z7187 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z4882 u127 127),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u2 Z1727 2),Z5574,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2408 48),Z6372,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3735,(R (R Z7326 u19 19) u83 83),Z3735,Z3735⟩⟩,⟨⟨(R u21 Z1101 21),Z5093,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1927,Z5743,Z1927,Z1927⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z6620,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨Z4100,Z7522,Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z320,Z4422,(R Z7721 u89 89),Z320⟩,⟨Z1372,(R Z5291 u127 127),Z1372,Z1372⟩,⟨Z2125,Z5946,Z2125,Z2125⟩,⟨Z3075,Z7030,Z3075,Z3075⟩⟩,⟨⟨(R Z587 u4 4),Z4662,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨Z1572,(R Z5505 u127 127),Z1572,Z1572⟩,⟨(R u48 Z2259 48),(R Z6208 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3437,(R Z7213 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z748,Z4924,Z748,Z748⟩,⟨Z1797,Z5605,Z1797,Z1797⟩,⟨(R u112 Z2485 112),(R (R Z6416 u19 19) u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3859,Z7368,Z3859,Z3859⟩⟩,⟨⟨(R Z1145 u85 85),(R Z5137 u127 127),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1962,(R Z5767 u127 127),Z1962,Z1962⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z6688,(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩,⟨Z4178,(R (R (R Z7578 u19 19) u83 83) u89 89),Z4178,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4242,(R (R Z7600 u19 19) u83 83),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u32 Z1215 32),(R Z5182 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2004,(R Z5810 u127 127),Z2004,Z2004⟩,⟨(R u113 Z2936 113),(R Z6912 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z377,(R Z4506 u126 126),Z377,Z377⟩,⟨(R u96 Z1440 96),(R Z5371 u126 126),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2164,Z6072,Z2164,Z2164⟩,⟨Z3151,(R (R Z7099 u19 19) u83 83),Z3151,Z3151⟩⟩,⟨⟨Z652,(R (R Z4732 u126 126) u127 127),Z652,Z652⟩,⟨(R u32 Z1629 32),Z5537,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2314,Z6288,Z2314,Z2314⟩,⟨Z3533,(R Z7250 u74 74),Z3533,Z3533⟩⟩,⟨⟨Z883,(R Z5011 u127 127),Z883,Z883⟩,⟨(R u68 Z1853 68),(R Z5692 u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2648,(R Z6516 u89 89),Z2648,Z2648⟩,⟨Z3982,(R Z7435 u89 89),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4322,(R (R Z7620 u19 19) u83 83),(R u65 Z225 65)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5227,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u48 Z2045 48),(R (R Z5837 u126 126) u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2998 u114 114) u126 126),Z6951,(R (R Z2998 u114 114) u126 126),(R (R Z2998 u114 114) u126 126)⟩⟩,⟨⟨Z472,Z4558,Z472,Z472⟩,⟨(R u21 Z1484 21),Z5420,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2204,Z6130,Z2204,Z2204⟩,⟨Z3223,Z7146,Z3223,Z3223⟩⟩,⟨⟨Z671,Z4822,Z671,Z671⟩,⟨(R u96 Z1654 96),Z5560,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2359 48),Z6328,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3656,(R Z7292 u74 74),Z3656,Z3656⟩⟩,⟨⟨(R u68 Z1034 68),Z5063,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1900,Z5721,Z1900,Z1900⟩,⟨(R Z2680 u114 114),Z6568,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z4066,(R (R Z7495 u19 19) u83 83),Z4066,Z4066⟩⟩⟩,⟨⟨⟨Z288,Z4382,(R Z7698 u89 89),Z288⟩,⟨Z1348,Z5262,Z1348,Z1348⟩,⟨Z2084,(R Z5865 u127 127),Z2084,Z2084⟩,⟨(R Z3048 u127 127),(R Z6985 u89 89),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z548,(R Z4614 u126 126),Z548,Z548⟩,⟨(R u32 Z1530 32),Z5475,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2236 u111 111),(R Z6179 u74 74),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3339,(R Z7194 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z735,(R Z4899 u126 126),Z735,Z735⟩,⟨(R Z1759 u114 114),(R Z5579 u126 126),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2456 48),Z6392,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3760,(R (R Z7331 u19 19) u83 83),Z3760,Z3760⟩⟩,⟨⟨Z1114,Z5104,Z1114,Z1114⟩,⟨Z1934,Z5747,Z1934,Z1934⟩,⟨(R (R Z2781 u114 114) u126 126),Z6636,(R (R Z2781 u114 114) u126 126),(R (R Z2781 u114 114) u126 126)⟩,⟨Z4122,Z7529,Z4122,Z4122⟩⟩⟩,⟨⟨⟨Z334,Z4438,Z7739,Z334⟩,⟨(R (R Z1407 u83 83) u89 89),Z5304,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2134,(R Z6036 u74 74),Z2134,Z2134⟩,⟨Z3081,(R Z7050 u74 74),Z3081,Z3081⟩⟩,⟨⟨(R u68 Z599 68),Z4674,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u32 Z1576 32),Z5510,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2273 112),(R Z6216 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3454,(R (R (R Z7218 u19 19) u74 74) u83 83),Z3454,Z3454⟩⟩,⟨⟨Z764,(R Z4935 u126 126),Z764,Z764⟩,⟨(R Z1815 u67 67),Z5634,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u113 Z2513 113),(R (R Z6424 u19 19) u83 83),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3863,Z7395,Z3863,Z3863⟩⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),Z5144,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R Z1971 u110 110),(R Z5782 u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u55 Z2844 55),Z6886,(R u55 Z2844 55),(R u55 Z2844 55)⟩,⟨Z4194,(R (R (R Z7582 u19 19) u83 83) u89 89),Z4194,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4270,(R (R Z7605 u19 19) u83 83),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u32 Z1221 32),(R Z5186 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z5815 u127 127),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z2959,Z6922,Z2959,Z2959⟩⟩,⟨⟨Z383,Z4518,Z383,Z383⟩,⟨(R u96 Z1451 96),(R Z5381 u127 127),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2183 u110 110),Z6084,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3155 u126 126) u127 127),(R (R Z7104 u19 19) u83 83),(R (R Z3155 u126 126) u127 127),(R (R Z3155 u126 126) u127 127)⟩⟩,⟨⟨Z657,Z4751,Z657,Z657⟩,⟨(R u32 Z1642 32),(R Z5541 u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2339,(R (R Z6298 u19 19) u83 83),Z2339,Z2339⟩,⟨Z3575,(R Z7256 u74 74),Z3575,Z3575⟩⟩,⟨⟨(R Z931 u114 114),(R Z5035 u127 127),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u68 Z1859 68),Z5698,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6530 u89 89),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z4002,(R Z7439 u89 89),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4338,(R (R Z7625 u19 19) u83 83),(R u65 Z238 65)⟩,⟨Z1307,Z5236,Z1307,Z1307⟩,⟨(R u112 Z2058 112),(R Z5850 u126 126),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3009,Z6957,Z3009,Z3009⟩⟩,⟨⟨Z512,Z4574,Z512,Z512⟩,⟨Z1508,(R Z5430 u127 127),Z1508,Z1508⟩,⟨Z2212,Z6138,Z2212,Z2212⟩,⟨Z3234,(R (R (R Z7175 u19 19) u74 74) u83 83),Z3234,Z3234⟩⟩,⟨⟨Z680,Z4854,Z680,Z680⟩,⟨(R u96 Z1658 96),(R Z5564 u126 126),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2363 48),Z6344,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3675,(R (R Z7307 u19 19) u83 83),Z3675,Z3675⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5069,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1911,Z5728,Z1911,Z1911⟩,⟨(R (R Z2731 u85 85) u119 119),Z6580,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z4078,(R (R Z7500 u19 19) u83 83),Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4394,(R Z7704 u89 89),(R Z295 u66 66)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z5266 u126 126),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z5869 u126 126),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3052,(R Z6991 u89 89),Z3052,Z3052⟩⟩,⟨⟨(R Z559 u67 67),Z4624,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1534 32),(R Z5480 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2241 u111 111),(R (R Z6192 u74 74) u89 89),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3394,(R (R (R Z7202 u19 19) u74 74) u83 83),Z3394,Z3394⟩⟩,⟨⟨Z739,(R (R Z4903 u126 126) u127 127),Z739,Z739⟩,⟨Z1765,(R Z5583 u127 127),Z1765,Z1765⟩,⟨(R u48 Z2462 48),(R (R (R Z6408 u19 19) u83 83) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3764,(R Z7347 u89 89),Z3764,Z3764⟩⟩,⟨⟨Z1137,(R Z5114 u127 127),Z1137,Z1137⟩,⟨Z1948,(R Z5751 u127 127),Z1948,Z1948⟩,⟨(R (R Z2786 u114 114) u126 126),Z6648,(R (R Z2786 u114 114) u126 126),(R (R Z2786 u114 114) u126 126)⟩,⟨Z4146,Z7537,Z4146,Z4146⟩⟩⟩,⟨⟨⟨Z341,Z4458,Z7775,Z341⟩,⟨(R Z1411 u83 83),(R Z5309 u127 127),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2139,Z6041,Z2139,Z2139⟩,⟨Z3101,Z7073,Z3101,Z3101⟩⟩,⟨⟨Z621,(R Z4690 u127 127),Z621,Z621⟩,⟨(R u32 Z1580 32),(R Z5520 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2280 112),(R Z6230 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3462,(R (R (R Z7222 u19 19) u74 74) u83 83),Z3462,Z3462⟩⟩,⟨⟨(R Z774 u111 111),(R Z4965 u127 127),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1820,(R Z5649 u127 127),Z1820,Z1820⟩,⟨(R u113 Z2517 113),(R (R Z6440 u19 19) u83 83),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3875,Z7410,Z3875,Z3875⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z5156 u127 127),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z1976 u110 110),(R (R Z5788 u126 126) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2866,Z6895,Z2866,Z2866⟩,⟨Z4210,(R (R (R Z7587 u19 19) u83 83) u89 89),Z4210,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4286,(R (R Z7610 u19 19) u83 83),(R u68 Z186 68)⟩,⟨(R u96 Z1236 96),(R (R Z5192 u126 126) u127 127),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2029 u111 111) u119 119),Z5825,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z6937,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u68 Z398 68),Z4530,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u96 Z1458 96),(R Z5396 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6100,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3166,(R Z7121 u89 89),Z3166,Z3166⟩⟩,⟨⟨Z663,Z4768,Z663,Z663⟩,⟨(R u96 Z1646 96),Z5548,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2343 u110 110) u111 111),Z6312,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3616,(R Z7265 u74 74),Z3616,Z3616⟩⟩,⟨⟨Z989,(R Z5053 u127 127),Z989,Z989⟩,⟨Z1865,(R Z5704 u127 127),Z1865,Z1865⟩,⟨Z2671,Z6541,Z2671,Z2671⟩,⟨Z4020,Z7460,Z4020,Z4020⟩⟩⟩,⟨⟨⟨Z262,Z4350,(R (R Z7632 u19 19) u83 83),Z262⟩,⟨Z1314,Z5248,Z1314,Z1314⟩,⟨(R u112 Z2067 112),Z5857,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R Z6963 u19 19) u83 83),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z531,Z4590,Z531,Z531⟩,⟨(R Z1516 u85 85),Z5439,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2219,Z6152,Z2219,Z2219⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7180 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z695,Z4871,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5569,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2404 48),(R (R Z6351 u19 19) u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3710,(R (R Z7322 u19 19) u83 83),Z3710,Z3710⟩⟩,⟨⟨Z1095,Z5077,Z1095,Z1095⟩,⟨Z1920,Z5734,Z1920,Z1920⟩,⟨Z2750,Z6600,Z2750,Z2750⟩,⟨Z4090,(R Z7517 u89 89),Z4090,Z4090⟩⟩⟩,⟨⟨⟨Z300,Z4406,(R Z7712 u89 89),Z300⟩,⟨Z1360,(R Z5283 u126 126),Z1360,Z1360⟩,⟨Z2115,Z5914,Z2115,Z2115⟩,⟨Z3066,Z7011,Z3066,Z3066⟩⟩,⟨⟨(R Z564 u67 67),Z4638,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1548 96),Z5499,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2249 48),(R Z6200 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3432,(R Z7207 u74 74),Z3432,Z3432⟩⟩,⟨⟨Z743,Z4915,Z743,Z743⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5592,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2481 112),(R (R Z6412 u19 19) u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3830,Z7356,Z3830,Z3830⟩⟩,⟨⟨Z1141,(R Z5125 u126 126),Z1141,Z1141⟩,⟨Z1954,(R Z5759 u126 126),Z1954,Z1954⟩,⟨(R u55 Z2807 55),Z6668,(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z4162,Z7558,Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4474,Z7852,(R Z348 u67 67)⟩,⟨(R u32 Z1419 32),Z5332,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2143,Z6048,Z2143,Z2143⟩,⟨Z3108,(R (R Z7082 u19 19) u83 83),Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),(R Z4714 u126 126),(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1600 96),Z5526,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2287 112),(R (R Z6244 u19 19) u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3467,(R (R Z7238 u74 74) u89 89),Z3467,Z3467⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4982,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1840 u4 4),(R Z5662 u127 127),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2603 113),(R Z6496 u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3879,(R (R Z7415 u19 19) u83 83),Z3879,Z3879⟩⟩,⟨⟨(R (R Z1199 u83 83) u119 119),(R Z5163 u126 126),(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R u55 Z1989 55),(R Z5795 u127 127),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R Z2890 u119 119),(R Z6901 u74 74),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z4218,(R (R Z7591 u19 19) u83 83),Z4218,Z4218⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4230,(R (R Z7597 u19 19) u83 83),(R u65 Z31 65)⟩,⟨(R u32 Z1209 32),Z5173,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u55 Z1994 55),(R Z5805 u126 126),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u113 Z2927 113),(R Z6907 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z356,Z4492,Z356,Z356⟩,⟨(R u32 Z1430 32),(R Z5339 u127 127),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2156,Z6062,Z2156,Z2156⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z7096 u19 19) u83 83) u89 89),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z648,(R Z4724 u126 126),Z648,Z648⟩,⟨(R Z1624 u127 127),Z5532,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2308,Z6272,Z2308,Z2308⟩,⟨Z3515,(R (R Z7246 u74 74) u89 89),Z3515,Z3515⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5000 u126 126),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1847,Z5684,Z1847,Z1847⟩,⟨Z2645,(R Z6507 u89 89),Z2645,Z2645⟩,⟨Z3885,(R (R Z7421 u19 19) u83 83),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),(R Z4310 u127 127),(R (R Z7616 u19 19) u83 83),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1245 96),(R Z5221 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),(R Z5833 u126 126),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2994 u114 114) u126 126),(R Z6948 u89 89),(R (R Z2994 u114 114) u126 126),(R (R Z2994 u114 114) u126 126)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z4550 u127 127),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1479,(R Z5411 u127 127),Z1479,Z1479⟩,⟨Z2201,Z6112,Z2201,Z2201⟩,⟨Z3182,Z7140,Z3182,Z3182⟩⟩,⟨⟨Z668,Z4815,Z668,Z668⟩,⟨(R u96 Z1651 96),(R Z5557 u126 126),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2350 48),Z6322,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3652,(R Z7284 u74 74),Z3652,Z3652⟩⟩,⟨⟨(R u68 Z1029 68),Z5058,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z5715 u126 126),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2676 u114 114),Z6557,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z4054,(R (R Z7492 u19 19) u83 83),Z4054,Z4054⟩⟩⟩,⟨⟨⟨Z282,Z4370,(R Z7695 u89 89),Z282⟩,⟨Z1327,Z5258,Z1327,Z1327⟩,⟨(R u112 Z2076 112),(R (R Z5862 u126 126) u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3045,(R (R Z6969 u19 19) u83 83),Z3045,Z3045⟩⟩,⟨⟨Z542,Z4602,Z542,Z542⟩,⟨(R u32 Z1521 32),(R Z5462 u126 126),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2230,(R Z6176 u74 74),Z2230,Z2230⟩,⟨Z3333,(R Z7188 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R Z721 u110 110),Z4885,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u2 Z1730 2),(R Z5576 u127 127),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2409 48),Z6380,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3739,(R (R Z7327 u19 19) u83 83),Z3739,Z3739⟩⟩,⟨⟨(R u21 Z1102 21),Z5097,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1930,Z5744,Z1930,Z1930⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z6624,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨Z4110,Z7524,Z4110,Z4110⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4426,(R Z7724 u89 89),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1373,Z5299,Z1373,Z1373⟩,⟨Z2128,Z5950,Z2128,Z2128⟩,⟨Z3077,(R Z7039 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z588,Z4664,Z588,Z588⟩,⟨(R u32 Z1573 32),(R Z5506 u126 126),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2260 48),(R Z6210 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3439,(R Z7214 u74 74),Z3439,Z3439⟩⟩,⟨⟨Z749,Z4926,Z749,Z749⟩,⟨Z1808,Z5621,Z1808,Z1808⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R (R Z6418 u19 19) u83 83),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3860,Z7375,Z3860,Z3860⟩⟩,⟨⟨(R Z1146 u85 85),Z5138,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1963,(R Z5778 u127 127),Z1963,Z1963⟩,⟨Z2840,Z6704,Z2840,Z2840⟩,⟨(R Z4182 u126 126),(R (R (R Z7579 u19 19) u83 83) u89 89),(R Z4182 u126 126),(R Z4182 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z4246 u126 126),(R (R Z7602 u19 19) u83 83),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u32 Z1216 32),Z5183,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2007,Z5811,Z2007,Z2007⟩,⟨(R Z2942 u89 89),(R Z6914 u74 74),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z378 u4 4),(R Z4510 u127 127),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1444 96),(R Z5372 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2165,Z6076,Z2165,Z2165⟩,⟨(R (R Z3152 u126 126) u127 127),(R (R Z7100 u19 19) u83 83),(R (R Z3152 u126 126) u127 127),(R (R Z3152 u126 126) u127 127)⟩⟩,⟨⟨Z653,Z4734,Z653,Z653⟩,⟨(R u32 Z1633 32),Z5538,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2315,Z6290,Z2315,Z2315⟩,⟨Z3563,(R Z7252 u74 74),Z3563,Z3563⟩⟩,⟨⟨Z894,Z5025,Z894,Z894⟩,⟨(R u68 Z1854 68),Z5694,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z6524 u89 89),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3990,(R Z7436 u89 89),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4326,(R (R Z7621 u19 19) u83 83),(R u65 Z227 65)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5228,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2047 48),(R Z5842 u127 127),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2999,Z6952,Z2999,Z2999⟩⟩,⟨⟨Z475,Z4560,Z475,Z475⟩,⟨Z1485,Z5423,Z1485,Z1485⟩,⟨Z2205,Z6132,Z2205,Z2205⟩,⟨Z3224,Z7147,Z3224,Z3224⟩⟩,⟨⟨Z676,(R Z4825 u127 127),Z676,Z676⟩,⟨(R u96 Z1655 96),Z5561,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2360 48),Z6330,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3658,(R (R Z7294 u19 19) u83 83),Z3658,Z3658⟩⟩,⟨⟨(R u68 Z1035 68),Z5064,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1901,(R Z5723 u126 126),Z1901,Z1901⟩,⟨(R u113 Z2712 113),Z6572,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z4068,(R (R Z7496 u19 19) u83 83),Z4068,Z4068⟩⟩⟩,⟨⟨⟨Z289,Z4386,(R Z7699 u89 89),Z289⟩,⟨Z1351,Z5263,Z1351,Z1351⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z5866 u126 126),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3049,(R Z6987 u89 89),Z3049,Z3049⟩⟩,⟨⟨Z550,(R Z4618 u127 127),Z550,Z550⟩,⟨(R u32 Z1531 32),Z5476,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2237 u111 111),(R Z6180 u74 74),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3341,(R Z7195 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z736,(R Z4900 u127 127),Z736,Z736⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z5580 u127 127),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2457 48),Z6398,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3761,(R Z7343 u89 89),Z3761,Z3761⟩⟩,⟨⟨Z1121,Z5107,Z1121,Z1121⟩,⟨Z1937,(R Z5748 u126 126),Z1937,Z1937⟩,⟨(R (R Z2782 u114 114) u126 126),Z6641,(R (R Z2782 u114 114) u126 126),(R (R Z2782 u114 114) u126 126)⟩,⟨Z4130,Z7530,Z4130,Z4130⟩⟩⟩,⟨⟨⟨Z335,Z4442,Z7752,Z335⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z5305 u126 126),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2135,Z6038,Z2135,Z2135⟩,⟨Z3086,(R (R Z7055 u19 19) u83 83),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z600 68),Z4678,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u32 Z1577 32),Z5514,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2274 112),(R Z6221 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3455,(R (R (R Z7219 u19 19) u74 74) u83 83),Z3455,Z3455⟩⟩,⟨⟨Z767,(R Z4936 u127 127),Z767,Z767⟩,⟨(R Z1817 u67 67),(R Z5641 u126 126),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u113 Z2514 113),(R (R Z6428 u19 19) u83 83),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3864,Z7397,Z3864,Z3864⟩⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),Z5145,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R Z1972 u110 110),Z5783,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u55 Z2846 55),Z6887,(R u55 Z2846 55),(R u55 Z2846 55)⟩,⟨Z4198,(R (R (R Z7583 u19 19) u83 83) u89 89),Z4198,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4274,(R (R Z7606 u19 19) u83 83),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u96 Z1229 96),(R Z5188 u126 126),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2025 u111 111),(R (R Z5816 u126 126) u127 127),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2962,Z6930,Z2962,Z2962⟩⟩,⟨⟨(R u68 Z385 68),Z4522,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1452 96),(R Z5389 u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2184 u74 74) u110 110),Z6092,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R Z3156 u126 126),(R (R Z7106 u19 19) u83 83),(R Z3156 u126 126),(R Z3156 u126 126)⟩⟩,⟨⟨Z658,Z4757,Z658,Z658⟩,⟨(R u96 Z1643 96),Z5543,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2340,(R (R Z6300 u19 19) u83 83),Z2340,Z2340⟩,⟨Z3579,(R Z7258 u74 74),Z3579,Z3579⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R Z5045 u126 126),(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u68 Z1860 68),(R Z5700 u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2659,(R Z6532 u89 89),Z2659,Z2659⟩,⟨Z4006,(R Z7441 u89 89),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4342,(R (R Z7626 u19 19) u83 83),(R Z244 u85 85)⟩,⟨Z1310,Z5240,Z1310,Z1310⟩,⟨(R u112 Z2061 112),(R Z5851 u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3018,(R (R (R Z6960 u19 19) u83 83) u89 89),Z3018,Z3018⟩⟩,⟨⟨Z518,Z4578,Z518,Z518⟩,⟨(R (R Z1513 u85 85) u89 89),Z5432,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2214,Z6140,Z2214,Z2214⟩,⟨Z3264,(R (R Z7177 u74 74) u89 89),Z3264,Z3264⟩⟩,⟨⟨Z689,(R Z4858 u127 127),Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5565 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2364 48),Z6348,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3677,(R Z7309 u89 89),Z3677,Z3677⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5070,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1912,(R Z5730 u126 126),Z1912,Z1912⟩,⟨Z2734,Z6584,Z2734,Z2734⟩,⟨Z4080,(R Z7513 u89 89),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4396,(R Z7705 u89 89),(R Z296 u66 66)⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z5267 u127 127),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2110,(R Z5870 u127 127),Z2110,Z2110⟩,⟨Z3054,Z6996,Z3054,Z3054⟩⟩,⟨⟨(R Z560 u67 67),Z4626,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1535 32),Z5484,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2242,(R Z6193 u74 74),Z2242,Z2242⟩,⟨Z3395,(R (R Z7204 u74 74) u89 89),Z3395,Z3395⟩⟩,⟨⟨Z740,Z4904,Z740,Z740⟩,⟨Z1770,(R Z5584 u126 126),Z1770,Z1770⟩,⟨(R u48 Z2465 48),(R (R Z6409 u19 19) u83 83),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3827,(R Z7350 u89 89),Z3827,Z3827⟩⟩,⟨⟨Z1138,Z5116,Z1138,Z1138⟩,⟨Z1950,(R (R Z5752 u126 126) u127 127),Z1950,Z1950⟩,⟨(R u55 Z2795 55),Z6652,(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z4150,Z7541,Z4150,Z4150⟩⟩⟩,⟨⟨⟨Z342,(R Z4462 u126 126),Z7790,Z342⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z5310 u126 126),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2140,Z6044,Z2140,Z2140⟩,⟨Z3103,Z7075,Z3103,Z3103⟩⟩,⟨⟨Z622,(R Z4702 u126 126),Z622,Z622⟩,⟨(R u32 Z1581 32),Z5521,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2281 112),(R Z6232 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3463,(R (R (R Z7224 u19 19) u74 74) u83 83),Z3463,Z3463⟩⟩,⟨⟨(R Z775 u111 111),Z4971,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1821,(R (R Z5652 u126 126) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2518 113),(R (R Z6444 u19 19) u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3876,(R (R (R Z7412 u19 19) u83 83) u89 89),Z3876,Z3876⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5158,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z1977,Z5791,Z1977,Z1977⟩,⟨Z2878,Z6896,Z2878,Z2878⟩,⟨Z4212,(R (R Z7588 u19 19) u83 83),Z4212,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4288,(R (R Z7611 u19 19) u83 83),(R u68 Z187 68)⟩,⟨(R u96 Z1238 96),Z5197,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2030,(R Z5827 u127 127),Z2030,Z2030⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z6939,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z403,Z4534,Z403,Z403⟩,⟨Z1466,(R Z5407 u127 127),Z1466,Z1466⟩,⟨Z2189,Z6106,Z2189,Z2189⟩,⟨Z3167,(R Z7125 u89 89),Z3167,Z3167⟩⟩,⟨⟨Z664,Z4773,Z664,Z664⟩,⟨(R u96 Z1647 96),(R Z5549 u126 126),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6313,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3617,(R Z7273 u74 74),Z3617,Z3617⟩⟩,⟨⟨(R (R Z1010 u4 4) u19 19),(R Z5054 u126 126),(R (R Z1010 u4 4) u19 19),(R (R Z1010 u4 4) u19 19)⟩,⟨Z1871,(R Z5705 u126 126),Z1871,Z1871⟩,⟨Z2672,Z6542,Z2672,Z2672⟩,⟨Z4026,Z7468,Z4026,Z4026⟩⟩⟩,⟨⟨⟨Z263,Z4354,(R Z7688 u89 89),Z263⟩,⟨Z1315,Z5250,Z1315,Z1315⟩,⟨(R u112 Z2070 112),(R Z5858 u126 126),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3028,(R (R Z6964 u19 19) u83 83),Z3028,Z3028⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z4592,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z5453 u127 127),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2223,Z6160,Z2223,Z2223⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7181 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z697,(R Z4875 u127 127),Z697,Z697⟩,⟨Z1712,(R Z5570 u126 126),Z1712,Z1712⟩,⟨(R u48 Z2405 48),(R (R Z6352 u19 19) u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3716,(R (R Z7323 u19 19) u83 83),Z3716,Z3716⟩⟩,⟨⟨(R u21 Z1096 21),Z5083,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1922,(R Z5737 u127 127),Z1922,Z1922⟩,⟨Z2754,Z6604,Z2754,Z2754⟩,⟨Z4094,(R Z7519 u89 89),Z4094,Z4094⟩⟩⟩,⟨⟨⟨Z308,Z4410,(R Z7713 u89 89),Z308⟩,⟨Z1363,(R Z5284 u127 127),Z1363,Z1363⟩,⟨Z2116,Z5922,Z2116,Z2116⟩,⟨Z3067,Z7025,Z3067,Z3067⟩⟩,⟨⟨Z565,(R Z4642 u126 126),Z565,Z565⟩,⟨(R u96 Z1556 96),(R Z5501 u126 126),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2253 48),(R Z6204 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3433,(R Z7208 u74 74),Z3433,Z3433⟩⟩,⟨⟨Z745,Z4916,Z745,Z745⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z5597 u127 127),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2482 112),(R (R Z6413 u19 19) u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3831,Z7359,Z3831,Z3831⟩⟩,⟨⟨(R Z1142 u85 85),(R Z5126 u127 127),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1956,(R Z5760 u127 127),Z1956,Z1956⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),Z6672,(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩,⟨Z4164,Z7560,Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4478,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1420 32),Z5335,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2144,(R (R Z6049 u19 19) u83 83),Z2144,Z2144⟩,⟨Z3109,(R Z7084 u89 89),Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z4716 u126 126),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1601 96),Z5528,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2295,Z6254,Z2295,Z2295⟩,⟨Z3509,(R (R Z7239 u74 74) u89 89),Z3509,Z3509⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4985,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1843 u4 4),(R Z5671 u127 127),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2604 113),(R Z6497 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3880,(R (R Z7416 u19 19) u83 83),Z3880,Z3880⟩⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R Z5164 u127 127),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z1990,(R Z5800 u126 126),Z1990,Z1990⟩,⟨(R Z2891 u119 119),(R Z6902 u74 74),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z4222,(R (R Z7592 u19 19) u83 83),Z4222,Z4222⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34904 ok34904)
