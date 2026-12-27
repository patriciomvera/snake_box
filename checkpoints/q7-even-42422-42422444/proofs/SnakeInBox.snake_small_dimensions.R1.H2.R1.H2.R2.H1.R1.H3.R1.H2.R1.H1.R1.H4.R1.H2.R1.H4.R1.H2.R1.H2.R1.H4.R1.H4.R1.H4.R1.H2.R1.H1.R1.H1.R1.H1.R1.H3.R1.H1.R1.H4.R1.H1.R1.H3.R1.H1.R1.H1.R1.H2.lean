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
private def s24530 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 1117004868713644108) (lf 1204363) (lf 1204363)) (node (lf 33538661834773) (lf 7305649321597894688782) (lf 33538661834773) (lf 33538661834773)) (lf 48933972369477) (lf 3408145)) (node (node (lf 11879456911) (lf 9150422815860589019164) (lf 11879456911) (lf 11879456911)) (node (lf 137451571470490) (lf 16509747220) (lf 137451571470490) (lf 137451571470490)) (lf 16711885001) (lf 3391869)) (node (node (lf 1286173) (lf 693632410155433998) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 127553684439066) (lf 117111747322053) (lf 117111747322053)) (lf 62129453998121) (lf 900809546141335580)) (node (node (lf 1044936280432255140) (lf 738667307118788620) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 112713566560397) (lf 129755660517446) (lf 112713566560397) (lf 112713566560397)) (lf 68177573347380) (lf 918829992434565166))) (node (node (node (lf 13423018128) (lf 981902377450422358) (lf 13423018128) (lf 13423018128)) (node (lf 65424767508531) (lf 945833992576712718) (lf 65424767508531) (lf 65424767508531)) (lf 134154915848388) (lf 3359007)) (node (node (lf 5704687637) (lf 7600842271570151194654) (lf 5704687637) (lf 5704687637)) (node (lf 12685058221) (lf 1044950569250865172) (lf 12685058221) (lf 12685058221)) (lf 120410684874907) (lf 810737552788455440)) (node (node (lf 1302559) (lf 10067386390) (lf 1302559) (lf 1302559)) (node (lf 1035945575865442498) (lf 11006263332) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1117020816129196200) (lf 837759151492251678)) (node (node (lf 130304007577741) (lf 8559982881516640485388) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 134155988795496) (lf 6375989323) (lf 6375989323)) (lf 16577781975) (lf 954862087988478004))) (node (node (node (lf 112709673787531) (lf 8855391997673941401616) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825655849) (lf 10066509844) (lf 3825655849) (lf 3825655849)) (lf 119311441748167) (lf 3473729)) (node (node (lf 963870386419859607) (lf 8043681222930297585694) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819292319) (lf 9002749780780306956310) (lf 12819292319) (lf 12819292319)) (lf 6241755165) (lf 107212048400400)) (node (node (lf 855771900802187414) (lf 11006910500) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14564270277) (lf 7305793448880598712356) (lf 14564270277) (lf 14564270277)) (lf 131957302050988) (lf 810740302842593320)) (node (node (lf 104465417232526) (lf 127552744914956) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436465225) (lf 1062958370958917682) (lf 5436465225) (lf 5436465225)) (lf 136905641238745) (lf 900822190994817082))) (node (node (node (lf 113809185431691) (lf 8855148809891132719132) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622809) (lf 90163309215764) (lf 16711622809) (lf 16711622809)) (lf 5973401673) (lf 3440993)) (node (node (lf 31887850700827) (lf 8043618185729653817398) (lf 31887850700827) (lf 31887850700827)) (node (lf 1548473) (lf 7748515298953851863062) (lf 1548473) (lf 1548473)) (lf 1990887) (lf 954852741401444376)) (node (node (lf 3557138469) (lf 945863684692525124) (lf 3557138469) (lf 3557138469)) (node (lf 8634004080183119200394) (lf 15570108466) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132506722107568) (lf 819749701120606252)) (node (node (lf 11879702701) (lf 9224434963340837355532) (lf 11879702701) (lf 11879702701)) (lf 14027399313) (lf 114852675792889672121417788) (lf 918844288233209928)))) (node (node (node (node (lf 1597587) (lf 963883583041880142) (lf 1597587) (lf 1597587)) (node (lf 64324987412501) (lf 9002749776382260445198) (lf 64324987412501) (lf 64324987412501)) (lf 51132995624981) (lf 3522833)) (node (node (lf 7674638256168252850316) (lf 8043699236229295472668) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124077) (lf 111055640870932) (lf 4094124077) (lf 4094124077)) (lf 1794139) (lf 3506557)) (node (node (lf 33537051025421) (lf 909815644944941070) (lf 33537051025421) (lf 33537051025421)) (node (lf 116561924366530) (lf 137449289236506) (lf 116561924366530) (lf 116561924366530)) (lf 61579698176040) (lf 954870333855924252)) (node (node (lf 475182) (lf 909804095509004300) (lf 475182) (lf 475182)) (node (lf 130306155323533) (lf 115462277578826) (lf 130306155323533) (lf 130306155323533)) (lf 1117027414004367540) (lf 954870335063883822))) (node (node (node (lf 9597722763) (lf 117660831416406) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258007) (lf 7453367389375915655182) (lf 65424633258007) (lf 65424633258007)) (lf 65426915254343) (lf 3490079)) (node (node (lf 47832447000599) (lf 8043591150937750011934) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564735) (lf 1108019656671526932) (lf 1564735) (lf 1564735)) (lf 120410617757850) (lf 900809545336029200)) (node (node (lf 34636696870927) (lf 1044923634303172630) (lf 34636696870927) (lf 34636696870927)) (node (lf 12101460473106039095364) (lf 115459727441956) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 16846250187) (lf 918823944785068062)) (node (node (lf 130304812884109) (lf 738667308058443788) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302181903) (lf 135255768875116) (lf 5302181903) (lf 5302181903)) (lf 2039929) (lf 1116991674574110772))) (node (node (node (lf 112711552868493) (lf 6862900447727854010392) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639541) (lf 945838390622994452) (lf 8120639541) (lf 8120639541)) (lf 119311441649815) (lf 3424585)) (node (node (lf 10330573015638421454868) (lf 9150566932148176764958) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1564831) (lf 108861718052886) (lf 1564831) (lf 1564831)) (lf 6376087583) (lf 774708756306296856)) (node (node (lf 270367) (lf 13153894433) (lf 270367) (lf 270367)) (node (lf 8560262142083443769540) (lf 9224254832549881741348) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7583948847) (lf 918826693899681832)) (node (node (lf 12752117902) (lf 137448349712396) (lf 12752117902) (lf 12752117902)) (node (lf 5436448785) (lf 1126010965704917042) (lf 5436448785) (lf 5436448785)) (lf 1121530463204868280) (lf 927843788759089210))) (node (node (node (lf 783713206245908618) (lf 8043537106642709839900) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8254890043) (lf 945846087204503572) (lf 8254890043) (lf 8254890043)) (lf 8120901717) (lf 3539297)) (node (node (lf 102815008792731) (lf 9150566947541339553850) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515681) (lf 9002956946363166375958) (lf 1515681) (lf 1515681)) (lf 1925315) (lf 1116982327987077144)) (node (node (lf 98967322140834) (lf 1126027460996972648) (lf 98967322140834) (lf 98967322140834)) (node (lf 59928820162635) (lf 16778215474) (lf 59928820162635) (lf 59928820162635)) (lf 16443662547) (lf 927836092177694764)) (node (node (lf 11879686313) (lf 1098956382188765198) (lf 11879686313) (lf 11879686313)) (lf 50033618231379) (lf 16779231422) (lf 963880284506996808)))) (node (node (node (node (lf 565261) (lf 963886879429279828) (lf 565261) (lf 565261)) (node (lf 103366442524836) (lf 111060204470286) (lf 103366442524836) (lf 103366442524836)) (lf 64327135043605) (lf 3473689)) (node (node (lf 115459056910483) (lf 8855419025868775440412) (lf 115459056910483) (lf 115459056910483)) (node (lf 4094074909) (lf 134148203626516) (lf 4094074909) (lf 4094074909)) (lf 52232909840411) (lf 734172510832263184)) (node (node (lf 85837127663781805736280084) (lf 90168610816020) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5235081287) (lf 1044919782925025306) (lf 5235081287) (lf 5235081287)) (lf 136904835915945) (lf 1116982328255512604)) (node (node (lf 4094009381) (lf 1107962482066096140) (lf 4094009381) (lf 4094009381)) (node (lf 1062963875027697804) (lf 135253487173706) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 66528440148023) (lf 1116988376039227438))) (node (node (node (lf 13624270987) (lf 131952335093872) (lf 13624270987) (lf 13624270987)) (node (lf 135802505322647) (lf 9076689875064563744782) (lf 135802505322647) (lf 135802505322647)) (lf 47834326425623) (lf 3506473)) (node (node (lf 87421443301523) (lf 7527109338470707314718) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228309039) (lf 693636809342795798) (lf 4228309039) (lf 4228309039)) (lf 6241869909) (lf 954852740864573456)) (node (node (lf 86441664369572614550798358) (lf 882794047985975322) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 128106595147973) (lf 135250937036836) (lf 128106595147973) (lf 128106595147973)) (lf 62129722466349) (lf 963859941058854942)) (node (node (lf 1062952877965025420) (lf 7748371178268217606156) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 113813078204559) (lf 137455463252086) (lf 113813078204559) (lf 113813078204559)) (lf 66528306077785) (lf 918834390481076278))) (node (node (node (lf 918828891648401546) (lf 8043618169236979400728) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416639157) (lf 738675003700232212) (lf 12416639157) (lf 12416639157)) (lf 135804116164759) (lf 3457357)) (node (node (lf 14563877015) (lf 8043618180232095678508) (lf 14563877015) (lf 14563877015)) (node (lf 499761) (lf 129752439291926) (lf 499761) (lf 499761)) (lf 778333) (lf 810737553325326360)) (node (node (lf 1319071) (lf 13288874054) (lf 1319071) (lf 1319071)) (node (lf 5235114059) (lf 9002956954059747770404) (lf 5235114059) (lf 5235114059)) (lf 639022) (lf 963862690173468712)) (node (node (lf 3288719377) (lf 1098955282677383180) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 1099005860212703282) (lf 14027448525) (lf 14027448525)) (lf 16846119099) (lf 963872585778118714))) (node (node (node (lf 927837191354310794) (lf 6862999529118679597084) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 67623924949019) (lf 409620) (lf 67623924949019) (lf 67623924949019)) (lf 8120901657) (lf 3375481)) (node (node (lf 120407194820755) (lf 725162012774154252) (lf 120407194820755) (lf 120407194820755)) (node (lf 1630403) (lf 8707601877799440515098) (lf 1630403) (lf 1630403)) (lf 1089999768120737954) (lf 878288799225069596)) (node (node (lf 1333122668064800809) (lf 6051171644292049518604) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 59928551710733) (lf 127556503011396) (lf 59928551710733) (lf 59928551710733)) (lf 2007157) (lf 981879287706239020)) (node (node (lf 16174686377) (lf 7453160223793056235534) (lf 16174686377) (lf 16174686377)) (lf 120410953392339) (lf 1056889) (lf 109964250021960)))) (node (node (node (node (lf 11342651537) (lf 1117009266760155220) (lf 11342651537) (lf 11342651537)) (node (lf 134153036538020) (lf 134149948997646) (lf 134153036538020) (lf 134153036538020)) (lf 134704738771141) (lf 3391773)) (node (node (lf 3556974613) (lf 8043537107742221467678) (lf 3556974613) (lf 3556974613)) (node (lf 8389107741) (lf 1098986069003108372) (lf 8389107741) (lf 8389107741)) (lf 67626072629275) (lf 756694357259911184)) (node (node (lf 87971467575436) (lf 127554154201108) (lf 87971467575436) (lf 87971467575436)) (node (lf 127008023109831) (lf 7453376403172240179226) (lf 127008023109831) (lf 127008023109831)) (lf 136904835670185) (lf 774708756708950046)) (node (node (lf 7315234829) (lf 84671790792716) (lf 7315234829) (lf 7315234829)) (node (lf 5436465227) (lf 134154512400466) (lf 5436465227) (lf 5436465227)) (lf 16712130791) (lf 837768497676632116))) (node (node (node (lf 42333143965709) (lf 8043483056850111528976) (lf 42333143965709) (lf 42333143965709)) (node (lf 1107989974287310998) (lf 8707908115977032499214) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 65426780905495) (lf 3391803)) (node (node (lf 118209782161559) (lf 8043618172535514284062) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325103) (lf 9224065673668950442006) (lf 12819325103) (lf 12819325103)) (lf 6241820749) (lf 981874338628845584)) (node (node (lf 105014032031895) (lf 1044923634571608090) (lf 105014032031895) (lf 105014032031895)) (node (lf 15638012103) (lf 945846087204618276) (lf 15638012103) (lf 15638012103)) (lf 61579966644268) (lf 1116982328389730334)) (node (node (lf 3288719375) (lf 107761535320076) (lf 3288719375) (lf 3288719375)) (node (lf 114363102445710) (lf 1126007667169984562) (lf 114363102445710) (lf 114363102445710)) (lf 113643749955257345633878072) (lf 1080963977066709046))) (node (node (node (lf 25840603766799) (lf 7526983236581629083676) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622745) (lf 945840589646282772) (lf 12416622745) (lf 12416622745)) (lf 1108004270018969750) (lf 3391835)) (node (node (lf 32437673631771) (lf 7822257255745224917044) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564861) (lf 891795194289471510) (lf 1564861) (lf 1564861)) (lf 1777825) (lf 900809545872900120)) (node (node (lf 1351843) (lf 16375881844) (lf 1351843) (lf 1351843)) (node (lf 113813212455051) (lf 13153894450) (lf 113813212455051) (lf 113813212455051)) (lf 111225898279994892218925104) (lf 92369916493864)) (node (node (lf 7583703085) (lf 9224263826554996965388) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 8560199086184591867974) (lf 14027432137) (lf 14027432137)) (lf 68727329366077) (lf 1116994973108994106))) (node (node (node (lf 10035389090458612408332) (lf 8043600157037493141532) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 138001528610971) (lf 14093533204) (lf 138001528610971) (lf 138001528610971)) (lf 14564384921) (lf 3473785)) (node (node (lf 8043618172539944263826) (lf 10805673996) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 46734412161093) (lf 107762474844186) (lf 46734412161093) (lf 46734412161093)) (lf 135255501365446) (lf 810737553593761820)) (node (node (lf 128105521160357) (lf 8707502790911056789516) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724082885) (lf 137452107808836) (lf 114912724082885) (lf 114912724082885)) (lf 68727329169461) (lf 810743601377476654)) (node (node (lf 3892740147) (lf 7748326143371455447054) (lf 3892740147) (lf 3892740147)) (lf 8929188018558074372242) (lf 3482023) (lf 963882481382768716))))) (node (node (node (node (node (lf 1335435) (lf 112161125793868) (lf 1335435) (lf 1335435)) (node (lf 64325524299827) (lf 7453223274187839537166) (lf 64325524299827) (lf 64325524299827)) (lf 64327403610195) (lf 3440913)) (node (node (lf 14026940559) (lf 837755300919853084) (lf 14026940559) (lf 14026940559)) (node (lf 137451705688218) (lf 16778215444) (lf 137451705688218) (lf 137451705688218)) (lf 14564270233) (lf 3416479)) (node (node (lf 15944730714125) (lf 693632416597884942) (lf 15944730714125) (lf 15944730714125)) (node (lf 954875284611965122) (lf 129752707727386) (lf 954875284611965122) (lf 954875284611965122)) (lf 66527500509225) (lf 918823944650850332)) (node (node (lf 3959808045) (lf 9395404812) (lf 3959808045) (lf 3959808045)) (node (lf 130305886871693) (lf 134153707094086) (lf 130305886871693) (lf 130305886871693)) (lf 136905641074869) (lf 927837191689322542))) (node (node (node (lf 13423149200) (lf 1080981569252753494) (lf 13423149200) (lf 13423149200)) (node (lf 65424767508503) (lf 1044913185855258638) (lf 65424767508503) (lf 65424767508503)) (lf 1761367) (lf 3408159)) (node (node (lf 1237015) (lf 8043564129339985739806) (lf 1237015) (lf 1237015)) (node (lf 12685058205) (lf 1098993765584617492) (lf 12685058205) (lf 12685058205)) (lf 138003407855771) (lf 819744752043212816)) (node (node (lf 17044242358287) (lf 882794047717539862) (lf 17044242358287) (lf 17044242358287)) (node (lf 1646665) (lf 107763145932836) (lf 1646665) (lf 1646665)) (lf 1117024664621220008) (lf 878304192522305566)) (node (node (lf 103915460010125) (lf 8707556834106585333772) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232104534031) (lf 135255500439656) (lf 52232104534031) (lf 52232104534031)) (lf 16577781943) (lf 963869287243235380))) (node (node (node (lf 112711552835723) (lf 5829873772398985314328) (lf 112711552835723) (lf 112711552835723)) (node (lf 3825655833) (lf 82466727706644) (lf 3825655833) (lf 3825655833)) (lf 135804250415315) (lf 3506497)) (node (node (lf 963870386419851410) (lf 8043699237328807100446) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564855) (lf 9076536757075279380502) (lf 1564855) (lf 1564855)) (lf 8389369885) (lf 734172511369134104)) (node (node (lf 855771900802187406) (lf 882795697723179044) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 15638012101) (lf 7748515306650433257508) (lf 15638012101) (lf 15638012101)) (lf 1080994218401956012) (lf 819747502097350696)) (node (node (lf 12752126127) (lf 129751768203276) (lf 12752126127) (lf 12752126127)) (node (lf 7583965263) (lf 1098987168514752562) (lf 7583965263) (lf 7583965263)) (lf 1121531563521933496) (lf 900827140340645946))) (node (node (node (lf 113810124972175) (lf 9150296715071022415900) (lf 113810124972175) (lf 113810124972175)) (node (lf 9150418326558640242840) (lf 882795691481792532) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 8120901719) (lf 3473761)) (node (node (lf 49481915793435) (lf 8043681238323460374586) (lf 49481915793435) (lf 49481915793435)) (node (lf 1548465) (lf 9002893895968383074326) (lf 1548465) (lf 1548465)) (lf 1892547) (lf 954870333587488792)) (node (node (lf 99517413531813) (lf 945864784204152902) (lf 99517413531813) (lf 99517413531813)) (node (lf 8634058123378647646346) (lf 15838576690) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1085497268139327664) (lf 837764099630121004)) (node (node (lf 11879702697) (lf 738668406630416398) (lf 11879702697) (lf 11879702697)) (lf 16174948497) (lf 114852675792886373586534460) (lf 927851485340483656)))) (node (node (node (node (lf 106663500726410) (lf 1080977171206242382) (lf 106663500726410) (lf 106663500726410)) (node (lf 64324987297813) (lf 9529868302) (lf 64324987297813) (lf 64324987297813)) (lf 64327135158341) (lf 3375385)) (node (node (lf 10403111059) (lf 918820094212669468) (lf 10403111059) (lf 10403111059)) (node (lf 4094124061) (lf 115454224252948) (lf 4094124061) (lf 4094124061)) (lf 51133398278219) (lf 3539325)) (node (node (lf 51129237069837) (lf 88520752545812) (lf 51129237069837) (lf 51129237069837)) (node (lf 1630279) (lf 882790193923768346) (lf 1630279) (lf 1630279)) (lf 65977744687144) (lf 963859940924637212)) (node (node (lf 1417261) (lf 1044912086343385100) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 127556905664586) (lf 130305886822541) (lf 130305886822541)) (lf 134706416484532) (lf 963865988708352046))) (node (node (node (lf 10403029131) (lf 1117012565295038554) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407855638) (lf 8707745986390446866446) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 65426915254295) (lf 3522847)) (node (node (lf 47832447049751) (lf 6863008537417445982238) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341815) (lf 1126034055449444372) (lf 4228341815) (lf 4228341815)) (lf 137453652033690) (lf 900827137522073616)) (node (node (lf 52228882915343) (lf 1062938032812687382) (lf 52228882915343) (lf 52228882915343)) (node (lf 12101532535098593321030) (lf 127554355527716) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 1941613) (lf 927831144039825438)) (node (node (lf 846773498580074636) (lf 7231862344203410636812) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858300615) (lf 137454792163436) (lf 114912858300615) (lf 114912858300615)) (lf 66528440393833) (lf 98966986260532))) (node (node (node (lf 112711552966797) (lf 8043492068447412797464) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825541145) (lf 1098960780235292692) (lf 3825541145) (lf 3825541145)) (lf 135804250415255) (lf 3457353)) (node (node (lf 84628054252200188107210772) (lf 981871588507598878) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516157) (lf 111060741341206) (lf 516157) (lf 516157)) (lf 6376054863) (lf 878296495538143256)) (node (node (lf 270365) (lf 13154656324) (lf 270365) (lf 270365)) (node (lf 1663051) (lf 8707755005684329529380) (lf 1663051) (lf 1663051)) (lf 917582) (lf 927833893154439208)) (node (node (lf 1450033) (lf 882782497342373900) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 1044950569250865202) (lf 7583965257) (lf 7583965257)) (lf 2056315) (lf 927848738104918074))) (node (node (node (lf 927828394321764490) (lf 6862963500321660567580) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228341811) (lf 1062939679260966932) (lf 4228341811) (lf 4228341811)) (lf 5973385241) (lf 3457393)) (node (node (lf 120407194837147) (lf 981886981670387770) (lf 120407194837147) (lf 120407194837147)) (node (lf 1450145) (lf 9224470997635414523926) (lf 1450145) (lf 1450145)) (lf 1925283) (lf 89620399226904)) (node (node (lf 98967590576290) (lf 1108015261510713452) (lf 98967590576290) (lf 98967590576290)) (node (lf 59928551710789) (lf 108864805060676) (lf 59928551710789) (lf 59928551710789)) (lf 16846348531) (lf 954857689941966892)) (node (node (lf 11879686289) (lf 5682272792713718054926) (lf 11879686289) (lf 11879686289)) (lf 5772050515) (lf 2048190) (lf 1080973872671359048)))) (node (node (node (node (lf 303125) (lf 963886881576763476) (lf 303125) (lf 303125)) (node (lf 1098981675520925860) (lf 115458251046926) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 119311307530437) (lf 3490073)) (node (node (lf 1946361877) (lf 9150566931048665137180) (lf 1946361877) (lf 1946361877)) (node (lf 8389107765) (lf 137447141163028) (lf 8389107765) (lf 8389107765)) (lf 67626072694859) (lf 878287698908119056)) (node (node (lf 85837127663781805736280076) (lf 1318932) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5771952199) (lf 1062934181702942746) (lf 5771952199) (lf 5771952199)) (lf 136905372803273) (lf 89620667662364)) (node (node (lf 3020201997) (lf 82472767504396) (lf 3020201997) (lf 3020201997)) (node (lf 1062962225558880396) (lf 137452510462026) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8054038614) (lf 95668451377198))) (node (node (node (lf 13624369291) (lf 136350381604984) (lf 13624369291) (lf 13624369291)) (node (lf 104465954168982) (lf 9224263827654508593166) (lf 104465954168982) (lf 104465954168982)) (lf 65426781003799) (lf 3522857)) (node (node (lf 118207768879251) (lf 7600896314765679738910) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228309023) (lf 7305604289999667413014) (lf 4228309023) (lf 4228309023)) (lf 6241869901) (lf 954870333050617872)) (node (node (lf 86441664369572614550798350) (lf 891797393312587802) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 13490512069) (lf 137449960325156) (lf 13490512069) (lf 13490512069)) (lf 68726792233005) (lf 963877533244899358)) (node (node (lf 1062952877763625100) (lf 8707601870102859120652) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114363102478534) (lf 891820483057057842) (lf 114363102478534) (lf 114363102478534)) (lf 113643749955258445950943320) (lf 927841589735833654))) (node (node (node (lf 918828892453707914) (lf 963853891463200792) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416639145) (lf 10334978068) (lf 12416639145) (lf 12416639145)) (lf 135804116066455) (lf 3359063)) (node (node (lf 14564139161) (lf 954857687324721196) (lf 14564139161) (lf 14564139161)) (node (lf 499745) (lf 134150485868566) (lf 499745) (lf 499745)) (lf 1056857) (lf 819744752580083736)) (node (node (lf 1319069) (lf 13288611910) (lf 1319069) (lf 1319069)) (node (lf 6040420427) (lf 8707908128071660404772) (lf 6040420427) (lf 6040420427)) (lf 1974385) (lf 981877088682983464)) (node (node (lf 7583703087) (lf 1125976880844259340) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 1099008059235991602) (lf 14027448521) (lf 14027448521)) (lf 1130536563082215610) (lf 963877535123947578))) (node (node (node (lf 1187857) (lf 7822230220953321111580) (lf 1187857) (lf 1187857)) (node (lf 8254873627) (lf 13153894420) (lf 8254873627) (lf 8254873627)) (lf 14564384981) (lf 3408249)) (node (node (lf 120409073901723) (lf 693631310643806220) (lf 120409073901723) (lf 120409073901723)) (node (lf 1663171) (lf 9002749782979330211866) (lf 1663171) (lf 1663171)) (lf 16577798375) (lf 756694358065217564)) (node (node (lf 10920940896786848227364) (lf 78074720927756) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 59928551661581) (lf 129755526299716) (lf 59928551661581) (lf 59928551661581)) (lf 68727597867093) (lf 1080958479508570156)) (node (node (lf 16174686353) (lf 84671925010446) (lf 16174686353) (lf 16174686353)) (lf 118211795902611) (lf 1056881) (lf 927853684363739212)))) (node (node (node (node (lf 13490266257) (lf 1117009268907638868) (lf 13490266257) (lf 13490266257)) (node (lf 1098981675520925860) (lf 137448483930126) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 118761551708356) (lf 3440925)) (node (node (lf 46732801155093) (lf 6862963501421172195358) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107381) (lf 1126007667169984532) (lf 12685107381) (lf 12685107381)) (lf 104576584825608357357961242) (lf 878294295977984016)) (node (node (lf 103364831715482) (lf 129753177489428) (lf 103364831715482) (lf 103364831715482)) (node (lf 963883583378350274) (lf 9224263834251578359834) (lf 963883583378350274) (lf 963883583378350274)) (lf 1117024664621465800) (lf 783715955963707422)) (node (node (lf 59926403915789) (lf 693631311784656908) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465223) (lf 135254024044626) (lf 5436465223) (lf 5436465223)) (lf 16712130775) (lf 900818892459933748))) (node (node (node (lf 42334217707533) (lf 6862900443329807499280) (lf 42334217707533) (lf 42334217707533)) (node (lf 135252682399894) (lf 9003056021156922195982) (lf 135252682399894) (lf 135252682399894)) (lf 103367511432038939215151126) (lf 3375425)) (node (node (lf 819742003801809042) (lf 8855274911780210950174) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819325087) (lf 90170020102166) (lf 12819325087) (lf 12819325087)) (lf 8389369941) (lf 1080953530431176720)) (node (node (lf 105014032031887) (lf 1062938033081122842) (lf 105014032031887) (lf 105014032031887)) (node (lf 128107132035269) (lf 1044925280483164196) (lf 128107132035269) (lf 128107132035269)) (lf 68177036410924) (lf 89620801880094)) (node (node (lf 401455) (lf 108861046964236) (lf 401455) (lf 401455)) (node (lf 113813011087502) (lf 909835981346619442) (lf 113813011087502) (lf 113813011087502)) (lf 136905775554793) (lf 1116992774085738550))) (node (node (node (lf 43432789811215) (lf 7600770212876601507868) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622837) (lf 1098962979258581012) (lf 16711622837) (lf 16711622837)) (lf 1108003719927611542) (lf 3539291)) (node (node (lf 50029859676187) (lf 8855392017465150701620) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564857) (lf 1044917583901769750) (lf 1564857) (lf 1564857)) (lf 1712289) (lf 900827138058944536)) (node (node (lf 1351717) (lf 108856349179937) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 13288128562) (lf 129207314800843) (lf 129207314800843)) (lf 132507057856721) (lf 107213659013160)) (node (node (lf 3288670225) (lf 8707773006888699510796) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 8707773038774536716358) (lf 16174948557) (lf 16174948557)) (lf 114852675792889672658419804) (lf 102265521143866))) (node (node (node (lf 9731956877) (lf 7896044218846057807900) (lf 9731956877) (lf 9731956877)) (node (lf 104466222637210) (lf 15570108436) (lf 104466222637210) (lf 104466222637210)) (lf 14564368585) (lf 3506553)) (node (node (lf 8043618172539944263818) (lf 9396297740) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5167980613) (lf 108861986488346) (lf 5167980613) (lf 5167980613)) (lf 1908841) (lf 819744752848519196)) (node (node (lf 15637749925) (lf 9002650696090946486284) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323595) (lf 111063962566726) (lf 130306155323595) (lf 130306155323595)) (lf 68177774944340) (lf 819750800632234030)) (node (node (lf 3892756531) (lf 8559982882616152113166) (lf 3892756531) (lf 3892756531)) (lf 8929206032956583854226) (lf 3514795) (lf 963882483530252364))))) (node (node (node (node (node (lf 1597579) (lf 112163273277516) (lf 1597579) (lf 1597579)) (node (lf 29140480991253) (lf 8560027918612425900046) (lf 29140480991253) (lf 29140480991253)) (lf 48933972369429) (lf 3457297)) (node (node (lf 14026940557) (lf 8043681221830785957916) (lf 14026940557) (lf 14026940557)) (node (lf 1548349) (lf 107756703334420) (lf 1548349) (lf 1548349)) (lf 16711884953) (lf 3441021)) (node (node (lf 33537051025429) (lf 10805690382) (lf 33537051025429) (lf 33537051025429)) (node (lf 112163609419970) (lf 134150754304026) (lf 112163609419970) (lf 112163609419970)) (lf 65978214719560) (lf 927831143905607708)) (node (node (lf 376876) (lf 76969169551372) (lf 376876) (lf 376876)) (node (lf 130306155323589) (lf 135253218738246) (lf 130306155323589) (lf 130306155323589)) (lf 136355885498580) (lf 927848737299611694))) (node (node (node (lf 13423149208) (lf 1117010366271782998) (lf 13423149208) (lf 13423149208)) (node (lf 34638307680279) (lf 1062927584633176078) (lf 34638307680279) (lf 34638307680279)) (lf 48934106587207) (lf 3440927)) (node (node (lf 30238650343447) (lf 6862999530218191224862) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992669) (lf 1099005860212703252) (lf 12684992669) (lf 12684992669)) (lf 138003407790235) (lf 878301992559493136)) (node (node (lf 34636696870935) (lf 891795194289332246) (lf 34636696870935) (lf 34636696870935)) (node (lf 57729259987013) (lf 108862657576996) (lf 57729259987013) (lf 57729259987013)) (lf 16846266603) (lf 900809546275553310)) (node (node (lf 130304812884133) (lf 9224065668171392303116) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302214671) (lf 137454523727976) (lf 5302214671) (lf 5302214671)) (lf 16577650871) (lf 981883685752750132))) (node (node (node (lf 95118293082253) (lf 6862891440528599253016) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639543) (lf 882787994900283412) (lf 8120639543) (lf 8120639543)) (lf 119311441748119) (lf 3522881)) (node (node (lf 1253401) (lf 8043744273325080887326) (lf 1253401) (lf 1253401)) (node (lf 12819226783) (lf 10066739222) (lf 12819226783) (lf 12819226783)) (lf 6376087639) (lf 734173610880778264)) (node (node (lf 855771900802154638) (lf 1062939679260966945) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 15638077641) (lf 8707745998485074772004) (lf 15638077641) (lf 15638077641)) (lf 130307833036972) (lf 900812295390167080)) (node (node (lf 11812593806) (lf 134149814779916) (lf 11812593806) (lf 11812593806)) (node (lf 5436465169) (lf 1126008766681628722) (lf 5436465169) (lf 5436465169)) (lf 1121531563521802424) (lf 918836589504331834))) (node (node (node (lf 113811198713999) (lf 711654511353249820) (lf 113811198713999) (lf 113811198713999)) (node (lf 1531963) (lf 891802890870751252) (lf 1531963) (lf 1531963)) (lf 5973401625) (lf 3490145)) (node (node (lf 49481915809819) (lf 8043699252721969889338) (lf 49481915809819) (lf 49481915809819)) (node (lf 1548449) (lf 8560181045397803286550) (lf 1548449) (lf 1548449)) (lf 1892515) (lf 963859940656201752)) (node (node (lf 810742502202319010) (lf 945866983227408458) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8634058124478159274122) (lf 16375513138) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577896691) (lf 900814494413422636)) (node (node (lf 11879702673) (lf 9529622542) (lf 11879702673) (lf 11879702673)) (lf 8855378520966094717072) (lf 16846348479) (lf 954873083104755784)))) (node (node (node (node (lf 172045) (lf 1117005968225271886) (lf 172045) (lf 172045)) (node (lf 134702591025317) (lf 107761669537806) (lf 134702591025317) (lf 134702591025317)) (lf 46734814781461) (lf 3408153)) (node (node (lf 14161207443) (lf 8043735265026314502172) (lf 14161207443) (lf 14161207443)) (node (lf 8389107771) (lf 127550328553492) (lf 8389107771) (lf 8389107771)) (lf 52232909905995) (lf 3383707)) (node (node (lf 85835946946058649289785356) (lf 90162369667092) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 47834058006599) (lf 891797393312727066) (lf 47834058006599) (lf 47834058006599)) (lf 136905372803303) (lf 963877533110681628)) (node (node (lf 3288703013) (lf 1062926485121302540) (lf 3288703013) (lf 3288703013)) (node (lf 1062963875027697860) (lf 129755928952906) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 136355885252788) (lf 981880387217866798))) (node (node (node (lf 13624254603) (lf 119857707188314) (lf 13624254603) (lf 13624254603)) (node (lf 11437512784544570728470) (lf 8560181040999756775438) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 65427317907539) (lf 3424553)) (node (node (lf 47281013456919) (lf 8043600158137004769310) (lf 47281013456919) (lf 47281013456919)) (node (lf 4228341807) (lf 1126035154961088532) (lf 4228341807) (lf 4228341807)) (lf 137453651968154) (lf 918823943845543952)) (node (node (lf 52231030431771) (lf 1098966829831716886) (lf 52231030431771) (lf 52231030431771)) (node (lf 114912455614661) (lf 129753378816036) (lf 114912455614661) (lf 114912455614661)) (lf 68727060930637) (lf 927848736225869854)) (node (node (lf 1062952877965025444) (lf 7305649320498383061004) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 114912858300559) (lf 135256305746036) (lf 114912858300559) (lf 114912858300559)) (lf 66528440295513) (lf 837769597188259894))) (node (node (node (lf 774704907479523466) (lf 7600842268271616311320) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8120639529) (lf 1107967979624251412) (lf 8120639529) (lf 8120639529)) (lf 135804116164807) (lf 3539273)) (node (node (lf 10330573028833030774806) (lf 8043618178033072422952) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 516145) (lf 115458787917846) (lf 516145) (lf 516145)) (lf 6376054815) (lf 783715955561054232)) (node (node (lf 270361) (lf 13154394180) (lf 270361) (lf 270361)) (node (lf 50033081294923) (lf 9002902910864219226148) (lf 50033081294923) (lf 50033081294923)) (lf 917550) (lf 954855490918711336)) (node (node (lf 3288719405) (lf 945832893065084940) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 1062964968028782642) (lf 5436416017) (lf 5436416017)) (lf 68727731871803) (lf 954865386523361338))) (node (node (node (lf 927837190414786698) (lf 8043555121041219354652) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3959840795) (lf 1098968476816801812) (lf 3959840795) (lf 3959840795)) (lf 8120901705) (lf 3482023)) (node (node (lf 120407060603027) (lf 954875279510765644) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295642878112) (lf 90170288537626) (lf 855787295642878112) (lf 855787295642878112)) (lf 1990819) (lf 107212585271320)) (node (node (lf 1384489) (lf 1126029660020228204) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 111063828348996) (lf 42336231399437) (lf 42336231399437)) (lf 16577880275) (lf 954870334929666092)) (node (node (lf 16174686381) (lf 82472901722126) (lf 16174686381) (lf 16174686381)) (lf 6040485971) (lf 2015422) (lf 1117002669690388552)))) (node (node (node (node (lf 565269) (lf 981901277938794580) (lf 565269) (lf 565269)) (node (lf 134153036562613) (lf 127552879132686) (lf 134153036562613) (lf 134153036562613)) (lf 134704738771155) (lf 3522841)) (node (node (lf 29139004497941) (lf 981870488995971100) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009373) (lf 891820483057057812) (lf 4094009373) (lf 4094009373)) (lf 50033349713947) (lf 734173610343907344)) (node (node (lf 85837127663781805736230924) (lf 107762944606228) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5772001351) (lf 1098962979258777626) (lf 5772001351) (lf 5772001351)) (lf 136905372803241) (lf 107212853706780)) (node (node (lf 7315234853) (lf 7231799293808627335180) (lf 7315234853) (lf 7315234853)) (node (lf 1062963875027648652) (lf 127557442535506) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 65978684325942) (lf 107214061666350))) (node (node (node (lf 1155085) (lf 5829873768000938803216) (lf 1155085) (lf 1155085)) (node (lf 135252682408119) (lf 8560199055398266290190) (lf 135252682408119) (lf 135252682408119)) (lf 65427317907527) (lf 3359031)) (node (node (lf 100615985504407) (lf 7822257243650597011486) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243487) (lf 7453178242589612261398) (lf 4228243487) (lf 4228243487)) (lf 8389369947) (lf 963859940119330832)) (node (node (lf 86441664369572614550765582) (lf 945840589646340122) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14027399367) (lf 891802890870865956) (lf 14027399367) (lf 14027399367)) (lf 68177238007884) (lf 981874339568369694)) (node (node (lf 8707709976289488437388) (lf 9002749775282748817420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936862535504150670) (lf 909834881834975282) (lf 936862535504150670) (lf 936862535504150670)) (lf 113643749955258445950812216) (lf 954863187500105782))) (node (node (node (lf 918828892453732493) (lf 6346391615862070296604) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639129) (lf 84665750994964) (lf 12416639129) (lf 12416639129)) (lf 1108004270019068102) (lf 3424599)) (node (node (lf 972878685320454294) (lf 7600878309163263246382) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1056817) (lf 135249997512726) (lf 1056817) (lf 1056817)) (lf 106390194915959185433296928) (lf 837759151089598488)) (node (node (lf 1319065) (lf 13557309514) (lf 1319065) (lf 1319065)) (node (lf 6040436811) (lf 9003074047650059616292) (lf 6040436811) (lf 6040436811)) (lf 7584194665) (lf 1080956280485314600)) (node (node (lf 3288703017) (lf 8707745985290935238668) (lf 3288703017) (lf 3288703017)) (node (lf 16174948559) (lf 1126029657402867762) (lf 16174948559) (lf 16174948559)) (lf 68727732084845) (lf 981886984287633466))) (node (node (node (lf 82209907429036952849072140) (lf 8043591149838238384156) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 94905178124558541550665754) (lf 13288128532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14564384969) (lf 3424633)) (node (node (lf 6862900449933387776138) (lf 738667307118895116) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1728707) (lf 9224110711864247484442) (lf 1728707) (lf 1728707)) (lf 15638257863) (lf 774708756574732316)) (node (node (lf 11879653541) (lf 639588116256112652) (lf 11879653541) (lf 11879653541)) (node (lf 100344237589254090412032012) (lf 134153572876356) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68727597867061) (lf 1116987276527599660)) (node (node (lf 32439284441139) (lf 693632411296284686) (lf 32439284441139) (lf 32439284441139)) (lf 8929206034056162730178) (lf 3416479) (lf 954875282128011340)))) (node (node (node (node (lf 13490266265) (lf 116559172304980) (lf 13490266265) (lf 13490266265)) (node (lf 1499191) (lf 891790796242960398) (lf 1499191) (lf 1499191)) (lf 134154915848402) (lf 3473693)) (node (node (lf 5704491029) (lf 8043555122140730982430) (lf 5704491029) (lf 5704491029)) (node (lf 12685107373) (lf 945864778902454292) (lf 12685107373) (lf 12685107373)) (lf 104576584825608357357895706) (lf 774708755769425936)) (node (node (lf 846764701413228684) (lf 10066599958) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1035941177416278210) (lf 8560235090792355086362) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1117024664621465768) (lf 810737553727979550)) (node (node (lf 97318390243469) (lf 7305604284502109274124) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 137453047332946) (lf 5302214727) (lf 5302214727)) (lf 16712130743) (lf 918833290969448500))) (node (node (node (lf 42334217805837) (lf 8043492064049366286352) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515577) (lf 693636807732150292) (lf 1515577) (lf 1515577)) (lf 103367511405016791359471638) (lf 3408193)) (node (node (lf 963857191877664914) (lf 9150422816960100646942) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564859) (lf 738672805616582678) (lf 1564859) (lf 1564859)) (lf 6241820701) (lf 1116982327450206224)) (node (node (lf 105014031999119) (lf 11006148641) (lf 105014031999119) (lf 105014031999119)) (node (lf 14027399365) (lf 1062939679261081636) (lf 14027399365) (lf 14027399365)) (lf 132507057627309) (lf 774711505823563816)) (node (node (lf 516143) (lf 111060070252556) (lf 516143) (lf 516143)) (node (lf 1712209) (lf 945864778902454322) (lf 1712209) (lf 1712209)) (lf 136905775554777) (lf 100066497888310))) (node (node (node (lf 43433863553039) (lf 7895918118056491204636) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416524441) (lf 1125984577425457172) (lf 12416524441) (lf 12416524441)) (lf 1777753) (lf 3375457)) (node (node (lf 50031738724379) (lf 954862085371232308) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564849) (lf 1062931982679687190) (lf 1564849) (lf 1564849)) (lf 14497218720) (lf 918823944382414872)) (node (node (lf 29140078370853) (lf 115454224252961) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478226456770) (lf 13556596786) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 132506990739664) (lf 783720904101576748)) (node (node (lf 7583703081) (lf 8707809035685718540300) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 9224281872839343685702) (lf 14027432081) (lf 14027432081)) (lf 114852675792889672658419772) (lf 107214866972730))) (node (node (node (lf 97316511015053) (lf 8043618171436002656284) (lf 97316511015053) (lf 97316511015053)) (node (lf 137451705696443) (lf 15838576660) (lf 137451705696443) (lf 137451705696443)) (lf 16711885013) (lf 3539321)) (node (node (lf 8043618171440365453450) (lf 1062926485121409036) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5704851525) (lf 111061009776666) (lf 5704851525) (lf 5704851525)) (lf 66528037642313) (lf 837759151358033948)) (node (node (lf 15637815465) (lf 675616911396077580) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 115462009143366) (lf 114912724082829) (lf 114912724082829)) (lf 68177774944308) (lf 837765199141748782)) (node (node (lf 1482805) (lf 90169483231246) (lf 1482805) (lf 1482805)) (lf 8929206034056095482002) (lf 3547567) (lf 981896879892283468))))) (node (node (node (node (node (lf 1335443) (lf 954876381639639118) (lf 1335443) (lf 1335443)) (node (lf 64324987412517) (lf 8707601871202370748430) (lf 64324987412517) (lf 64324987412517)) (lf 64327672045651) (lf 3490065)) (node (node (lf 14027202705) (lf 7822338307344378200092) (lf 14027202705) (lf 14027202705)) (node (lf 4094124085) (lf 108856349179924) (lf 4094124085) (lf 4094124085)) (lf 9150562459341049888920) (lf 3473789)) (node (node (lf 51129237069845) (lf 891801246435426318) (lf 51129237069845) (lf 51129237069845)) (node (lf 116561655931074) (lf 135250265948186) (lf 116561655931074) (lf 116561655931074)) (lf 65978214719528) (lf 954852741669879836)) (node (node (lf 475180) (lf 882782497342128140) (lf 475180) (lf 475180)) (node (lf 114912724033677) (lf 137452242026566) (lf 114912724033677) (lf 114912724033677)) (lf 136355885498548) (lf 954858789453594670))) (node (node (node (lf 109962438312080) (lf 117658683932758) (lf 109962438312080) (lf 109962438312080)) (node (lf 65425170161715) (lf 1098956382189010958) (lf 65425170161715) (lf 65425170161715)) (lf 65426915254355) (lf 3473695)) (node (node (lf 47830836387863) (lf 7822230222052832739358) (lf 47830836387863) (lf 47830836387863)) (node (lf 851282596235411612) (lf 1099008059235991572) (lf 851282596235411612) (lf 851282596235411612)) (lf 137453652033738) (lf 837759150552727568)) (node (node (lf 52228882915351) (lf 909815645481811990) (lf 52228882915351) (lf 52228882915351)) (node (lf 57730333745221) (lf 111061680865316) (lf 57730333745221) (lf 57730333745221)) (lf 15906726091) (lf 900827138461597726)) (node (node (lf 130303739076749) (lf 90169349013516) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 134156257230956) (lf 6375989319) (lf 6375989319)) (lf 9150697582724241866934) (lf 1080962877555081268))) (node (node (node (lf 112710479126669) (lf 8043483061248158040088) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825639449) (lf 891795194289242132) (lf 3825639449) (lf 3825639449)) (lf 135804250415303) (lf 3547567)) (node (node (lf 10330428900450345598996) (lf 8855419026968287068190) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564847) (lf 107762206408726) (lf 1564847) (lf 1564847)) (lf 6376087631) (lf 756694357796782104)) (node (node (lf 1318945) (lf 1318962) (lf 1318945) (lf 1318945)) (node (lf 15638143177) (lf 9002893903664964468772) (lf 15638143177) (lf 15638143177)) (lf 131957301805228) (lf 900827139132686376)) (node (node (lf 104465417232526) (lf 135249326424076) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436448841) (lf 945866977925742642) (lf 5436448841) (lf 5436448841)) (lf 1121531562716496056) (lf 918841538850160698))) (node (node (node (lf 113811198828687) (lf 6862945485923151052828) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094124083) (lf 909817289648668692) (lf 4094124083) (lf 4094124083)) (lf 5973385289) (lf 3514795)) (node (node (lf 87421711769747) (lf 8855419042361449857082) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515697) (lf 9224263832052555104278) (lf 1515697) (lf 1515697)) (lf 1990891) (lf 1080953530968047640)) (node (node (lf 94569275629730) (lf 1098993768604794962) (lf 94569275629730) (lf 94569275629730)) (node (lf 1679437) (lf 16509747250) (lf 1679437) (lf 1679437)) (lf 16846332147) (lf 918828892922937388)) (node (node (lf 16174686383) (lf 78068681179150) (lf 16174686383) (lf 16174686383)) (lf 1728595) (lf 2048246) (lf 963880282359513160)))) (node (node (node (node (lf 303117) (lf 113260637421646) (lf 303117) (lf 303117)) (node (lf 134702859460773) (lf 108861181181966) (lf 134702859460773) (lf 134702859460773)) (lf 64327135158293) (lf 3424537)) (node (node (lf 14161240211) (lf 954848891231698972) (lf 14161240211) (lf 14161240211)) (node (lf 4094074925) (lf 129749620244500) (lf 4094074925) (lf 4094074925)) (lf 52232909905947) (lf 878285499884830736)) (node (node (lf 85837127537679366701088780) (lf 90170758299668) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 47284235075655) (lf 909811792090644506) (lf 47284235075655) (lf 47284235075655)) (lf 136904835915977) (lf 1080953531236483100)) (node (node (lf 7315267629) (lf 1098955282677137420) (lf 7315267629) (lf 7315267629)) (node (lf 936861435992506508) (lf 134153975529546) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023543) (lf 1080959579020197934))) (node (node (node (lf 10403045515) (lf 1117024659922944112) (lf 10403045515) (lf 10403045515)) (node (lf 135802102669463) (lf 8707754993589701623822) (lf 135802102669463) (lf 135802102669463)) (lf 65426781003847) (lf 3457321)) (node (node (lf 47282624118807) (lf 7379535385880762466334) (lf 47282624118807) (lf 47282624118807)) (node (lf 4228341791) (lf 84672461881366) (lf 4228341791) (lf 4228341791)) (lf 1126020317460381850) (lf 927831143100301328)) (node (node (lf 86440483642843358226989070) (lf 10805788698) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 119310502125765) (lf 134151425392676) (lf 119310502125765) (lf 119310502125765)) (lf 68727060930605) (lf 954852741804097566)) (node (node (lf 1062946280693858444) (lf 7453223273088327909388) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912858267791) (lf 137455329034356) (lf 114912858267791) (lf 114912858267791)) (lf 66528440295481) (lf 900819991971561526))) (node (node (node (lf 918820095555379338) (lf 6862999526919656341528) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8120639513) (lf 1125982378402168852) (lf 8120639513) (lf 8120639513)) (lf 118211661586583) (lf 3391821)) (node (node (lf 10330573028833030774804) (lf 7822230229749414133804) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 499769) (lf 127553416003606) (lf 499769) (lf 499769)) (lf 6375989279) (lf 878297595049787416)) (node (node (lf 270353) (lf 13288128545) (lf 270353) (lf 270353)) (node (lf 49483258363979) (lf 8707773020082839044132) (lf 49483258363979) (lf 49483258363979)) (lf 7516831790) (lf 954870334661230632)) (node (node (lf 3288719401) (lf 1062926485121548300) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 1126015363751493682) (lf 7583965201) (lf 7583965201)) (lf 8255127610) (lf 954870335869190202))) (node (node (node (lf 927837191354318991) (lf 774704906136551452) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8254873651) (lf 1125990074983677972) (lf 8254873651) (lf 8254873651)) (lf 5973286937) (lf 3506545)) (node (node (lf 120409073885339) (lf 88520081440780) (lf 120409073885339) (lf 120409073885339)) (node (lf 1614019) (lf 738675004639838234) (lf 1614019) (lf 1614019)) (lf 1597603) (lf 734173611149213724)) (node (node (lf 1333096279248805924) (lf 5682236762817187397644) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 59929625469003) (lf 115461874925636) (lf 59929625469003) (lf 59929625469003)) (lf 16846315731) (lf 963864889196724268)) (node (node (lf 11879653521) (lf 675618012786769934) (lf 11879653521) (lf 11879653521)) (lf 6040502355) (lf 1056893) (lf 109962102538312)))) (node (node (node (node (lf 565285) (lf 1080980469741125716) (lf 565285) (lf 565285)) (node (lf 134152768102564) (lf 129751902421006) (lf 134152768102564) (lf 134152768102564)) (lf 134704470319301) (lf 3375389)) (node (node (lf 46731190542357) (lf 6862945487022662680606) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107757) (lf 945863679390810132) (lf 8389107757) (lf 8389107757)) (lf 67626072694811) (lf 878288798419763216)) (node (node (lf 103914386186381) (lf 115459526115348) (lf 103914386186381) (lf 103914386186381)) (node (lf 127007486189767) (lf 9224254827052323602458) (lf 127007486189767) (lf 127007486189767)) (lf 132506789159081) (lf 756694358199435294)) (node (node (lf 7315365933) (lf 6051225687487578062860) (lf 7315365933) (lf 7315365933)) (node (lf 1695823) (lf 129756465823826) (lf 1695823) (lf 1695823)) (lf 7986659382) (lf 819754099167117364))) (node (node (node (lf 24740957921293) (lf 6862891436130552741904) (lf 24740957921293) (lf 24740957921293)) (node (lf 135252279746710) (lf 8707773007988211138574) (lf 135252279746710) (lf 135252279746710)) (lf 65427317907479) (lf 3424567)) (node (node (lf 118208171548823) (lf 7896044219945569435678) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325111) (lf 8707556839604143472662) (lf 12819325111) (lf 12819325111)) (lf 6241869853) (lf 963877532305375248)) (node (node (lf 87421577519247) (lf 945844442769276954) (lf 87421577519247) (lf 87421577519247)) (node (lf 14564270279) (lf 909817289648783396) (lf 14564270279) (lf 14564270279)) (lf 68177238007852) (lf 1080953531370700830)) (node (node (lf 1433647) (lf 9395650572) (lf 1433647) (lf 1433647)) (node (lf 114363102478478) (lf 945863679390810162) (lf 114363102478478) (lf 114363102478478)) (lf 113643749955258445145505848) (lf 963870386754863158))) (node (node (node (lf 1171471) (lf 6862900449926877265948) (lf 1171471) (lf 1171471)) (node (lf 12416622761) (lf 891797393312530452) (lf 12416622761) (lf 12416622761)) (lf 972895731106496662) (lf 3359067)) (node (node (lf 1269787) (lf 8043618181331607306286) (lf 1269787) (lf 1269787)) (node (lf 96718788214909369626001440) (lf 137449020801046) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1777873) (lf 878304192119652376)) (node (node (lf 1319057) (lf 14094180434) (lf 1319057) (lf 1319057)) (node (lf 120410416455883) (lf 9224434976534976888868) (lf 120410416455883) (lf 120410416455883)) (lf 62129722695729) (lf 1116985077504344104)) (node (node (lf 3288702993) (lf 8707754992490189996044) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 7748524331441874059332) (lf 14027448465) (lf 14027448465)) (lf 68727329366109) (lf 1080966176089964602))) (node (node (node (lf 10035389090458612408334) (lf 6863008536317934354460) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 138001394393243) (lf 13556596756) (lf 138001394393243) (lf 138001394393243)) (lf 16711885015) (lf 3449251)) (node (node (lf 8043492070650799079562) (lf 9395511308) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 10335174682) (lf 1613893) (lf 1613893)) (lf 16577781959) (lf 783715955829489692)) (node (node (lf 12416524453) (lf 8559928838321111941132) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114897932) (lf 135253084520516) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 66528305913909) (lf 94568939749420)) (node (node (lf 3624304691) (lf 7305604285601620901902) (lf 3624304691) (lf 3624304691)) (lf 8043744303020015894674) (lf 3449251) (lf 954875284275494988)))) (node (node (node (node (lf 11275534480) (lf 116561319788628) (lf 11275534480) (lf 11275534480)) (node (lf 31339772796951) (lf 909805195020877838) (lf 31339772796951) (lf 31339772796951)) (lf 134154714497220) (lf 3490077)) (node (node (lf 46732801187861) (lf 6715398556030482104350) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107357) (lf 1098987168514752532) (lf 12685107357) (lf 12685107357)) (lf 138003407855819) (lf 783715955024183312)) (node (node (lf 103364831715468) (lf 10805755926) (lf 103364831715468) (lf 103364831715468)) (node (lf 1035945575462789314) (lf 9224434971037418749978) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1080992019110232232) (lf 819744752982736926)) (node (node (lf 130304007577765) (lf 7748326142271943819276) (lf 130304007577765) (lf 130304007577765)) (node (lf 43435743043599) (lf 129757942218856) (lf 43435743043599) (lf 43435743043599)) (lf 16577880279) (lf 927840490224205876))) (node (node (node (lf 95117487743115) (lf 8043618164838932889616) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825655861) (lf 738672804676943892) (lf 3825655861) (lf 3825655861)) (lf 103367511432038939215052822) (lf 3440961)) (node (node (lf 963870386017198226) (lf 837756400431480862) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819292335) (lf 7305649325995941199894) (lf 12819292335) (lf 12819292335)) (lf 8389369933) (lf 89619862355984)) (node (node (lf 720663361889681550) (lf 11007172644) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 128107668906181) (lf 1125990074983792676) (lf 128107668906181) (lf 128107668906181)) (lf 131957302051020) (lf 783718705078321192)) (node (node (lf 385039) (lf 115458116829196) (lf 385039) (lf 385039)) (node (lf 5436465229) (lf 1044943972181000242) (lf 5436465229) (lf 5436465229)) (lf 136905775456473) (lf 107214598537270))) (node (node (node (lf 43433863667727) (lf 8043492070646436053020) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622825) (lf 11006148628) (lf 16711622825) (lf 16711622825)) (lf 5973401685) (lf 3408225)) (node (node (lf 50031738740763) (lf 963869284625989684) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564833) (lf 1098960780235522070) (lf 1564833) (lf 1564833)) (lf 1925351) (lf 927831143637172248)) (node (node (lf 3020234789) (lf 115457378631730) (lf 3020234789) (lf 3020234789)) (node (lf 8043708269824413548682) (lf 14093533234) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132506990543024) (lf 810742501865848876)) (node (node (lf 7583703057) (lf 9003074034455920082956) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 9224434995226674561094) (lf 16174948553) (lf 16174948553)) (lf 114852675792889672658288700) (lf 918844286085726280))) (node (node (node (lf 114908697059469) (lf 8855274910680699322396) (lf 114908697059469) (lf 114908697059469)) (node (lf 1126004373065261210) (lf 16375513108) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 14564368537) (lf 3375485)) (node (node (lf 8043618172539877081226) (lf 725162012908371982) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5704884293) (lf 115459056353306) (lf 5704884293) (lf 5704884293)) (lf 66528037642281) (lf 878304192388087836)) (node (node (lf 15637881001) (lf 693631310173995020) (lf 15637881001) (lf 15637881001)) (node (lf 130305886871749) (lf 127556637229126) (lf 130305886871749) (lf 130305886871749)) (lf 65978550091828) (lf 900815593925050414)) (node (node (lf 31339638579221) (lf 738668407570071566) (lf 31339638579221) (lf 31339638579221)) (lf 1744981) (lf 3375377) (lf 1080976071694614604))))))
set_option maxRecDepth 524288 in
private def p24530 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x155e2ab818f0a71319e57d8953092a09b41a9835501ca06241b782b518cd33d66698c47036e09940c44cf383f2061c0fe818b02d533c600a8b6a99df16ac2bd852d0a0933b6178815918ed33ae1a88cbb864632c61b38304993f056461a40a1814207da649c2f118ed32461b8835098ff004c53a4c6b892a0fba18ac39f06291936237864c8937052424d4c698bde31fa627c5ef189d31462358c9e8beb12f42fa4c1582963242346c5f1192518ae1e3862a8d0712e465846778bde32ea336c5f118a119a62f98c6a8ccf052c634466384ae30522dcc5f10b7116de2f885b68b6717c42d941138296044a088c14b022104360a5810c821f052c0874115829604522dac5f10b6917762f785dc80f3053c03c4075829e01d22acc5f30ab1033e0a680ce8193053406440cb829a032a063c14d018d03360a680cc8bbf17bc2ef45db8bde176a2f0c5ef0bc118a633386288ca319b432846558cee1952324c6770c9118de33b86368cb31a0c32c464f8d06193a31cc6830c71195e346865689ab19a426a46618cc6135232fc66109a9197632f84d48c87197426a42d78c860b5a320c64105ad33161778be6826305240984133829204ca097c149025d01de0a78076826b052409a4cc38796331265fc157198532ae0ab8cbe995305546544c9b85e632aa2f1c2930bc531760a78c9a98a717cc6294c1984ae3062182c2ef060902260ab80888233054c08c411d82a604721b0c2f306c105160a88144828305440a0430985de0c221fcc2f507f10fde17a83f687eb0bd41fa430385de0c0a18fc2f1063d0c6e178831a863b0bc418e43fb85ea0fea1fec2f507f90d76179835c86cb0bcc1b240d582aa03521afc2f306bd0d8e179836282cf05640b34be5811a2f920b2c15902c905ae0ac816a827f054409f414382a2050a33ac2ef18b902e60aa80b88c5b19dc316464585ae135433a864499d312541aa463b8c760b5a323c2d70c8e1912673c13700d53396014807b00a1311e0458137188d338e03d806a99a700bc66941c996fe15545c041c5838a0b740e44ce188620c5266fc56f09e1337621c831499b712241f74cd989320d5266bc49707dd3356272800a99a704dc0384cd188460c52667c48906a9333602780e700d1332e0df886e99930e941aa4cc789320d4a326c0cf065618563268614998b17cc0ee85010ab1330e0f5808899830f6426e4cbf87c2022208fc153023d32f60f581b099770a642f04cb98c42182a05cc0b904aa32a265bc475196b0f4c26e4cb38a2614540114cb185f20f1c1bb4c6782920efc02f865b89aa319c09a462b88ce0be4194449b8262126c32d862a995f052c14a80370229178e2f784bb0af2178a656c20704162a1a302c4d50c0a032a655c02d06bd32a623c80d4994f02040ba8022994b09340b94ca3870200b4027464d8c8e1932650c08f18e9327e04b84bd18c9327633786078cce181a64dc1df079e01d264cc56509e613c264bc44f0179325617883330609324e0a6824f08e2032c63685b89923130c14c85e30222323e344861f8cce187a646c56509e1322e199802499130c041ca45fd8bfa18aa643c273030d32161788333060d320e19980208beb11a40a5824f012e17d2640c4c30c33052c2fac1110c3217d430680ce98ff0a6426185df189a16d262bc02f18ad31f60a684c3012a31a263dc16f18f31844317c66d0c5d31960a68c6498ef022c63ac02b001518fe16b80cd0c7e183e33b860e98e718fc16b4c3f987e0b5a638c14d019e01e4637c60f0cee180a31ac68d0c691996332811298db19ec309c6670c2531ae0e9855898d30a6408a4c518aea3142633c6210cb9181630786770cc117e62fc86048cb717f432d46218d1a1882632c0cf18b60452631c42307d53186276858698bf146c0c0403f807e002a0b4c15902d131761a183048c1317f43044c5b8c321a0c306466b8bf219aa33cc6790c9719b4325421b82b6086a319c5fd0c6531660b181ac98af022c0054c558066002a021c0430015314e0ef83cf0ab1314614985e2989f0a6426185b90bc6313633986818d061a02625c5f90c5e05ca624c5fd0c29311e01780fe988b023c621c02f001521be0c5818490d721ac146828910dd21ae43582971105310616b85b7187f17dc31f432185e20c8261ec02b00a130ee151811b82a6046a076c2a302a603b408d4c3982a6137261bc2e705b6070261ac56709e103ee23d841c81f303ec00080f8985b0bbc1e98c2d09ba0d5c23d8308986708a44db463d8c7a0b5a618c5550a9d30b61e98c2d09b930be1778306985b0cbc1da4c2b85e2002a614c02b0099309e13781fa8ceb17f433445f78bee19d2332c4d50c321a0c32f45fb8bf6199426a4c258a4a1512611c5190b9130862928542983f07a4150816303553076294838c983715ac2784c1982c6305e1508212982b0a840f482ec982714942784c11873e0c42607c91305d930363418618981717bc2f985368ca71a343294c09872e0d52603c39f06a930161918310980710bc18a4c0188160fb25ffc2f307020c225fec10301c52fee21183ee97f310bc1f74bf78af20fb25fac20703f12fce10481f897e300a40364bef873a0d525f6c36b06a52fae13681fa97d300a403d806c89d313ac2748be78052002a5f2c4e909ce113c1fe4be380f60e425f0c39d0629) (ReplayFast.packedGroup 6 0x355c1f5842f084e10cc57289251a4924062aa854a91e723cc480822319f236e40cc8dbb12ef25dc01789a091e724041118cf905ee302c0c28d4d06ce0dc418483ff1206267c4d088f31aae0fac21784271a49240e0c28d4d06e236e401789729203088c67c8db90b9600ac01489f91202240c4fd8d570aaa36ec0c385390a6e099c1b3836f06d233bc18485df07fe1a241f584270bf536ee0c5816b1ab207f40c181f89b730e946dbc1bf1b6b0c3c0c24db382f60ce42748167063a07b46b34db18332061a6d7c2bb04f536a62b78da89b5b128c0478d709a3b062c68e416582ca36ae17182e7042936a617a8da782b213c2650c2f51941311617a8c449b4b0a840f082ec9b47005453c4da18316367e0bd81669b3b159c2e94d9b89b6054c0ab838d009d36662058a7e9b2f0dc41b589b89b2b11fc06a4d9383da157a6c8cbe9137d363e0bd81689a1310bc6844d8595f200545294d7796b208a45634d6f941a357600a89e49aa70f7401145d98bb2353e25a864497db12545f64d39885e0c4a653c4f5067213a4653855f07aa0c72696c35107d60e5c211831a997f32fc5b5417982f233761068168997f005453a4cb187ba32fa49fc15906e20dac4dc8be7141913a60bd83390a3d0c3e1a885310a9d088e49f8223061e2c946bb84e897e30e5c19084230b2d24fe187893f06a20e5c5f88d59199e2caa5f8c351074a0e5c0db8d4d13fa06645f489a6927f24fc187836b164524fe187893f17e20d446ac83971a722caa5f8c93f030a14c42a783a504460c3c4fe8d77196124fe111856f061e06dc0df89fd127e35dc658835106a635341cb848903320fec4d3841317e201fc26e4cb1927e0dc44d38cc51b0a32c42098d9084470c3c1118b28999f13d46b7430f9aba363c0ca81851a9a0dc41b381bf036e061c6a7830f000e023c0468d2d199e0e7466e4ccf9aa609b45ad430f8b1e06540c2818704ca06546a683670cea13e418744e9873a0d542448d7108462f82187c56f032a35341b88367037e06dc187855509d20e742a544e9941e26ec5f484e9072e333c2e9430f96fe270450a839d09d20c3c1824d799af22c026c8c32d09b935ce5be839d19ba2b340458d729b1f06540c28d4d06d6088c5b78195030a06fc0c382231a9e36361328a1316fa0e7466e835516be2b34244826d188e2bfa6a7c195030a353c6a64d8b8ade0fe422084dc838f0afc0e34d89858617b26c1cd83009d361e1cf8cea952f004c54b4d858ade001c617830907f208ee23a8cc0846f08ec16d823699d733ac1884d83854a06b26bbc08f011a35dc57641fb845207ea6bbcabb16422fae1148bea861f0c8c1878355084635da6c0c417185d126e264849a9aef12246bb4d7f802627926bec51f0a36097c2e24d778ade0bd46bb4d7b802629e26bcc26d16c135de6b8800709e135d620b83089ae72bfc1368b5e9ae315bc1fe4d6f86720c7203ec07d009935b6191831c9ad707f40fb4d69873a0d426b3c3d50abd35962aa8508987330e407b4d63840a07e26b0c2291a61357e1a18c2e99eb13d4194c339063d088e19485cb1abe24f44a08b2306d635041d0839919ea0d4c55d848b08660fac200840b0cbe17ec2fb86891ac215542cb8593044616e26b0c5390a6a065c2ef4d5f865235760ca81851a9a0dac6adc01314e535662aa854c9aab0cb418e4d3989ea0cc418e4d27805e334c09b806907ae0eca68fc1bf03090ca668f8329164a10bc1ce8ceb1aa10ca668f8d2706160bdc1948b2b09ea34e2194cd57128224f42aa8d4b1aaa3494325818f032e0d441a9839909160ca26abc48d07420d526aac5ad0a0a119c1f54d278616250449e82f70846109c219842d1576349c595864b19e9349e27a8d268c9715546928d4b031e065c3254cf586a20d4c1cb83a5091212544fe8cf515d9192e1b7864a9a9706f42a64d258aaa061c0c285370a720ab40dd84bf051a192e1b483298c8a19842d7864b0652141268fcd2509d6347c6a54c67830a10bc2138433085a06fc5078ac905de319a6a5c195030a06dc0df8d4b18d635341b3837117c2354e5078afb137600bc03d8ccd1989352e2178c7e9a3f349426f8d4b1a3d35461ce830e9a4b349468f4d3986620c741cb8d389a3f06540c28d1f1a9b0d442a485389a4b0654177842f084e10cc2168d4d09c213940c28d251a9e2b240df8a0f18cf315c6338b5a9a9f0d9c64a4d25832a34926a6c42f18fe352e2118d4986660c7a6a3c01514bd351600b8b6a8c5318a416b4d2786620c7a684cd091a4d350e1a683ee9a830dac1a84d3f985e34f623984dc9a7711dc2e24d3986a20d9c68a83029a6f31fc5924d35801e26ea699c49515f134c610381f69a5f08d412a80bc9a5b2b141368aae9a570c8c694c3ff185d349e68a8c2e9a4b349424483529a4b061c13285d29a4712541a983ed1a430d9c1ff83089a3f0d9c68a83089a37062c68d8d1d82da059a68dc3670a620c14191850899df0d9c184830507fe0c8c6774d198b5615fa68bc39f06a134561ff83ea9a2712541a94d0d84ee3432688c39706a1343e10481f69a1b09e41764d0b8ce61a042ef4d0986460c4a683c1fd0b11341600a8a609a07102c2078a629a032d1c2068a6c95cb10bc2198ae499ff0d542118397064133f620783ea99f70bbc61a4cf984da33ca67bc29d0361)) (q (ReplayFast.packedGroup 6 0x15761ea855c97770e0c0d38050943b28741d283a9177537661648142943f15d456f4a1d943a0e7450f4dd783ca01940444dd58ba217a26e9c2c70bd9374616185e8860f137423a8473060d32d6184830508f632d26e7c31d04760c826e6c5d50b01372e24983ec9b9305dc0b34dc782ee05a26e2c0310a4e0d842a0837b0ac1370e1ef85609b83059c15081689b7f0a6c0b54dbd87a20eda6ddc49306a936ce24f8d708b4b16942f64da1865e13726c8c1e9053a0bb2653c4f7194d363626f85450a8235e61ed85609aef0f7c2ae4d7389be0ccc64a8c2f063e0c741e88d3c9ab3127c1b14d57805201ec6728d51809e353e152811a9a9711dc2e34d43811a11442b683f89847097c6114d33812a11940654d27855608fc31e4d25898600f42998113191e178268ec0b501a9346e12485750b6933be16185a50bd113a61bf84e899cf11d424180be99a7121406a4ca788a60c8264fcc5b01951476272851c85070e2c182428184de09cc52a421985020b64141421784320b8410b4c9d81a22fc2635c0490045319e06d888298a709bc0fc4c0b8aaa14262848d1d0a71300e0cc81c891cb0e0433a48c38eb21d54297873c913b103c1f6489b884633f2444c88911860364472485590aa227406e889a97f70fc42544bf180f600825e5c07b009d2c760898c5d0bf218721f9c3f308390d3e58e834e977f0d5458ec39717f60c82572c28d0c892a860178ce69443114c11a48eb91d6036444a49fb84de06224fcc44f07f926862fb865e92ef06fc0c4495f806612841b1495d805a002a4adc02d07020d824a9c42f07d516561148594929f0a64332c0390cc924fe20e8c2e926b047c07a493382960a5401e8664925317e4313492581aa0082481c18100452406192831091e701ec026464b8d0219722d7cc53193a31722d6c49307dd164e1ce831086ef193c1bb454d8a4a327a29ac527005a0e0c1b044e98a4e0d821d0c03100150c3e15281b08393155429c418f8ade128c04783fa81c3088c0e48db9031e03846a0839d0a56284c6538b7c81c3063c0708b6e832f13d4274418f831e35041ce8015039229d41cb8cce831f03841d08185061e0e745b583a1030a0c3c1cb81c901c213d41908423030a0c3c1cc8189032e063c6ab8d4306a6122c2a685f30b2e164c155824507d611a44a48644874336e40e480e1044606dc50683a1072e0e745b584f517e20c842118c6b15f2334c6bb43a18742300c5b543a18a560dbe27a8db2839303840e48db916de35041cb836f1ab20054550436f86d606dc6a68a1303323642198c0151309072607081c906620e746c28d57092a31ac1a9842706d625244a6864b16e10cc66a08d3306a907260e480e1064f2d64135c01514e10726070826b1aae14ac1d0816d06620e741cc8b7f16d6253c4a981c906de3594283836b0a6a352c0c78197064e16bc6a783528663355c6018330874336e4111834b02ce05a40c581fd030a07dc0db8d4d06d628346938d7684d70384135816d05e20c2c6ab8db904460cc41b7818b033205ac0fe81f703f208a40c183a1011635dc29bc01514810e8606b8159001600ac6ac897686df355c0c28c0b1a9a0dac1a6894916e20fbc213864a866335041a88949129a2dc42aa8d650a0e11b4325426b85e236e4070822302ce05a40c581fd030a07dc6a6836b127e022c6bb416f92520bb2070c22301c205bc6d08159030e06146a6836706120c141ff83311ae6319c1f5416f81c236e411182ef02b2002c0b7826b03320dbc4df802914250dbe6918999005227ca135c15905de002c0b78db9030e06146a68367060a0c8c1988d8d18ce348c6a88afa82df36e4015802f02de06644b9416f830a35341b8897281c3088c13588f302de062c0c7819702ce05b41b78537172a155468d85071ab2352c29a835106a617c42d785ad030612d41d083990c8a05240a580e1126914de1778d231aae24041a88353073a0e642458b110aaa35942838d4b064617c42d785ad060e19141ff8d2d12650dbe0c5816702da065c0c7808b06de257c5e5895d0aaa346c2838d4b0a6a0d441a985af0b5a12d41d083990c890dbe0c5816702da065c0c782ef1aae0dbc2aa8d651a36141c6a5853506460d441a985f10b5e16b425a8307073a0e641ff86451a5a256a1b7c2ef15b610cc1f583ff060e0c8c6a88333177d05be479826b0446056c2e58187030a06f40dd8d4d06ce0dbc1828323120624045e585551aca33bc28285370b5e0a342ef86850c5a05ba480c36706120ffc69183ed069a2404588490386ce0c14191830907fe0dbc605808b12062f2c4ae855519de141429b85af051a27e2481c3eb07da10cc1a6890115b523ce1358db904460bbc0ac800b11e60664481892513ea348c5104903805600bc4ba48f384460564177800b04d606146a6837111e6240c492c0291336348c4e64903830a35346dc8a2106ce0c241ff8db91a460fb44fd834d120123ce015890284d7088c479826b031636ec0b581fd03f207dc1148d7902b20bbc005808b159d09ae111815905de23cc00585cb04d6022c492426b830a35341b3830506460c241ff836f0376061c1358267181633e44d08b1d126a155467785050a6e16bc4fcc5df0d0218f24d0c3ed069a24046bc499f88660faa492c1851a9a0d9c18483ff030e0bdc64a8d731816) (q (ReplayFast.packedGroup 6 0x51c26d82eb0bf6197426a86890c6230343048c49021622ec2b18e230a26225c45781db049621e2085c10502a2054c0848857096e055c41d88451c4e136417484db0aa6077c08585710b92171442484fb09e619dc296852f1162215409288b5024e22941238c7d10f200d464488ae824f05440ab883b0c6a0b9426d82eb036a0e540b183010a3d04960a8815310ae0b9417580970af2199c4528035036a056c0b18897049605ca085c15102a6215c6f888be8213054c08280db09b60bac084855f10fd0426084810501b6054c16f85ed0b1e042c4408125096a220a092c105108a11c4127815702a6036c41b83cf03be17cc08484c9028e0b9417589a10c8a13fc433884910d60a4c62c887082170b7c2f6815702a6036c41b83cf03be17cc264884505d205440a382e505d6055442f862f10ee030443d80a5048624ac232855502de16ec49685d9109104260ab8153020a036c41b8845059a04a409282b310ee21d442f887f11020f3c63741058436136c17581050c59041e68585b8820b055410d88510bae23a4238824f0c7a054c43e8157107e054445c814703be0f3c0858107020a0424638410b82aa21440ab883f02a222e4094812518dd041e09383cf03be191416b81070216181c3098c5d0246032a093c1df025a04ac09382d70c0e184c71245d78c7a086c0aa88510bae090c434463d8436136c17585f30c5b157c47345d78436221442585d702aa21440a9887d02ae20fc0a888b91c4e1364174814705ca0bac16b863d18e6181c41e86810c5a238c42388cd1072172447584fb0a26130c33b817311ce056c1e7852f00f2234401a81b4908f086c442884b0bae389c423488582a222e4159886990be2382425c153043621f40a888b9053223aa423c15510a2054c43e8157107e054445c84d9028e0b5c31e8681107a238c41c8c22907b184c303846f10f120e62b888eb0986177a2ebc157107e076c0ef88cd1c46239a10dc151108e175c06c821b08ca11c446288c90c5f0b7c301c59b0bd9086e0a885d701b2055c41e828b108e0ba40a382e5109622640ed824b10ea231c2f983cf10720aac456885f119213fc3178c7100f2025430188a90bee18b42dc8ca50ae2086a317c24b03b605440a982e505d600d401b810310aa033c0da861102b618bc65248398496076c16b88390c0e21a2425c1510bae0364423884b0486093c45688c910bf0b7c2ce85ec9097175c06c815110960ab471088a29097175c06c815702a220f426d82eb1096077c2af88c69097175c06c885f02ae054441e828b108e389c26c81470c8e31cc16b868b0c1e181c43c88c1110a232461185711096177c46548858bae03640a8884702ae20f40a3885f051631cc30782d70c0e21e44608885118e191c34585d705160364713815102a60b94175884b119619dc2ef85750a5e22a462c8854910b136c17585170ac521e61e6886d819e21a6081807890bf05442f985f1118e388c46445d782a6175c44a483983b637cc0674635806a01e22ebc15102a6217c15781571072211c26d828d0c6a224c2eb84fb10da11c412785ef028e0b7c323867d10f1175e127847110d217bc0a981571072051c26d82eb05be158c44881df0c8e0b5c33e86070c26175c43cc8790b6d175e345815305d6136c2b188911c4e054427e88850bae17742f085ab0ae612fc4b5888d111215ac1808c1d0ba5175e0a982eb09b6158c448867d02ae20e41e78471049e17bc0a8885f028e175c26a812b024e317400680ca8baf11c416f85d71bca21e62c785ec90d30b7c43485e890eb136c175855e90d317bc0a981571072051c26d858f10d213ec2db867d0c8e21b60eb81df10da364c44848698b1e389c4b685ef02a6055c41c814709b60bac2b189691122077c27f852f0c8e21a4436867d0b6a346c2b88c1910e918d616f85ed051a17bc0a8815310be0abc0ab8839108e051c26d82eb0b1e167443c80a50486157c44881df04da18ec31a822a9c4f0b7c2e585ea98cf197c32a843a917b055c0a8883b03be22ea440c15102a622f406d8880909305440a98c66908b05440a98155108a036c4244e2598ba040c065484b81b2130c465484782a2054c0aa884b01b2211a4d0c5f1049e11c44d085b69c47136c17585150ac5388617582df0385387e2fc86408c53029412186290269319e63388be9c3b10bc67e4d03834a13720d9c1b3147d34066818d00988713942718c429c370c941894e19837e153a70bc04b023d385620c84dc9c270dfc1b14e11863e0f4c1904e0f85420842706c36307a20d926cec5251b39382e1ea85609c1306bc3b34307985e0f641834e0789ce0ff2702c38106bd380e1e8856f1ae234f41fd4c05980a0c12510c2e902a20b7c0aa80bb144202f2700c43307dd37fe2188cfc9bfb055c0aa801e9bf7055c0a88df9876201aa6fbc3230041325e0a88155011a325a6fac5bb0b0d14ee2ea853a9be7183c6394df18532177a6ebc3d71bad37be0d3816a8367278c0918a50835f06bc17181b29bdb009400f847507c213726f5c2f105e60f541d94c6f849e11c40668c6f00ed37a626782c90e65379e02c82b50269379612785b49bc7125c1f641a588f611cc18f41a3834a067c176419d833a068c17645a5858616926f0c03107620d826efcdc30ac20f8c0114ddd88620faa6edc1eb02cd) (ReplayFast.packedGroup 6 0x235a13fc2df05ca09fc4344595892a2e4a284c015150629dc24b8354815b005c056440184522c1a1ccc22917350d3e13985ce83f709c40fd40ad802a297c00a8a7119f2005470280ad09ee13845368a71150210cc4cf83ff081608a42ca8a7f03ee16a468340ad9a8e38141a780ac86df14a41b2434f802a0d3c295836f14f50d3e0008555069e0e5c1d88e1913c90d3e18e83210646108c2848e2907dd02b670280ad015e0dac1a78bed14da1034668434f802a02bc0518e2106d629ec2aa8d41072e35b428440af802a29da056c0ad002a299c057836b196a3812056c01514ce0dac056812513c502b6702836b069e3344245848d07d21004000890d122235041cb839909aa312400880ad18822602712c5651c4938a6244836706bd389e2948c1a9c4b16ec2c44e2182f60ce471088b49c47106c2c44e218c7e148270bc26f1611384e1048dcc98e331c42d34e09802226fa702c01514be312c701ccf914e137ee00889829bf3174c6f8c2bd0bd9083e107816a917314a445c4de98452309a66fc52919bd37960fe858a969b08245a6448f8be2123a6e7c26d1b9d375600b8a589b9f06240df89fc9b430a6c10a49b1802226c26acc26d12ed354600a8a7c8cf316dc33c832a87130e2426e4d3399ca260a693c44d064134961d784dc9a3b12940b746318c62008a682c2dd0359338e252836299a70f9c0704cd187d6108c6888320996b12541a74ca5888e322619b831e98fb16ac2198594906b37841d888351b9d31c616185ea8b2f08a42cb4c6f888e0c7a62ec0151775238606b88e0813b02740714c599482023453c4a6d94da2902628c0d70121312e53c808f14a531060908ce2987331b40664a59947e02345344a3d987229640468a3c9873035c0478a5892ff0054008897e984700540088988983b005c54b4c1980220cc252cca490116296260ac39719a12fde0068a8497a7003c00989849773003c5dc4bbb93562c5e0078b169773004c4c34b4784162f4a58bc00d14c526564ca8011001a29124cac995002a25f254bc011002a2602536c08b14a52946624868a946b08144c74a2d84de2fca513c47b08fe2fc24fcc20910f927be54c8013168d279e00b8d049343005c6a3496d802e0054536496b802a2a2a4b4ca9716852596252836492670944108492d802e004c54248eb89122fda474c19511a1239e58b826d1771238e03d801e91c3028c04848d184da061a057ca3f01162942056c0ad015e090c06748cd84e22fd2463c07b118d232e16c82dd119306b445d48c797e218be3178022918b22fc00f48c188620c4a45fc0d50906008a45ec473083522ee08d804c917300b445184dd07560d8245bc1ed03e6014245ac339004922ce15081ac9163054c0ab804c884311cc21048af8536084a076c0ed00a522b6042805091530d1401148a5856e0bb2451c37d09b922662d58594912f0a7c08d489584da2fd2449ce0d09b9224626b8420911b27bc13689ea911310841fc4885873a28da441c2c50289220644089e9040a289a0d4c2c70bd506860d481a105d92206103820b13cd21fe23c802490fb09b40fc487b9aa2014243cc39719b60d9243bc49f1072380c1b2487588a60c7a436c26f17e921a625580f890cf09c40fc4629829a18a2247c14d091d0b360a782cc821705340854865898224ca431c02b187119360a6864c860f0bbc1834861850e349a42fc32d1b41217665a83608c1f0f44307485b82b2382242cc2471a65215e14b8d2490ab17bc60a410988e20422096c4f3025921462618df09097149c7094849899637a2423c4711bc921160188df8908702344fc483f805a381241ec02d177520ee12a8d1c907314a46ac4677898619da248c2bd092120de1528e16906b00c46fd46f1859217a2333c2c9028918fe1308cd28c7b0af46ea46358912108c1fe463180160084045862f84ba0352316c37f1929183e1e983048c130b7417382328bb307840e045d7834e059a2d0ca2d073a28d22cfc2e705c6084225bc379060a0f4c1b044918ba217aa084c24f0b6d03e616f80f90bd617b4292810882530f3409484d4891f11c4127863e8603183c06642d78ad6304a166c1db0496312c320421b805a0d8a0dac56d089a0ff20b7c527005a0e0c1b1410584de061a07cc15102a603e4082892e828f12d42e6849c825b16ec28d412b89260d4a093c24718a104961d283508217093c2388c40821315ac2e9410582a6041408480df02a20374432828d096a042c0ab883510ea21841e781df0be6389c0a384db05be17b42f581250ad6174c32e86610a521a042fc85e10a5a216431a8390824b054c0a8815510861194238885d0c5e218a085c1050212037c0a9815101ba1bc437782df098a124424784c710ba049442d410982ae054426d82eb021220ec08583cf0abe22ea085c105108a042c4408471049e04ac0a881530212215c25b81571076051c26d82eb024e13542af88bd02533124304886c824f04140a88109098a124424784c7116e22cc0a887210e460b7c092c5ed0bd616842cf81250a5213c2092c4db076611344b2410b825605440848105024a04a408584c5024d04ae0a881090bde22fa094c151021204144228465024f18bc45b412582a2055c41d84db05d60f3c1e688bb115e144c2b1410b820a05440a9810910ae12dc0ab883b108a)))) (q (q (ReplayFast.packedGroup 6 0x55400f8021068606040ac85a3114d2136438830b11fd1a3627f868c81f305540a8827f109a02f421182e505be09ec07c848907de255a46cce2106b52136438830b11b223fc279884c91ff1364174815105be055422a82350181236626c88710616055c26d815506920082426c007109921c64a8887111b2055c0aa8c83121a252a46cca2112a123560a8815319b603da453c8ff04fd226e0a88155113602f2439c15102a621cc45380d903f121c646a8962909f24dc0a982e505be055413d826d109e236404b887091ab23540aa8157190523fe67d852906b52136710884c91ab245c00a89608aa306fc2a8423991fe249a037c2390316347c0ab815109b60ecc17582df038601bc482484d811a2132431cd69120d0d6e17282df06b508e616f886304720bac0e1815702a2055448288d500dd218e487823910c600bc482486385d60b7c0e1815702a2218a487c23905d60b7c0e182f1121e055c0a882e504f603e425684a90ade38140d88905005201a246ac3170041218e034890484730b7c2f584db00ae0edc11c84f705e2243c17282eb0ad62354226891f10c638140d84863800200ac431491f847213dc178856b02ae0b941758155123e14940d88c831b35247e6d3890e91ab13dc19042398472325c510884d85ca0b7c045835a84730b7c0df84db00ae0edc17581c305d205440aa82391cf6213445088d5014a247a487c2e505d606b40d58943121d39ee1d289549287055c14182e905d605541a18181003d218e2548862921f243c4a1801312290d6e13d835a921f005c4874c0f802a0ba417282eb05be303a47fc12511fd218e26c815105ca136c16f80f910c609ea73cc25d1951376e0ba8ddb004d39de01880709a97171c6a5847d07f139d623c847f07f139ce508839d141d39c60b1858a9cdf09cc1378aee9cdb0b6c16c82109cd70b0405f813e9cd302fc0a04e67860a106a62ac2f318a925161a684b311fb197432c849c86570c3419546cf857e070a365c2c10cfb02d40a246339cc61b2c367800a82e305c4319867c91eb23d44a2819311f939960f181c28d9f1b240c186cc8d971b2c0c186ce9cc71b5436b800a9cc30a940d54e5f87ba0e3a72ec1eb03551c9e3928727001523d60ca819911e91c8e39087230015396e023811c989b31342dc4e4787c6391a72cc17502cd395e1518210861f07a41874e558546047a729c2b50265229612888a49a07340c1dc45958b2a2e7457f8499171116562ca849709262bf22cac595161139461ab84ac9c9f36645b78b75081e29ca6ccce4f1b3229e2727c411081a2e62726c14100d1392e1f185609c930b8c08d4e4783e60222722c56907f5390e2b3858b0b0a120412d85c69c83138426f83fb07fa38fe23988929c7b200c42d8e3b8a5e1ffa71cc3df0a7d38de16082349267161c2d382a3126538d610c827d057603da719c79b0f3e0c343d14e3182b2085a717c19b0ec935f62728d7c9c5b0e041824e2b8f1e1d74297879299bf38341ca4629856618a24f7c2f319bd02ce27a80b292db25b44f748778a5221da183c3070611329627b8ca4962f004458b4ce38066338a4b2c03312c921d627b88748253053c09443a185e60e8266ac2f300623352714c2590425373e00a8a7a85fb0bf417f8dcf015d37561788be69b9f38a46e781591baa0bc4486895c9c53004471482ff137938a60088dd505e224346e78159001600c46ac89729b9f005c6ea8011134e24346e782ff164d373e178802d0016139427588351b9d389e00a89829bab005c6ea4e2185e6389a646c1591919335666a8834986b14a461a4e0582b2304a487c015121d37d61d883209bcb15946fa4bed873a2402486c015121a29c2076c00101d9243600a801717da243452f4ce38a52338a4b2c52912c9375667c8b249ad735ac2c54c1b89e6306a679c26f19e52fb600a8bed05fa29d26c6c4730b4d35b61ed8d409a8f0c8c4604d4183e2157a683c43119ad33fe67c8a5e9933149c64c4cd1802a2a1a65ac5650b761612653cde503f13146293855e85fb10c41f582fd118131260bd85d6988310c45f04bed87ce2fb2076c16f0706069c0768dee97db0b5c13545099b1a0b742f642d7802a0b5c28480a318a2312a284c2d71baa0b5c2844a6d84a608d252cc2c90bd928f6012802103de060216bc01505ae005c52f49e38a4a30d2495c18b0a850b5e00a892b05ae165c540493b9be236722cbc4330b2d24ae00a890c922324ac045893a921b33e453648ef86da270a45acafd01162b2a059ce21065205ec05988b485ff125468982ff07d90d6e25480f885af00541ad80a318a20b5c625483d8002069c2eb801b00a10b5e27b8017121a004416b89e3194a24440ab88ef107a243a4f1c4f7000e002416b84f10ad6278c5418a3d072e36ec53b4a3d98c60c824f1c4f7000e002416b84f10aca3662488c4f7000221a418e8cc106c121a61d584dc85af13dc48682d71506149c53b849310d124360568a7c91af13dc638435b802e00541ad8a590a1333e451e435b86b6001c27b800909e215ac2b2801514da29fc2058de315050d6e46b801514da035c056890d194e0e5c1ad8508921b00546288a6c91af005c00a8a6d015a149467c8a6a887f194c21f486999fe16b216bc009000e0b5a1adc3b10a4e0d6c5d58a170432071413681bf092e) (q (ReplayFast.packedGroup 6 0x3a4615984cf026939be7378a409d1f0b1c2f44af3840a08245794e8d80262c92628cc5106ae1512745c14b0986192c33b451783e2145c6e1433f867e30ba2dcc2490b713a261f88e669d0f16fc1754af18b820baa4cbc2af026524e649c899703322bc2742c05903a201da6b9c0a504860332234c4691ae52d2e0a483c500b62d2a741c3e9098a319a5a5c4cf0cb5219606c84cd10c916360fe85a907fe15dc2c682f9013e2a6215dc2bb0289275e05a81409223166c69d43cf879e24424d6c9d7169606644d649d7832a064c4eb4aa7848e2a9a740c47905d527561b3853305f2151c18189d49cff13a442585c505c923c620982ea91b30e0442e43f791e2383422783b111b20fda73ec4811cf70f4c1754e1584be098470a8e4105d539be1148a808c67001c00186329cd70a1c14987da9c83007c1f080249c7f27f45fa8a189c6b01747394e1584be098424080249bfb1f8c1f086ae828f0d340a34df7852204326f6ce4b0a7d2ac606c8ab09b4f1cfc0ae875c9b4b1da4186876e953b2a743db80a50e612a7605380a90e3d2a1e380870b061a1c1252bc09b012a1c1a17eca95153a291c54382fd14ad366e5648ad5085e2b326c8c761008a1bea6c5c5f303ba18ea6b9c577049216d2485c15904210ae6003800304320ae44854d0389da001c6814d3f9232056473681c29a7b095416182349a4b11cc222818f028134363db830d0f5d340e23d847507f134061c58308958705645618013149918061e484bf00ea1784340860099b70564001801904ba03440c082eb03d233661e880509983056429e8049035d32e604f809b0d8532de00184eb06fa0d841eb804e96af2d5c3af4ca3906620742bb87aa992f13b40ac8c8f8b0a085a641c00700061f5406d872298f313941ec83db0a35313e0ac8a5e989b1d543ab84fd0e892d56406830d0fd92cf6735814294d72cf45aa820914d530b637882c908a2050257ac15915e92d0e5a187f4968f29ac0cc898095eb39bc57a4b439a022d0c5a8841114d12bd60ac8b3f04da2bd214ec00302b206bc14e8b46985309b41378a5d80262972607c20b13092f4624c8b4e96af1dac04f86f4969f09cc3ea4b47809e07ac0d649df80060c2402989d513be10444c64b4588d6093c2b98c4e954b05640f48aa495570564552c29d03552a36546820504162f42546caa5040e2a32236c46d14412a9e04d80ce944309243368575189927864f08205168d27865478207154d274e5498207155526ae0e18778934b1eac04f881c93471de404f8786933707840e149678326270a4b1cc8f10a125860038003053638d24acc95913a609b44d2495984e609bc4cd495782b206544d5836b135d255613689ce92a305644a3819316ad252e0ac8e56928f278413789ce928b1f6c3ec85730f99250e38382f90e0524e60c98195134524de3b5803d0fe924c601b80390ecd24be2758159035e14fc0f681aa9257018c1db4927898e0efc4a2492382b2064c5a2836d169d247e0ac891b93aa005c4d9491982b2167a48bc4e51911245612684ff0b6d244e1db816f1acd24460ef8076921f04dc05e490b81ee0a7c13e433b87a20cec1824909860a0f444384907895a0ff2482c569082e23e201fc2f102b2367c0bd80b3007e0ce619c802291ff11cc22a48358a5220d247cc30707f11f863ef87e109e101be0378e3e912701bc44948f180de390246dc06f1a79229603788a491b301bc681438980de0e22434c06f10d123560378d24917301bc45c487780de21da451c06f1145068603781a0916301bc70a419d80de06720d1c06f0345229e0378dec847701bc11d430780de0c1a450c06f1b21226e0378d7290bf01bc42f485d80de2172439c06f1b4921c60378d3e90c701bc6c5484f80de3432426c06f1981198e0378cb68b8b01bc61644dd80de198a176c06f05d9136e196837906090c5e0378d3d06350bae03784dc85bf07b46e14173848202a40658c7902e509fe0b38169060a30bc29e851f0a4613cc23e858304b617120abc3a9037e38640c28553125505560378333089e0c6c18f8155185e0f4420984dc82ab0c5c18241538a5236cc24f800106c905461ce8cd881f30dfc293853e80df213c426815302ae328c13f836702aa01bc458802901f22424641886281f3213c426815302ae328c03788b1005230a426d82eb05be07041db80f902a2255449783a5024606fc450484f91f20034489484d981e252a13fc15702a609fa094c46f025108e6293854481f3055c0a980f9109e23c4426802d00de01541b3802901f208e2426c0f902ae054c60788b1109a248a427c0f9001a242a426cca300dd168e65c812e89b315ac2d3435b874a33a207cc0f9128d0ba60c9818684ff01bc02a40f981f20234174815105be055405d827f01790b961bf830484ff114411a40f984fe03e44b384d905d20b9420e8215122e08242d1884e84ff21c442680f90146136417482e509b60bac44d80070116243420e821504fe13cc2b088a7081e082443988db126224e42aa830906b62442453c4d9083a24546178309064624646fe816d1aca246c1adc37f06b509fe46c827e913721c444d891290e3256407cc0f90b4721c44ab815102aa022c05e842311aa00cc5f0895481f321c40aa815101f20304211831302ae05546fb40f9909a03e4174815705d6) (ReplayFast.packedGroup 6 0x11bc2f783bf1d15025e09486c10d661a9434786970d361aac349828d08ce09040558097193d04a644381290bde0b54269881f0eb61efc38a86ed012e05ca094c14f059a1a042ed87f10f2a1d6c3df8715100a1bb423081d104820a2c09483c8859b0b341e6828d0fe11b6e42484cd0e590b361e68747059a1b6a1e6c14f08c20f3235bc8870e661fec414881310121adc3f487d30e1a052426780d908ce253a271c50909ba3b3c15085670b0a096c0f682bd05d913762b3850905de0bcc27185250a7e137473885d70a3e0f641c744dd8a4a14fc2b3858505de0bcc27185091d9e096c26e851f068a29a42b385850a4a14fc76785090b820a8416e83890355137628485250a7e159c2c285c11d9e0e2460f41639d9e142415085670b0a096c29285990a7e2bc415084dd02c62ba2439c2c710e52bc62b385851d9e096c28482a11c1e002400281a30bae047c15e82c901e92ba6004800505ba0af416481ab009603d2534c1a1071d16660f682ed0bca166426b855b0b8d166657885608a13159c2c28525184a15041ed850905920bac2de85ec8a9b0adc119450d88ee0baa284cecf0ace161412d8c250a4a1504284850d0a9a0f6c17982ef071e0bd400480051bd6174403584a9008e03d22a6c0051b3a37ac14d82bd00e201ac0f282ec8a1b3094292854107b6159c2c28af10a9a159c2c28c250a4a15041ed850905e20bbc1a4850c8a9b3094292854107b629a21a4c4810691143601180251c8e12141c445098a1215342b38525184a15041ed85851d9e096c17585c1090a120476e45098a4a15042b385850a1a16642844ae389960f042f78e8a8ab31534108410983b20f2c2ac40cb821211c463680ca8aa30ea42a84ae1868230bc23f8020958313dc693435d8a52127c1ae4a5192e206645034a4d86fe0b9423d830893f726d410482071301226e2ce8dd090bb21c418f483d889a13dc73e831e8b270dc40e44537837e27ea273c56d07f90fce33a8d5f0686367c6c7817b0092009c021c2591b2901060ac8a4d00862f9c4f68537158e0fcc56580411592139c1b38d1689cf293402181590a6e2b1c0208ac917ce27b41f98acb073e30121f9c159149a010c5f389ed0a6e2b1c0208ac9005a39fc1c08ad10cea2b3c141c1bf1d71010e52480411592010c617832317fe164c565404387fe0a0c56883f3159e2b240008043159620f41c08e2d159a2174191855509be139c29483eb0846366c28285a918e1010e1418ad1107a010c566483d82b2328456043f38cea0d0c6cf817b18d50a0e141838b1079010e000839d1b720d446da89ed1a460d9c0db807b199a2aba020ca4d06663254642889b050638b41b38ad1159601040218ad509ee329464683f31a91010e0ac8a51155e328456680e102562b5a020cc85192a0ccc0ac800b008601046e48d9500412b065578a5199f22b12076c02d02b203b40054a4d85de292629b8ac6948f2684522cd5b164528c6014807b1c991b3e0f186ce84ff05ec1a1827e91db1284019895f06be139c1d583fb11b60ff20abc52706fe055a16fc305184a0b7c29f48dd96a2082459c4619948e186452648cf919e292c571840d15d1233e4678a4908222b82469cac1157a082451f48cf881e102c52240c1818202fc04581428c17194c305488f911e234c14788dc911f0a5c14988ce879b0f3432e488b861a016c5184619885e29222f1c35d06c200cc255446b88d629442f1429185221862429c8550522027c4298619848e186242ac579013e2152443c88f110e12ec25e888a910f223c44384c311d9223e25c84bf0982223a770c2f105e6018c1da4edf83e6392a76ecaa700493b6e102820b15bd025604a80970f41379e24282ea954f07c40c04a918e32379c34e446b88d62a9a545c2e3023d29a60f8856084c3121413085c684bf097c0b58180946b2a2c548840b150927465348aa3040e2a2a4dac9b5146a27424d7c9db032a26ba4b1c96302253b661f181f30abd3b5e73e83609dab0f6c17543af875e0cb418d4ceb873a33aa769c37905d53b46294895b1c5a2ffc1e988b09d9f159c2c54e45882e3912766c03111620eb42744ecb857a17aa764c03110ed3b1e01682f3001621ec27583d706c1167e2cf86649d5b063c7568ce29d8b0f4c1f0806a9d8730bc09683db11613b061d683609d7f034405f4d2991820c8c6948ddc9d7b0f7464a4ce789ca0c7c7088ce705d53aee22082ea9b6f0e7c6db4eb9875230c262dc3dd0a8501f6014807c90c3135c1da46399c2206941754275850e07d4430863904e924a603a8929132d22962f585ed07720edc22388b88ccb0a6c45243c9879219924a7c5ef077e253a42cc0950522216462d81109d6f0f44175433b99ea357c667847306760baa75ac02d10ed363623e8d8c9d670e0464a4eb1871619d20e0c2d905c60702757c56d07f2110c1754ead86f223c2755c0ff01ee0a7c08f4ea9894231541bc84ed07fa217c4384ea788f60baa285c5ab0a153a960128d95185d3a8e70a822f0b4d0aee07b82bb01f93a8617182e704253a7e2248c8880df01bc1fd4e9d9c220baa74dc49f07f53a661648140993f290c1368097097a327c0884e05836238140d54e97879a3a12302c14d097a025c30245b98aee16e274ac0630ccd05c627f81711229044e261829902253a4e04b84bd021d))) (q (ReplayFast.packedGroup 6 0x85c46787a11db6234a167c4ed09ca3a1c2d341298252385417584810513056451e412989ca13b406585a70086048400380c302b2172c48e8ad5158a2aec144831f1b362b246d68db31ae210a421a8aaf159612242e8826d04460d4c3ed889502521f02145cd0305d50a2600380cb0186010c17583371a06366a090c121153a1b12065c043000e0a24173823d1c2a094c1288255017a08dc2c782eb0196340c01240cb89ca032c1a38520819713b42b080cb004a0d0423d85890516393c39780a70dc10a2e276858902b2233c3d08819102e234c27f8a8c8197056438b86c7014e2aec36387410eae13b40658c4d08f616243a68edb0aee292a065cadb040a032a144c2c3000e08cc05e80db81a20baa021c04301b61564175428789ca14841ef851c81b7001c02180c30586042c3c580db037208ae0df8a0a8373000c14540db8e62001c02180c3058602f412a823502161e2c15a859d104a05642e5822b0fa217442cf882710421e8c25a82930aea132406d8249037108ae1de88250be21cc40a4815904ca0abc136826703061dbc70787a3049208ac17681cb010e190435a85f91d0908ae3d1882509da001c0018159054a209c2c380f50aea2bcc52d410b8512070a021c73109da139408580430bca08cc3db85a7050e08aa145c08300d10a260438003038a078c762802284572b14021810b0bca08cc3db822b0fa21cc40fa87a3051203644a5870a851308ac27684eb0ba612245578dad07de2b32021c10b04561f44003800302b208dc3db8043104a0a2414581f50f4609b45578e5701e90a2e0218825158a0a2611b85d6850f029424e4043821608ac14385a9046e1edc3e884ed104e010c3d1858703ea0b3a021c8270e6208dc3db80a50dca16a43e884ed000e000c021894b1022161407a870b0ae603642008b14850f042c11587d10e62001c00182870512252c07a8ab10e150a2641385a909da176c3d14287846e1edc3e88731000e000c0fa87a3129603d438580d9155d042e398822b0fa20abc0ac82db05ce0b8470a882509361b9408587a304a2095c54e8751050e123c14582890e161dbc0d58045003d0a1e0e781c30f15042e24d86e51c2a20942f882e705b61cc411587d1055e0a1c32e823704a6163c3a881c30f16073c08584fb09fe140c4118dc30fcd19760fe849b0dca3854412822b0fa213b43db8a9d03ea209c2edc587143d126e70a882504561f44276825504b21edc3d181f5104e161c167c57516c908ae413822b0bb6126c54e86e50cba385412c82ce8cbb08ac41385db09362a74372857107921e8c2bc8d951021176e39882bd0ba2208406d84c9104e12d42e585db104a385411987b7056619643d18293047e06e232cc29b1215176e1158731057a174441080db0992209c25a85cb0bb61edc54e82b3048a1b9432c81b9050a0a4c48587a2837317bc0a485df0cfe1a2c31086470266072c02b81b90cb919662f7814904b209743d187510526177c33f868b0c42191c09981cf03aa015c3c585d90edd176e41385ef057a052411b86090466094c2c78665038608f412a87510f461e2c3728293056a073c61f88468baf2a7424ec63f0dc9126e11b86090b3a1994167c8250aea1e8a115c731057a174441080db104e12d42e5868f0d2e1edc2b882b30bae08ac24d40db81ae036c13d829f0e1508ae15984c9096a172c09886230c4a1a0432c86370bbe176c24e82cf19a608aa34bc5d702b21a5c10b87a28d2f056455e86939db6290a347c82709da08dc304859d0cca20943d185870aea2b4a32ec2ed03821e2a2ebc26502b22aec2eb8bf515a5175e00384ed0ba20ff4566826503f207f468a858a8b3316641028207153d16665a68a64870b0cf41c283048acf2af40098a428ab3001c06880bc8a2730bc1c6451183061c62287c3ad0389142618f83b889c71cc43958725087f118418683c1087e190a26ec5310a6620c2269c15913c229aa233c3d700450f260ac88ae878f12fc260871281bb320c06e80d90e690ade2f985f1105d098664b8588812f3b3c28482a10ace161412d8599012d058e0b68022812f149429f85670b0a058c2e080971d9e142416a82b709e2143c130802285ab0f7417542b78ace161404b8ecf0a120a8412d84e50ab10986150825b0a2215620b9c2b70469058e292853f1d9e142415085670b0a096c0b185c704c2390c26b887305aa05cc1c183c7183e009a1e3c1eb01120bb401883bf859201c216ac1631c863b3c2b3858504b6171c292853f05aa174c1ab81739d9e142415085670b0a096c617817306910b560b18df0855308a46b541639d9e142415085670b0a096c0b185e505d909061bd82ea833f1c3c37b85490e09058e284819f0ace161476782a104b60842090c12108462a7405586d2812f159c2c2852505e60bc417782f502c6025c154824105a90d2626b838e85ab149425485d2859b07b42b042a986920f6471c42418ace3b3c2c2850904b6090460f82a1057a068c72e802284830a840b9c1a7042104a62f783c7097e197434085da812f3b3c28485670b0a096c7078ecf0a120a842b3858504b613740f682ed0552144c28a853d0b8232d427d800502c60bd400482f10a5615c42e5815b0bae04742718d891bd621cc22a8a5900e2030c723863f0d6e1b6c04b86d70fba1f2c3e186ff0f8e) (q (ReplayFast.packedGroup 6 0x14b432585e080e712740dc82230e561e0c40585f303a601cc357824380b227b2039c7b30f060ac40a4807303de37f4176846100320a1436f8d73048637ca111c49d03720ef40ac89ed050e0f840f78181003213ec111805f0ef61dfc3668461065618546b94287850e1c6c02e8694850f017c02d869e848b00e408080cb0c7e3902055ce1502b202aa085c3e31c2a05640988cb3154d01de080859d0bca385427280cb1c22010c0ac8121021606e4122801d003201dc055c515154d01de055871b0d2a1cdc03b85490e5501de0e883bd000e000c27585cb07a20eec3948e0d0ba21cec39184bf0a5a0a342f086870bf206fc03b40ab877a052426680ab0ef61ee43d786a30be6118474b85f90cc215243d983d10f6212fc3de424583720ca4098824501561dec3dc82af00460f5c14342af87a60a1e2a487b2848b000c275871b048a0f841e983d90d2a1cac1b08e34848b1cdc27287250a3e05c628081bf142904c61f183df0045040601c84e5019613b408082af059600e409484e5019638440218237024205c412e801d003204c405587af0d4609141ea888b0f6509163d787bb09ca146c21487b8826304c4272871f0e721c9412282870a361cdc214c4fd17450a1e1de815907aa2a9c39584fb039f0c3433c4171846e0a1c19484290e3e1ce41228463038a1c6c0e7817117461cdc28183df0e4910a614380ab0f76118c21481c50ef510a612681cf0bda0b746ef81710f710abe01c82af01950ca63a180ab0e2d0abe0dc82c7055d0b2e01c812915aa00e406584ed09ca04062f28100855f13b427285ed038618242d341018b4e08cc12982551c8100e609480cb09ae0ef402184ed000e13ac2e580a3018602f41618255046a167401c83fd0ba6040432c85ef0b0e0abc39a882b0f4a052426684631a3619ec2fd84bb083a2052157c4d7077a12d4157832908c6117c1654329829212d426285ef0cbe3a0c2fb82cb1a3610743d042cb883a2062157c7390e3a118c1498d1b0aea342a111c7370a921c6a098c46308c21fb2080c4d7077a13b427585d3105a20cc32c85f108c6161c08083d107b6127416941018e76052440184b31d06107440e4039800e030c16180bd04aa08d42ce80a30252032c1de8043000613ac0ac85cb0ba2088c19482cb055e04c408080f509520d842878cb707aa0f4c1eb8301035e0adc01c873b0fb6200c4328776807304044438429099a1cbc39487250d2a1c6401c89d48853052c26a8e8b0bfa38ac54885331c750abe16584d7077a21341e883db07ba127415782b705a610a439786950976053c2714429829210d421488170856202a21ac7e50efe1f8c35484bb056a2d2a214c14908521e1c3c1842b897610fa214c149056a152440386af0976016432d42d3901e20c42a4879282630b2c00380c3017a09541de81310e76207438988331006052426684b9129617c432f87ab0bee11a2098c2cb000e030c05e8255085204c426682af0e721bbc39483d507a6252c39b87250e3a14b427e8a20826313b42c28007018602f412a80a3077a000c275813101ae12a41b083d50602325c16980071d8e0462169c7030df21c3c29684d2826313b42c28007000613ac0ac81311296305c07a854500a624e437a4131885204c40a482d30e721cbc38e8d1b0ae6342a165c46308be2062157c4cd09961caa098c5ef0852135432f85fb0bfa17dc34481310e72346c38e413182620b2c15789450bbd10a625d84bf0fe90ca626b84ed000e000c0ac84e5065212a407a893308390ca626b800309d612dc20d42238ba2001c06182c3017a095411a859d014604a406580430b960f9c6d68db31a86088c19484290dde1c4c0a484cd0e2217c426b83bd02b210ec32986711a36190c37c84bf12321c0c42683dd18f2240a214c4ed00060564272893302322244042838710f50ca6001846308c21c443f683e107b221ec08c42238146139470883bd04460ca426680d9055e04c431186250d02195421d846308c220cc3f688510ae20cf4448432982960ef439c873b0be2118c2618c6709961cac1e883d507a60f5c1dd87290e6e1c9434a80570a5a13f401c85ae8447052c39087d90fb613342f884630986319a094c0070b1e04a40618d3d017904a62c784e5019638441de804309da001c11b81291b5a36cc6b883f9091217441948121087210dc215842916b605642e582290e3e1ef43d685ef0df603647458223163110a608d82e11b290ca61de81590b962b245658aaf12422b142148435044609b43ed8e8b01c50c0627583d107aa14fa09ac059111904a62c784e50196384414580428197010c276800709ca032c0618129026a0c7c17584851cea169c145cd9b05162e142188b9a851710cc21c8b7c826b04a424182ea825313940948329019604a416780430242001c06181350602126c094828b01960b3c0218121000e030c6cd8ac916aa36cc1d943018b222b5209ac0cb0da6126c3dd824f0086119438f84cd05161ebc09482cf09f6048400380c309921ecc6e9877b07720ad402b813506021892264c24f02b20c341e08abf00261932083c573020d0a2e02180cb024204a4167800701860a2c6cd449d8006127224dc0cb02520b3c0218121000e030c24d82ea893b070c0e281e500d5126e276800702b21394240847d067e170418f83f90c32) (ReplayFast.packedGroup 6 0xf641578361046602d472086cf030201b40f48dd90a86035c6d6814b1d4201dc0a7807909a5052e27681359232388a089c03702261bd2088ca3714560db44bc410d8196007401c84d710760082065c10b04ea00742ce84e507c2146c01c84d7107639041298288806f043401b80ca821b1a4401d870282032d1c0c98195131903060ac88f480fb0eec40587b90fae1e9c0fa8a1c803b00e4164801d00e6376403e80c100fe0462060c0030182014408c40c180060f440368e49038501f601c8d4f00e713b427580eb0489007627284ed04ea169c70a810b0b1e00e416484d7000605642e5801d02da01f40608073133606bc01a804f07c20f5c03f851f033e199c2e4814b014615c408688271062200c40787ef0be60f1c0804073803a01cc1e983d702c5032e08986ac80f3137409a40738b9600e408584e5003a0304001805300fa3844275815906c2032c1f0814f00e61a4437a87050e2626b401d8297135e0e7c088407389d6000c1b0814f00a60564089807909d6000c1b0814f0226014c0ac80730a66057c4d9407389d6000c1b0814f00a6172c34e87730ed201cc29685d113b60d343b84113926200f434e40cb8b9600e413a810b09ca13b42d3801d0182000c029807d02da385470884d707ca147c06582cb0b920a6426185710bbe1a1434386490cd604340418dd901ae36b42148e67126e07443ff81130ecd074642b8da50c55044e01e852f19861f7a086c96301ae020c6ec40c182da010a03ec16d09d614fc021c3d91aa5007627284ed04ea169c70a810b00720b242758043003a14fc2a083d907ba2284011401d89d6000c02185d11c1a139427682750b4e3854085858f00720b2470885cb003a0f441ec83dd00fa01b46ec866701ae213c05181cb018201340f480228183139470883bd02b206bc16581290296032c2f784c301821dbc3b487650203132c21f40c182b226b401b80c1135d032e0ac81af0202203a060c0370226187430f85f90d1201d433b839f0a5e202a00ec00709da0ff42728e11077a000c0ac829d00a6030400e86ad0ffe1fe440187030ffa216c2f9852f126213144d689dd084a3a2a00ec00300a603042758e0d000e13b41fe84e51c22032c00e83bb00ae043437a871303ae137401d82970c010436498810d0ee61ddc0ef852d05321802086c4dd138500760018053018213ac706815907ca00743a586f30e7a1d4c1a68931135d007670a80070006056428c8181003a078c05f82aa81830b242728e1107c20f5c04183290cce006406040cb82b21aec35f86910d721a74296803d135e215c24a89dc8087139427682750b4e042c01c82c91c22000c27585cb00860f841e983d91dae14fc027814f00e61a64732810c80e713ac29f8159035e032c37a8705135a00ec03940cb89d614fc0ac81af1262032c03cc77700f2203a065c4eb0a7e05640d780cb00ae07146ec80d710ae1da402e875c829f13ac29f81590006013c0d786ad0fe61c0c42d893100f326b4039c39d135d010e27684eb0ba6042c2728e110072000c2e5807307a20f5c180804f00f2015c0338043029e1f143c0818310b5053e0ac8003009e06bc086814f0dea21ac389803b0221053e0ac81af1262032c3bb87db09ba255449c40cb82b206bc49883c7053204443b98763019614b44aa411183ae1374300410d82b206bc34f86a703061a72021c03900e61394708827509da13ac2e9807907ae169c09b804281971dcc37a8931163901e66ec84a5077501ce13a810b0b1e00e4164807307ba020c33380c1014600643aa87510e921d2c3a286f30be6132c1e3814b087d01ce2728e1100720b24085807d000601b46ec80d70072000c2728e11059209d4085807d00da37646d684ed0b4e385426b83bd02b2172c011807305da060414284fb0b76085c20e82a7033e032c29581af006a043430d861d0c9217e403c86b50d5e1aa4230832a80f301e40ef81d10f1d043608681131349032e16985ef0cee130c34386890d0219ac30f8111134619a441186bb10160f343f54073804638542728e1109ae000c27581cb02fa07a448c85c90a8201340658571029e01cc08085ef0596258c2618851006e1a043b78765079b132c1e642cb82b21bd454389ac80fb13ac0e181c51336078c03e8541065104060ac88270eee04043f7410b84ea00e427284ed0596042c2d342cb80060f8c1ea82c903ce01b433e82ca885713b42728ea2885313b427584e50eca1f8438088570fdd0ca60ac87510e7a1d2c080874485970f8c158c3df0041079e0f381c2855f0b2400182e7045e070c155c06d0ccd09d652c8038848b03a42e9424384ba008209ac7730a5a1dda094c1590d6a1a7435786a902030c344d640a98152366a065c4eb0a821ad435186bb0d7e1abc35386a90d3a1a84186852f03ea2f0203bc7ab0f3a1d7c42b86f880e71ecc40587c90f3e17cc1558274808718fc0104039808604a401c810100e608dc561863f024101ce0808e15007213940658e11008617942ce8077021609140398e6507ae0f4c1e883bd000e000c27585cb03720eec7068ce30ba214fc09a87370e521cec391852d15ba09b455b4135855e04d415882430ef90ac62668149111a01643bf87810f2611841468222826b1f5c09a878e855f13340a486ad0d521afc3538461051a1aec111c4bf0be6))))) (q (q (q (ReplayFast.packedGroup 6 0xa2c169847b06561ea4368824f019a184c33d85b709f60a22195c01d05d611ec01c82c9013e139427685cb018e032c069800704c6169c4eb8dd90b1e028c22e81590422085c48c8285054615c4012815909ca060427d851b0042157c031852b069216cc19586730dd61a042ee4349904a20343f6871115c620ca195c5b3049e30e2169cc970f410a2e1ff828a859f1d7c0c187988517031c0038039003a0bac04f80cb01a6098c64b82c909ca13b42d389d7090e16241a0842484c70b24242859d1cd109462df828881a7001c71b8ebe8197027c74c8038815304dc1dc409f8072027c09b801d01a60ee400e891705d5027e00e82eb09ca3224065801d05d613b40ac809f0906120423d8c8f018e00e4128813b046636b427685890151027e01c80cb04a2034c031809f00410946069801d000e000c1da84a50575027e0658dad003a0bac242809f018e13b427285e50466169a04fc01d05d611fc2428c97051613b42c488250e1620443d1809f029b15dc53f40d3803a0bac063803901a604ec09b8233029a121424085ed059e0a22117c00303d60784036414d818e034c01c813b09ca13b409b823305a502a627284ed0b4e08bc054825081a7007417580390cce034401c86670592259406b801d05d61174063800702b2172c05f82350b1e16740e280d3029a38c42b8826309f62464108859f1c1e157c14282a30a56025c61288b1069200d419485b30ce61a042ee87770f26060c3ed43299066258c3884263803a24642b0414d81a6056410b80070072199c05f80c7059208d42ce801d09da161416482350b3a0bac272847b03e1034e06380390592001c33380bf046a16742768587018e00e416480070cce02fc11a81c50b3a163c051896509ca0c8400e82eb08ba034c23d8263029a0abc40387870a92205a157c1c5055e203436f87830aee026c0df89e8855f056450e8599053305641d4839d1102280a0a6c2b70f461ea436887a10f3e1e9c127814d09960f0c30286f901d61e942588e8284c7145c00f83471dbd034e00380390cce02fc06382c9046a167427280d303e3146c14440d39b5a001c01c8667017e031c16482350b3a00741758487083e056401281f1154e157c75880890041025614b80950da1031e063801d01a60baa063c0c700720b6c157415d9c9e1f343b581830f0d041e3d486d10f561e845a286f8818f031c00e8329020e3a9c04b410782b2085c19480d71c2a0b9c16d801d00720bac23d8263020e1d7c19580e90f32060c4d54107818e057468e801d05320ca401c8e1505d6098c1a0847b08ba36b406b80030b960fa4075842900a224ac72786e110321fd44038815029a041a214c047003d0fa600e80c706520bac13183411b5a035c23d829708ba14ac11e8e4f111e20741e68c810e0d057600e80c705320ca470a82eb04c60d0423d80d705c213ac08f832b02ba0e3c2a2415d9b5a056423d829713a212940ae87510e9a0fa43a9415d88f60a5c727876b02ba313a195c7a90da21d7c3d086f9052a17d2131c329003a0bac23d80c705c20b9c27784ed09ca38146808329003a00e470a829904c60bac23d845d1b5a08f42e5832b046e163c2128e4f103201cc40e87070aea31a2212c47b08510cae194801d1c2a0a64175847b1b5a0cac21284299c9e1e82212c51d02b2393c3a68819102e13fc5468b2a865700e405184ed09de0b8417384e51c0a00d4194801d05d611ec22e80d7018e14ac29e8073110e0f3419588110f46214c38543cd8da21b8436188550dd50cae70a823d019a18343408c0d06561be474987a086572164388866d0e250ca614c802485a7169c2f64251904a20443d18577197229fa054c0a90f761e5c3da857701362a7c5258439155108be00380bf09ca13b42d3828b0dc9041e2f88926818f031c170803900e6046a063c22f05a6094414c82e7003a00e42e583291ace0bac012847b05c211740ac82e7035a385411e80c70ebe1ea437c87410f561e843d3829509fe041a063ce1505c2056417381ad047a134c4618297003e018c74a80891bb2028c01a80d70656031c3068c0d1bee1c4438787130aea1a32195c6e70d9214bc375432985a6094470a8c60855f050421585ec845f00e411782d31d3210ac6c44107897a041a14bccb914ae1b82117c2d304a20a640ac82e105ce06b470a801d007213b42e580d71b5a2594175845d052e08bc15786670abe161c15b832906561e8c3af879f0df21e9c3d584cb078614bc745432b82b2134c03c807b004a0d041c8847b16850ca65f1851d09da161c03b84d3151a01e440087ff09fe1d22169c299003a0bac169847b00490b4e14c8e15192e098a165c28b0f450a6612984e509da38542d3829785b617b213ac9fb136a303c4d4424582b238a2089c15905b2341201bc03702261d9a0e8c1590201067e275853e82c714fc0d7410b858a399205ac0b5105e14043f640b589fe140c3f5401d80720b2413a810b003a167405a8e991bb2275c2158e4102b21394367816307c207bc62f4163800601b41e9802082bf0f4c086c3d7004102d605a80cb80e600e205ac275003a167408584e5016a0d1428d40b5821a032c00e827500720b240a583d107b20abc11980b50041052e19e8304821b032c13a801d0b3a042c01c82c909ca384426b800309d605642e5810d07a6) (q (ReplayFast.packedGroup 6 0x28e2124c28709fe1af41248832850f05645118a05040e28ea131c7790f1e1e4c34f82490f01093e03b81bf0cc61de43c787930f021e443bf80b5097e14b423640598e2e1a6439f87590e921d543a0805904930a4c2968600848f13ac1c4853e845f08ec00d41df87a20ee40e8c44705d5067e438838e8203067c0e88101109a077c0118159035e040429e801b09ca09740f481ab03020b64301851a83bf0b5408041d18202067c0e7c84d05aa00820cfc159035e040429e801b09ca11dc23c84750a360564144802105c23972080c159035e14ac00d80fb03da24bc5558e6105b20b84150899b02020f8c17588db0c0611e423a8097012a0a2427d8107189e29c4087c20714fd040627584ed0ba601cc00d800300d204041b0830105d60ee422385ec820301cc001800701ea006c25485ed088611441758ca9056103ee0ac819f035d032e23c84750041020639086a700b21df203bc287037e1e0a039c01b09d6056404080fb0202391c0a283dd02c613ac00181df0102006c07d8101028a0f741b084e507c20c7426b8e4700e613b42e585431bb2035c25180eb08ae02dc0658076820302040e880fb003604043338139039d03264438095079a03243068c0d0c9e043c38087030d061c1a0efc0fb0102006c1eb82eb03be04fc22483b883bf020407d83d700e612941db40738036020403983d705d60b240e78e94828b0bac23c814480e7040406b80fb0102006c2768007000613ac27285cb06ca01cc2e982bb059202dc0ef82eb07c20f741f1831d0a7e2964301829d08a201de28d88a70512095c2c380771cce134c15780790fe9077e07d81010592006c003800300e6073c15d41d1810a0baa0a2c08903de229a080cdd901f7006c07d847908ea2fc400d80fb0592349423a847908ee11cc22e808100c613b400184eb02b213942c281011cba06bc0f58e611556229c17082a10a56174c0c0809509f6146c0838cc106c2221c25480d7079a0a4438987110aea29fa080c01b01f611cc27684770b0a11d426b887108f20204031800309d605640e88217028a025415385d106ca397c2a2810110b61d943b587750dea16343af41d1803603ec23984ed08ee16141648d2508ea135c43881d11c9e1daa0e8c01b01f611cc23a84d710e20b2423b847903a2325c04a808100c613ac0ac81010a8215140f98e5f05da229c0bf8dc4834b06943af41d180e604720e7c44b0bd90696364877708d61daa04fc09f146a1daa07dc08101060baa040c01b010203ec05b814f9cf2008a085c59b08b103ee040802081a70f541ed8360818f006c2758097184a15042398ed4813f05644c2819314c1020600d8007000613ac23a82eb07be0f6404080b7021603ec0a780c701fa027c2a18aa5114d027e04080c7026e04e406b809f003602dc0a7810b01a613ac001866308ea0bac1ec836109da05642e581af006e17b42c3807708a2114c15789fb083a287440340c781f6006c04080b709d613b40638daf0ba5031e0ac82e305c2031a0a7c10b028b01cc08c40fb8216034c04f801b010202dc275847505d60f641ef84ed0a7e161c07d80eb023103ee0ac81af09d6000c3318361006e03ec184809503a226244c3898d06d61d9a07dc3f101f5042e00d84eb08ea0bac1ec83df0a7e042a0a1c1d303be1a7a085c003003611d417583d900a2013c152866302b2044c0d6822f00e6050a069c01b01970b24301409f8036056404f8e1504220b6430140c788ea0bac45383450301027e04f801b0006198c0638d3f00d9031e0ac8e6d0285027e040813901ae006c05b84eb0006198c23a82eb07b20d841ef83bd09da05642e58217123215c40cf88b300a2395401b85850652027c2f6824f08e2163c22884530b6a22f40a7867305ee01e41e38376812b0a5c04a86f88103000c00d80810cc60b740a2806d02160b9c65488a6813f1bac4b186c28103006c3318003055600e616281c2803b000c1ee804d0725006e00e82eb08ba031c01c84ed000e056427285cb0196028c069858f00360f9c6d98d7107f239d46818415082611f40d2821707661744040809f104a1ea45aa80cd8b32073c5e1409f82b2085c04f88270f461f4468d828d0aea19cc34085dd0bbe14ac25f838d0ff1027e1278159042e027c1238e33019a182c21e424782b215d43f7880f061a16640e7ccad1669027e42386710ce6194c340843d087638cc26884cb1cd6177c407408182b2085c37286e90da21b6437586df0aea0c342cc8bc2803700e4164809f09ca13b4063801d05d6032c069800704c6169c4eb8dd90b1e1174145801b0dca1ba412480810db20084144806309f61b7c1e081ce810311ec37081fd09da16241a08e4e803707f401c82c9013e139427685cb018e007417580cb01a6001c13185a713ae376402b858f0146117412382d3090e162400d83470682007c06680810c26377c727867b102e206448a874c8037145c123845d02b2006c1a380cd03021834308861305c607a460685f90cf6046c14b832b08d2205c1e786b08657206438886bd0eea12f465742d3848e0b2427284ed05d6034c00382630b4e275c6ec858f0146117423d802500423274144817d019a018c08c84fb0a36184c2af867b0a5616dc1a4428b80720b2404f84e509da031c00e82eb0196034c00382630b4e275c2c780a308ba) (ReplayFast.packedGroup 6 0xf5c010825d151606020c8c75d0d3e00ec3c041338cc60bac23b8479004207bc099818105c2047a099c51b0a8a157a083c01b00fa198c01188a707ae3a02080c2eb088e0eca04fc01b00fa198c039800700060f44438809f020204641c783571d55040604f801b00fa0f4417584790cc6037e0238020813f001c039801b00fa0f4417584790cc6000c04f80f706ae0edc5f8819e813f006c03e866307a20bac003807308f202ec06f847302b2085c04a847710e2016400184e502020e3c1ca8877189e14ac04f802103de05146eb883508b617940ae827b05c206940c0819309f627ec083410180360f4417584770cc60164001804d02020b6c03d801b03be17b2080c1ef07a20564272818100f6146c6de891318a2157a06fc479114d01f6039807d058e127206cc3e318b501f602c8073000601c403e80d701be0364080875d0e361e0c3bd869f0566133c1e281d70266189c2fc8075023b064c093410181be01f4039805902020994001807103aa049a080c00300e2049c0a48a19000e03d408082cf023a18cc05d89ed03220294288411d8546091206cc0df00fa2594001807300e2006c00380d901fe12242728113063a39cc1aa8a1082031d840c187ac81b3000c039807100fa037c06b826504ee040411e8e1503960474122812701b2075650c8191800601c45fa822a81b3000c0398071024e01643ae871b0f061dec06c87910d9a133c2f881910c51072e001807300e2037c09381011c2a037c03e800300e601c402c81490eba1c6c3c1877b01b21e446d3828f099e17c412e86290d990526115820714310476001807300e201643bc879f0e3a1e5c3af87a9024e052415984cf039a17c47298621032218ea080c0df00fa035c001807300e201641e4884f03de07cc080811d1432049c10387a70a921e7a093c15913f904763ae871b0f061dec3bc873f0f1e052415984cf047e0a3c6c58621026504060ac89ff0456369c3bc40df80fa2594001807300e2006c272807701be0454089831c81bf01cc080815912ee07d412440d980b21d740e581d503b2213c39f878f02fe392a03ec00300e601c400d84e5024e01f406f807702020f8c0f98e4702260bac2af8535063a11cc23b8115192e03640fa87210efa017c3e440df80fa049c001807300e2016400d800702b2139408e89ff045627d43ae871b0efa037c0ca81930f1a28944ba8535022a2fec254831d07be218a08ec00300e601c408e826d13e504760ac8e3e80fb049c02c807d023a000c039807100b213ac0ac89ff04561d740ca85411449047608e81eb0ed2060c3c141eb83d61dcc0c1878e83d705642a4877b03ea068610b8778823b1f5c3be85490f9101f600d807d1c2a244203ec073003601640938077022607ac0d081ef09ca146c0ac818104ae036400c82db063a000c03884eb0a8217b408e822f07ba0d8403e855509a508be175887111b6110c0ae411d89ca044c18e811d11b6046c5468297189d04761ee8085023a08ba0d0c4e50a3604040ac80b50342092610b80d883d7139400d807300ee044c18e805909d6056416c82e305c207ac15185410c06146c0c0822f07ba091e43f82ea845f000c0ac8053037e1d743c183a9135907ae170801b024e01cc03b81130202016406c891105c20b8c0ac84e50a36060405a81a1837e05643be8da703ea2cea093c00300e601c402c801b09d60564272812703d6150c15e860304f60b8c170829b053e014c0d08cab0a36060405a8a1501b206fc7158da716a50686001805300e205640d041eb800601c40ac889700a6391c0d0c077006e25d44bd8971112a25ba093c127000601cc038801b000e0684175847308f211d461780bb071a14ac272801b08ea0c742398c2f08f211dc02c84eb057a37c413d84430a820b8c14d829f0ac2025427d82fd020e0a641578806834305641ee83d9057a180c13d8c7900460b8c1708180824f000c27585d106c903663bc879f00be1c7202cc01b00b20364089c47507c20baa080c71f0f66017c3bd40d982260364144815900b207ac17081ad020201242758dec8227040402c80851d02006a06cc10100b2021400d84e501b2143428d40d989f6040402c807b010a0124182804503d6062c00d84ed09ca0bac239847708f2325c2c480950a4205fc0e2855f0a56068408380d9077211042248447189e08dc4408113037e39bc51a878681b3006c0808059010a0bac23c847308ee011464b810708ba012401a8073057a036208aca1d04561e0a089c7bb1b221ed43698b450f79036664b809509da16244438e6b060a056408980d914c62a141038a9882271b6438081270fc903664a181150c2e186c31085f702261cbc3c388070f9a017c26780d9132d044e17c85b91001032e3f585490fc5016600d80cb00b102d605a8c4c80b30404001815905d601641ed88b707be013c15281ad0ab6044c1218dde82270164080800305d60f6c02782a502b222dc0d6855b0302377a02cc2eb0202006c123811300b208bc301815918f2008c0f4824303010166080824702260bac1de803500e6006c00181590b96013c15281ad03960b9c0f481e10c06252c02c800300d213b428e8587049e098c126824910021e7427f8286849b0adc39b882f0d761e9c4188149056a093403a82931c3d0926276858704921eac3d4852d09fe))) (q (ReplayFast.packedGroup 6 0xbaa1fbc9c503fa260c68c83ff031e26644fc89b687d3210c22784e106410f361d48310878f154c61043c5802e26c21e0c19911a10eae473839384e609bc585438f801a26fa1c6c97d001e28fa1c4ca5f001e260a1bbc20b11b90d261bf8a4d06123b3420e416182c207e2195cb7909262dba194c3251a710c5e019808f10ed0bf605b814085a711dc16a42cf809232c215bc2f312b90ad637884a701fd0ac65ff8ea71c590abe52f82a7801a269a14dc56d089a235c41e8320834b0694143c28705d50a661398976852f00240038c34852b14a467d4293865e110418f429180262a4a147c01314e10a360098a768517004c53f4287865e31ba13dc27b179e12645e3427b892a125c5e4426381a6008a127cd770aba0c72126c38119c509260ca8104847f00344dc423d80262c8a117c013168107ae0cc859283cb125444e41e186ce344a0ecc5211ada146a0ebc1bf141907560f081e51175074e6a48333039721c40d2c60f1aa9067e04683f6829305240934115877604520a5c401155d051e04788ec826b131c0a3413387620c5a04fc3ff013d04be0478ea881db0bcc076412d8ade3a6a089c08b121d042623d884c820f022c05e40c78716069c06340d3835e07a46c140c782ce0c1428b854681833b0c182407584522dda01ec3dd0a2500760838020803700f4276801b003a11dc239858480e709b40c4405b8fe61ca402d86ac80871c643b4805b0d39007600e801b0086198c02cc46705d5010e0608075003a00f402c807305d6031c021800301a6020c03540d389d6000c1b084e5038a1d743c187810f1e14c40ec81d68183007409882ea816b29440c9819512f101d6175800300e606dc05a8071037e007401e8059018e010c00184eb06c222b40a58074816b06fc0db801d007a0164039801b000e000c272866305d6031c0dc83d707aa0f44028851f060a285403a80b510ee0eac2cd8454803b034c0db80730036108c003800309d60bac0dc801d10ee224c24481bf07de284a00ec07301a606dc17581b9007a0164063801b0006007433183d707a2014418280b9837e01d6093813303261d9c088837106e628a200ec13500e6034c0db82eb0372016400d8003003a0c8c08983d900a204cc2a487691bfa00ec3f9401d826a01cc06981b705d606e401e8059018e139418e81a5003a075c298819f036e01dc02f83dd0e51007606981bf00e6016401e80d305d6031c09a81a5036e06e400e83dd0fe614c450b401d80e6034c0db82eb0372049c39582b509ca0c7400d803d00b2031c09a81a50172074c2a983bd07ca1abc00e8393006a01d42ff86070c4219bc060812d0fc613ec0ca8108825b1f8c27680070486285401084fd1cf220342288d4a8183056422a8457025a028c121812f0302035c72440b989ca0c740e985f30aa606dc17581b902b20c141c38c2f1b020f7447f8077025a0304093824303aa00840c0872b0d5e0f3c05c8919056a17e43d9879f047e0a3c32041a58a921da209ac07301a606dc17581b9007a0164063801b0006139409a81cb03d6145c1ea83e3060a0c7403b8051024e06947398768834b07543f981a50d5d07ae0db81b900061cdc3b987ff03d6198c1eb830500a2069435d41eb89ca202c02f812703aa076619a831c839706dc0dc84e51b7a0f6c1ec83dd10161dcc18e8077033f07540934135807a016417580d300e6006c2768007000605642728877033e0f6c75b83d907ba0de418e8455025a090c0c0859b0269067e0db81b9000613ac1b083d707aa01443b986bb0ffe00ec09940d3807a0164039801b000e000c275819f039621dc17580c703b2034c3c741d985d6000c3ae81d90f06198c75b83d7060a1e0434f80510a6200ec48f41d985d61c6c00184eb09ca0e5c1b083d907ba0c7434f807708ae028c01083cf017217fc3bd86211d21072e02c819f0eba00f403984e505d6031c0dc81cb07c20f741f183d70f021e3c3c1831d0a62075e0eb83a9074a2f6a0ebc15903aa281a0e5c1b90eba056427281cb1b7a0f643c18077063a0754501839d140107560ea8195145d07560ca888483971a7c3ae800300a21e040a581a5807606860ac89571235067e0f181a4831b004c62e409f813e328c2b987a8813f15e4651403d8036169401e407d859e1de201ec059000601f404f803d00a2014c1eb818d076e338c00d811b05b222920c6c01b00fa0164001809f007a01441eb82eb08f2198c5f8414d800e02ec38e87970f421b4405288ce820f01940e2403d8b96006c02c807d013e041c01e81c500ae375c01b8663060a13ac0ac8217029a108404a847905d606341ea850f0f42150c4ef879d12ae2d5a0c6c15913f626d410589a8829b056410b8037060a26144c78981130e27ec3af86a10f361be43ce8295032a063417c86010b0100f6083801b00fa198c04f805900e605640cf82eb08e611dc23c8021042e051404a8d33060a29cc0d08937029a0be401e8764829b056410b879d029a20020d0c9430e01067e275815907ae0f540dc80370a8604cc3ae878f0f0214c426981a0826706fc4b94107820e067c0be8133034b0b1c0e141338036041c03e866309ca05642758059013e04cc1eb802104ba0f540cf84d71afa01cc00180691952006c22983bb19c604620cfc107003601f433184e502b213ac02c809f0266) (q (ReplayFast.packedGroup 6 0x13b400381291cea0bac1e9806f1ca20c14287877d03ae0f5c0408017024d04a602e84e501360bac23c84830a11046e27282eb076a11e4241831e8137006c00184eb0956383202ec1150136006c10c800309d605643e4811b06c20d940e2877d029604a41be837b00ba09ca094c01b09da001c2558e7505d501760c584e50642000c275836102b20df41ee837b07b20174094414b82b23a0423c824106fa0f740d786a70ec6017602e80b48237116c00d82190f92026c0ac87d5023611e417581c50efa179c2f5859b05b60b741e1834d0f8a31e41ee83d91205046e00384ed07fa037a04dc09b01bb006c0038dd9017a33bc05d409b8136006c10c8007000606cc08a8e6301ba12b43ea40dd803608643e48007000604fc39180dd0efa017c244814b036a1eb4052811b17a227c20dac01b000e13b467783fc82971f243be805f0036286a06ec489000e000c00d8219027e1c8c0e081c70f5a029406e811b8212001c55a814b13d60e7c0da8ab281bb037408d86fc839f04241368109003609bc55c41c78c12071a0d9c09b01bd0456084801b04da09bc52e8af481bf006c2578109043216543ea826d1c2d026e00d800309d60d9425584eb00060d840e784ed000e04542728d03063a006c21e809b07ee04240ac821701be38cc0fa8119058608cc0a0c2530049046668687b281bf056410b84eb00060d9421e813f1a060d841f884430282025406f8118828308dc0ac821700360424737871f0f2e06cc61389d281371394681831d09d6000c1b281090036086400381590f82398c3e48141042e115c3cc830d0fa20fc422187cd046e026c73787ac828313b40038115882a0fe423b8584821308ec115814103a2006c25581150212109400384ed07f211f42728c710bcd04260a0800709da074400d823b036e12ac1fc811509d6335410c800306c201b4105810907ba1f043e487d105d60c3420a8456828308ec0db81d1022a006c001815909560fc413d8357052201c403683dd05aa3a04222814105b20b6c72d821105010a46115823a84f704540e8801b09560fc4003823b04f63abc2f34281812a29c213dc4eb03ba08aa139c1af0ec508ee00d8219047609a60d4877c847711640e881150522006c2768007000613ac27284ab086e0fc447c839308be0d8411d831d07ee09a47478eaf0886166c13d8c79064a0a02134c29109da074400d84ab000e10dc1f888f90726117c001811509d60d846168e770f0e09cc13489f500ee0f740a282d3008e3a043c886f70bea1b3222fc01b09560fc472881a90cc61e043c382f90efd10de0e8801b095604542768007000613ac1fc820b06c210dc21fc3d31d4d10de105845905220c1400b83928417006c27281d10956001c27683f90c720fdc22c811502b20d5c084820b0482228c13d843712b206bc0cd8da48417006c272800709da0fe431c83f702b2105410b820b1c6509ee00d81590482228c21b8959035e38ba0e8c01b043209ec3ea811509d6000c0e8427b822a01bc1488af7092e2d7a109c2c90bd5074644981d1022a01bc00d84ed02b213942f385eb18e20b6416d82c30592120423e85bd090a084c617820b0299074608a800309d6383400d843f04f607442f3443f89d6000c08a8c1506c909ee08a806f0522006c10c8b0d07ee2ef424b87d480df13b4003800309d601bc1fe41158522006c10c811516ba116c13d843f17a22c3221fc007003606d42f34115822a13b4003801b04f63054483411588b6045400b843e88b7006c2564281852209cc5884115822a0a4400d821916162ed42568bd084171164148827304160a0222cc01b15e9082e1058b1488af056410b801b04320fdc229c0cd0f3110fe148801b043205645778bd1166d045600d84ed000e000c0ac84e5095a09ec47c8e4507fa104c46d8d55067a0c141ed83dd0046008412e8e79016e11440358d7d0302078c08a427b803612b41488219087e2c3c13d8b4e887f056421f8aef0026295221fc291003608645e84291803605641488b3e887b13b40038e75088a10ee59e80bc886f10dc137826d163d10de5ea8273162510d648680ad05ae2f32117c22f152910b60e48cbb1ac910ae20c8bfe885300b443d4427811e381c4af42e587be0b92212c3ad05d50f0e0df8a1086070c0c1e1442187c601b2181c413065e0c0a201c4031bc1101e27084070b8e096c2c5440789c21612201c4df1be90fde1fb826d04e62f121fbcb0d04de2c6a150cdab03630a840d8406380c600821e5c16b1b9236820f6c1ed0a450cb62208ed31d760cb418243c389b60baa1d1c1e919ed0d763318e2c844f0e1c1824223865a30ba110ced306ba39ec18242038482149c019886906c107760188ec0820b10841fb89bf136e27142d588f7020a07741f58d190af6254c2118427085a07f410189bb02d205b4285850706460f2c18d82231a21077621083f7137e26dc4e28c7d132605642d582ef11f623dc1ff8403080e0c2461783670646344c2858505133205b40ee8c5702d225cc0fe835103ee15f40fc83c3074608841138ae4820b271421083f7137e26dc6e5810507fe05b461783230a1510864d3841d8026260a1fbc9c5136e0fdc4e4810502da142c1918c2f07fe34641048982820b059c0c5810487ef27144db83f7130605a4104816d1a3234ac2854401867a) (ReplayFast.packedGroup 6 0x45c1618ea702820bb2025c05d09ca13b400380030b4e02a427284ed0b4e0484023805d020e0074190801b02b203bc08b8ea70bd60b6c1088587009602f4229404b803a056408c8e3311a61a4c76d8e6e808f017408384ed000e13942c283f901aa012c09085a7016e01740778159042e007400d8007000613ac15a8e8f06c22ffc0388047029a01dc44088d2809705642768585042e001c1fc801d00ba006c00184eb014a182407a81170586129c17683610096011c0358c3700ee01f403188811411035602e8107000e000c05f80c9814a03d408f82c305c208ca05fc01b09da13942d380b7023e0b642f440b789ca13b42d3805d000e000c054c63d01e9020612b802480b313b423f8260809f1204175403b80ba006c0038003057a0ad200ec04f01aa00ec00e8e1500b2017400382eb08ee041c05f82511c6d013e06a810d0077007424282eb0602000c02c80a9016e0174003803b01ea007424282eb07a20f5c14e803700060bac1e883d7009e0f5448480808077007424280a905d60f5c1e883d500b202dc02e84ed000e000c275811501fe046c08b82a50546019474485430b160324269803a8237007424282eb07ae0f4400181590236047c131805082370074242830105d5045600e848501520bac02c80b71212385402e801b09da000c275829f01de242c44982b903720eec43a844f1a7622f42c540a9803a12141758059003a121470a805d09da001c001815907aa0f441eb8305004602a418080d3187a395408f806505b20b8c14f825f019200ec269858b1bca106c11a83fd01d6030a01dc6a10ebe00ec3ce40c9803605644d989cf128e2634102879881530c0400183d107ae013c18283d502b206bc01b808182b206bc032891a80f304dc034401d8236045404081f300f2117426b80d500b2028c02e80d7000e13940128e9f003a094c12b817f017602fc2b1813708e605142958861006a0e0c0b780eb0191007603c805909ca3a7c26b805d0152007204fc09f00c61e8200ec08100b20354012801d00f2017427680070006041c05d890908e6112c2228a6d02e60b6407a890b0b12047c022815c810301e406a808100f2135c06a805900ba139418f811b02260ee208dc07901a2016208ac0d5022a01e402c80d10049045627280d50a3601e426b805900ba001c0688e9f0512094c05480ba80f3016402e80c501aa045417583d700f2008a08ac0d500ba001c00184e5022a03d417583d507ae146c01180d500b205640c0828905c6336c08f411581aa006c0ac84e505d60f541eb851b0046060406fc2dd05c609f206ac3d305d6016402e86630906041c062c13901b9018e04f8ca30aea206202cc01b09da139402c866300c608dc73e8c7080c70164331801b09da139473e80de80b3031403180dd05860164242801b09da139406f405980b20314031801b01aa0bac24285eb003613b427282c301bf169c2f340d5818a097426b80d4818b00841eb82eb00c6006c06e82c302be179a03cc3d7048501be333812080c7018c123846700c739e4031406589d6150c03c8e3c80c7031400d85e709ae018c22383b880c701940db805d0036001c00180df00de0bac23c85eb00c62fc476582d91269037e06f84e5022a0bac23b847903e1045606f84d707ae2492084c01b0bd1037e16d80dd803617aa052c0df0a990196032877f00ae017406b810900c61b3438d846f014a03743bd40a5856602942d18d72821311e417583d7029d037e00d80de80cb01940a7802081bf0b6c170827c81bb006c67740c5821a0baa05ec01b15b209bc573408188f2008202ec01b00ba2bd4614810880df000c1ea842080bb01bc02e801b000617ac0d483be80df01bc02e801b09da139404080bd18e206a42f582c903720bac242815e817b006c2f3408180360204053c2c10bd5020600d806f00ba13b400384e50586029c6388e15046602f424284250101029e0038d2f046d020648380de80df006c10c8269003633bc0db805d0036086403786d508f2020416482fc810306e4175406f8036017400380c500de02ec09e85ea80df006c10c87ad000e000c03780a51d321c8a037c10903f2056455d8109040a290202ec01b0432001c001808101ba04fc08a8e630e4601743d680a5038a029a02ec1150036086406e81c70efa08dc02e806f0cc61f0408d800309d6077c1b183050f8a12ac1f881d705f21f32053c77d013706fc4f6406f81ba046c040805d003608642768007167a026c03783f91ca210fc18280a70f8a04a43e082fb158d029e08d805d000e13b404d83f9087e006c0378e51060a020459e80030756052c053872905f61c9a053c01b00ba046c0378e51060a0eac06e81cf0102029c36e82fb0db1052e003811b00ba13b404d83f9087e006c0378e51060a0eac3fc82fb0fcd04a600380030252398a04dc05d0296046c04d83b8836711f42de88cf0f99057e27684e50b4e385473e825082432a7409086e48297017400d84ed09ca0c7c73e88d70bcd037604080dc82531f440538722823701741db808102be0172040c1c5010204a408d801b043206fc3be4129810227ca08dc1090036385a040c01b04320424136812900ba116c3ea811b07ae052c00d81c50efa02041e184991435052e02e8129000e04fc36580b719ce0eea094cdd9021209b400d821900ba)))) (q (q (ReplayFast.packedGroup 6 0x4ac6908dca808f017c6af40438086011a02fc3ff1b95017600189f717ce267202dc00313c5016627b81a4804b0094068893e80a313dc0e5831e807f05ec667803f032e0ce40308e46809f00dc6c0404b882e3212023cd7505263adc19040438882105c11182ea807b000c1798c988077000c1d0403980060ada01bc3410801008623f847b004100761ca8391082614a4449401b938226f408289c6800f16fc1a3851a800700ec00183d907ba008400384d70c5d000e01c80370076007400184eb00360714041806b058a266c028854300ca270a00dc039007a013c3c781430d3e00743c1803700760ef402e80d70036017c765871b00ee1df42678928807b0074027878300721e3c01e800309d60d8401b803b09ca0f840428083008e036418e89c30aaa012a01ec039000600742758361006e013c01d83450cea0f940428083008e03644e181c50eba255c3c04039800600742758361006e013c01d815907be0f8c09880590ab6018c18280d30f0201440d0875c806f013c01d8159006a010c01c803707c6156c03181af032100e601d8043007a007400183dd00b601b401c806a80b7071401d804307ba00f401a804f003a056406e82d903561d7402f80770239010e01d801b02b2016401b83d907ba0084011825d03020b742f540378086013c01d84eb00de1e0429f80370106071201bc03510b605640d7801d00ba006c00180371006016c03580e901d61f143fe85cd12a1016e42d804f0f02001c00e81591106016c05a4043806a13ac0ac836702c60d9c0378003003a13ac1b080350076017406b854300e20f9401b833d12461ddc3b4869d0ee6010c02b806b079e03a407585ff0ec61dc432b81348087013c3ae8003003a13ac1b38361000e0444441804280e313ac1b3854300de000c00e8361009e00ec1f08083060a248c0e2875c80df00d40ac852b035e0192031c03b07c6007402e8003038a079c09d806a80bf001c00e80030555013e01d801d000606dc027808300d9013e00e803b009e017400184eb02b2017c1f183db0262156c1b0867501a630f405c405f803a013c667803b068a001c26b801b09ca147c28d805f0032042c44d806f0135017e027803b068a139428d801d199e001c26b801b004206fc50785e70bd6042c2dd82d9048a0524719404f809e016601d815907be0f8c098802104ba2a9a027c0070076135c02783d907ba014e3178020809f00ec00d805900a6013c1f0828905b617aa02cc0070ccd013e01d805307c20c140274053803a06dc01d83e500ee0cf4093801703ad011e01d83dd01f5001e00e8003008e00ec02983dd00d6135c1ed8159038a01dc00388a306f606bc05a87690eba15243b94053800600742758361000f011c02e801b000e000c2f385eb1d9608c407f80c308a2129a027c003003a13ac1b0803b07ca020c00c84e50a3e007402781d700a6202c3f181710e95014e02784e50a3e007418e804b00a61d1438b832500be283a029c4e5003a0c7406583250a02283c02f8736809f0714272851f003a0c743c1878f0efe1cfc280804b8b420ea41d28bd8808f031402e403d8076021c0be88a8807700f406d804f003a1394029804b007a017400d84ed000e000c275863f0b4e011c33382eb0bd239d423f848300b20af401d8c2f01ea0d8441b815c808f014c27284ed009e00f431f85a7008d013e027803c80a73a0401e404b807a3a0401e8de7007a13b4272804b0b4e013e12a82c301b608ca025c01d00ba000c0848047027601c2023c2c7021100f600e805d09d605640238e1500c6013c055808103021464667803d17e22aac175854108ee11f42e0833f0b7e044c03e83c9072a019426982ca807b013c0238e1502b2018c04081810a3200f415e8062807b018c04080471c2a013c0108089003a02ac275805d0036000c13e88a1053e1504029809501e60d94025803c812b01740038003092203da040c01b01bd013e012804f008d018e023806305d6120470a801b051216fc378406381ba0174023850d020e018c00d82c305d6048423e807d0bce120423e8c2f003616f40d98aeb04de2b7a031c0470096018c023807d010229e40ac8571042e1eac3d0801d0006102c04c85d5012a2a3c54284e906122a241b3812a812b05642b882170f42102c04a80999c2a006c54d8c2f0902357c2e4409590da056400d8a6f18a62982040c04700fa05640318081013202545314099840e2a1404ac04f185d02062b8815913a2102c40e801711d6056400d8a6f003a000c2758365102a124c53340638ae2011c0ac82170096018c37080990f41018e0238571009601f40ac82170822103c1bb804700c601f627680070a1a0fe2031c04705d60074272848108ee0c746178e3317ad012e23e82ea808f006c02380a7008e017427684e500c6122407582eb00fa161c02585a71b1a110c211809f012a0fbc551404b8096011a03ec04705d6006c27684e5192e3634378406380ba006c27680070006056403182170b0a0bac23d807d12c203f203ec0811295018e2768587008e056427282eb0096169c6c6809f060e25b2025c01b0de1011e02e801b000e000c02380f701fe0a7c15e827c808f011c46d84ed0b0a05641838217013e25b2023c05d020e011c05f805d000e000c0644047808e017408380070006012c052860901ea) (q (ReplayFast.packedGroup 6 0x10c4b5411b801a2722081ccf9148d038e1cc8acc818b0e946dd406186b62832025c9690087038c021804b05e2020c0628afd01c6031403080dd99f22d72030c06101c603145c98b5d04e203740fc40c58096113c02183b1018a100a071c04b011a010c05480e300c200444e48121010a2662071c04b011a010c054815500c202145bc89b914e60eac57c81030932038a030c1230086012c046844f0ade0fe408d82f10016222419b80608247010c025808d089e15bc1fc841505d6235419a831a820f365c477404b8086012c5608ca511a903ae5ba8d0f14e503760a78b268097010c042804b01ba04bc0758af716ba04845b440eb809603742b7812f16ba074c64a84df06ce0d4c2448df88097010c04280dd00962abc13680eb15a615a420b8ca681d709b45fa8cf91575012e06e804b01d62c1c5d6889519f22cc2075c04b04522fac0fb8b050412294a06ec3271492010c042812917d6361206accdd118901560758054815b0db4663404381aa02b406e81230085037e13785ce81bb02b4083804393e602b45058cf9008502b606a812f0159031606e831a815b037c05680c501aa04fc0918af701aa048c29b8b08827f041c5574123894200cc5f2814281bf03146ac829916d102b605680c509ee0a6a056c12901460354083804301be048c0568015002229f407689828247031406a80a3020e04fc06f8237007225fc09180110432256461988aa820f035402184a1028e023c019810707fa15a415d88371b9205ac1518214820f0354019808f028e128402184410406228c15d8e5502b9037e0518237027e037a062c0c501a9037e0e281d70b1e037c5ac40d5820e06340aa80d51595041e0c6810701aa06445c84197818e064e4de800d14ed064606a818d009606441148a771a1e2e3a0c8c0d516b9063606a817f815e2db2097c4db066623c461740438086291c097830307020aba097c04301aa2c9a021ca47008604bc1818381029a052626d8148829b003c4e3412f8086291c06a81071721010e523817f025e0cb4181836707020dfc0c681910676163c021814d16c226dc5b1819b039105360a68ad7155e2334569419186060cb426d808d0322138447883f883230234190835900ed010e02184171b020cbc203414d8b1e35840a68b04831b03dc6d9417f81aa0a320bec0110072269a0bac193190d053e1028a7681ab035422684f7194a3a7206ac0d5029e05541998c850826014c75e815502cb022417381ef1b2a322a0a7c0d5190a3254209838705d5043e087801304122cba087c10f14bd035606a826b16b2035606a80e501aa036611f8a7281ab0354043801513ca356452940d581b2021c0a78a49010e15bc227808d1086035424482eb066a302418d414f814608dc0e281d7027e283406fcaf900ea048c44f40d981b2113427b834b064238441db40d981b2037c0aa8165029e29cc00689b919da05ce67c8af882cb00540728ced1c06294a06fc0df01b1058e0c68c1d162e261a06fc155148d03660b18d6f01be036402080d901be05944ca41719326057e0068a4081bf057c0b8808716d2037c57b417182be03640b7816580960ccc6428c950826014c1ee8089059e05d40b2416f98322fdc4e5415f82be058e1998c85192a104c02983dd11e1057e0af816196f20054541415f9bd204a65bb8015150103960088e2681b303642b38abb0026293c009838d010e019413884990b9d036606c8b2101b2004c54980d917a6021c03280df8932332206cc0d90a6e2cca06cc0d90026037c0948aac81bf004c00780e51322012c19d8c8507fe263c13a8d191315036606c80df1692005453740df81ca037a06cc01700262a6c06c80e5810e01940918271093203920aec169061e05aa0acc2071a31053e0aa8b58816716442be403f816600fa0a6cbad03f62eba01fc2f1007e002a0a5c4130441052627b8286828b0b8c0ea4143833e0fa205cc08d017100761c0801c800f13cc00341418942109a09bc37f047104be0978146826b0f5c77041318a4a0b7a094c22903ee08145414127840a29ca090c499069d047e1b68d1280c30084030831a814310cc05083ea823b0bc4041411b889e0ebc47841198c1e0eca08bc07b118900be017810a822b289c46341138a9e0d9c0c583c682232ef405489cc821b318c67a40c18686030204ac56b012903a617780e882170bbc0054109873a33a205cc56f0171041e22684f71a9102f613680bc820b125460340ff83c219d207dc1e1192903de2b7849f0a52000441c8365003a0fd43318c2e81eb0c641dc40c58ade036c06240f385e601f2077c5c51c5903a6045800a80a3338c4b2885f07a21294294885d00a213846fc40df952e2eea06ec3371099036e27b809e81b3005c5dc401d86f20dfc24f80d90002007206cc8db1b65035622480d10875034e1c081dd0561032e01b8e2c81930e044ad821b0b8a0c12062c49f0a5237e205fc4310b5902f60b0818681730e1447888f8816f16fc49f402586860092001c003052902d60018c748157000c62a40a980063752053c0031835029600189ee813f000c710409b800618c204cc00317cd02560018c12810f000c650408580063112041c00318ad02060018c9280fb000c63b4077800630aa038c0031989002e001800a80df000c278406595da018e0098a5280bf) (ReplayFast.packedGroup 6 0xffc0588ddd172e36dc5c440b19b0e2b2a04fc3a9037e153c0ec855503b500a60a38a10800f01ec01482f30076001c03e81dd00d202c447180ef01ce13cc04f821281df0b8c0f488ba81cf060417088c8800f00ec0ef807b005202440f1811717d201a41d680e7036a03bc6c98006822f078c0f081c305b20b6c0d6811719ca06bc6a08007800e228a0f1c03b00f600a40f3806901ce06d40f182e703d2045a0f1c1ad05c2078a0f3c1e103860b6c0f1c181022d078617381e3022d077e03d802905ea021404c808d03ba232c51841dd828a070c16c88c883b72b3c6708b9483b32b446708b9683af270448089b883ab004c54141d392e6324450b41d182b6004c1c441cf82b6291a0e5c4db116232120e4c027033a083c0b341c7833a39640e1411982322fa2013c17719b900960bd8d8f0686009412d82590a463b640134023868605ec6cf8675059e008a03fcbff02820e04478807f085106ee17a81ba837b0a8c0da41bb811a02620dcc08f15f906d601488f2836314946d44025804a063206bc16d0859022626d833301ae321449f8ae108fe376c04441a385da068c72c403785d600dc113416785da067472c415d84fe05ec6cf8d8f0686357c15081b10b0607b20a5c17b1b3e363c6e08167197a096445f412d83fa314a07bc0f7029604b207ec033094205741508e55079603f20d9c493113901b61d8884500da0b144cd40ab811602aa095c36d025506be016837d1159059e0b38dc1197a007a0d5c3ff1bc506a61cf835105f630420d2c039009506860ce8166833f155428385a90b0d066e29488d8832301f457e415d82d605a40ae83a301f906360bd83431d4906261378db0804b05ec012402181ae0082083c2f7020d03be0148bca814308a405040d381a603ba0bec0430869059602182d682b33acc0254155873e0c5431a8354828f2f8431a8bee8287105c5ff4141870212840a0835d107d04fe1a5804a826f0dfc67141338a521294671803319bd03be000895b070203bc1b1412f84da358a094c00f13b104961ce8c90824710c443c8ce081d3048c02180e8822b023408a412381d2012c0918b2116460b5c0be412381d2012c06b802100963acc3168b21165a269c1e08aec81d300c459240d78666321426d8132804300cc17984db01d20ccc7598c2f060a008406b8089127e07bc23f8c8a80170bd4046800a823b125c13885ce82270bd404140318226291a005c0310015045622884e6822733ac0898b26812b13cc04a411394be2c84089811516663b44153411584de309c0fc820103fe250449e8189037a06ec6398637001a269c1c08e2d1aea0c8c5948d39118208b2089c11316422cbc52f82ef17e609bc1368b3315da14a475680a7165238745984113822603e607c82e5059a04da089c1131642297c5948b2f165a2cac5f98cfd113a1554132826d0862122457681031576311c4fe41139642297c5978bf304de09b45998ead15d904462078e128183351c71640b789e60d0c33a80c1016e0762086c03301d1040e1d48e1881d700041a48e7e81c7243401d409b86ce14ea040c37f070a23c4184406f869601ba025c08116ba0204021804b01be2d7a025c0810136012c06ac90d16b1012e040804b05e22d6457b80b51831026e088808181020ccc617804b00de0ffc021805917122e4404d899f1169026e037808106660c14617804b15fa074c0218b8907fe310c6de8c6306350206025806f15fa0bc404080b518462db2030c40f00c1020602182d716d90086010809a80df01bc19980d50101037e19980d5860a30bc1ff80d481af0ccc20c805307ba059206ac3671a590206037833b0666012c02182f101aa0c1402c83670102040c5cb80d7010629e4071804306a6309c6878489173a24ec5cc40d780860d9c06b408186660c141b38043185e020408a80d681ab010c57f406f80de035400882f100860b5c05a8e2681ab012c6c2406f8096037c53980d500de2dc401f823c81ab010c5b78b7904de010c6e583ff1c9e1594653406f89f62be45398ca509ee010c5b78949129a0bc42b5810d00de2834292811d16e6093c563855500262c8c5df848b091a07ac4dc88c700f603541918b75083e393c0758d650a0a302c5f98841043e08942d8836904ce076c32240d5918e01ec1918d6502da0352086c56b00de36e42928b7281bf010c5b7804b15f20bc45bb810d09ea2dc409281130656037c5bc411396ee334c5b9809707fe267c5638083141a075c1d28d1f02260d42086cb7700862dbc0258af905e20434591803f16e20494091832b1c022b1c03e80d8824b29cc5ba8e4f00c104365398205021a314c5bc410d96ee010c5b782f102462dd47278159021a2dc2091ccd300b62dca090c40d1b9501861048d188097012c0308b5c823f0a345934061809602f403040fb841229da030ccf9164d012e03080fb00950186030811180862d7a030ccf900c1035e0928a1280c3010c594804304da358c53c404b8096018409080d7023e2434054833081af012c02181230242018406b8111086a04a400889cc8253000403d81a71bde30ec02641118086012c09080610616004408841238242012c4f3412196b2012e67c804b05fe2912025ccf90095040e5ca8c03137d012e030804300960b5c05480430789018608182ff00c2040e0818043176e))) (q (ReplayFast.packedGroup 6 0x9dc13c8a47034e37240d140938142024c06140b7883e224404780b6818b128c0be848907da2dba049c00d0125030e0508e27137102ee05d80e50176028406c40bb815e347402540b380222daa057ccbf0143028409b8005015e01bc0598c7e815f04dc059804b16b5028607480af014202ce07a8367026e35a400240af826e012a054c2291a1d028653a8cf114ea031c0734093802229ca03ec439113101ee6c3800480f3010c6758b5a80d309b4174406794ea3a345c0801516d6348c57d82ef069629d400689bb00fa01040508b851b72029408c81e10bca070a029c08f005e361c0524027804e01e40298b8300ce012a029cb65003e031c034401f85de2e9c00f8b99008a2e8467c8d290aaa2c1456980830206029200fc053022e33ac00f406794fe032c033406b9b720292029cbaf00d6029403d8b9900f2014c0028043170602140a88b0480f701ac0528baf00f600140498b75121a04ac6dd89c5073a02a45c1409380f6001402f8bae80f701ec03580a5015e2b4c04981491a522e0a057ca7f00d602945d7809301562d94582826f092e378c5fe83ff17fe271203dcbaf00f602ac5b2811d1609024e0718b7480f72eb45d78ad31bd22d92035c06b173201ec002805300f101ee0218b8300f6361c5ba407b802a29fa035cbaf00f601ac5ba890d01262e9c68f819900722712049c3e71996149c6cf8e590a8235e470585e280d72ebc1f3804500d601ee062800480d72e840df80f9174e30c468f83a900d63acc5c1407994fe00545ba4067801a2712029c067138a0504029406b938a06645d3405380a60e04034c9c500cf003453f405394fe00344e281171aae2ebc5b2804d8a6e0292013c28b165d00960ca8966800b02bc5b68a7701de00145c48027032e2e32002c005004a047a002c0af16da01340028b8e809b2e2c53b8b5d0412018444e8d0f081e33f42bf858103f22e44244821d084616a413285cd172615ac2e984df09b100960c9817f000a031c5c68027004900160c9828d164e01345c48b5d009600145bd404d804e35d45c6838b032500160028d2919f206445654049800a01f2022c27f004900d614c80a4804f009c5c8856d16ba007c5c98a77006a01145c78dcd17e60ffc13881b911f1011600f8b5d004e2e442b68a77006a2e4c482808f10ce2bf201ac1fd04122e3c20b858a804f2d7401a8027164d00d600f8b9316ba053c6294027804e2e3c2b48417120a02341548aca804f010c5bd801f1726009c1ff80fb1b99009e2ea8c2f06120c8c1b3853b031605ac0fe8313016607da00fca7700262c9c00f808f01ba2bf200fc1930ade23e4209803680330264002c03505de0bd4067815b000a05dc0b88dc9004e371c00f80450092107c727825b0e121b8c3fb874f103613042388093019100160268019000a04c403d805300d204ec07b4053858e013606782f505de07240ce8167026a019c0e0841f1c9e1e243e781830ed9006606782f505de0014051805300d607240d0819d02ce04d4033817b02d60a140e082a30b86107c727804d0f121f3c3b6881b00320ab40e6848f0dc501ae02982f105e601ac05280bb02720b1403c81088177014c17a800905e20342035c00900f604f406f80c301fa11e405d4067819e06740b381bd02d5014e098806b00a60bcc098806b00f600240db80670286037c061810107a221bc6724143838e033a09ac0cf033a36fc0b34131814a0bc417983bb038a042608481bf0f09034616181310186034422a413185920b0c05d407985e2001417983b507ae0f4443d406785e2001417982c5026a019c2ec8cd90769014e17882f3077601ec00283b309ae0f441e98d5700f2014a035c00500f62fa403582c50386051455081e082130ea41d28b7a81fb0bd400482f108aa030a07bc00500f63a6403440df800a0afc1608068819f0bbc52340c98496319406782d118f502966b780298052284c0648a1b014a017c50840c9814a012c0648a0f05de02945088029142639cc620810903a627b403e89f28193283c06f80a5142200a4509809707fe39cc6ee80c913d9037e0528a1901ee283c0148a1301be2842052cd6f0196029207bc9e50052284c1858a1103ca06cc6ff89f3143627b473980f6819300a450980c9021227ca064c0291426032407bc2ef00fa0d441b381d301eb19d409840c99b76286a019c4a10066023c482884b028203f2052c0c913c900a600e8a1b0052282c04789f304e2279400a8a0d03022fcc0068a19028625ca014cd6f120a28644f2801d143628b4505401d8ade00a400089e5030214a424f88391c1a02941b780f507ea007407b41819422279407b804319d6283a07bc0151419032600689728053010c507856f030200a429480c901ed06065068043141e15bc00889731d6a00a20bec3ff012e393a0b8c25904ba05a208bc0cb01ed03be0098b2681cf00344dd40b78ade0fec46d8d7081630c5c09b8b6e813f046c5414087801a29d2036c1711482004c0208aba800f001c0434055805613dc6fa83b1088e0c7417588a307c23b141af806d00a9001e0ad804b194a06940038eb3117205f4506853716f1018e4748062810f073c04382ef00fa004c53e88e914a5021e0ad81cf013e021c6bf409f83be001c05b81e70231021e0e7809f010e056c05e8064813f31fc04f8d5f11ca) (q (ReplayFast.packedGroup 6 0x3ad201cc001016900d6000803a805326ec1b98b80804300a4002802102c100a6541811b004b000401c401980020062010c021027e2e1a010c0011b0e029400c809e803f010c0444009800201c2003c1a50003001c00f890d011e2ddc0008009000a036c5bc803507ce0094051809101b201540264009827e0002003c00100b2023c00f83e7000e2ea4075800500be348c5d88041160d001e000804b011e00240038021007a2ec2004c08f000200d40048b3100de0014759814c801301640004007803e001c000890d16e2002402c8ba2801300240008007003e24345b88ba500960086000801f07ce0094051805101210026000804b000e007c012843319ae2c044868b7100020f9c0104001801200040038b7e801300240008029170d0026000803f00122e04000804115f500fe2aa852b0a960e5c0008035003e0f9c01280a3012225940338004807b00d4096803e8053000400f890d07ce2dac01e802700522e04075805f000900fe0b581690316035a01ec01f07ce00940518001121a2dac048803504de017c00280eb170236c429b89bb013a0292014c001003e00d40888a748013007c1f388e10049000600f890d01160024012843100020fbc6838ce1091212545bc839706de0012004c01f005200240028025003e10c40038035121a00044a4894d16e229cc6ee8ce102461014204839b074e149c33084d507de23f45b9865118a6309c0c48375040207fc11285570c8d00260128c41003d001e01e801f004a34a4023803d1abe0ffc01f833b006a007c0128009164a267c5c28095000e34d2023c03d004a028c1f9827f029500fe01e833b003e0f9c01f80ab008e011459240478156009c050803f007a00d400f83e7004a10c4023800501d60d0c6af8045127e2cb4087821708e6175446f4047814200f4023801e815700fc074803d004a028c0bc818c814300fc01e801f07ce00940518b331b1e06341068044807f00f419d8c7f03aa00fc00280a1006a09bc174841c814300f400f80c1004900fe00f8025017e075201ec01f121a00f401f8b6c807b007c01e8025006a24340508b791bd22ddc6ee801f07ce0ffc65a8e4e8143007c01e8025000202ba03ac04115f100fe00f8025188200f600f890d16d6012c00f890d00ea2de401a808f16ee09bc01f8b2317ea009c01e80aa807f007c486803f16d5023e00f80350b2e009203ac01f121a2dac27a8035004a023c06d829700ea009c698803f1645023e00f890d00962daa01ac03501aa007a045c0251a52007a01ac01f005200d45ad8005003e0f9c01280a30042024201ac13f16b500a66948024803f00d4014801f19fe312a031ce1b1202108c1cb839d02a6001200fc035003e00a403180e880ff013c045406380c633e40478d85011a013c013808f022e28b45844035803e023c57b8a71002a00345ac89b700f2001408b807f006a2da2031c04316b6023c0218b2519f22bea014c28f02b6007c0478065003e056c523804f112a009a00fcb5f0052007c5be816500b22dba014cd7b005200945af80a3003e02440748b7d02ca2dbc5ca806303fa05ac0b4818b02da10b45cb80a119e62e72014cb5f003e00a40b28b7c80532df419d8b6e803f007c6bd8b28803f29e45af80b1004a028c04880b70052023400f820918a62e74126838e816f031c1c74029804a028c0488001011a0e3c0cd8b9d04de02744bb8028813b2ffc1c0842b1c5a000421288b1193603c4762408d99d60012045cbf3004d018e012839903ed0096036808d004a018c5948b5f0116024e67c8afe80c700940098c58804b00940318159004a012c049806d004a018c04680e90113072c044409380c600940ac81d080c724340318b2300da0234049808b02e5018e036808d01262434539808b025e2be2012c09d02b60094036808b00c9009604e815b004a00146918a46804b027401281cf01a62ffc29483ff00c6378c5b44063804a01b404e81cf01a614a404680eb0116018c08e8baa804b02740ad8a4700da02340758025016e23445b140b791d20324538409d818a0274018890d00da022c04680bb019e2be40758b03016e2c2406580d081bb0f3405240d184de01b40458db1133102de036808b019e243457c8a530002066c05b40cf99f202ee036808b011a024c57b80eb16c6033c5b48de307fe2ffc05d89b6819f01b4046809314e200040cd80c9801a26da04ec09d000a01b40458af7011a348c049409d818a0014036808b121a02746758af8813b243413684951a4629cc04e83ec818b032448680c516f6348c5b540c9818a29d4073890d16d600040cd8bff03562e1a062c06d01162bea05dc199190d02de0068998816300545b740af8a52048a055cb7304922de2053cb5b1a6e37bc0fe887d15f602bc6298b86806f023c2b688f9082629d401b80e68083010429280b1017602ac17980a7016e009c06280a116ee10bc1f3817d07d50316205801512a62a0205bc5250156010417980a7094a24ea058c041062e347470480b0815702ac18580ba815702ac18b8040815702bc050804112ca0e5c05b8b6f0156030e6708ac6816f010468e80a112ca0e5c00881d6812703545af4041800a024c02080a1017600545238c4917da29ea020c0a1018a028404980bb0186367405b818f02fa2dbc52380491bba0102061c0a10126) (ReplayFast.packedGroup 6 0x26001c00080030019000600380010119000e02c80028003001c0018059000e00340128001006a055c0524001800a00040038035014a0024086800b001e2e5a004c035014a0024007c1991a3d002600480e8801700340038d2902bd001600080e9000e00344df8d29001604344c9400381d2000c006800700963acc00f4003800e00c40018d09001e2d9c00180a51b0e001467c8d29160e043456a400f8002000c18582ef001e00bc01a8019000a0574691805f09f22c1c580802101c22c0c02d802700c2294a001c00116be000c052802f0125000e0008b9b16be00441858057004613e46c38005000614dc010401180020bbc0138045172a01f467c8acd15fe020c086807b0149001e074800700222d6406c8def03fa07e4137826d00ea2de2008c007002200145b98b59004a26e40c483c1002e2de2008c00716e604fc00680111b2e35a2008c06f00022dbc1cf810515f201240614007800e00140088015004a260a005c07f136d001e074801b0042001c020802b002204fc005800d19f206a4014400b80822bdc24a83ed18020ffc00e40079aa20dac00a800b0332260c0038019001a06a4052401b805603a40198005006e378c072802d002a294c07980510036290201bc00101d200cc00283ff081a36646fd80ed14fa29c467c8c53184e294c0fe80f302d239bc0b685651c4a067c53d4033805604846798a70805700046d1401d812e009a00dcddd0019005e00d8af880270744147801702b6004c05e80650056011c539400d801a021c4dd400d801a00140538032801b29d400680251375003e007801d006a001401b8b6700720ca45ac4039805e348c57b4037806a001400e8019006e00bc03b400f801e006400e8035000a0c9c017815d1a462c0201bc0b31375003e00e8035000a003c5928b7f1a8a00bc07f8064801f00d4002801d011200bc032849517f22cc40078066803b00045af40078022001c4c1401b808204ca004c06d16c500060048001003601741474009801200e401b801c8073006c004800100ba00f4002807916b2004400c89b6806f006c018809500010026000801b00ba00245b18021007200c46cf818b006e2d6400889b70032014a01cc01b00020174010800916c606544968037809e19d404d80268053029400c8998803700a4002801b0012010c019cb811b7201ba014c01b0076008404580370a6e06ec052401b80360d2c0218009170226ec0cc8d1f030e0294048826f0115006e0048043170200144dd819906e2002e6a681848003002402180011702010c000800b05ea022c01b801b19f22bec019808300d6001200dc001011603a401b804305ea23a40ca800f1a3e00fc08980a480170004021800b1766010c668400b801600dc000800900862dfc5c08b6b0aaa06ec4dd8029033214e2005c001001600740048043037e01cc5c08afb1b720c5c002400b80020134004804317be28cc68f8db903322f7401289d88003002c0008b59003633ac034401b8002002c05283a9037e00242a783111a3e0c8c5b18db7033215540028b711c5a2702000c0010aa20292005cdcf0036002c00889b7050600046ae401b80320c9406e400b80122e7c0048b630016018c010400b800214dc6ae40098012010c00d808b001633cc5c3400b8036002c02189a1045d006e01c801b0062002404c40398036002c5908b5900aa00e40024055801200840058b590aa2029400c8085136e02b457b403981da306200dc00b125a00240108017024e314a005c0090042002c04080050036056c01c8d87014a006401789b702ea019201cc04f004e002443680208037010c027800b02b6022c066800905ea07e41fb826f007204a2005c0090086002c045802119e62c92005c081011900260048117000a01e405c8036801300242b78041001603b400c8005003a010c02a8afb19f22d6a005c009001601040b78cf912fd002e0048041011e2be2004cb17134226e401d800500862dac2b7808900aa0072000c07105ea000404f800913722dcc0c481250121002601b809d05ea0024018800100ba027c0278cf30016020c048801b024a01b204fc05d013a010c27c8009013e00c2038c05d013a010c27c8009006200d40028d6900e2027e0d880988013017404e803702b6003c044800b009e002400d409d806e04542448bef00d300d4002405d80ba02940348031012b332c6cf405d80ba0bd400080e480d3005c02ec05d006201a4052809500f600940e8409580ba291a034c05d006201a433a803506ce35a41464069803201740188037137201a40898af880bb00dc17a8d9f03160174000808302ba234457c405d9b3e062c029cd1f014900de029805d006d01fe67c899880db33e4581405d812a0d2c0488021014a045c18b805d002235644cc405d9ab22be2029c0370076008400c804c806f0174029804300da29d400a8b6b009e009c01b80a917090176029804315f609b453a801500fe2daa029c00500a633cc010856f00b9014e0028031017a01940298a46813333cc0104095806a0132048c005007a0082047ccf916b1022e0218b5a811300640b140779a462bea038c019020d01be00c80a480cf00644e340018002026202ec001028d01560008154805f00040174051800201da023c001021500fe000805c807b0004764403b8002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24530 : (runProg 6 (evenMask 217) (s24530,get4 s24530 0) p24530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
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
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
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
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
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
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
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
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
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
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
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
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s24530 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4610,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1313,Z7086,Z1313,Z1313⟩,Z2138,Z3393⟩,⟨⟨(R u68 Z385 68),Z5145,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R (R Z7225 u19 19) u74 74) u83 83),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u112 Z2285 112),Z3874⟩,⟨⟨Z671,Z6109,Z671,Z671⟩,⟨Z1749,(R (R Z7417 u19 19) u83 83),Z1749,Z1749⟩,Z2647,Z4150⟩,⟨⟨(R Z1037 u83 83),(R Z6903 u74 74),(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1957,(R (R Z7600 u19 19) u83 83),Z1957,Z1957⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z4386⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4674,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1364,(R Z7121 u89 89),Z1364,Z1364⟩,(R (R Z2188 u74 74) u110 110),Z3460⟩,⟨⟨(R u2 Z479 2),Z5227,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1556 96),(R Z7272 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2339,Z3998⟩,⟨⟨Z724,(R (R Z6243 u19 19) u83 83),Z724,Z724⟩,⟨(R Z1817 u67 67),(R (R (R Z7490 u19 19) u83 83) u89 89),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R Z2678 u114 114),Z4210⟩,⟨⟨Z1137,Z6940,Z1137,Z1137⟩,⟨(R u55 Z1991 55),(R (R Z7620 u19 19) u83 83),(R u55 Z1991 55),(R u55 Z1991 55)⟩,(R u127 Z3042 127),Z4442⟩⟩,⟨⟨⟨Z277,Z4885,Z277,Z277⟩,⟨(R u32 Z1418 32),(R (R (R Z7175 u19 19) u74 74) u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2217,Z3617⟩,⟨⟨(R Z563 u67 67),Z5272,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1604 96),Z7317,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2363 48),(R Z4044 u126 126)⟩,⟨⟨(R Z773 u111 111),(R (R Z6351 u19 19) u83 83),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u68 Z1859 68),Z7522,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R (R Z2782 u114 114) u126 126),Z4262⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z6965 u19 19) u83 83),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2035 48),(R Z7700 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3092,Z4514⟩⟩,⟨⟨⟨Z330,Z5069,Z330,Z330⟩,⟨(R u96 Z1458 96),(R (R Z7204 u74 74) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2247 48),Z3760⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5658,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1648 96),Z7355,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2512 113),Z4094⟩,⟨⟨(R u2 Z900 2),Z6542,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨Z1920,(R (R (R Z7582 u19 19) u83 83) u89 89),Z1920,Z1920⟩,(R (R Z2891 u119 119) u128 128),Z4322⟩,⟨⟨(R u96 Z1229 96),Z7030,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2074 112),Z3182,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4628,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1317,Z7092,Z1317,Z1317⟩,Z2143,Z3399⟩,⟨⟨Z403,Z5160,Z403,Z403⟩,⟨(R u32 Z1521 32),(R (R Z7240 u74 74) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2295,Z3878⟩,⟨⟨Z679,Z6138,Z679,Z679⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z7422 u19 19) u83 83),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z4164⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R Z6909 u74 74),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1966,(R (R Z7605 u19 19) u83 83),Z1966,Z1966⟩,(R Z2996 u114 114),Z4396⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4688 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1376,Z7129,Z1376,Z1376⟩,Z2197,Z3465⟩,⟨⟨Z522,Z5242,Z522,Z522⟩,⟨Z1572,(R Z7290 u74 74),Z1572,Z1572⟩,(R (R Z2343 u110 110) u111 111),Z4010⟩,⟨⟨Z738,Z6270,Z738,Z738⟩,⟨(R Z1840 u4 4),(R (R Z7494 u19 19) u83 83),(R Z1840 u4 4),(R Z1840 u4 4)⟩,(R u113 Z2724 113),Z4218⟩,⟨⟨Z1141,(R Z6948 u89 89),Z1141,Z1141⟩,⟨(R u55 Z1996 55),(R (R Z7625 u19 19) u83 83),(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z3052,Z4458⟩⟩,⟨⟨⟨Z289,Z4926,Z289,Z289⟩,⟨(R u32 Z1426 32),(R Z7181 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2224,Z3654⟩,⟨⟨(R Z587 u4 4),Z5304,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R u127 (R u96 Z1608 96) 127),(R (R Z7323 u19 19) u83 83),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,(R u48 Z2405 48),Z4062⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6409 u19 19) u83 83),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1865,Z7530,Z1865,Z1865⟩,(R u55 Z2797 55),Z4278⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R Z6970 u19 19) u83 83),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2045 48),(R Z7711 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3104 u128 128),Z4522⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5083,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u21 Z1475 21),(R Z7208 u74 74),(R u21 Z1475 21),(R u21 Z1475 21)⟩,(R u48 Z2254 48),Z3764⟩,⟨⟨Z647,Z5744,Z647,Z647⟩,⟨(R u96 Z1653 96),Z7380,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2516 113),Z4110⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z6670,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1927,(R (R (R Z7587 u19 19) u83 83) u89 89),Z1927,Z1927⟩,(R u113 Z2927 113),Z4338⟩,⟨⟨(R u96 Z1238 96),(R Z7050 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2084,(R (R u127 (R Z3259 u119 119) 127) u128 128),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4650,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z7099 u19 19) u83 83),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,Z2156,Z3436⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5183,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1531 32),(R (R Z7245 u74 74) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2310,Z3978⟩,⟨⟨Z694,(R Z6179 u74 74),Z694,Z694⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z7438 u89 89),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,Z2663,Z4178⟩,⟨⟨(R u21 Z1100 21),(R Z6915 u74 74),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1974 u110 110),(R (R Z7610 u19 19) u83 83),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3009,Z4410⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4714 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1405,Z7143,Z1405,Z1405⟩,Z2204,Z3514⟩,⟨⟨Z539,Z5259,Z539,Z539⟩,⟨(R u32 Z1577 32),(R Z7296 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2349 48),Z4022⟩,⟨⟨Z747,Z6310,Z747,Z747⟩,⟨Z1847,(R (R Z7499 u19 19) u83 83),Z1847,Z1847⟩,Z2750,Z4230⟩,⟨⟨(R Z1145 u85 85),Z6952,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2016,(R (R Z7632 u19 19) u83 83),Z2016,Z2016⟩,Z3066,Z4478⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5007,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1440 96),(R Z7188 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2231,Z3675⟩,⟨⟨(R u68 Z600 68),Z5459,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u32 Z1633 32),(R (R Z7327 u19 19) u83 83),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u48 Z2456 48),Z4070⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6414 u19 19) u83 83),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z7549,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R (R (R u55 (R (R Z2813 u51 51) u53 53) 55) u63 63) u183 183),Z4290⟩,⟨⟨(R u32 Z1209 32),(R Z6989 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),(R Z7720 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u127 Z3147 127),Z4530⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5116,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1485,(R (R (R (R Z7216 u19 19) u74 74) u83 83) u89 89),Z1485,Z1485⟩,(R u48 Z2261 48),Z3858⟩,⟨⟨Z657,Z6038,Z657,Z657⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7406,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R u113 Z2521 113) u114 114),Z4124⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z6887,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨Z1934,(R (R Z7591 u19 19) u83 83),Z1934,Z1934⟩,Z2946,Z4350⟩,⟨⟨(R u96 Z1245 96),Z7060,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2110,(R u48 (R u32 Z3283 32) 48),(R Z4584 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4662,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z7104 u19 19) u83 83),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,Z2176,Z3452⟩,⟨⟨(R u2 Z473 2),Z5203,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u32 Z1535 32),(R Z7254 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2315,Z3986⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z6210 u74 74),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1808,Z7453,Z1808,Z1808⟩,Z2674,Z4194⟩,⟨⟨(R u21 Z1105 21),(R (R Z6933 u19 19) u83 83),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u55 Z1980 55),(R (R Z7615 u19 19) u83 83),(R u55 Z1980 55),(R u55 Z1980 55)⟩,(R u127 Z3030 127),Z4426⟩⟩,⟨⟨⟨Z262,Z4763,Z262,Z262⟩,⟨(R Z1411 u83 83),Z7158,(R Z1411 u83 83),(R Z1411 u83 83)⟩,Z2209,Z3591⟩,⟨⟨Z548,Z5263,Z548,Z548⟩,⟨(R u96 Z1600 96),Z7306,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2359 48),Z4030⟩,⟨⟨Z762,Z6326,Z762,Z762⟩,⟨(R u68 Z1854 68),(R Z7515 u89 89),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z4242⟩,⟨⟨(R u21 Z1151 21),(R (R Z6961 u19 19) u83 83),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z7696 u89 89),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,Z3078,Z4498⟩⟩,⟨⟨⟨Z308,Z5064,Z308,Z308⟩,⟨(R u96 Z1451 96),(R Z7195 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R Z2240 u111 111),Z3735⟩,⟨⟨Z621,Z5601,Z621,Z621⟩,⟨(R u96 Z1643 96),(R Z7344 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2483 112),Z4082⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6438 u19 19) u83 83),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1901,(R (R (R Z7578 u19 19) u83 83) u89 89),Z1901,Z1901⟩,Z2866,(R Z4306 u126 126)⟩,⟨⟨(R u32 Z1216 32),Z7008,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2067 112),Z7770,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3176,Z4542⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5133,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1508,(R (R (R Z7220 u19 19) u74 74) u83 83),Z1508,Z1508⟩,(R u112 Z2275 112),Z3862⟩,⟨⟨Z667,(R (R Z6050 u19 19) u83 83),Z667,Z667⟩,⟨Z1723,(R (R Z7413 u19 19) u83 83),Z1723,Z1723⟩,(R (R Z2626 u83 83) u119 119),Z4138⟩,⟨⟨Z1030,Z6896,Z1030,Z1030⟩,⟨Z1951,(R (R Z7596 u19 19) u83 83),Z1951,Z1951⟩,Z2965,Z4370⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z7075,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,Z2133,Z3335,Z4598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z4614 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1314,Z7087,Z1314,Z1314⟩,Z2139,Z3394⟩,⟨⟨(R u68 Z386 68),(R Z5146 u126 126),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R (R Z7226 u19 19) u74 74) u83 83),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u112 Z2286 112),Z3875⟩,⟨⟨Z676,Z6111,Z676,Z676⟩,⟨(R Z1759 u114 114),(R (R Z7418 u19 19) u83 83),(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z2648,Z4154⟩,⟨⟨(R u21 Z1044 21),(R (R (R Z6904 u19 19) u74 74) u83 83),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1960,(R (R Z7602 u19 19) u83 83),Z1960,Z1960⟩,Z2988,Z4390⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4678,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1370,(R Z7122 u89 89),Z1370,Z1370⟩,Z2189,Z3462⟩,⟨⟨Z512,Z5230,Z512,Z512⟩,⟨(R u96 Z1557 96),(R Z7275 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2340,Z4002⟩,⟨⟨Z735,Z6254,Z735,Z735⟩,⟨Z1818,(R (R Z7491 u19 19) u83 83),Z1818,Z1818⟩,(R Z2680 u114 114),Z4212⟩,⟨⟨Z1138,Z6941,Z1138,Z1138⟩,⟨Z1992,(R (R Z7621 u19 19) u83 83),Z1992,Z1992⟩,(R u127 Z3043 127),Z4446⟩⟩,⟨⟨⟨Z283,Z4904,Z283,Z283⟩,⟨(R u32 Z1419 32),(R (R Z7177 u74 74) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2218,Z3618⟩,⟨⟨(R Z564 u67 67),Z5280,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u127 (R u96 Z1605 96) 127),Z7318,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,(R u48 Z2364 48),Z4050⟩,⟨⟨(R Z774 u111 111),Z6362,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u68 Z1860 68),Z7524,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2783 u114 114),Z4266⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R Z6966 u19 19) u83 83),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2038 48),(R Z7702 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3100 u128 128),Z4516⟩⟩,⟨⟨⟨Z335,Z5070,Z335,Z335⟩,⟨Z1463,(R Z7205 u74 74),Z1463,Z1463⟩,(R u48 Z2248 48),Z3761⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5712,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1649 96),Z7359,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2513 113),Z4096⟩,⟨⟨Z920,Z6574,Z920,Z920⟩,⟨Z1922,(R (R (R Z7583 u19 19) u83 83) u89 89),Z1922,Z1922⟩,(R Z2892 u128 128),Z4326⟩,⟨⟨(R u96 Z1232 96),(R Z7039 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2076 112),Z3184,Z4558⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4634,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1327,(R (R (R Z7096 u19 19) u83 83) u89 89),Z1327,Z1327⟩,Z2144,Z3432⟩,⟨⟨(R u65 Z443 65),(R Z5163 u126 126),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1522 32),(R (R Z7241 u74 74) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2300,Z3879⟩,⟨⟨Z680,(R Z6170 u74 74),Z680,Z680⟩,⟨Z1765,(R Z7434 u89 89),Z1765,Z1765⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z4166⟩,⟨⟨Z1095,(R Z6911 u74 74),Z1095,Z1095⟩,⟨Z1969,(R (R Z7606 u19 19) u83 83),Z1969,Z1969⟩,(R (R Z2997 u114 114) u126 126),Z4398⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4698,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1383,Z7132,Z1383,Z1383⟩,Z2199,Z3467⟩,⟨⟨Z531,Z5247,Z531,Z531⟩,⟨(R u32 Z1573 32),(R Z7291 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R Z2344 u110 110) u111 111),Z4012⟩,⟨⟨Z739,Z6274,Z739,Z739⟩,⟨(R Z1843 u4 4),(R (R Z7495 u19 19) u83 83),(R Z1843 u4 4),(R Z1843 u4 4)⟩,Z2734,Z4222⟩,⟨⟨(R Z1142 u85 85),Z6949,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2004,(R (R Z7626 u19 19) u83 83),Z2004,Z2004⟩,Z3054,(R Z4462 u126 126)⟩⟩,⟨⟨⟨Z293,Z4932,Z293,Z293⟩,⟨(R u32 Z1430 32),(R Z7185 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2225,Z3656⟩,⟨⟨Z588,(R Z5305 u126 126),Z588,Z588⟩,⟨(R u32 Z1627 32),(R (R Z7324 u19 19) u83 83),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u48 Z2406 48),Z4064⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6410 u19 19) u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1871,Z7534,Z1871,Z1871⟩,(R (R (R u55 (R (R Z2808 u51 51) u53 53) 55) u63 63) u183 183),Z4282⟩,⟨⟨Z1201,(R Z6982 u89 89),Z1201,Z1201⟩,⟨(R u48 Z2047 48),(R Z7712 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3105,Z4524⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5091,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u21 Z1477 21),(R Z7210 u74 74),(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u48 Z2255 48),Z3829⟩,⟨⟨Z648,(R Z5745 u126 126),Z648,Z648⟩,⟨(R u96 Z1655 96),Z7396,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2517 113),(R Z4114 u126 126)⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z6682,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1930,(R (R Z7588 u19 19) u83 83),Z1930,Z1930⟩,(R u113 Z2930 113),Z4342⟩,⟨⟨(R u96 Z1241 96),Z7053,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R u127 (R (R Z3261 u111 111) u119 119) 127) u128 128),Z4574⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4652,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R Z1355 u89 89),(R (R Z7100 u19 19) u83 83),(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2164,Z3437⟩,⟨⟨(R u2 Z470 2),Z5184,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u32 Z1532 32),(R (R Z7247 u74 74) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2312,Z3980⟩,⟨⟨Z695,(R (R (R Z6182 u19 19) u74 74) u83 83),Z695,Z695⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z7439 u89 89),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,Z2671,(R Z4182 u126 126)⟩,⟨⟨(R u21 Z1101 21),(R (R Z6919 u19 19) u83 83),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1975 u110 110),(R (R Z7611 u19 19) u83 83),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187),(R Z4414 u126 126)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4722 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1407 u83 83) u89 89),Z7144,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,Z2205,Z3515⟩,⟨⟨Z542,Z5260,Z542,Z542⟩,⟨(R u32 Z1578 32),Z7298,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2350 48),Z4024⟩,⟨⟨Z748,Z6313,Z748,Z748⟩,⟨(R u68 Z1848 68),(R (R Z7500 u19 19) u83 83),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2754,Z4232⟩,⟨⟨(R Z1146 u85 85),Z6954,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z7688 u89 89),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,Z3073,Z4482⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z5045 u126 126),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1444 96),(R (R (R Z7189 u19 19) u74 74) u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2235,Z3716⟩,⟨⟨(R u68 Z611 68),(R Z5492 u126 126),(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u32 Z1634 32),(R (R Z7329 u19 19) u83 83),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u48 Z2466 48),Z4074⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6415 u19 19) u83 83),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7552,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z2840,Z4294⟩,⟨⟨(R u32 Z1210 32),(R Z6991 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),(R Z7724 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3156 u126 126),Z4532⟩⟩,⟨⟨⟨Z353,Z5120,Z353,Z353⟩,⟨(R u21 Z1486 21),(R (R (R Z7217 u19 19) u74 74) u83 83),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u112 Z2269 112),Z3859⟩,⟨⟨Z660,Z6041,Z660,Z660⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7408,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2603 113),Z4126⟩,⟨⟨(R Z1015 u4 4),(R (R Z6888 u19 19) u83 83),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1943,(R (R Z7592 u19 19) u83 83),Z1943,Z1943⟩,Z2958,Z4354⟩,⟨⟨(R u96 Z1247 96),(R (R Z7069 u19 19) u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2113,(R u48 (R u32 Z3284 32) 48),Z4590⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4664,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R Z1359 u74 74),(R (R Z7106 u19 19) u83 83),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R (R Z2184 u74 74) u110 110),Z3454⟩,⟨⟨Z475,Z5211,Z475,Z475⟩,⟨(R u96 Z1546 96),(R Z7256 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2318,Z3988⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z6214 u74 74),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R Z1813 u67 67),Z7460,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R Z2675 u114 114),Z4198⟩,⟨⟨Z1114,(R Z6935 u89 89),Z1114,Z1114⟩,⟨(R u55 Z1983 55),(R (R Z7616 u19 19) u83 83),(R u55 Z1983 55),(R u55 Z1983 55)⟩,(R u127 Z3031 127),Z4430⟩⟩,⟨⟨⟨Z263,Z4773,Z263,Z263⟩,⟨(R (R Z1412 u83 83) u89 89),Z7160,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,Z2212,Z3614⟩,⟨⟨(R Z559 u67 67),Z5264,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1601 96),(R (R Z7307 u19 19) u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2360 48),Z4034⟩,⟨⟨Z764,Z6330,Z764,Z764⟩,⟨Z1856,(R Z7516 u89 89),Z1856,Z1856⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z4246 u126 126)⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),(R (R Z6962 u19 19) u83 83),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z7697 u89 89),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z3080,Z4502⟩⟩,⟨⟨⟨Z309,Z5065,Z309,Z309⟩,⟨(R u96 Z1452 96),(R Z7199 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R Z2241 u111 111),Z3741⟩,⟨⟨Z622,Z5634,Z622,Z622⟩,⟨(R u96 Z1644 96),(R Z7347 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2485 112),Z4084⟩,⟨⟨Z883,(R Z6497 u89 89),Z883,Z883⟩,⟨Z1911,(R (R (R Z7579 u19 19) u83 83) u89 89),Z1911,Z1911⟩,Z2878,(R Z4308 u126 126)⟩,⟨⟨(R u32 Z1218 32),Z7011,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),Z7771,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3179,(R Z4546 u126 126)⟩⟩,⟨⟨⟨(R u68 Z380 68),Z5142,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R (R Z7221 u19 19) u74 74) u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u112 Z2279 112),Z3863⟩,⟨⟨Z668,(R (R Z6051 u19 19) u83 83),Z668,Z668⟩,⟨(R u2 Z1725 2),(R (R Z7414 u19 19) u83 83),(R u2 Z1725 2),(R u2 Z1725 2)⟩,Z2628,Z4142⟩,⟨⟨(R u68 Z1031 68),Z6898,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1953,(R (R Z7597 u19 19) u83 83),Z1953,Z1953⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z4374⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z7076,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,Z2134,Z3337,Z4600⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z4616 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1315,Z7089,Z1315,Z1315⟩,Z2140,Z3395⟩,⟨⟨(R u68 Z392 68),Z5152,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1519,(R (R Z7238 u74 74) u89 89),Z1519,Z1519⟩,(R u112 Z2287 112),Z3876⟩,⟨⟨Z677,(R (R Z6118 u19 19) u83 83),Z677,Z677⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z7420 u19 19) u83 83),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z4158⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R Z6906 u74 74) u89 89),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1962,(R (R Z7603 u19 19) u83 83),Z1962,Z1962⟩,(R (R Z2993 u114 114) u126 126),Z4392⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4682,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1372,(R Z7123 u89 89),Z1372,Z1372⟩,Z2191,Z3463⟩,⟨⟨Z518,Z5236,Z518,Z518⟩,⟨(R u96 Z1559 96),(R Z7280 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2341,Z4004⟩,⟨⟨Z736,Z6257,Z736,Z736⟩,⟨Z1821,(R (R Z7492 u19 19) u83 83),Z1821,Z1821⟩,(R u113 Z2712 113),Z4214⟩,⟨⟨Z1139,Z6945,Z1139,Z1139⟩,⟨(R u55 Z1993 55),(R (R Z7622 u19 19) u83 83),(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R u127 Z3044 127),Z4450⟩⟩,⟨⟨⟨Z287,Z4910,Z287,Z287⟩,⟨(R u32 Z1420 32),(R Z7178 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2219,Z3619⟩,⟨⟨Z565,Z5298,Z565,Z565⟩,⟨(R u96 Z1606 96),(R (R (R Z7321 u19 19) u83 83) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2402 48),Z4054⟩,⟨⟨(R Z775 u111 111),Z6381,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u68 Z1863 68),Z7526,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R Z2785 u114 114) u126 126),Z4274⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R Z6968 u19 19) u83 83),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2039 48),(R Z7704 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3101 u128 128),Z4518⟩⟩,⟨⟨⟨Z336,(R Z5071 u126 126),Z336,Z336⟩,⟨Z1466,(R Z7206 u74 74),Z1466,Z1466⟩,(R u48 Z2249 48),Z3762⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5720,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1650 96),Z7364,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2514 113),Z4098⟩,⟨⟨(R Z931 u114 114),Z6602,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1923,(R (R (R Z7585 u19 19) u83 83) u89 89),Z1923,Z1923⟩,(R u113 Z2921 113),Z4330⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z7040 u19 19) u74 74) u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2079,(R u127 Z3250 127),Z4562⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4638,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1348,(R (R Z7097 u19 19) u83 83),Z1348,Z1348⟩,Z2145,Z3433⟩,⟨⟨(R u65 Z447 65),Z5173,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1523 32),(R (R Z7242 u74 74) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2306,Z3881⟩,⟨⟨Z692,(R Z6177 u74 74),Z692,Z692⟩,⟨Z1770,(R Z7435 u89 89),Z1770,Z1770⟩,Z2659,Z4168⟩,⟨⟨(R u21 Z1096 21),(R Z6912 u74 74),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1971 u110 110),(R (R Z7607 u19 19) u83 83),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R Z2998 u114 114) u126 126),Z4402⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4702 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1385 u19 19),Z7139,(R Z1385 u19 19),(R Z1385 u19 19)⟩,Z2201,Z3510⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5253,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1574 32),(R Z7292 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R (R Z2345 u110 110) u111 111),Z4014⟩,⟨⟨Z740,Z6282,Z740,Z740⟩,⟨Z1845,(R (R Z7496 u19 19) u83 83),Z1845,Z1845⟩,Z2748,Z4224⟩,⟨⟨(R Z1143 u85 85),Z6950,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2007,(R (R Z7630 u19 19) u83 83),Z2007,Z2007⟩,Z3060,Z4470⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4971,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1431 32),(R Z7186 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2229,Z3660⟩,⟨⟨(R Z590 u4 4),Z5368,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1629 32),(R (R Z7325 u19 19) u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u48 Z2408 48),Z4066⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6411 u19 19) u83 83),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1873,Z7536,Z1873,Z1873⟩,(R (R (R u55 (R (R Z2809 u51 51) u53 53) 55) u63 63) u183 183),Z4286⟩,⟨⟨(R u32 Z1203 32),(R Z6985 u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2048 48),(R Z7713 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3115,Z4526⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5097,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u21 Z1483 21),(R Z7212 u74 74),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u48 Z2259 48),Z3830⟩,⟨⟨Z651,(R Z5800 u126 126),Z651,Z651⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z7398 u19 19) u83 83),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u113 Z2519 113),(R Z4116 u126 126)⟩,⟨⟨Z989,Z6686,Z989,Z989⟩,⟨Z1931,(R (R Z7589 u19 19) u83 83),Z1931,Z1931⟩,(R u113 Z2933 113),Z4344⟩,⟨⟨(R u96 Z1242 96),(R (R Z7055 u19 19) u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R u127 (R (R Z3262 u111 111) u119 119) 127) u128 128),Z4578⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4654,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z7101 u19 19) u83 83),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2165,Z3439⟩,⟨⟨Z471,(R Z5185 u126 126),Z471,Z471⟩,⟨(R u32 Z1533 32),(R Z7248 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2313,Z3982⟩,⟨⟨Z697,(R Z6194 u74 74),Z697,Z697⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z7441 u89 89),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,Z2672,(R Z4184 u126 126)⟩,⟨⟨(R u21 Z1102 21),Z6922,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1976 u110 110),(R (R Z7612 u19 19) u83 83),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z4416 u126 126)⟩⟩,⟨⟨⟨Z247,Z4751,Z247,Z247⟩,⟨(R (R Z1408 u83 83) u89 89),Z7146,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,Z2206,Z3572⟩,⟨⟨Z544,Z5261,Z544,Z544⟩,⟨(R u32 Z1580 32),Z7299,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2351 48),Z4026⟩,⟨⟨Z749,Z6321,Z749,Z749⟩,⟨(R u68 Z1851 68),(R Z7513 u89 89),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z4234⟩,⟨⟨Z1147,Z6956,Z1147,Z1147⟩,⟨(R Z2025 u111 111),(R Z7689 u89 89),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3075,Z4486⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5058,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1445 96),(R (R Z7191 u74 74) u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R Z2236 u111 111),Z3719⟩,⟨⟨(R Z614 u74 74),Z5524,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1640 32),(R (R Z7330 u19 19) u83 83),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u48 Z2471 48),Z4078⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6418 u19 19) u83 83),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z7558,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R u55 Z2841 55),Z4298⟩,⟨⟨(R u32 Z1212 32),Z6996,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2064 112),(R Z7726 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3163,Z4534⟩⟩,⟨⟨⟨Z377,Z5122,Z377,Z377⟩,⟨Z1489,(R (R (R Z7218 u19 19) u74 74) u83 83),Z1489,Z1489⟩,(R u112 Z2273 112),Z3860⟩,⟨⟨Z665,Z6045,Z665,Z665⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7410,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2604 113),Z4130⟩,⟨⟨(R u68 Z1027 68),(R Z6890 u89 89),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1946,(R (R Z7594 u19 19) u83 83),Z1946,Z1946⟩,Z2959,Z4358⟩,⟨⟨Z1255,(R Z7071 u89 89),Z1255,Z1255⟩,Z2130,Z3331,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),(R Z4666 u126 126),(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1360,(R Z7119 u89 89),Z1360,Z1360⟩,(R (R Z2185 u74 74) u110 110),Z3455⟩,⟨⟨(R u2 Z477 2),Z5217,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u96 Z1547 96),(R Z7258 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2319,Z3990⟩,⟨⟨(R Z721 u110 110),(R (R Z6241 u19 19) u83 83),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1814 u67 67),Z7468,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R Z2676 u114 114),Z4202⟩,⟨⟨Z1133,Z6937,Z1133,Z1133⟩,⟨(R u55 Z1989 55),(R (R Z7617 u19 19) u83 83),(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R u127 Z3032 127),Z4434⟩⟩,⟨⟨⟨Z267,Z4779,Z267,Z267⟩,⟨Z1413,(R Z7173 u74 74),Z1413,Z1413⟩,Z2213,Z3615⟩,⟨⟨(R Z560 u67 67),Z5265,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u127 (R u96 Z1602 96) 127),(R Z7309 u89 89),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,(R u48 Z2361 48),Z4038⟩,⟨⟨Z767,(R (R Z6349 u19 19) u83 83),Z767,Z767⟩,⟨(R u68 Z1857 68),(R Z7517 u89 89),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2776,Z4254⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),(R (R Z6963 u19 19) u83 83),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z2030,(R Z7698 u89 89),Z2030,Z2030⟩,Z3081,(R Z4506 u126 126)⟩⟩,⟨⟨⟨Z310,Z5067,Z310,Z310⟩,⟨(R u96 Z1456 96),(R Z7201 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2242,Z3758⟩,⟨⟨Z628,(R Z5636 u126 126),Z628,Z628⟩,⟨(R u96 Z1645 96),(R Z7348 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),Z4086⟩,⟨⟨Z894,(R Z6505 u89 89),Z894,Z894⟩,⟨Z1918,(R (R (R Z7580 u19 19) u83 83) u89 89),Z1918,Z1918⟩,(R (R Z2887 u119 119) u128 128),Z4314⟩,⟨⟨(R u32 Z1219 32),Z7017,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),Z7775,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3180,(R Z4548 u126 126)⟩⟩,⟨⟨⟨Z382,Z5143,Z382,Z382⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R (R Z7222 u19 19) u74 74) u83 83),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u112 Z2280 112),Z3864⟩,⟨⟨Z669,Z6081,Z669,Z669⟩,⟨(R u2 Z1727 2),(R (R Z7415 u19 19) u83 83),(R u2 Z1727 2),(R u2 Z1727 2)⟩,Z2645,Z4146⟩,⟨⟨(R u68 Z1034 68),(R Z6901 u74 74),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1954,(R (R Z7598 u19 19) u83 83),Z1954,Z1954⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z4378⟩,⟨⟨Z1307,(R (R Z7082 u19 19) u83 83),Z1307,Z1307⟩,Z2135,Z3339,Z4602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4622,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1316,Z7090,Z1316,Z1316⟩,Z2142,Z3397⟩,⟨⟨(R u68 Z398 68),Z5158,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u32 Z1520 32),(R (R Z7239 u74 74) u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2292,Z3877⟩,⟨⟨Z678,Z6134,Z678,Z678⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z7421 u19 19) u83 83),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z4162⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z6907 u74 74),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1963,(R (R Z7604 u19 19) u83 83),Z1963,Z1963⟩,(R (R Z2994 u114 114) u126 126),Z4394⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),(R Z4686 u126 126),(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨Z1373,(R Z7125 u89 89),Z1373,Z1373⟩,Z2192,Z3464⟩,⟨⟨Z519,Z5240,Z519,Z519⟩,⟨(R Z1570 u126 126),(R Z7284 u74 74),(R Z1570 u126 126),(R Z1570 u126 126)⟩,(R (R Z2342 u110 110) u111 111),Z4006⟩,⟨⟨Z737,Z6262,Z737,Z737⟩,⟨Z1832,(R (R Z7493 u19 19) u83 83),Z1832,Z1832⟩,(R u113 Z2713 113),Z4216⟩,⟨⟨Z1140,(R (R Z6946 u19 19) u83 83),Z1140,Z1140⟩,⟨(R u55 Z1994 55),(R (R Z7624 u19 19) u83 83),(R u55 Z1994 55),(R u55 Z1994 55)⟩,Z3049,Z4454⟩⟩,⟨⟨⟨Z288,Z4916,Z288,Z288⟩,⟨(R u32 Z1425 32),(R Z7179 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2223,Z3620⟩,⟨⟨(R Z586 u4 4),Z5303,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u127 (R u96 Z1607 96) 127),(R (R Z7322 u19 19) u83 83),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,(R u48 Z2403 48),Z4058⟩,⟨⟨Z777,(R (R (R Z6406 u19 19) u83 83) u89 89),Z777,Z777⟩,⟨(R u68 Z1864 68),Z7528,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R Z2786 u114 114) u126 126),Z4276⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R (R Z6969 u19 19) u83 83),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2041 48),(R Z7705 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3103 u128 128),Z4520⟩⟩,⟨⟨⟨Z346,Z5077,Z346,Z346⟩,⟨(R u21 Z1471 21),(R Z7207 u74 74),(R u21 Z1471 21),(R u21 Z1471 21)⟩,(R u48 Z2253 48),Z3763⟩,⟨⟨Z645,Z5743,Z645,Z645⟩,⟨(R u96 Z1652 96),Z7369,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2515 113),Z4106⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z6642,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1924,(R (R (R Z7586 u19 19) u83 83) u89 89),Z1924,Z1924⟩,(R u113 Z2924 113),Z4334⟩,⟨⟨(R u96 Z1236 96),(R (R Z7042 u74 74) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2083,(R (R u127 (R (R Z3258 u111 111) u119 119) 127) u128 128),Z4566⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z4642 u126 126),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1351,(R (R Z7098 u19 19) u83 83),Z1351,Z1351⟩,Z2146,Z3434⟩,⟨⟨(R u65 Z450 65),(R Z5176 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1530 32),(R (R Z7243 u74 74) u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2308,Z3976⟩,⟨⟨Z693,(R Z6178 u74 74),Z693,Z693⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z7436 u89 89),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,Z2662,Z4174⟩,⟨⟨(R u21 Z1099 21),(R Z6914 u74 74),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1972 u110 110),(R (R Z7609 u19 19) u83 83),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2999,Z4406⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4710,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1396,Z7140,Z1396,Z1396⟩,Z2203,Z3512⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5258,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1575 32),(R (R Z7294 u19 19) u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z2346 u110 110),Z4018⟩,⟨⟨Z745,(R (R Z6298 u19 19) u83 83),Z745,Z745⟩,⟨Z1846,(R (R Z7498 u19 19) u83 83),Z1846,Z1846⟩,Z2749,Z4226⟩,⟨⟨(R Z1144 u85 85),Z6951,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2010,(R (R Z7631 u19 19) u83 83),Z2010,Z2010⟩,Z3061,Z4474⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4980,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1432 32),(R Z7187 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2230,Z3672⟩,⟨⟨(R Z591 u4 4),Z5436,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1632 32),(R (R Z7326 u19 19) u83 83),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u48 Z2410 48),Z4068⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6413 u19 19) u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z7541,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),Z4288⟩,⟨⟨(R u32 Z1206 32),(R Z6987 u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2050 48),(R Z7717 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189),Z4528⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z5100 u126 126),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u21 Z1484 21),(R Z7214 u74 74),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u48 Z2260 48),Z3831⟩,⟨⟨Z654,(R Z6034 u74 74),Z654,Z654⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7400 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2520 113),Z4122⟩,⟨⟨(R (R Z1010 u4 4) u19 19),Z6886,(R (R Z1010 u4 4) u19 19),(R (R Z1010 u4 4) u19 19)⟩,⟨Z1932,(R (R Z7590 u19 19) u83 83),Z1932,Z1932⟩,(R u113 Z2936 113),Z4346⟩,⟨⟨(R u96 Z1244 96),(R Z7057 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R u48 (R u32 Z3280 32) 48),(R Z4582 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4658,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z7102 u19 19) u83 83),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,Z2170,Z3451⟩,⟨⟨Z472,Z5197,Z472,Z472⟩,⟨(R u32 Z1534 32),(R Z7250 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2314,Z3984⟩,⟨⟨Z705,(R Z6206 u74 74),Z705,Z705⟩,⟨Z1797,Z7452,Z1797,Z1797⟩,Z2673,Z4190⟩,⟨⟨(R u21 Z1104 21),Z6932,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1977,(R (R Z7613 u19 19) u83 83),Z1977,Z1977⟩,(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187),Z4422⟩⟩,⟨⟨⟨Z261,Z4757,Z261,Z261⟩,⟨(R (R Z1410 u83 83) u89 89),Z7147,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,Z2208,Z3575⟩,⟨⟨Z545,Z5262,Z545,Z545⟩,⟨(R u96 Z1599 96),Z7302,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2352 48),Z4028⟩,⟨⟨Z761,Z6322,Z761,Z761⟩,⟨(R u68 Z1853 68),(R Z7514 u89 89),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z4238⟩,⟨⟨Z1148,(R (R (R Z6960 u19 19) u83 83) u89 89),Z1148,Z1148⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z7690 u89 89),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,Z3077,Z4490⟩⟩,⟨⟨⟨Z300,Z5062,Z300,Z300⟩,⟨(R u96 Z1450 96),(R Z7193 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R Z2237 u111 111),Z3733⟩,⟨⟨Z618,Z5537,Z618,Z618⟩,⟨(R u32 Z1642 32),(R (R Z7331 u19 19) u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2481 112),Z4080⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6422 u19 19) u83 83),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1899,Z7560,Z1899,Z1899⟩,Z2853,Z4302⟩,⟨⟨(R u32 Z1215 32),Z7004,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),Z7734,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3175,Z4538⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5127,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1502,(R (R (R Z7219 u19 19) u74 74) u83 83),Z1502,Z1502⟩,(R u112 Z2274 112),Z3861⟩,⟨⟨Z666,(R (R Z6049 u19 19) u83 83),Z666,Z666⟩,⟨Z1712,(R (R (R Z7412 u19 19) u83 83) u89 89),Z1712,Z1712⟩,(R u113 Z2615 113),Z4134⟩,⟨⟨(R u68 Z1029 68),Z6895,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1950,(R (R Z7595 u19 19) u83 83),Z1950,Z1950⟩,Z2962,(R Z4362 u126 126)⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z7073,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,Z2131,Z3333,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),(R Z4668 u126 126),(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1363,(R Z7120 u89 89),Z1363,Z1363⟩,(R (R Z2187 u74 74) u110 110),Z3456⟩,⟨⟨Z478,Z5223,Z478,Z478⟩,⟨(R u96 Z1548 96),(R Z7262 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2338,Z3994⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R (R Z6242 u19 19) u83 83),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R Z1815 u67 67),Z7482,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R Z2677 u114 114),Z4206⟩,⟨⟨Z1134,Z6939,Z1134,Z1134⟩,⟨Z1990,(R (R Z7618 u19 19) u83 83),Z1990,Z1990⟩,(R u127 Z3037 127),Z4438⟩⟩,⟨⟨⟨Z276,Z4854,Z276,Z276⟩,⟨(R u32 Z1414 32),(R Z7174 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2214,Z3616⟩,⟨⟨(R Z562 u67 67),(R Z5266 u126 126),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1603 96),Z7311,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2362 48),(R Z4042 u126 126)⟩,⟨⟨(R Z772 u111 111),(R (R Z6350 u19 19) u83 83),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1858,(R Z7521 u89 89),Z1858,Z1858⟩,(R (R Z2781 u114 114) u126 126),Z4258⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),(R (R Z6964 u19 19) u83 83),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u48 Z2032 48),(R Z7699 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3086,(R Z4508 u126 126)⟩⟩,⟨⟨⟨Z320,Z5068,Z320,Z320⟩,⟨(R u96 Z1457 96),(R (R (R Z7202 u19 19) u74 74) u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2243 48),Z3759⟩,⟨⟨Z634,(R Z5641 u126 126),Z634,Z634⟩,⟨(R u96 Z1646 96),(R Z7350 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2511 113),Z4090⟩,⟨⟨(R u2 Z895 2),(R Z6507 u89 89),(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1919,(R (R (R Z7581 u19 19) u83 83) u89 89),Z1919,Z1919⟩,(R (R Z2890 u119 119) u128 128),Z4318⟩,⟨⟨(R u32 Z1221 32),Z7028,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),Z7790,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3181,Z4554⟩⟩,⟨⟨⟨Z383,Z5144,Z383,Z383⟩,⟨(R Z1515 u89 89),(R (R (R Z7224 u19 19) u74 74) u83 83),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u112 Z2281 112),Z3873⟩,⟨⟨Z670,Z6106,Z670,Z670⟩,⟨(R u2 Z1730 2),(R (R Z7416 u19 19) u83 83),(R u2 Z1730 2),(R u2 Z1730 2)⟩,Z2646,Z4148⟩,⟨⟨(R u68 Z1035 68),(R Z6902 u74 74),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1956,(R (R Z7599 u19 19) u83 83),Z1956,Z1956⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z4382⟩,⟨⟨Z1310,(R Z7084 u89 89),Z1310,Z1310⟩,Z2136,Z3392,Z4606⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24530 ok24530)
