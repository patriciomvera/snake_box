import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s36374 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3539279) (lf 882787998121885718) (lf 2113542)) (node (lf 1368103) (lf 1144046257687216240) (lf 1368103) (lf 1368103)) (node (lf 178126521434181) (lf 7600869300864496861228) (lf 178126521434181) (lf 178126521434181)) (node (lf 1597603) (lf 8707502788712033533960) (lf 1597603) (lf 1597603))) (node (node (lf 1206988891270283277) (lf 734170311808974864) (lf 909817289648783396) (lf 1206988891270283277)) (node (lf 846773498580074636) (lf 8043681215233716191248) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130306960629957) (lf 1107974028146950152) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523800663) (lf 76970511728652) (lf 8523800663) (lf 8523800663))) (node (node (lf 7674638256168252833928) (lf 116559171977246) (lf 111058459639858) (lf 7674638256168252833928)) (node (lf 103366442524836) (lf 1116978477548159004) (lf 103366442524836) (lf 103366442524836)) (node (lf 1761367) (lf 88520752775190) (lf 1761367) (lf 1761367)) (node (lf 1056889) (lf 9076491716680959082510) (lf 1056889) (lf 1056889))) (node (node (lf 120407060603019) (lf 1135006073083625524) (lf 120407060603019) (lf 120407060603019)) (node (lf 4094009373) (lf 918828887084204062) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 91270270582822) (lf 6241869853) (lf 6241869853)) (node (lf 3522847) (lf 91262820859924) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 7453223280784909303834) (lf 13221798021)) (node (lf 26940786663461) (lf 6641530507245635469328) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027664488512367419398) (lf 8043699245025388494892) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 68727060930605) (lf 9076473698983914684424) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6346382602072256233604) (lf 89620398456856) (lf 909817292467552292) (lf 6346382602072256233604)) (node (lf 105015105872015) (lf 756688302966554648) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 76970511835148) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117028513516011702) (lf 738667310205927436) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 47830433718279) (lf 918826693899681832) (lf 107759924822084) (lf 47830433718279)) (node (lf 135801968320663) (lf 7379481341585722294300) (lf 135801968320663) (lf 135801968320663)) (node (lf 135254830153943) (lf 882794047985975322) (lf 135254830153943) (lf 135254830153943)) (node (lf 3482023) (lf 78070828908558) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736280076) (lf 927843788759089210) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228341791) (lf 837768490630152222) (lf 4228341791) (lf 4228341791)) (node (lf 16980353181) (lf 107762944622660) (lf 16980353181) (lf 16980353181)) (node (lf 3309867) (lf 909834881834975252) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852209159) (lf 3457393) (lf 1107970178647736346) (lf 40133852209159)) (node (lf 97318121808009) (lf 837748699420672016) (lf 97318121808009) (lf 97318121808009)) (node (lf 181425459003467) (lf 8043699252721969889338) (lf 181425459003467) (lf 181425459003467)) (node (lf 17114734767) (lf 747672309632122888) (lf 17114734767) (lf 17114734767))) (node (node (lf 43433863667727) (lf 1144003925751349272) (lf 7453367402570055188518) (lf 43433863667727)) (node (lf 11879702701) (lf 7822176175558769311768) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 78073983025166) (lf 7583965201) (lf 7583965201)) (node (lf 16980533467) (lf 76973598982156) (lf 16980533467) (lf 16980533467))) (node (node (lf 117659959222418) (lf 927836092177694764) (lf 111058459705418) (lf 117659959222418)) (node (lf 8120639513) (lf 8043618171436002656284) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 90163309215777) (lf 8120901657) (lf 8120901657)) (node (lf 3440913) (lf 909805197839646734) (lf 3440913) (lf 3440913))) (node (node (lf 52231030431771) (lf 954875282128011340) (lf 52231030431771) (lf 52231030431771)) (node (lf 516145) (lf 954865381221548062) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 129751030005830) (lf 14967038159) (lf 14967038159)) (node (lf 3359035) (lf 1108015258624950292) (lf 3359035) (lf 3359035)))) (node (node (node (lf 756688309946753156) (lf 3187075) (lf 1062934181703204890) (lf 756688309946753156)) (node (lf 3288702989) (lf 7379472327789397770256) (lf 3288702989) (lf 3288702989)) (node (lf 51132458688525) (lf 725156514947497992) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974449) (lf 909801899304763400) (lf 1974449) (lf 1974449))) (node (node (lf 44531361898509) (lf 1134996726765027356) (lf 1062940779310055462) (lf 44531361898509)) (node (lf 31339638579237) (lf 9371846792941266337816) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 141298384551956) (lf 1744981) (lf 1744981)) (node (lf 16980484317) (lf 747675606019375118) (lf 16980484317) (lf 16980484317))) (node (node (lf 828750302635278472) (lf 981880387217866798) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228341811) (lf 8855419025868775440412) (lf 4228341811) (lf 4228341811)) (node (lf 52232909905995) (lf 1157560355171254308) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490073) (lf 84665750994964) (lf 3490073) (lf 3490073))) (node (node (lf 1351843) (lf 981901280086278228) (lf 1351843) (lf 1351843)) (node (lf 2105535) (lf 1080983764853276702) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 8657993810) (lf 1827037) (lf 1827037)) (node (lf 3342663) (lf 9076536757075279380502) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3293523) (lf 82471157284886) (lf 1597573)) (node (lf 3691323431) (lf 684626310210977808) (lf 3691323431) (lf 3691323431)) (node (lf 7822338331541218279556) (lf 8855247897879028072492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 581671) (lf 738665108095533064) (lf 581671) (lf 581671))) (node (node (lf 86321394720907) (lf 774708755769425936) (lf 1107975676205875236) (lf 86321394720907)) (node (lf 1062952877763625100) (lf 9150503874056812068880) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132676) (lf 675616912134291468) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13798732086666477617206) (lf 6051225687487578062860) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 46731190542357) (lf 119857706909726) (lf 135247849734194) (lf 46731190542357)) (node (lf 65425170161715) (lf 7379454319987958022172) (lf 65425170161715) (lf 65425170161715)) (node (lf 65426915254295) (lf 88520752939030) (lf 65426915254295) (lf 65426915254295)) (node (lf 2105593) (lf 738668408912248846) (lf 2105593) (lf 2105593))) (node (node (lf 981870491076804746) (lf 918834390481076278) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12685107373) (lf 981879282806915102) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 4698030113) (lf 8389369933) (lf 8389369933)) (node (lf 3309861) (lf 91264968343572) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 9076536759274302636058) (lf 4764803079)) (node (lf 31338833158153) (lf 7526974222785304559632) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166948361) (lf 9150566939844758159404) (lf 48933166948361) (lf 48933166948361)) (node (lf 1639371844329504812) (lf 8707556831907562078216) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 7527046286980775231620) (lf 783715955561054232) (lf 1107975676206137380) (lf 7527046286980775231620)) (node (lf 855780697969049742) (lf 837753097467183128) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972559) (lf 88520081948684) (lf 14966972559) (lf 14966972559)) (node (lf 66528440393817) (lf 747674507313201164) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 47832447049751) (lf 963862690173468712) (lf 1107993268392460356) (lf 47832447049751)) (node (lf 1107986675685179542) (lf 8043564128240474112028) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1108007568621101206) (lf 84671052955674) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3178761) (lf 882783596988366862) (lf 3178761) (lf 3178761))) (node (node (lf 121508719730843) (lf 963877535123947578) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341879) (lf 954862082686615582) (lf 8523341879) (lf 8523341879)) (node (lf 6376087631) (lf 107762944720964) (lf 6376087631) (lf 6376087631)) (node (lf 3359023) (lf 111055641034772) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40134926082057) (lf 3178869) (lf 8707745992987516633114) (lf 40134926082057)) (node (lf 11342749833) (lf 954842291477135376) (lf 11342749833) (lf 11342749833)) (node (lf 120410282221707) (lf 9150566947541339553850) (lf 120410282221707) (lf 120410282221707)) (node (lf 17047617710) (lf 74771488718856) (lf 17047617710) (lf 17047617710))) (node (node (lf 96216999387275) (lf 774708756574732316) (lf 9076680881059448520742) (lf 96216999387275)) (node (lf 11879686313) (lf 7379481339386699038744) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 88520216068110) (lf 14027448465) (lf 14027448465)) (node (lf 17114554555) (lf 882782500563746828) (lf 17114554555) (lf 17114554555))) (node (node (lf 48929945346069) (lf 981879287706239020) (lf 129750157590610) (lf 48929945346069)) (node (lf 16711622839) (lf 9371783744745506291740) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 90164651393057) (lf 14564384921) (lf 14564384921)) (node (lf 3178773) (lf 1107963581578231822) (lf 3178773) (lf 3178773))) (node (node (lf 86441664234464075638292494) (lf 1117004868713644108) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 499761) (lf 1116994970222805022) (lf 499761) (lf 499761)) (node (lf 778333) (lf 135250735710278) (lf 778333) (lf 778333)) (node (lf 3440961) (lf 7231817313704694988822) (lf 3440961) (lf 3440961)))) (node (node (node (lf 900812294652559497) (lf 3416479) (lf 9076861018447473901594) (lf 900812294652559497)) (node (lf 7315234853) (lf 8043555114444149587984) (lf 7315234853) (lf 7315234853)) (node (lf 59928551661581) (lf 725162012505718792) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528305913909) (lf 1107960283043348488) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907429036952849072136) (lf 107213926793246) (lf 909834881834975282) (lf 82209907429036952849072136)) (node (lf 29140480991253) (lf 756690501989810204) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610181) (lf 10805100564) (lf 64327403610181) (lf 64327403610181)) (node (lf 2089087) (lf 78070828662798) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 819754099167117364) (lf 1269787) (lf 1269787)) (node (lf 11584834534455804051482) (lf 783718697226534942) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12765570287955624935450) (lf 882796795087323174) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293467) (lf 1062934181702746132) (lf 3293467) (lf 3293467))) (node (node (lf 1315079681447624741) (lf 1117009268907638868) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105533) (lf 1117024657037197342) (lf 2105533) (lf 2105533)) (node (lf 1826977) (lf 135250735710324) (lf 1826977) (lf 1826977)) (node (lf 3539273) (lf 747680007018823702) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 1062931982679949334) (lf 1335443)) (node (lf 3691307015) (lf 7379382255796850196496) (lf 3691307015) (lf 3691307015)) (node (lf 47834058006599) (lf 7527109346167288709164) (lf 47834058006599) (lf 47834058006599)) (node (lf 16174882985) (lf 74774575480840) (lf 16174882985) (lf 16174882985))) (node (node (lf 112711552835723) (lf 900809545336029200) (lf 882795694703280164) (lf 112711552835723)) (node (lf 3288719375) (lf 8043744265628499492880) (lf 3288719375) (lf 3288719375)) (node (lf 8707854107422429315212) (lf 738667307118895116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140204444672215) (lf 693631313932140556) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1243039678521868309) (lf 138549404860446) (lf 909834881834991684) (lf 1243039678521868309)) (node (lf 65424633159703) (lf 6862963500321660567580) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 1062938032812687382) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 9076536752677232869390) (lf 3227907) (lf 3227907))) (node (node (lf 981886983751221386) (lf 963870386754863158) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685058205) (lf 837765192095219742) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 111055640870945) (lf 14832853197) (lf 14832853197)) (node (lf 3424553) (lf 107756703334420) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2617434119) (lf 3424615) (lf 7453232287984164061210) (lf 2617434119)) (node (lf 10920724719606218129416) (lf 8043483056850111528976) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14564270277) (lf 7896026217641687826484) (lf 14564270277) (lf 14564270277)) (node (lf 132507057627309) (lf 738665110377365512) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 25839664226311) (lf 927831143637172248) (lf 882796790993535014) (lf 25839664226311)) (node (lf 3288719377) (lf 954846689523646488) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 88520215658510) (lf 5436465225) (lf 5436465225)) (node (lf 13872528070710125068344) (lf 8707610877302113878028) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10256777044238889312262) (lf 1144006675268616232) (lf 1107996566926999622) (lf 10256777044238889312262)) (node (lf 3825655861) (lf 8043591149838238384156) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 88521021472794) (lf 5973401673) (lf 5973401673)) (node (lf 3260685) (lf 882783600075374606) (lf 3260685) (lf 3260685))) (node (node (lf 990895282853224602) (lf 918844286085726280) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325111) (lf 1116991671687872542) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 111055641034785) (lf 8523604055) (lf 8523604055)) (node (lf 3227955) (lf 135247849635860) (lf 3227955) (lf 3227955)))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 84667898839066) (lf 92918464454789)) (node (lf 3959808045) (lf 1116971880478392336) (lf 3959808045) (lf 3959808045)) (node (lf 981896882577490058) (lf 88519813898248) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1657395039200706608) (lf 74774575726600) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 95667176464522) (lf 918823944650850332) (lf 91267250307110) (lf 95667176464522)) (node (lf 16174686377) (lf 7896017195049270280216) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 88520216444942) (lf 16174948553) (lf 16174948553)) (node (lf 139654889947322) (lf 1062926485121712140) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 84626873552489231146975240) (lf 1144008874291871788) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416524441) (lf 7822338307344378200092) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 909817289648668705) (lf 16711885001) (lf 16711885001)) (node (lf 3326229) (lf 747680004065902612) (lf 3326229) (lf 3326229))) (node (node (lf 1318945) (lf 963883580894396494) (lf 1318945) (lf 1318945)) (node (lf 1056825) (lf 927853678659469342) (lf 1056825) (lf 1056825)) (node (lf 761945) (lf 111061479604298) (lf 761945) (lf 761945)) (node (lf 3547567) (lf 9076491721079005593622) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10403045515) (lf 3539325) (lf 747687702794911780) (lf 10403045515)) (node (lf 90673421238059478307602444) (lf 7527055287578597376016) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724082829) (lf 1157516372826439688) (lf 114912724082829) (lf 114912724082829)) (node (lf 1675405039931916340) (lf 7231763265011608305676) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 114908697059469) (lf 100066497314846) (lf 1107993268392067122) (lf 114908697059469)) (node (lf 64325524299813) (lf 837755296490438684) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726248130400632852) (lf 10805198868) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089207) (lf 7231799294908138962958) (lf 2089207) (lf 2089207))) (node (node (lf 50031738740763) (lf 927840490224205876) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548349) (lf 954855485616750622) (lf 1548349) (lf 1548349)) (node (lf 14967070923) (lf 91268122722342) (lf 14967070923) (lf 14967070923)) (node (lf 3473693) (lf 90163309215764) (lf 3473693) (lf 3473693))) (node (node (lf 99517413531813) (lf 981902377450422358) (lf 99517413531813) (lf 99517413531813)) (node (lf 1450145) (lf 8043618178033072422952) (lf 1450145) (lf 1450145)) (node (lf 1777873) (lf 630578719320277000) (lf 1777873) (lf 1777873)) (node (lf 3293515) (lf 82468070113302) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 11074084997) (lf 3391835) (lf 6125057707475405668378) (lf 11074084997)) (node (lf 95668787273890) (lf 702640708720492560) (lf 95668787273890) (lf 95668787273890)) (node (lf 4899528711) (lf 8043681230626878980140) (lf 4899528711) (lf 4899528711)) (node (lf 16107765928) (lf 675614714251886600) (lf 16107765928) (lf 16107765928))) (node (node (lf 112710479126669) (lf 963877532305375248) (lf 1062939679261245476) (lf 112710479126669)) (node (lf 11142112670088899641358) (lf 7379400274593406222360) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 43435743043599) (lf 88520081686540) (lf 43435743043599) (lf 43435743043599)) (node (lf 135805995245751) (lf 738667308058443788) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 17044108140551) (lf 810740302842593320) (lf 1107993268392083524) (lf 17044108140551)) (node (lf 135802102669463) (lf 8043555121041219354652) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 738678859909857306) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 9076545759876487626766) (lf 3318163) (lf 3318163))) (node (node (lf 33537051025421) (lf 1116992774085738550) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091037) (lf 981880382318559262) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 129753177489458) (lf 16980353237) (lf 16980353237)) (node (lf 3162411) (lf 129749620244500) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3285391) (lf 882790193923768346) (lf 1122313)) (node (lf 11879653543) (lf 756683904920043536) (lf 11879653543) (lf 11879653543)) (node (lf 972891882211803272) (lf 9150539922645040398388) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 131957301805228) (lf 738665113464373256) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 43433863553039) (lf 963877532842246168) (lf 1062940778772709414) (lf 43433863553039)) (node (lf 7583703085) (lf 1116976278524903448) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 738678859104550926) (lf 7583965261) (lf 7583965261)) (node (lf 1153058410315055288) (lf 76970511974412) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 100065759912082) (lf 819749701120606252) (lf 129750157590598) (lf 100065759912082)) (node (lf 3825639449) (lf 7379535384781250838556) (lf 3825639449) (lf 3825639449)) (node (lf 8120901717) (lf 88521021751322) (lf 8120901717) (lf 8120901717)) (node (lf 3244303) (lf 1062927584633339918) (lf 3244303) (lf 3244303))) (node (node (lf 34636696870935) (lf 963880284506996808) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325175) (lf 1080963973643681822) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 10805198918) (lf 8523603999) (lf 8523603999)) (node (lf 3424565) (lf 129749620506644) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92919001391241) (lf 3449251) (lf 909811792627712026) (lf 92919001391241)) (node (lf 19998916652) (lf 6420241635954756255760) (lf 19998916652) (lf 19998916652)) (node (lf 51132458688581) (lf 88521021857818) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974509) (lf 74772294189064) (lf 1974509) (lf 1974509))) (node (node (lf 113261375774858) (lf 963859940924637212) (lf 9076707902657212792870) (lf 113261375774858)) (node (lf 168228903354419) (lf 8043618169236979400728) (lf 168228903354419) (lf 168228903354419)) (node (lf 1522266157846528083) (lf 90162369667092) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727329366077) (lf 1107962482066604044) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 101715094462601) (lf 954858789453594670) (lf 101715094462601) (lf 101715094462601)) (node (lf 1531963) (lf 8043708243428550230044) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1062939679260966945) (lf 1794139) (lf 1794139)) (node (lf 3375385) (lf 82468875190292) (lf 3375385) (lf 3375385))) (node (node (lf 270353) (lf 1144027565989544014) (lf 270353) (lf 270353)) (node (lf 1564861) (lf 1117005965339246622) (lf 1564861) (lf 1564861)) (node (lf 729121) (lf 1107996569813041226) (lf 729121) (lf 729121)) (node (lf 3260741) (lf 7453223278585886048278) (lf 3260741) (lf 3260741)))) (node (node (node (lf 24740957921293) (lf 3441023) (lf 747687705881919524) (lf 24740957921293)) (node (lf 103915460010125) (lf 7527091316375616405520) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629963) (lf 141296371548168) (lf 130306960629963) (lf 130306960629963)) (node (lf 69827109511255) (lf 738667307118788620) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114908697043081) (lf 109964249595934) (lf 7785201714) (lf 114908697043081)) (node (lf 103366442524836) (lf 954848888546902044) (lf 103366442524836) (lf 103366442524836)) (node (lf 14765719765) (lf 725164212468531222) (lf 14765719765) (lf 14765719765)) (node (lf 17114783967) (lf 693632411296284686) (lf 17114783967) (lf 17114783967))) (node (node (lf 1270064576834289691) (lf 963877534721294388) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8389107771) (lf 783720896249823262) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 91264968343585) (lf 1810525) (lf 1810525)) (node (lf 3408159) (lf 90165456699412) (lf 3408159) (lf 3408159))) (node (node (lf 810742502202319010) (lf 1144031964036055126) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1663171) (lf 6715425585324827770924) (lf 1663171) (lf 1663171)) (node (lf 1712289) (lf 7231763262812585050120) (lf 1712289) (lf 1712289)) (node (lf 3359055) (lf 1107967979624480790) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 1138821) (lf 3162451) (lf 9076680872263355498518) (lf 1138821)) (node (lf 30239724216359) (lf 1144050655733727352) (lf 30239724216359) (lf 30239724216359)) (node (lf 178126521466949) (lf 7822230229749414133804) (lf 178126521466949) (lf 178126521466949)) (node (lf 16241934498) (lf 639585921662042120) (lf 16241934498) (lf 16241934498))) (node (node (lf 1207006483456327693) (lf 89619861585936) (lf 90165456814116) (lf 1207006483456327693)) (node (lf 1062952877965025444) (lf 9371846788543219826704) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 121509793800333) (lf 639588115115261964) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800631) (lf 1062926485121302540) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111059) (lf 116561319460894) (lf 1107996566926999602) (lf 10403111059)) (node (lf 1499191) (lf 1134992876326076444) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 882787994900373526) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056881) (lf 6125057700878335901710) (lf 1056881) (lf 1056881))) (node (node (lf 120409073885339) (lf 1144013272338382900) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107757) (lf 927836086473162782) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 1107976778603741222) (lf 6241820749) (lf 6241820749)) (node (lf 3178789) (lf 882796790993436692) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 738675006787321882) (lf 1006706695)) (node (lf 31338833174565) (lf 6715317483540607893520) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 7896134299634698403884) (lf 1646665) (lf 1646665)) (node (lf 62129722466349) (lf 693629112761401352) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7526974222789667537028) (lf 107212584501272) (lf 9076707901557701165092) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 774702701744472088) (lf 12819226791) (lf 12819226791)) (node (lf 14027448463) (lf 88520081850380) (lf 14027448463) (lf 14027448463)) (node (lf 1144050661371592886) (lf 8707601870102859120652) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 47832447000599) (lf 927833893154439208) (lf 1107993268392181828) (lf 47832447000599)) (node (lf 855785096552431766) (lf 7527055294175667142684) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122060287959190) (lf 882790198017556506) (lf 122060287959190) (lf 122060287959190)) (node (lf 3514795) (lf 1062927584633176078) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736230924) (lf 954865386523361338) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341883) (lf 900818886352863262) (lf 8523341883) (lf 8523341883)) (node (lf 9298154428528259072156) (lf 141300398080068) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3326251) (lf 1062957271447273492) (lf 3326251) (lf 3326251)))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 882790194058133530) (lf 22541666230281)) (node (lf 11879653541) (lf 900799095143383056) (lf 11879653541) (lf 11879653541)) (node (lf 181425459019851) (lf 8043708259921224646714) (lf 181425459019851) (lf 181425459019851)) (node (lf 16174932143) (lf 747672310437429256) (lf 16174932143) (lf 16174932143))) (node (node (lf 9961448981879765196806) (lf 89620666892316) (lf 882796791933206566) (lf 9961448981879765196806)) (node (lf 11879702697) (lf 6641602569237720039448) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 882783596853862414) (lf 14027448525) (lf 14027448525)) (node (lf 16980336827) (lf 1107962482066341900) (lf 16980336827) (lf 16980336827))) (node (node (lf 1253401) (lf 954857689941966892) (lf 1107996566927065162) (lf 1253401)) (node (lf 12416639157) (lf 8855274910680699322396) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 90170758414372) (lf 14564384981) (lf 14564384981)) (node (lf 3457297) (lf 9076707889463073259534) (lf 3457297) (lf 3457297))) (node (node (lf 34636696838159) (lf 954875284275494988) (lf 34636696838159) (lf 34636696838159)) (node (lf 516129) (lf 963872580610506782) (lf 516129) (lf 516129)) (node (lf 17114587351) (lf 141303082745926) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 135247850012692) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900803498022609028) (lf 3219847) (lf 84670180638746) (lf 900803498022609028)) (node (lf 7315267629) (lf 7527046280379342618640) (lf 7315267629) (lf 7315267629)) (node (lf 59928551710733) (lf 725157614459142152) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023667) (lf 9076707886164538376200) (lf 2023667) (lf 2023667))) (node (node (lf 26939175837705) (lf 1144003926019784732) (lf 9076861025044543668262) (lf 26939175837705)) (node (lf 31339638579221) (lf 7822338305145354944536) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158341) (lf 10804936724) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980484285) (lf 78068681179150) (lf 16980484285) (lf 16980484285))) (node (node (lf 972878685320454294) (lf 1080959579020197934) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 34638576115739) (lf 9150566931048665137180) (lf 34638576115739) (lf 34638576115739)) (node (lf 50033349713947) (lf 91270270042150) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522841) (lf 882790193923571732) (lf 3522841) (lf 3522841))) (node (node (lf 1368227) (lf 1080980469741125716) (lf 1368227) (lf 1368227)) (node (lf 1548473) (lf 1117012562409111582) (lf 1548473) (lf 1548473)) (node (lf 1827033) (lf 135250735710290) (lf 1827033) (lf 1827033)) (node (lf 3424585) (lf 747680004871340054) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204363) (lf 3342675) (lf 1107967979624644630) (lf 1204363)) (node (lf 2751782919) (lf 6346364587667236257808) (lf 2751782919) (lf 2751782919)) (node (lf 918844288368394372) (lf 9150395803058917769260) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 196820500791334) (lf 747672307484491784) (lf 196820500791334) (lf 196820500791334))) (node (node (lf 112709673787531) (lf 783715955024183312) (lf 882795691616272420) (lf 112709673787531)) (node (lf 8707709976289488437388) (lf 9371864802941729341456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 725162012774154252) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140204444672243) (lf 6125012663782550487052) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 46732801155093) (lf 119859854393374) (lf 129750157590578) (lf 46732801155093)) (node (lf 30239992635415) (lf 8043537106642709839900) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317907539) (lf 909809593067249686) (lf 65427317907539) (lf 65427317907539)) (node (lf 2105585) (lf 738668409717555214) (lf 2105585) (lf 2105585))) (node (node (lf 981886983818403986) (lf 927841589735833654) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685107357) (lf 1080958476085461022) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 10805100594) (lf 6241755165) (lf 6241755165)) (node (lf 3326245) (lf 1062940778772611092) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543626759) (lf 3490145) (lf 747682203894595610) (lf 1543626759)) (node (lf 89462576903014139050622984) (lf 7600761199080276983824) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12101460473106039095304) (lf 9150666019036560490540) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1639378441399271468) (lf 9076491713382424199176) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7527046286980976582788) (lf 810737553325326360) (lf 1062939679798427684) (lf 7527046286980976582788)) (node (lf 1450033) (lf 900803493189894168) (lf 1450033) (lf 1450033)) (node (lf 999913480378728590) (lf 141296640081932) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 66528440393785) (lf 7231871351402665394188) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 47832446984199) (lf 981877088682983464) (lf 111056177938502) (lf 47832446984199)) (node (lf 9076653869361651826838) (lf 6862999529118679597084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135254830145686) (lf 909811792090505242) (lf 135254830145686) (lf 135254830145686)) (node (lf 3211529) (lf 7453367389375915655182) (lf 3211529) (lf 3211529))) (node (node (lf 121508719730829) (lf 981886984287633466) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228243487) (lf 963869282075574302) (lf 4228243487) (lf 4228243487)) (node (lf 8523604059) (lf 1062957272856887364) (lf 8523604059) (lf 8523604059)) (node (lf 3457327) (lf 5503500308) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740061028098951421958) (lf 3277173) (lf 882790197145141274) (lf 9740061028098951421958)) (node (lf 11879653513) (lf 963849490866094096) (lf 11879653513) (lf 11879653513)) (node (lf 981897982156300482) (lf 9298140900131284402234) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16107815086) (lf 909801896485994504) (lf 16107815086) (lf 16107815086))) (node (node (lf 113809185431691) (lf 810737553593761820) (lf 909818389160575014) (lf 113809185431691)) (node (lf 11879686289) (lf 6715425574329711493144) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 909815644944941070) (lf 14027432137) (lf 14027432137)) (node (lf 16309248187) (lf 9076680866765797359628) (lf 16309248187) (lf 16309248187))) (node (node (lf 31337759301641) (lf 1080958479508570156) (lf 1108015258624950354) (lf 31337759301641)) (node (lf 12416622761) (lf 7822320292945868685340) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 90170758578212) (lf 14564368585) (lf 14564368585)) (node (lf 3227925) (lf 1062927585170522126) (lf 3227925) (lf 3227925))) (node (node (lf 86441664369572614550798358) (lf 1135019267223158860) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499745) (lf 1135009369000722462) (lf 499745) (lf 499745)) (node (lf 778329) (lf 135248588226630) (lf 778329) (lf 778329)) (node (lf 3473729) (lf 693636810684973078) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9597722763) (lf 3441021) (lf 1107970178648277018) (lf 9597722763)) (node (lf 4094009357) (lf 8855211853688846254096) (lf 4094009357) (lf 4094009357)) (node (lf 100344827939109294114947140) (lf 725164211529007112) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727329169461) (lf 1062924286635638792) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849055752) (lf 95668450738206) (lf 107757643006002) (lf 82209907429036952849055752)) (node (lf 64324987412517) (lf 774704900767727644) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045637) (lf 111055640731668) (lf 64327672045637) (lf 64327672045637)) (node (lf 1720445434923499582) (lf 78073110364174) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 32437673631771) (lf 837768497676632116) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107355) (lf 837761893560287262) (lf 12685107355) (lf 12685107355)) (node (lf 14832853195) (lf 1157532867514368038) (lf 14832853195) (lf 14832853195)) (node (lf 3375389) (lf 84670180179988) (lf 3375389) (lf 3375389))) (node (node (lf 160531650773029) (lf 1135023665269669972) (lf 160531650773029) (lf 160531650773029)) (node (lf 1515697) (lf 1135039055815114782) (lf 1515697) (lf 1515697)) (node (lf 1810649) (lf 5239505895649074839560) (lf 1810649) (lf 1810649)) (node (lf 3162443) (lf 747680009300525078) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597587) (lf 3424599) (lf 82471157383190) (lf 1597587)) (node (lf 10846928735012546469894) (lf 7526956208386795044880) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 5302198343) (lf 8043618180232095678508) (lf 5302198343) (lf 5302198343)) (node (lf 16711753897) (lf 1107960283042840584) (lf 16711753897) (lf 16711753897))) (node (node (lf 86321394720901) (lf 954852740864573456) (lf 9076680879959936892964) (lf 86321394720901)) (node (lf 4228243495) (lf 702645106767003672) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898083468) (lf 738678858970333196) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140204444672183) (lf 8707556834106585333772) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1243039680132481045) (lf 139648916504606) (lf 107757643022404) (lf 1243039680132481045)) (node (lf 93696104730989123407757334) (lf 7527046286976412385308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003799) (lf 88520753315862) (lf 65426781003799) (lf 65426781003799)) (node (lf 3252619) (lf 7231871352502177021966) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 963877534855512118) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 900815587817930782) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 111061479538738) (lf 16980353243) (lf 16980353243)) (node (lf 3457321) (lf 4698030100) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764917767) (lf 3178861) (lf 747682206042079258) (lf 4764917767)) (node (lf 92919941079177) (lf 9150287701274697891856) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490495625) (lf 7822257255745224917044) (lf 13490495625) (lf 13490495625)) (node (lf 139104127393965) (lf 7453223270889304653832) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43431850270727) (lf 954852741401444376) (lf 91264163135526) (lf 43431850270727)) (node (lf 7583703087) (lf 963853888912605208) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 725162012908371982) (lf 7583965263) (lf 7583965263)) (node (lf 16712130777) (lf 747674511742386188) (lf 16712130777) (lf 16712130777))) (node (node (lf 10256777044239291965446) (lf 783720904101576748) (lf 129749620506694) (lf 10256777044239291965446)) (node (lf 3825655833) (lf 6863008536317934354460) (lf 3825655833) (lf 3825655833)) (node (lf 8120901719) (lf 84671053053978) (lf 8120901719) (lf 8120901719)) (node (lf 3293453) (lf 9076680867865308987406) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615939724) (lf 918844288233209928) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325103) (lf 1135006070465789982) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 111061479538758) (lf 6376054815) (lf 6376054815)) (node (lf 3277107) (lf 1062960569982205972) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110510650499205) (lf 3277175) (lf 1062934181703106586) (lf 110510650499205)) (node (lf 163831125229612) (lf 1134986279256309776) (lf 163831125229612) (lf 163831125229612)) (node (lf 981897982089117834) (lf 88520082333708) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132188794928) (lf 1107960283043086344) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 113259362508938) (lf 927831143905607708) (lf 1107976775717666854) (lf 113259362508938)) (node (lf 16174686353) (lf 7379517368183718068248) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 1107974028549603342) (lf 14027399313) (lf 14027399313)) (node (lf 138554707230906) (lf 76973599145996) (lf 138554707230906) (lf 138554707230906))) (node (node (lf 84628054252200188107210772) (lf 810743601377476654) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622825) (lf 8043699236229295472668) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 909817295487451172) (lf 14564270233) (lf 14564270233)) (node (lf 3162391) (lf 82466727706644) (lf 3162391) (lf 3162391))) (node (node (lf 270367) (lf 963883583041880142) (lf 270367) (lf 270367)) (node (lf 401441) (lf 981896874993221662) (lf 401441) (lf 401441)) (node (lf 761937) (lf 1157554860163170378) (lf 761937) (lf 761937)) (node (lf 3178821) (lf 6125057705276382412822) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13624270987) (lf 3359103) (lf 7453232293481722200100) (lf 13624270987)) (node (lf 97318390243469) (lf 7600842263873569800208) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849541) (lf 88519813251080) (lf 121509793849541) (lf 121509793849541)) (node (lf 1675407238955171892) (lf 639588117598289932) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 97316511015049) (lf 102265520603166) (lf 111055641034802) (lf 97316511015049)) (node (lf 64324987297813) (lf 900805692213149724) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 8657715220) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114783967) (lf 675618014128947214) (lf 17114783967) (lf 17114783967))) (node (node (lf 1270046982769180699) (lf 954862087988478004) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094124085) (lf 963862685005709342) (lf 4094124085) (lf 4094124085)) (node (lf 14967070875) (lf 141298384814118) (lf 14967070875) (lf 14967070875)) (node (lf 3490077) (lf 882795691481792532) (lf 3490077) (lf 3490077))) (node (node (lf 95119098552453) (lf 1080981569252753494) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105521) (lf 7822320299542938452008) (lf 2105521) (lf 2105521)) (node (lf 2105561) (lf 8707493781512778776584) (lf 2105561) (lf 2105561)) (node (lf 3342667) (lf 909809593067388950) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 13221568645) (lf 3440987) (lf 738675004639838234) (lf 13221568645)) (node (lf 100066833784994) (lf 6198808649475800924176) (lf 100066833784994) (lf 100066833784994)) (node (lf 5839118407) (lf 8855337969871575646252) (lf 5839118407) (lf 5839118407)) (node (lf 16644636840) (lf 675614715594063880) (lf 16644636840) (lf 16644636840))) (node (node (lf 112711552868493) (lf 981874338628845584) (lf 90167738679332) (lf 112711552868493)) (node (lf 97318524477583) (lf 7526974227183351070744) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322848423588720623630) (lf 882782497342234636) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 140204310192311) (lf 7231862344203410636812) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30238650343447) (lf 819747502097350696) (lf 8707773037675025088580) (lf 30238650343447)) (node (lf 105015642742935) (lf 9297933718055750565916) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215052822) (lf 747686059164614682) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326211) (lf 882783596854001678) (lf 3326211) (lf 3326211))) (node (node (lf 51129237069837) (lf 1135007172595253302) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564735) (lf 1116988373152940062) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 10805477426) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 7785037844) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13745036271623) (lf 3375473) (lf 84667093368858) (lf 13745036271623)) (node (lf 101716168335497) (lf 774698303697960976) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 8043618185729653817398) (lf 1663051) (lf 1663051)) (node (lf 138554371571884) (lf 9076536749378697986056) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 25840603750407) (lf 981874339165716504) (lf 91267250143270) (lf 25840603750407)) (node (lf 3288670225) (lf 1134990677302820888) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 747686058359308302) (lf 5436448785) (lf 5436448785)) (node (lf 17114833139) (lf 909804095509250060) (lf 17114833139) (lf 17114833139))) (node (node (lf 117657945956498) (lf 900814494413422636) (lf 1108015258624950342) (lf 117657945956498)) (node (lf 8120639541) (lf 7527109337371195686940) (lf 8120639541) (lf 8120639541)) (node (lf 5973385241) (lf 1107974029354909722) (lf 5973385241) (lf 5973385241)) (node (lf 3260687) (lf 78073110773774) (lf 3260687) (lf 3260687))) (node (node (lf 52228882915351) (lf 1117002669690388552) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325167) (lf 900822184887795742) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 8657715270) (lf 14967070935) (lf 14967070935)) (node (lf 3359031) (lf 7785299988) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110511187435657) (lf 3473785) (lf 8707773014585280905242) (lf 110511187435657)) (node (lf 19998916654) (lf 6641602564839673528336) (lf 19998916654) (lf 19998916654)) (node (lf 59928551710789) (lf 10805583942) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175177937) (lf 1062924286098456584) (lf 16175177937) (lf 16175177937))) (node (node (lf 1187857) (lf 981874339434151964) (lf 1062940778772971558) (lf 1187857)) (node (lf 168229171789875) (lf 7822320290746845429784) (lf 168229171789875) (lf 168229171789875)) (node (lf 185823237144659) (lf 90170758299668) (lf 185823237144659) (lf 185823237144659)) (node (lf 14020102025498824769596) (lf 1062926485658894348) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 119307280507017) (lf 954870335063883822) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124083) (lf 8043735265026314502172) (lf 4094124083) (lf 4094124083)) (node (lf 51133398278219) (lf 90167738400801) (lf 51133398278219) (lf 51133398278219)) (node (lf 3408153) (lf 82471156891668) (lf 3408153) (lf 3408153))) (node (node (lf 1319069) (lf 963886879429279828) (lf 1319069) (lf 1319069)) (node (lf 1564857) (lf 1135020364117164062) (lf 1564857) (lf 1564857)) (node (lf 1056849) (lf 129749620506657) (lf 1056849) (lf 1056849)) (node (lf 3293509) (lf 738672807764066326) (lf 3293509) (lf 3293509)))) (node (node (node (lf 42333143965709) (lf 3473791) (lf 9076545771971115532324) (lf 42333143965709)) (node (lf 130304812884133) (lf 7379535378184181071888) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793849485) (lf 909815644542287880) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147479) (lf 747674506507747340) (lf 8121147479) (lf 8121147479))) (node (node (lf 7674566190327676371080) (lf 112161125400606) (lf 135247849635890) (lf 7674566190327676371080)) (node (lf 12617973941) (lf 963856087935860764) (lf 12617973941) (lf 12617973941)) (node (lf 14497259716) (lf 738672804677034006) (lf 14497259716) (lf 14497259716)) (node (lf 17114783935) (lf 7231817309306648477710) (lf 17114783935) (lf 17114783935))) (node (node (lf 102814874558611) (lf 981883685752750132) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074925) (lf 810742494416699422) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 91270270304294) (lf 6241869909) (lf 6241869909)) (node (lf 3440927) (lf 1062939679260966932) (lf 3440927) (lf 3440927))) (node (node (lf 774711505958748292) (lf 1117012565295038554) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1613893) (lf 6862999537914772619308) (lf 1613893) (lf 1613893)) (node (lf 9445732885817342951584) (lf 639585918575034376) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408207) (lf 882787995034877974) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 1204357) (lf 3227987) (lf 82468875583510) (lf 1204357)) (node (lf 3154452519) (lf 1144052854756982908) (lf 3154452519) (lf 3154452519)) (node (lf 117111747322053) (lf 7896017206044386557996) (lf 117111747322053) (lf 117111747322053)) (node (lf 974919) (lf 9076437670186895654920) (lf 974919) (lf 974919))) (node (node (lf 1207006484530069517) (lf 107212047630352) (lf 1062939679261081636) (lf 1207006484530069517)) (node (lf 1062946280693858444) (lf 7600977371862391160848) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886822541) (lf 725157614727577612) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826975031351) (lf 76973598736396) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10335994003) (lf 117658683621406) (lf 129749620506674) (lf 10335994003)) (node (lf 31339772796967) (lf 1144000075715035164) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254355) (lf 882794047717539862) (lf 65426915254355) (lf 65426915254355)) (node (lf 2105599) (lf 738668407570071566) (lf 2105599) (lf 2105599))) (node (node (lf 120409073868947) (lf 837769597188259894) (lf 120409073868947) (lf 120409073868947)) (node (lf 8389107741) (lf 954857684640038942) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 1157560355305472038) (lf 8389369941) (lf 8389369941)) (node (lf 3227941) (lf 91264163037204) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 8707601877799440515098) (lf 1543577607)) (node (lf 22542605918217) (lf 6862891436130552741904) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 8855392013067104190508) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792233005) (lf 693629114103578632) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046280383705464964) (lf 756694357796782104) (lf 1062939679261343780) (lf 7527046280383705464964)) (node (lf 11745419407) (lf 783709901133430808) (lf 11745419407) (lf 11745419407)) (node (lf 122609439694991) (lf 909815644810723340) (lf 122609439694991) (lf 122609439694991)) (node (lf 1144050111280234678) (lf 738667312487628812) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 30238650327047) (lf 954855490918711336) (lf 1062957271984472132) (lf 30238650327047)) (node (lf 1107989974287311014) (lf 7600842270470639566876) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568621101206) (lf 84667093229594) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3547567) (lf 78073110609934) (lf 3547567) (lf 3547567))) (node (node (lf 103914386186381) (lf 954870335869190202) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228309039) (lf 918833285130780702) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 909834887673495620) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 107759924707348) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40133852274697) (lf 3506545) (lf 7453367395972985421850) (lf 40133852274697)) (node (lf 101716168319113) (lf 918813493921300496) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410416455883) (lf 8043735281518988918842) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114456239) (lf 9076545756577952743432) (lf 17114456239) (lf 17114456239))) (node (node (lf 9961593105863934074886) (lf 107212852936732) (lf 8707745999584586399782) (lf 9961593105863934074886)) (node (lf 11879702673) (lf 7527046284777389129752) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 882794047180668942) (lf 14027448521) (lf 14027448521)) (node (lf 17114751195) (lf 882782497476739084) (lf 17114751195) (lf 17114751195))) (node (node (lf 13745439023113) (lf 954870334929666092) (lf 9076861044835752968266) (lf 13745439023113)) (node (lf 12416639145) (lf 9150422815860589019164) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 882795691481792545) (lf 14564384969) (lf 14564384969)) (node (lf 3490065) (lf 1062927584633438222) (lf 3490065) (lf 3490065))) (node (node (lf 52228882882575) (lf 963882483530252364) (lf 52228882882575) (lf 52228882882575)) (node (lf 1056831) (lf 981886979388424222) (lf 1056831) (lf 1056831)) (node (lf 17114587343) (lf 10805477446) (lf 17114587343) (lf 17114587343)) (node (lf 3375425) (lf 6125012669280108625942) (lf 3375425) (lf 3375425)))) (node (node (node (lf 900812294115631236) (lf 3375485) (lf 1107970178647998490) (lf 900812294115631236)) (node (lf 4094009381) (lf 7600833256674315042832) (lf 4094009381) (lf 4094009381)) (node (lf 44535388872717) (lf 88519813005320) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727597867093) (lf 1062924286098554888) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82208726765350394861289480) (lf 92369915805726) (lf 1107976775718043686) (lf 82208726765350394861289480)) (node (lf 33538661834789) (lf 7896134288639582126104) (lf 33538661834789) (lf 33538661834789)) (node (lf 46734814781461) (lf 107756703195156) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980353213) (lf 882783596853755918) (lf 16980353213) (lf 16980353213))) (node (node (lf 7969822190145161576584) (lf 1116988376039227438) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341787) (lf 9298140883638609985564) (lf 4228341787) (lf 4228341787)) (node (lf 12765570287955625001034) (lf 882796790993436705) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244315) (lf 84667093172244) (lf 3244315) (lf 3244315))) (node (node (lf 1351717) (lf 1080980471888609364) (lf 1351717) (lf 1351717)) (node (lf 1548465) (lf 1135026961187029022) (lf 1548465) (lf 1548465)) (node (lf 1827025) (lf 1108015261510713452) (lf 1827025) (lf 1827025)) (node (lf 3457353) (lf 7231871356900223533078) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 909809593604456470) (lf 1335435)) (node (lf 3691372583) (lf 6641512492847125954576) (lf 3691372583) (lf 3691372583)) (node (lf 954873085387358340) (lf 9371756731943835041836) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16712081609) (lf 74770146295816) (lf 16712081609) (lf 16712081609))) (node (node (lf 95118293049483) (lf 810737552788455440) (lf 7453367401470543560740) (lf 95118293049483)) (node (lf 1433647) (lf 7896134284241535614992) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 693631310643806220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905775538391) (lf 693631311784656908) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 46732801187861) (lf 131952334995486) (lf 1108015258624950322) (lf 46732801187861)) (node (lf 65424633258023) (lf 6420241642551826022428) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232641470487) (lf 909815645481811990) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162371) (lf 8707601871202370748430) (lf 3162371) (lf 3162371))) (node (node (lf 981886983818403978) (lf 954863187500105782) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 16980091067) (lf 1135001672419213342) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 8657616946) (lf 8389369885) (lf 8389369885)) (node (lf 3309863) (lf 91267250044948) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 7231871359099246788634) (lf 2617368583)) (node (lf 10920724719606218145828) (lf 7822122127965194256400) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12101460473106039078920) (lf 7379508373079091216430) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 139104396091597) (lf 6125057697579801018376) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1171471) (lf 819744752580083736) (lf 9076861023945032040484) (lf 1171471)) (node (lf 3288719405) (lf 918817891967811608) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 88520082227212) (lf 1712209) (lf 1712209)) (node (lf 113643749955258445950812216) (lf 747674508655378444) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10256632915856673923078) (lf 1080956280485314600) (lf 1062960569982206022) (lf 10256632915856673923078)) (node (lf 1107989974220062870) (lf 7379508363183486566428) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777753) (lf 909815645750247450) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 882783597793673230) (lf 3178765) (lf 3178765))) (node (node (lf 846764701413228684) (lf 981891933633462330) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8523341871) (lf 981883680853491742) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 107759924707361) (lf 6376087583) (lf 6376087583)) (node (lf 3162419) (lf 129749620408340) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205152083657170950) (lf 3309941) (lf 9076680874462378754074) (lf 9740205152083657170950)) (node (lf 12416524425) (lf 981863889644011536) (lf 12416524425) (lf 12416524425)) (node (lf 8043708269824413548682) (lf 9371927876426256826426) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17047339182) (lf 74772294025224) (lf 17047339182) (lf 17047339182))) (node (node (lf 113811198713999) (lf 819744752848519196) (lf 91264968605734) (lf 113811198713999)) (node (lf 16174686381) (lf 7379508360984463310872) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 88520216166414) (lf 16174948557) (lf 16174948557)) (node (lf 139654890143962) (lf 909804095509413900) (lf 139654890143962) (lf 139654890143962))) (node (node (lf 48929945329673) (lf 1116987276527599660) (lf 135247850012754) (lf 48929945329673)) (node (lf 12416622745) (lf 8043681221830785957916) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 90168611094564) (lf 16711885013) (lf 16711885013)) (node (lf 3277077) (lf 1107963581578510350) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572614550798350) (lf 1144026466477916236) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 466993) (lf 1144016568389681182) (lf 466993) (lf 466993)) (node (lf 778321) (lf 141303753916486) (lf 778321) (lf 778321)) (node (lf 3506497) (lf 7453178242589612261398) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10403029131) (lf 3473789) (lf 747687701452734500) (lf 10403029131)) (node (lf 7315234829) (lf 9150359758868735950864) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114947084) (lf 738678858701897736) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1675407239156768852) (lf 1107960283043627016) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 79724190736521) (lf 107214061027358) (lf 1062957271447273522) (lf 79724190736521)) (node (lf 64324987412501) (lf 783712100156686364) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 111061479538708) (lf 64327135043605) (lf 64327135043605)) (node (lf 1720445434923302974) (lf 1107963581577723918) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 50029859676187) (lf 900818892459933748) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325083) (lf 900812289282998302) (lf 12819325083) (lf 12819325083)) (node (lf 121510733373595) (lf 91264163037217) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391773) (lf 1107970178647539732) (lf 3391773) (lf 3391773))) (node (node (lf 160532187643941) (lf 1144030864524427348) (lf 160532187643941) (lf 160532187643941)) (node (lf 1515681) (lf 6641602578033813061672) (lf 1515681) (lf 1515681)) (node (lf 1810641) (lf 6124949611188743929864) (lf 1810641) (lf 1810641)) (node (lf 3244363) (lf 9076545764274534137878) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 873787397950750852) (lf 3539287) (lf 1107967979624742934) (lf 873787397950750852)) (node (lf 100617059377319) (lf 7822104113566684741648) (lf 100617059377319) (lf 100617059377319)) (node (lf 43435608825863) (lf 8855274919476792344620) (lf 43435608825863) (lf 43435608825863)) (node (lf 16644964552) (lf 6051207670890045292552) (lf 16644964552) (lf 16644964552))) (node (node (lf 112709673787525) (lf 954870333050617872) (lf 909817289648947236) (lf 112709673787525)) (node (lf 3154436111) (lf 6346382606463792283672) (lf 3154436111) (lf 3154436111)) (node (lf 1695823) (lf 1157515273583230988) (lf 1695823) (lf 1695823)) (node (lf 136905775308983) (lf 9076491715581447454732) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1243039680132513813) (lf 774711505823563816) (lf 1062957271447289924) (lf 1243039680132513813)) (node (lf 101717107859607) (lf 7600833263271384809500) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907527) (lf 1107967979624341526) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260675) (lf 747675608167006222) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 981884785264377910) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 918829986595848222) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 111059332055090) (lf 14832853149) (lf 14832853149)) (node (lf 3506473) (lf 111055640870932) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 747682208323780634) (lf 4765048839)) (node (lf 11342766245) (lf 9297861653864642740240) (lf 11342766245) (lf 11342766245)) (node (lf 14027399305) (lf 8043618184630142189620) (lf 14027399305) (lf 14027399305)) (node (lf 138554573168844) (lf 738665111182671880) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 25840603766799) (lf 954870333587488792) (lf 909818389160411174) (lf 25840603766799)) (node (lf 3288703017) (lf 981868287690522648) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 725164211931660302) (lf 5436465169) (lf 5436465169)) (node (lf 16712130745) (lf 9076545758776975998988) (lf 16712130745) (lf 16712130745))) (node (node (lf 100615582834835) (lf 810742501865848876) (lf 7785300038) (lf 100615582834835)) (node (lf 8120639543) (lf 7379517370382741323804) (lf 8120639543) (lf 8120639543)) (node (lf 5973401625) (lf 141297579606042) (lf 5973401625) (lf 5973401625)) (node (lf 3326221) (lf 909805195021041678) (lf 3326221) (lf 3326221))) (node (node (lf 990895282853224588) (lf 954873083104755784) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325179) (lf 837769590141796382) (lf 17114325179) (lf 17114325179)) (node (lf 8523604047) (lf 141300800766022) (lf 8523604047) (lf 8523604047)) (node (lf 3309875) (lf 111058459639828) (lf 3309875) (lf 3309875)))) (node (node (node (lf 92919001325701) (lf 3408249) (lf 84670180540442) (lf 92919001325701)) (node (lf 163831125229612) (lf 7527028265980833103888) (lf 163831125229612) (lf 163831125229612)) (node (lf 1679437) (lf 88520216551438) (lf 1679437) (lf 1679437)) (node (lf 1657395039200477232) (lf 882780298453483528) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 927837190414786698) (lf 954852741669879836) (lf 909818389697478694) (lf 927837190414786698)) (node (lf 32439284441139) (lf 7896026202248525037592) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948497) (lf 88520752545812) (lf 16174948497) (lf 16174948497)) (node (lf 139654218858682) (lf 1107962482066505740) (lf 139654218858682) (lf 139654218858682))) (node (node (lf 84628054252200188107210760) (lf 819750800632234030) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622809) (lf 9298077833243826683932) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 1157536165915082788) (lf 16711884953) (lf 16711884953)) (node (lf 3211543) (lf 882787994900283412) (lf 3211543) (lf 3211543))) (node (node (lf 270365) (lf 1117005968225271886) (lf 270365) (lf 270365)) (node (lf 1056817) (lf 963883575726948382) (lf 1056817) (lf 1056817)) (node (lf 761889) (lf 111058459639841) (lf 761889) (lf 761889)) (node (lf 3195205) (lf 738672805616582678) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13624369291) (lf 3383707) (lf 747687703600218148) (lf 13624369291)) (node (lf 130304007577765) (lf 7379508356586416799760) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871749) (lf 882794046778015752) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023543) (lf 8707502790911056789516) (lf 2023543) (lf 2023543))) (node (node (lf 114908697059465) (lf 107214866432030) (lf 5503500338) (lf 114908697059465)) (node (lf 93091568025198314593222676) (lf 918820090991067164) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120960776315076) (lf 7784898580) (lf 120960776315076) (lf 120960776315076)) (node (lf 2089183) (lf 675618014934253582) (lf 2089183) (lf 2089183))) (node (node (lf 1270064574955225115) (lf 954870335466537012) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4094124077) (lf 981877083783626782) (lf 4094124077) (lf 4094124077)) (node (lf 14698504347) (lf 909818394999078950) (lf 14698504347) (lf 14698504347)) (node (lf 3522845) (lf 90164651393044) (lf 3522845) (lf 3522845))) (node (node (lf 99517145063557) (lf 1117010366271782998) (lf 99517145063557) (lf 99517145063557)) (node (lf 9445588753034933305504) (lf 6641611587432091074604) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777825) (lf 5534662808028219293704) (lf 1777825) (lf 1777825)) (node (lf 3391821) (lf 82468875419670) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 11074117765) (lf 3490139) (lf 7231862351899992031258) (lf 11074117765)) (node (lf 100067236438178) (lf 6346382602065745772560) (lf 100067236438178) (lf 100067236438178)) (node (lf 5302181895) (lf 9150485875051465343020) (lf 5302181895) (lf 5302181895)) (node (lf 1941613) (lf 675614716399370248) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 1144003925214478352) (lf 1107975676206039076) (lf 112711552835717)) (node (lf 11879702695) (lf 7895909108658213191704) (lf 11879702695) (lf 11879702695)) (node (lf 12322848423588720590862) (lf 882794047046451212) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1144050661371822294) (lf 738667309400621068) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 47830836387863) (lf 837761900606865448) (lf 909834884653596740) (lf 47830836387863)) (node (lf 135802505322663) (lf 9371720694350722990108) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415255) (lf 88521021210650) (lf 135804250415255) (lf 135804250415255)) (node (lf 3350935) (lf 78070023602190) (lf 3350935) (lf 3350935))) (node (node (lf 85837127537679366701088780) (lf 1144014371850010678) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228341815) (lf 1135002771930857502) (lf 4228341815) (lf 4228341815)) (node (lf 16980353229) (lf 135247849472033) (lf 16980353229) (lf 16980353229)) (node (lf 3244331) (lf 135247849472020) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541129293831) (lf 3408241) (lf 909811792090644506) (lf 22541129293831)) (node (lf 12416524455) (lf 783705503086919696) (lf 12416524455) (lf 12416524455)) (node (lf 50033081294923) (lf 7896161326730020814902) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039063399170220) (lf 747672308289945608) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 43432789794823) (lf 1080953530968047640) (lf 1107976775717503014) (lf 43432789794823)) (node (lf 7583703081) (lf 1143997876691779608) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 78068681285646) (lf 7583965257) (lf 7583965257)) (node (lf 17114833115) (lf 76971317280780) (lf 17114833115) (lf 17114833115))) (node (node (lf 963870386017198226) (lf 918828892922937388) (lf 135247850012742) (lf 963870386017198226)) (node (lf 3825541145) (lf 7600896313666168111132) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 747687708901818404) (lf 8120901705) (lf 8120901705)) (node (lf 3375377) (lf 1107963581578133518) (lf 3375377) (lf 3375377))) (node (node (lf 34636696870927) (lf 1135017068199903304) (lf 34636696870927) (lf 34636696870927)) (node (lf 516157) (lf 918836583665713182) (lf 516157) (lf 516157)) (node (lf 14967070927) (lf 17247649862) (lf 14967070927) (lf 14967070927)) (node (lf 3473719) (lf 135247849734164) (lf 3473719) (lf 3473719)))) (node (node (node (lf 110512261177481) (lf 3506553) (lf 909811794909413402) (lf 110512261177481)) (node (lf 1417261) (lf 6715389541134645952528) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 111061479989322) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177905) (lf 74774575890440) (lf 16175177905) (lf 16175177905))) (node (node (lf 9346855575561) (lf 981891931620196380) (lf 91267250405414) (lf 9346855575561)) (node (lf 168229171806259) (lf 8043681219631762702360) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823505580115) (lf 141298250317844) (lf 185823505580115) (lf 185823505580115)) (node (lf 14020102025498287898684) (lf 9076861010750892507148) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 119309428007063) (lf 963865988708352046) (lf 119309428007063) (lf 119309428007063)) (node (lf 33539064487963) (lf 9298113862040845713436) (lf 33539064487963) (lf 33539064487963)) (node (lf 51133398278171) (lf 90168611471396) (lf 51133398278171) (lf 51133398278171)) (node (lf 3424537) (lf 1107967979624251412) (lf 3424537) (lf 3424537))) (node (node (lf 1319065) (lf 963886881576763476) (lf 1319065) (lf 1319065)) (node (lf 1564849) (lf 963886874261880862) (lf 1564849) (lf 1564849)) (node (lf 663585) (lf 7785300001) (lf 663585) (lf 663585)) (node (lf 3342661) (lf 8707601875600417259542) (lf 3342661) (lf 3342661)))) (node (node (node (lf 42334217707533) (lf 3506559) (lf 882795691481907236) (lf 42334217707533)) (node (lf 130303739076749) (lf 8043618164838932889616) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 88519813513224) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147447) (lf 76969169551372) (lf 8121147447) (lf 8121147447))) (node (node (lf 7674638256168252850316) (lf 112163272884254) (lf 111056177938482) (lf 7674638256168252850316)) (node (lf 12349513892) (lf 981870486713778204) (lf 12349513892) (lf 12349513892)) (node (lf 14765695172) (lf 738678859641421846) (lf 14765695172) (lf 14765695172)) (node (lf 1056895) (lf 693632412638461966) (lf 1056895) (lf 1056895))) (node (node (lf 120407060603027) (lf 1080962877555081268) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094074909) (lf 837764092583575582) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 91268122820646) (lf 6241869901) (lf 6241869901)) (node (lf 3473695) (lf 90167738400788) (lf 3473695) (lf 3473695))) (node (node (lf 810740302977712260) (lf 1135026963804553306) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 46734412161093) (lf 7379508371979579588652) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 7453124191697502322696) (lf 1990851) (lf 1990851)) (node (lf 3440975) (lf 882787995840184342) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 1335429) (lf 3277139) (lf 1062931982679851030) (lf 1335429)) (node (lf 30239321546759) (lf 5756068777307456864272) (lf 30239321546759) (lf 30239321546759)) (node (lf 954875284611965122) (lf 8043591158634331406380) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 974887) (lf 675614712372822024) (lf 974887) (lf 974887))) (node (node (lf 1207006484530167821) (lf 756694357259911184) (lf 90167738515492) (lf 1207006484530167821)) (node (lf 1062952877965025420) (lf 7896125277042280857616) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306960629901) (lf 88520081440780) (lf 130306960629901) (lf 130306960629901)) (node (lf 7986667575) (lf 1107962482066096140) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 117660831105054) (lf 7785300018) (lf 29139004497941)) (node (lf 34638307680295) (lf 6862945485923151052828) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106587159) (lf 82468069974038) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105597) (lf 7231862345302922264590) (lf 2105597) (lf 2105597))) (node (node (lf 837755303000948874) (lf 900819991971561526) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12685107381) (lf 963864884028997662) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 107762944606258) (lf 6241820701) (lf 6241820701)) (node (lf 3260709) (lf 909818389160312852) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 738675009069023258) (lf 2617319431)) (node (lf 26940786647049) (lf 7379400270195359711248) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 8855419034664868462636) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639378441600868396) (lf 7453178234893030866952) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 7527046286980976582794) (lf 774708756306296856) (lf 90167738777636) (lf 7527046286980976582794)) (node (lf 12819226767) (lf 810731499300306968) (lf 12819226767) (lf 12819226767)) (node (lf 13893197967) (lf 76971317141516) (lf 13893197967) (lf 13893197967)) (node (lf 2039929) (lf 9076536751577721241612) (lf 2039929) (lf 2039929))) (node (node (lf 47830836371463) (lf 954870334661230632) (lf 9076861041537218084932) (lf 47830836371463)) (node (lf 1107989974287310998) (lf 7822203199355556839452) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135254427492502) (lf 88521021374490) (lf 135254427492502) (lf 135254427492502)) (node (lf 3358983) (lf 1107963581577969678) (lf 3358983) (lf 3358983))) (node (node (lf 121506572230797) (lf 963872585778118714) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228309023) (lf 927840484519739422) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 107757643005985) (lf 6376087639) (lf 6376087639)) (node (lf 3522861) (lf 1107993268392067092) (lf 3522861) (lf 3522861)))) (node (node (node (lf 40134926016521) (lf 3539313) (lf 882790194863439898) (lf 40134926016521)) (node (lf 12416524453) (lf 927820693310259216) (lf 12416524453) (lf 12416524453)) (node (lf 113813212455051) (lf 8855419042361449857082) (lf 113813212455051) (lf 113813212455051)) (node (lf 17047617742) (lf 882780298319118344) (lf 17047617742) (lf 17047617742))) (node (node (lf 9961593105864873598982) (lf 756694358065217564) (lf 882796794214907942) (lf 9961593105864873598982)) (node (lf 16174686383) (lf 7822194189957278826520) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 78070023462926) (lf 16174948559) (lf 16174948559)) (node (lf 17114751163) (lf 882782498282045452) (lf 17114751163) (lf 17114751163))) (node (node (lf 31337759301653) (lf 963864889196724268) (lf 1107996566927343690) (lf 31337759301653)) (node (lf 12416639129) (lf 9297996768450533867548) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 882795697723179044) (lf 16711885015) (lf 16711885015)) (node (lf 3522833) (lf 78073110872078) (lf 3522833) (lf 3522833))) (node (node (lf 86440483642843358226989070) (lf 981896879892283468) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 499769) (lf 1080966172666970142) (lf 499769) (lf 499769)) (node (lf 1144036915530088654) (lf 135247849635873) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3408193) (lf 693636809342795798) (lf 3408193) (lf 3408193)))) (node (node (node (lf 900812294652502148) (lf 3391869) (lf 1062934182240288794) (lf 900812294652502148)) (node (lf 3020201997) (lf 7895981161854204739600) (lf 3020201997) (lf 3020201997)) (node (lf 51132458639373) (lf 74775447896072) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727597867061) (lf 74774575988744) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82209907429036952849072140) (lf 94568939094046) (lf 107756837699634) (lf 82209907429036952849072140)) (node (lf 33538661834773) (lf 8043735262827291246616) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158293) (lf 107762944606228) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153060608667254972) (lf 78070023356430) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 972878685320454280) (lf 1144009973803499566) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 3959840795) (lf 9371927859933582409756) (lf 3959840795) (lf 3959840795)) (node (lf 12765570287955625000986) (lf 882796797234806822) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3277083) (lf 909811792090447892) (lf 3277083) (lf 3277083))) (node (node (lf 29140078370853) (lf 1117009266760155220) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548449) (lf 1144034160575987742) (lf 1548449) (lf 1548449)) (node (lf 2105567) (lf 1157560360003092588) (lf 2105567) (lf 2105567)) (node (lf 3490121) (lf 747680006213517334) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 909809595886157846) (lf 1597579)) (node (lf 3154436103) (lf 6862873421732043227152) (lf 3154436103) (lf 3154436103)) (node (lf 954875284410613892) (lf 7379535393577343860780) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16712081577) (lf 74771488473096) (lf 16712081577) (lf 16712081577))) (node (node (lf 112710479093899) (lf 819744752043212816) (lf 882795692421578788) (lf 112710479093899)) (node (lf 3288719399) (lf 8043735258429244735504) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898132620) (lf 725164211797442572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905775538359) (lf 693631313126834188) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1243022086335823893) (lf 136350381572126) (lf 135247850012722) (lf 1243022086335823893)) (node (lf 65424633258007) (lf 6641602571436743295004) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003847) (lf 88520753037334) (lf 65426781003847) (lf 65426781003847)) (node (lf 3195139) (lf 738668411999256590) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 954870335600754742) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685058221) (lf 810743593928343582) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 17247551538) (lf 14832853205) (lf 14832853205)) (node (lf 3408169) (lf 1107976775717404692) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4764852231) (lf 3539297) (lf 747682205236772890) (lf 4764852231)) (node (lf 10920724719606218145800) (lf 7895909104260166680592) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399365) (lf 8043618181331607306286) (lf 14027399365) (lf 14027399365)) (node (lf 139104396091565) (lf 738665109035188232) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 17043571204103) (lf 900809545872900120) (lf 1107975676206415908) (lf 17043571204103)) (node (lf 3288719401) (lf 927825091356770328) (lf 3288719401) (lf 3288719401)) (node (lf 5436465229) (lf 1107974028415385612) (lf 5436465229) (lf 5436465229)) (node (lf 13872528070710259286072) (lf 747674509460684812) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10256777031044749778950) (lf 1134999476013858856) (lf 111058459639878) (lf 10256777031044749778950)) (node (lf 1515577) (lf 7822230220953321111580) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 84667898535962) (lf 5973401685) (lf 5973401685)) (node (lf 3244301) (lf 8707745986390446866446) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084556) (lf 1144016570873266234) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8523341855) (lf 1080962874132037662) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 107762944999492) (lf 6376054863) (lf 6376054863)) (node (lf 3195187) (lf 7785201684) (lf 3195187) (lf 3195187)))) (node (node (node (lf 84122371432581) (lf 3342709) (lf 909811792090808346) (lf 84122371432581)) (node (lf 6789194545579406164104) (lf 1080943082922557456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 927853687049044106) (lf 9298113888429124780108) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1974385) (lf 1062924286098292744) (lf 1974385) (lf 1974385))) (node (node (lf 113811198697611) (lf 900809546141335580) (lf 1062940778772873254) (lf 113811198697611)) (node (lf 11879653521) (lf 7822230218754297856024) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 1062938032275816462) (lf 14027432081) (lf 14027432081)) (node (lf 139654890143930) (lf 76971317444620) (lf 139654890143930) (lf 139654890143930))) (node (node (lf 48932092846101) (lf 1135001675037114412) (lf 1108015258625015916) (lf 48932092846101)) (node (lf 16711622837) (lf 7600977378459460927516) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 141298250596388) (lf 14564368537) (lf 14564368537)) (node (lf 3293461) (lf 738672804676943892) (lf 3293461) (lf 3293461))) (node (node (lf 86441664369572614550765582) (lf 954876381639639118) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 466977) (lf 981894675969933342) (lf 466977) (lf 466977)) (node (lf 778273) (lf 111056177938465) (lf 778273) (lf 778273)) (node (lf 3522881) (lf 693636811490279446) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13624254603) (lf 3506557) (lf 7231871364596804927524) (lf 13624254603)) (node (lf 59926403915789) (lf 9371720687753653223440) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 747686057956655112) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1675407239156768820) (lf 6051171644292049518604) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 97316511015053) (lf 98966985670686) (lf 107759924707378) (lf 97316511015053)) (node (lf 33538661720085) (lf 810733698323562524) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762089264516544363790356) (lf 5503197204) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 14093889002893308837950) (lf 5682272792713718054926) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 50031738724379) (lf 918833290969448500) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466222637210) (lf 927833887449874462) (lf 104466222637210) (lf 104466222637210)) (node (lf 14832853147) (lf 91270270205990) (lf 14832853147) (lf 14832853147)) (node (lf 3440925) (lf 747687700647411732) (lf 3440925) (lf 3440925))) (node (node (lf 160532187676709) (lf 1144030866671910996) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105529) (lf 7379508369780556333096) (lf 2105529) (lf 2105529)) (node (lf 1810593) (lf 7231754255613330292744) (lf 1810593) (lf 1810593)) (node (lf 3260747) (lf 882787994900512790) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 9463472261) (lf 3359067) (lf 1107967979625021462) (lf 9463472261)) (node (lf 819750800968704162) (lf 7895891089861657165840) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 5839069255) (lf 7896107278036934131756) (lf 5839069255) (lf 5839069255)) (node (lf 16644964520) (lf 6124994647185017716744) (lf 16644964520) (lf 16644964520))) (node (node (lf 95118293082253) (lf 963859940119330832) (lf 90165456977956) (lf 95118293082253)) (node (lf 4228243471) (lf 6862891440528599253016) (lf 4228243471) (lf 4228243471)) (node (lf 44535523139599) (lf 747686058225090572) (lf 44535523139599) (lf 44535523139599)) (node (lf 140204310421687) (lf 6125057699778824273932) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1237015) (lf 783718705078321192) (lf 107759924723780) (lf 1237015)) (node (lf 135802102669479) (lf 7895981168451274506268) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 738675003700289562) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 747675608972312590) (lf 3293443) (lf 3293443))) (node (node (lf 51129237069845) (lf 1080963977066709046) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091053) (lf 954858784151683102) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 10805198898) (lf 14832804045) (lf 14832804045)) (node (lf 3522857) (lf 5503336468) (lf 3522857) (lf 3522857)))) (node (node (node (lf 79187223900077411688054791) (lf 3309933) (lf 9076545766473557393434) (lf 79187223900077411688054791)) (node (lf 97318121824393) (lf 9371648630159615164432) (lf 97318121824393) (lf 97318121824393)) (node (lf 14564270217) (lf 7822338320538517733428) (lf 14564270217) (lf 14564270217)) (node (lf 138554573168812) (lf 8707601867903835865096) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 43432789811215) (lf 963859940656201752) (lf 91264968441894) (lf 43432789811215)) (node (lf 3288702993) (lf 1080947480969068568) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 738668406630522894) (lf 5436448841) (lf 5436448841)) (node (lf 16711884985) (lf 882782497342373900) (lf 16711884985) (lf 16711884985))) (node (node (lf 118209782161559) (lf 878300894926897196) (lf 135247849734214) (lf 118209782161559)) (node (lf 3825639465) (lf 8043600157037493141532) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 1062938033081122842) (lf 5973385289) (lf 5973385289)) (node (lf 3211535) (lf 78070829072398) (lf 3211535) (lf 3211535))) (node (node (lf 17044242358287) (lf 963880282359513160) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292335) (lf 981884780365135902) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 5503500321) (lf 6375989279) (lf 6375989279)) (node (lf 3326259) (lf 1107996566926999572) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110511187370117) (lf 3424633) (lf 1107970178647900186) (lf 110511187370117)) (node (lf 19998818348) (lf 7822176171160722800656) (lf 19998818348) (lf 19998818348)) (node (lf 44535388921925) (lf 10805583892) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577380161132188794928) (lf 909801896486158344) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 113261375783055) (lf 954870333855924252) (lf 909818391979180070) (lf 113261375783055)) (node (lf 1378133375436881971) (lf 7379535382582227583000) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 50033618231379) (lf 88521021014036) (lf 50033618231379) (lf 50033618231379)) (node (lf 2072701) (lf 1062926485121810444) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107194376) (lf 837765199141748782) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9150418326558640242840) (lf 7896134290838605381660) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9150562459341049888920) (lf 90165456699425) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3277079) (lf 82468069883924) (lf 3277079) (lf 3277079))) (node (node (lf 270361) (lf 1135020366734786638) (lf 270361) (lf 270361)) (node (lf 96718788214909369626001440) (lf 981897974504865822) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056857) (lf 111061479882826) (lf 1056857) (lf 1056857)) (node (lf 3227973) (lf 738672806958759958) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1155085) (lf 3408255) (lf 8707610890496253411364) (lf 1155085)) (node (lf 130304007577741) (lf 7822230214356251344912) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 88519813414920) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523817079) (lf 9076437672385918910476) (lf 8523817079) (lf 8523817079))) (node (node (lf 97316510998665) (lf 109962102112286) (lf 129749620408370) (lf 97316510998665)) (node (lf 103366442524836) (lf 927827290380025884) (lf 103366442524836) (lf 103366442524836)) (node (lf 120960776315076) (lf 135250735710228) (lf 120960776315076) (lf 120960776315076)) (node (lf 2089151) (lf 675618017215954958) (lf 2089151) (lf 2089151))) (node (node (lf 1270064576834273307) (lf 963869287243235380) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094124061) (lf 1134999473395925022) (lf 4094124061) (lf 4094124061)) (node (lf 999920078253801626) (lf 1157536166049300518) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3359007) (lf 909817289648668692) (lf 3359007) (lf 3359007))) (node (node (lf 6641602578041397330052) (lf 1135024764781297750) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 7527055302971760164908) (lf 1614019) (lf 1614019)) (node (lf 2105553) (lf 639585917232857096) (lf 2105553) (lf 2105553)) (node (lf 3457357) (lf 82471157121046) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 13221601413) (lf 3539291) (lf 738675005982015514) (lf 13221601413)) (node (lf 1384489) (lf 6420169578360718196752) (lf 1384489) (lf 1384489)) (node (lf 5839052807) (lf 7600977387255553949740) (lf 5839052807) (lf 5839052807)) (node (lf 68727060930637) (lf 675614718681071624) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552966797) (lf 734172511369134104) (lf 909817290185850916) (lf 112711552966797)) (node (lf 11879702671) (lf 8043483061248158040088) (lf 11879702671) (lf 11879702671)) (node (lf 14027448523) (lf 882782501436162060) (lf 14027448523) (lf 14027448523)) (node (lf 1144050661371822262) (lf 7453223273088327909388) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 30238247673863) (lf 900812295390167080) (lf 1062957271447388228) (lf 30238247673863)) (node (lf 135802505322647) (lf 6862972507520915324956) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068439) (lf 882790193923629082) (lf 135804653068439) (lf 135804653068439)) (node (lf 3449251) (lf 909805195020877838) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663781805736280084) (lf 900822190994817082) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228341807) (lf 819754091852234782) (lf 4228341807) (lf 4228341807)) (node (lf 14832738461) (lf 107756837699617) (lf 14832738461) (lf 14832738461)) (node (lf 3260715) (lf 107756837699604) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40133315338247) (lf 3441009) (lf 84670180376602) (lf 40133315338247)) (node (lf 11342766217) (lf 810727101253795856) (lf 11342766217) (lf 11342766217)) (node (lf 181424653697099) (lf 8043681238323460374586) (lf 181424653697099) (lf 181424653697099)) (node (lf 17114734799) (lf 7231871349203642138632) (lf 17114734799) (lf 17114734799))) (node (node (lf 43433863536647) (lf 1134996726496591896) (lf 882796791127900198) (lf 43433863536647)) (node (lf 7583703057) (lf 7379454317788934766616) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 88520215904270) (lf 5436416017) (lf 5436416017)) (node (lf 17114833083) (lf 1062926485121548300) (lf 17114833083) (lf 17114833083))) (node (node (lf 117659959230615) (lf 918841537910636588) (lf 1062960569982271562) (lf 117659959230615)) (node (lf 8120639529) (lf 7822257242551085383708) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 1157516374705487908) (lf 5973286937) (lf 5973286937)) (node (lf 3408145) (lf 909805195557945358) (lf 3408145) (lf 3408145))) (node (node (lf 52228882915343) (lf 1144024267454660680) (lf 52228882915343) (lf 52228882915343)) (node (lf 516153) (lf 927843783054671902) (lf 516153) (lf 516153)) (node (lf 17114587355) (lf 129749620408353) (lf 17114587355) (lf 17114587355)) (node (lf 3522871) (lf 129750157590548) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110512261243017) (lf 3539321) (lf 9076707896060143026202) (lf 110512261243017)) (node (lf 3288703013) (lf 6862963493724590800912) (lf 3288703013) (lf 3288703013)) (node (lf 59929625469003) (lf 10805583988) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974481) (lf 1107960283043250184) (lf 1974481) (lf 1974481))) (node (node (lf 26939175854093) (lf 1116982328255512604) (lf 1107976775717765158) (lf 26939175854093)) (node (lf 1482805) (lf 9298059816646293913624) (lf 1482805) (lf 1482805)) (node (lf 185823505596499) (lf 91270269943828) (lf 185823505596499) (lf 185823505596499)) (node (lf 114852675792886373586534460) (lf 1107962482066882572) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 119309428007049) (lf 963877534318641198) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094124059) (lf 8043744272225569259548) (lf 4094124059) (lf 4094124059)) (node (lf 51133398212635) (lf 1107975676205760545) (lf 51133398212635) (lf 51133398212635)) (node (lf 3473689) (lf 738675003700232212) (lf 3473689) (lf 3473689))) (node (node (lf 1319057) (lf 981901277938794580) (lf 1319057) (lf 1319057)) (node (lf 1564833) (lf 981902372551442462) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 10805477458) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211591) (lf 738672810045767702) (lf 3211591) (lf 3211591)))) (node (node (node (lf 42334217805837) (lf 3539327) (lf 90164651507748) (lf 42334217805837)) (node (lf 130304812884109) (lf 7822320286348798918672) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 88519813791752) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528440148023) (lf 882782497342128140) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7674638256168252850312) (lf 113260637044766) (lf 1062960569982206002) (lf 7674638256168252850312)) (node (lf 12617949348) (lf 1080949679992324124) (lf 12617949348) (lf 12617949348)) (node (lf 120960776315076) (lf 747686058896179222) (lf 120960776315076) (lf 120960776315076)) (node (lf 1056893) (lf 693632413443768334) (lf 1056893) (lf 1056893))) (node (node (lf 102814874558603) (lf 1116991674574110772) (lf 102814874558603) (lf 102814874558603)) (node (lf 8389107765) (lf 900814488306286622) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 1157554857747251238) (lf 8389369947) (lf 8389369947)) (node (lf 3490079) (lf 1107975676205760532) (lf 3490079) (lf 3490079))) (node (node (lf 810742502000967812) (lf 1144034163059310682) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 178125984563269) (lf 7527082324569524437036) (lf 178125984563269) (lf 178125984563269)) (node (lf 1990819) (lf 639585919380340744) (lf 1990819) (lf 1990819)) (node (lf 3457359) (lf 8707745990788493377558) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p36374 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f161eb83690f821f1294bc7c507ad4a561eb87d10f9d4a4e16e91af84b61ece8d787b2a52301ac07680a4a51f040c902522b80e20362910d22124554a3641d87a990ea1ea2945c30305b91c5638a80008d3304e434c813aa4af1c1c3829256a5130374062524f802e491a387c70f0001459e38387050aea198c36641e985d607a2429c83910a529c65388a850182291239cc0b701722e62063c1b70056031c00091670e711d8e0ab842b249e1d8a943c045056e01e492046578e060af432b41b58bea17ac1c881b4a50b0b2c07e52838b861482940c4d505a603fa8ebc4c323ad49fe26585910bf519563818654a4fb134c07e527b8e0e0d3c35c527983b606d293bc2cb050d49d61c286dca4e71ddc3ac52278036489a938c137068e4962937c5e10bca123a936c5450b8213142fd526b8c1a183c032526987fa12dc237526783a612bc06092358bbe48d40e7526583aa0ddc0b7819ea4c714d408e8152a4c307541c080790345497e37f85850cd61b7a92ec2eb05e63e4a3a1c3410a82177c3a18152a4b701bc22652598a92058a92bc6630d9d495619f8230a4a70924032525188ee01bc051524f8fa21fa2926c1090b0e48ba626c8450e8b20b43a24be7857e13040734bcd8b1a48dc58e86de96cf17fc00a472383ae0d042a0872302a52d262c683850dbe067c58ec86f0ee720b43b94a6f94de2d9c5a48171160929be5378bcd02da31323c0c40509251c96392878094df05bc0b58be6946f2c7451b807f14dd2c7603d807d16391d860ea8760a49714e40ea834102121d860ab876d033d1c8e3b0872310ba1ac290ac071242949260eb858d020e48da3c9c8430f2548be0eb922ea48f040c8ef524587ae05543e4875d90b21d72921c7c907ad47ce38591f2a483075c0ab80eb10bf1d7442c87408f7f217c18987250f7d1eee43a87baa38f471c0d0523f90ba48f64168760a47701cc00a52398e161c141528648a46f0e140d1520d8cce483291ac777104548ce2ef87438eba216441347218e421d0a918c83b0eef21d43bb522f82ae1db40d1522d89b645e416c41fd83c207f2915c70b0e1217dc2f984390c2948a691183fea44f10cc20552258806488e90481eca4431c2c384823f0c2d1d1e3928746a43f1c2c38482350c2d48761ff920903d51db63b688690eb52106390884090b7216c3f2c8430fc9486e0f283008f2f1c943cb52198e161c2430a521783e20c0290ac1030029484e0378014a42301d400a520f857e130432b520d86fe1b7a433c86910cd482e20187dd0f1607ba904c7890fb720843ed52078e4a1d8a902c0710321480e38587070c69480626f88078002201c41c8714a3ff1c2c3828646a3fb117413380dd14c51ca64308728a3f70bcc0f751f98e0a17142fd51f78b02169c8fa4b1ba3ee0de41ba8b1aa3ef2c441c18b46a3c3132c8f051f5a38e068a8f9c7050c9147c6262801507ee10e20bdc17f02f60052406c06d014906c60ed81b089e7177c40684f2a3df1bf42bd91ed8bbe466c4398822a3d70e440ed817d036147a68e186eea3cf076c1c583b107e947961db87aea2a70fac1ed9152a3c70b0414351e1880a10e28efc06d002906362a584f883170634005818aa3bb0fdc26285bd19ba47542fd84450a96103a8edc5e70bd20fd28ecc4050b2e122a66ec58f0b22103a66dccdd19b60fd28ebc44509551f1e3e383d6a3ab131425551d387ee10328e1d1c307ad47460f081e3049d473e289830f15a947361858f8ea39701b405051c98cc61a7242bc725105d1ebe10a83228eab1ebc3aa471f8e3e215a8e3c5df0eda21a4412480d904a21a4406482b8e4620ac2ef51c58bc612aa8e1c7c510e721d443951c1888a15da8dfc8630ea946f6127821d83c608723b2c8510ec9325655d86671571324e64a8c9307e946ee20284f48f7321643dc51b98cc6180a8dbc1f1071e0be20b0c1dd02c1338666f8ce107e946d637b8648a3670ec41b751b18ece46be41c879ea35b10fc8b1d16304b105960ee855302c946ae0ee8164a3530fdc00a51a789ba469622091a38f3a20128d0c8510e711f0643a87c0a33f1bc4352519d8de2191a377c6fd0b6a1bba8cdc6fd0ddd4666434876ca32f1c0c32a919587ae210442187caa3271bfc3818626a323177c40b88751045204643a88108ff321d43fc480989ba1c6640486730e322132419c86110651d5e41c8756a31f36f412d518d852a096a3d1c06b22ed1c7638e87a29b7b1e8438bc0010e321c5a6c7c44322c6096a3f6c7090e0e1c143f686630d9a1b3c34e869f0ab20d6428083031b1e45ec3048dbc9b1f18246c7473790c61cda8c5c5631b9b45a422147118e2200023f6c6090c0e37323cec8510fd91c4e3ce81eb0e261e123c5c71d0f1546261fc801f08ee103a8c3c7830f3146163e98802a2b700048ad81ee8e9321843a45183832a05da8c0c2db22f213728bfc821101145f641c8806a2f7137c16e9179901220843da47af90c61eba8bbc01f002945d60ca8114a2e70c3416e51718f5a1e0e4308782a2df0bac16d472d90c21cb28b6c8390f6545ae220916980021fb48b3c8510e2145968b083fea2c71e843f8c8210fe145863f587d390c21f4a8afc1ed22bb00048adc78310c21c328acc195010d455e03580148fbf218c3ef515590a21e728a9c1e30551454625e82bd0ca9) (ReplayFast.packedGroup 6 0x4a6633a860503c6489c13492990f421e643cf917f0f0645b443a81eb03de087c10d830325ba4d1492e92d31cb94b761fb9348a53309a412b828d043208741a292dd022e0c9c37b86490c224a6296ec21d0606078c1fb92dd0f121e1c8bf916d10ea4d2a94cc40725aa4a62614c1e30a26143c22a868718520a3412b87a10f3e45fc8b69345269a4d1c00f840f09c213729a6c3f70ac64d22614c67b03c64ca422a934d092a10f4326864b0d8a198410c86110c1e102c614801f05094d3634385130a1e4aac221856303c60fdc96e878722da4d2e9a29349a68e007c923903b263e41529a3ceb9263e3b4a9a2cff1263e40229a1d165087d4d0638e8256a67f08940f5533d8036474a946d28d05314cee0148e16a5af181c96b53398efe0f5a99bc49501b14cd638f8878a64f1ffc41152d7a64e4b5c3029070a5af4b5c1348605217e116c96687d708064cce27190d0a5af181496b530d85d23e1296bc2692166434417592d703de3ab400f87890f0a45fc966930d09b54cc62a386b8a65f0bac7c6532d8db6219c41e532b85d6431a993c50f0d0e41c499390b2a6530fdc301532784d24c969658f84a647116c1ff9321a59a1f5a973c45b25ce458421f531f85d60b6298ec60d0c914c6e3e98000a6330d1c09d5317852a095a98ad2870dd94c4e0768064a62300848bf87f1261f158c22084dd261b1154270840ea4cf087c10d430986ce0b740bc825b0612499a985c23303ed4c260a28025260f04c4982c7570e294c0e18792c6a60309b423192b8a5ff008c38b52fd8e2e1ed416c52fb8e361fcc21f52f9868a0c9a97bc8410ca94bce1b592f2a5eb0bb416c52f386da0fd2978c6bb0c054bbe2d0839924f14bb637a864690ab215443386daa5d720943d652e98906103a973c45b07fd4b9606e8084a5c7143c2898fd6a5c30d9c83f52df88b6139420152dd8432087c0f552db88b6100c26b8440a347110c8d18874a5b30d9c95f868725354b5e1348463259a4b5a91bc563246d4b5e3c281eea5ab201440191550f064a9a969c0250e2d4b468bf8788a2ef01b48bb52cf854a0862966d1550f3a209c12b843f0c520a3442b52cb85d24aca964c26d25714b1e27382ed24594b1618192bd843a086c146821f25794b0e95981ef06061e1410e915525830a3412b52bf8ac621d41b3880522f64554181825b051a087295ec71304ad4aee152922a90a7139490646898c96191c14686e904ae1a24429879ea573008c06e87110e5e021295bc7890f424a9a95ac2eb25670b648b8d17103dd4ac613492af88b64aac21f52ad86ce4a6a955c7eb0fe61e0c954c71d254f07ac952c2572547087c950c28d043146a6036801f23514a7e1b382db04b20b7c12e81fea53b138c26d5287905621f293ad22b251e0a34934c35904b5498e14c87ab0e194936010840ea49700840ff5237a34a21d2906c4db23ef461420151f58cd60b6a3aac2d90eaa04c28f7c463087d47963278628979b158c1b3844305ba1edc3f94b498c9a156424a844290eb158c26f48698fe2110a431c6531082208a3b1c53f0ec521860ea91f490b307548fb4851874647ba425c4bf250d1d0e0eb8742909307545e64843868a479241cc53b249920d62c3924a906307545a447238e021c8a417c1d724c520b62c1926890431bfc93a481d8e0248323e8c1d5246d1ebe1a287ae8d631c0435846af8e021aba0d0c1d50341067e0ea819e833b07540ce41a383aa068a376c6fd0dd91bae37e86ea81cb076407246ad8e021ab2075c1d901d5039e0ec80e68ca31c0c328415783ae055a0a9c1d702a505460eb815082ab075c0aa46db8dfe1b6a36fc6ff0dbd1b7637f86dc8ca71c0c32947a78fa21e9a3bac7d10ee91f9e416881c8f8720b43f3477f905a1dfa38dc7c30e351ede3e187b68ea31f0c3a847358f861cd23b4c8210ed11d3e410874e8e67208439947ff90861ffa3fbc8430fed1eae42187aa8f4b210c3d2460b90b2182a409c8591025203e42c880e8fc721643f1481990d220623fac8690fe900de43a8036902f21d440b48299072212a3b3c8390ecd1d3641c874c904f214441a472f90a21cba395c8630e55209643088488c1720c430545df905e177a411c8290bbd1f3641385de8f9720942ef47279046177a1ebc7cd07ad1c363e583d6806f1c9c01b40018e1a000238dc71b00011e8e1fb87a28393074c0e441cb83a6072a0e6c1d30399071e0e981c681d3076407441cf83a6073a32bc4bd0cad475e2de91d6a50b077c942527d83be49f2928c01f24a149660ee9258881b0084206525b87f2496a92fc37f24bd2f9e0ec8be6a4cb1604932520f8e06483a66ec3f719b947862a591e0a3b3132c8ec51b7869646da080c1df020103ee0ef80fa81ff077c07f440b87ee102a07ec1df01f906be0ed81ae835b076c0d641b383b606ca227c3f9089d10261fb8408881f0fdc20751518e064542203c3f7080d112e1fc844a88a70fe4229416783ba059a0b1c1dd02c508660f18218889b0fe4226445187f21142373c7070dcd086e0f1821a842f078c10b46b98e121ae20fdc1e103f507de0f081f683f307840fc41ff83c207fa940c1df2501489e1fb9226a4e3077493851eb8b2a47aa3e4c22f07ae1f243c8c8590f214a6e16e87b304b1215e32784950c951f3e1eb85df10ae1f3a94cc4e109b5)) (q (ReplayFast.packedGroup 6 0x4ebe0fd81fd04ba0b7c19647358e6a1fca9d5c8670f8d4ea6181821aa73b36f412c539b846a086a9ccc195010e1cbc388535f851a0c0c949532383c2180a981c7150ece05d2980c38f05820fd205fc0bf006e4c0c302803725c24de410d82a52756007400c8ecf1cb24c0479b53218daa1b3c2c9935ea60708d49704cab995632a41fa4d359a6a34c41fa51b5854646d205fc605017d4b266de8256a3cb138c3394def861a0b6205fc607017d1a1e290813a817f00dc05f9303273a1a1c00e8019264208d4152821b060637bc9c88eb91c924b2478e4def9bde4e6c9cc826d04ae4c8c3cc84231066479430c53999d0239cc9cc8df0a7373b1472a92c91e514e46231845b1d6d37be231845b1ce23b2473f8def05da008c97e537588c6116c7554687806e1a1c859855b046a487c151821b03fa07ec1a1838f1b160fd2343c037275200dc9ba90bf272211042ac8563205e4e6c28085130d0e3f9c949931102060d64121928f05520edc0a053ad846a086c9d5c1fd03f60d0c1c782faa75308d410d830326214e76981803726f24e7400e9321a6ea4c8485f539d806e4de498180bf217e42cc01b937926ea4e6c01b937926ea1a1c949931106ce09248178e41273a4e4478a84410046135c9d3c0010fa64daa9d2c1a505f54e2637b8324a62307f40fd82df04ba0b643d98256a60700dc05f81e10c3a19d41fb80212606156c11a921f26f2086c0fe81fb05460d0c12e838f064e095c8f183f5248e1e849888d26a60700dc9c49302a747153c0b153a19e36109c6fb538d8e3e1ac2981c037205e4e349818f14a32346442b3539f804e1c6a8e1d1c30dd94e3e3ce8440817f0a3401b93790c0e18141468037219a02fc78a9375273e40bc2b184410fd61f4c9c4938f217d4e269c490b2a73f1814303939ca6433ab47c2826d26424b7a9cec037219a4c0c85f9375272210fc24a922aa737214c7c2530383c20fdc010921521664c0c8685375806e0784231845b1d5a42fc00e90b327124dd4817539980464e5205fc6070c0a4e3485f845b272210fc05f93979f0a4e5698d92dea727064c04353918fd61f4c9c7d2df1f094e3601b81e107ee008485990d1271240bc9ba938d248e4c0e7f393031f094e3601080ad1d5a09b495c8e410492489c219806503f64e2e2679284a6eb0fdc22a8463244e3ab472092471f0a3f9c2899374a71300849c3d311270b1e843da929ea70713b49b5538188464b32981c51326054dfe2718f8ca6fb201440591550f6e4a7a9bdc26d01094de611a8218a6ef11542075341a6821fca945d28b04394dd61879308a6e70d9c949537188664cf29b7c44126db1fac3e98402a6d7116c201536985ba117e8b6871481570d9c22f40a78156000c05353678daa1b341c686e6a6cb15ec2015363842a4af29b0c36705b94d7e1c986e6a6bb0d2435c5357a6ae028a9a7c30f05b900de9a7803726ba00dc3029096a6bb1814134913521ea4d6e17592c2865b09643d982da86530cb41ed8328a6b30d9c8b95357872a0a0a9aad31b08054d4e015871aa6a30c3470c534f806e4b829a6c6190c2a0d4c35c532d849a1ae2970c6050c0e433296dc0110c054b5601587168a0b007c2054309847a086201bc0370a0a4b54184860510a63dd296cd1a509bd4b3698d83fe86130c2401b92cca5af009438852d5861200dc22d92cd8c0a422a93ac23d062a086a8bbc1a5030d1a2601287148a0b14142878309006e4b5c97186890ac64b8422087ef22da1a1c16e907e8d13422c344826d22ee4c8420151778a16422a344d01f0206156c8458d4f1a963a740368689087e110424a855909ae45dc718823f0432086c151831507ea4bcc0d2818ea2ef100c3eb87dd22aa1c6c93a80231e111a2684587eb0fa6100c285c4e51ee9141601b83090a1e116c84544078846101a184d2d70d120c2401b826d0c0a078c84d8e9d20fe4afc8bb901e86134b5c01b868904da0fdc0f1850f0a0a144c28592e31a9a3a7400f924720fe407c2b18367061211043f7868708bf45b416e43098ac6115422f840f09c21374402880b0eca45543ce87b70612110a344c68925ae00dc0f1860520fe426c95f901f22ee3a7423192cd100a136c2738f74a2ef0fdc00f92471fae4c0c7ba4689a5ae00dc287907f21364b8c28783f703c61a1c96c901f020645dc74e8463259a1ec416c82ed1ee9156e14e82398472086201bd2d7006e4b6c13492d5255611042ad8269255610fc24a92bd06064b343c281eb03de087c10c828d04ae1e6441986290c56193c15e84b306fe1a2432a866726594b5622d92d7006e4b6c13492d509b64af4181934d09ce4b2c877534d9f4a4ad47c8534b8312076c0d385faa693139c26d51a38ac6468a96dc50f269209a496687850fae4aac0f792db21ce0bac88b534988b61a1c28790e704d2464e9658f9e98530bac7d24037a5ae30a401b9192a68f006c0325345861e4c7a8c9c269259a1e140f592ab043e10fc10c821b092a0a3418182570f3220cc314864f0d121a9c30b40378a16144c282850f04d2080496687b10f0a4d140f592ab043e110421f82190ab60a3438882570f421e643998833010e02148c981d5096a02cc01e80370e4d4d1628785130d0e4d140f1934d2556110294cc43323a530a696b861d04d2118c614845508c64a6296ec80709b5) (ReplayFast.packedGroup 6 0x2b740b68c8ea8f713dc53f4c97a8f6325aa3ec28d016a0344642547b8c12328aa3cc03914ea32741f681df03b60fc40ee8a27153200ec0218b0928ea0a34a3b8303042a093c64b81f50426321c596878d021635daa3bc1dd03b62a64579800502722cd408d8c8aa8eb076c57981df144e000ca3a4a75800a000c1f681df03b60fc40ee80210036007c6438c6114ea289c5798a99028a010c6458b090272093c10a947581a251e45904a758036007c6308a75043e51d253ac01b003e31846438021000a000c1f681df07ce0fc40ee9477028a041c645813905ee29d45d18bef049e08540688c2d28f302d46425477803e0084a3c5475803e0084a3a947728f3321c1ef83f107da0f9c64981dd05ee32641748acca8ef321c1f681df07ce041c02182f714e951d664383ed07ce077455f810705ee2fbaa27c4c9289d51ce1a58343043501063a787db0e2e044c0208400a8e3007413e81fea8df01c49478103030e285e2ca92788513292c08d8a16850b0a141f28288a8db00bc24c92faa8d70d0c0fe546980ce01842a284d307dd519e16182c70c2d217e15f84c10ca914ae1a0854102aa217c07445278a56178c293546587f2170425585f10a4147562a2852084f70fe48ea4279805a008c720427584f609d417f427384e609e417f518589b64614200478f90ce1e3aa31c4a7089d518618d821ca8bf144426d545d8ea21f72a2dc23528aa4a0407d84d30c31516600e823528aa07ec94082730c32134c07f5457828a043aa2ac23300324de40fe85f327e3086c1db834307c14c2e985834327e1514e3338ff6a8a308d41a4821aa89f0b1406680fca89b138ca0e544b8dce1b42a24c021081e11449e0854b0b7a163c26283eea88f11741ff54458b3e49e23eac7d50801510e2cd9278a88307fc1a581faa87f006412281faa87b006412281fca87700641199434a8730a9410e54378b2e0fbaa1ac1fb071e07f2248c38703fd123624885ed09194c2e00c930aa86701640b35431884e0ffaa17c145009950b611f8218a8570e2c0c181b0a8530b241c482fea84f13b42005425846a186aa11ccfd18d250860ef81dd003208cc030541da83a100aa0fc455080550768c284dca837108c034541983be0342a0bc6091ac5505622a80a295cb077c0ee8ae5142e02dc55954138de21a72a08c45b087d503e03580ed002e4a44051940d872a06c2a05c647019a1922a04c07308a1501e9ae868f0c05501634a935ca807188415c54018b1a4ffe43386dca7fb163403f862527f7068458e86dc85730ae4329534b88ea113a980c03b01054bce2aa835502cd49fe16981008d4715542a486a2a4db15540b1521f802e49e28f3c167244e13ea3b6c76d02a514162428504a3bb19648b383bb0c8d459e32c864a9bcf02a405182cb01fd374e32c86389b8708f418b821a9ac33fd42718fee87c30f849804d4f87c24d2a385c3e125e51c261f0927e8e0b0f8493645fb87c247721fac3e123cd0fbe1f085fa85ff0f841fa42fd85fe0f8c17e43e9802e056c3f643e187de1c2c38487050c920f8430b921f042a0fa46b0860527d6353a6b0c3ef0e161c1432483e10e12185c10a921f22ce374c95e8d6087d30fbc8b383e91bce370a9fcd3e717c94fde0b68b46a7eb100c3ed884ca7e74b4426e5223a44610029f8c23304354fbe23b9226a7db09b412b53e589f2103a9d8c5b9075e47b2945c3af0dd92a7657d811b153948e61818501258d47fe43986ec9b0b2d4c5e9816b188135fe17d81fe831b103c0c6840a9ad72bac5c4816f16f935562ff86cc9a7f02dc05a92568fdb03b4031470783422f9c39087708bef0a3494545e7892a4ec21f7c7ed1aaa1c2c38285f70bce47fc24a84ab2472192414683ef0e0e07842fe8d5507d235fc3018663017e36121f9c28d24ad0fbe1f48d7f0e161c2430a84230c2e087c1f983ef1a7e093c134843327ca35aa9a0c30b05b1374e1f493409aef1f6c2004d558e161c1432483e91ba635dc38587090c2e487c10a8d5527d709a495e53e980e2034a9f3cc4b02d62d929f2c45b24394a4600b9290a7c7158c26e53e18e3e1f329efc4e308014f768b682d8a2c7458c2204de78c0a379a9a0cde704d23582910c8270c51486603980d8a3e72f0c5da81231551471e0378477089d1b6636c87ce8be700642f94d7383aa0e0403f91c698f3072c39285de8e0f1c1c38286cd0d9e31c62ac83591b1d17ce11981fa87d30fa4211921887d347cc146870b0e121c1c1f983e90be6185421986370c6a09742428281243e31c463c8d7304ae009c6de4c718c1231c412b80291b79480e17981ec9b47202c9a445f38e161c2438385f70be6185c30a821f244210e412492030c6e115412e8da3243a34fc3048d4e9b4748846d186091ad536d63e987989aef36d43048d76a4af4d0421f43e18e161c141f983e10552129c323516787d20f8492b916706dd4f6e0f191b8a7b30bac91253d7843e09740f553d586b21b3a9e9c25d04ad4f463c481ea8e271c4c12c53cf90ce1f2a9e6c8410ee14f2e038818701260342434c8690f414f26133878303d54f1e420887aa78b08cc10c53c3858a03f492780fea783008420553bf872a0a1a9dec05f06a2059a9ddc4230c314ee61db93b7868e0c929dac0270062386a9d9c23526f2086c0fe8343076e0c9a9d8c79d087d))) (q (q (ReplayFast.packedGroup 6 0x527e36b86d10bea0fb4a4ec6f10d71526e3e6949990261462a4bc1df14820afc5e3549583b62f240b68b44a7ef076c9fb4a9783b6077454b816d1551524e5f3819502a552465b1816b17c5523e0ef81db1462217c25a8b610c7e2d62a46c16b0b1a2f92a45c1db03ba2ad40b58a9ea7c31c041a0854127c21abaa44c0e90e421c3299cc11b06664ce40e753f7a7ee2f2aa43cd2d191e118c69b54838a1e4d22a3fd47f1efa139484854818b2a5032a3fc4e309ce3dcaa3ec26703d551ee0ea81d903a6286402d8af2a8f316ec291547783aa076404054758b2a06ca983c5310b5e177a980c09f28894ba61658100a4cf11d4228517b84d209628b8c0350e35455e19094389b07461c0f74d81872e0b041404d778cc61b52670c4510986114a66dc01b0811325e136846322c5324e38a874d22da04540b782da98c31fcc2214c57850a24f2088d301022130b600f92e897df139426e440d87ee10325a5c26722ea07bc3a68786966b005c8ab4b2d83be076c1f385f90bde0fc424480a716120a0a590c00501452c260ef81db003a028a560c1db03ba2b0c0848b0e94af295c0228ac095c30d6416d4adf83c6045c28883230a46241445b811b13212b76289917a95af37243038d6e95a71824566c6051b052b263048d80957f1394a0e4a8383ba040c190813894f7077c0694a758c1235ea513c6091975284621180628edb182468d43bd9a4e109c63542d785d2089e8b882da807b109c01e41f58c1236ca0cec19f03961ddc3b5414b83ba01b409d8cf8809b349c3028d3a807b17d40ef81db0bde077453a804d144e284401e810928f500f60ef804d1486077450881db144e00f400b801d14ea001400183ed07ce0fc41ef8c6518ae339c66d819d2902052c53f85870a760ef43b681f50396335c2dc81870d922a0a0fac1df1486077450881db144e07440b58a7b0d922a0c2dc81cf004607d416b833d044e0df40a98a818eba490a3b6c7790ef646643ae81a3078e054a1dec3bd077e1db40d1419d83be290c0ed8a2703122a040b68cd682970fb401e83e707be0fc400e8cdb002e31940268a7519ce06741128ce1043e0864146822703be290c0ee8a110232052c62b81db144e0744a408a7f0b0e1c4416b915506fa079c0d1877307ae0e841294a998b720ebc0e6419d83be290c0ee8a1102322a62026c03d002e0134632819d008600ec1f383ed003a0fc41ef8cdb14ea07d46734a9987ce0fb41f883df19b607d60ef81db00024b343c1845503ea07aa0ceca7503b6077454c8abf0b0e067255fc1dd29022b6a0cec04d033a077455581db153205b40b58ad703ba2b7455581db15321b243618ae115be16e41d787d123fe1daa0cec003000a076c0268cd7030e06240ee8a9914ea339c2fa85ef19e213dc56d858709c606743b9886f0d862b7c08fc3850db5013601e8a75009a007408f42d780021e0c0ef81db259a07bc22a81f584ba029a08fc1dd03b62a641f683e729022b6c08682f71599013601e8017003a29d40028003009a047c63a803b028a34140fa82e91b0d07d60ee813906064bf46c3411f8006001401e801d002e01340fa811f020e0b5c01e801d07da0f9c56480af157d2b2602182bb067a03943a08791041608ba55fc2f71745047e0018005007a007400b81f50086047c02647d598de181c640411f87da076c1f3811f18e50b5e0ef81db0e36000496687dd0f06115420080a7021609740f741f5809a0fb40ed83f103ba521455f8af31612093c0fa821502722cd408d8c69007600020fac1db15e601341f681df07ce034459080b5197e047e17b82e9165901361f681df03b60fc40ee8c6d028a010c67e8139009a2bcc584824f042a034408f8b20809b0774636814519fa04e402183ed03be0fc4083804d17de2e8c127821501a230b408fc0b5197101361f683e705ed00f653a83ed03be076c1f383f107be327401e804d14862bcc3ea8b6d190e041ca428ba303ea324a026cc87000a00f402681191916076c0ef82d7144e32640ee81390606047c16e87b50fb629d464e810908010b5e00281dd007a013408c8c8b0272000c0ef80af0076321463080d100d2085464b411f94ea32740ed811f190e52045a584e51951013601e8a75193a0fb40ef81db07ce0fc41ef8c87009a047c51394790faa318400c8ad300010136643803d14ea32740ef81db1592289c026810919320b5c6bb87b495932b2464b4ad3957e324a564c03d0faa321c53a8c9d07da077c1f383f107be07745648c61284201a4649948528ea0854a3b4ac9990e00f4a3c804d08be0b5c64c4abf8fa61e0c200810b03d90b5e08382d68fab077c0ee821f008601a4630403d83be076c0ee8a1115322aac64b804d28fa2b4c564821500d22afc630803d0faa0c8464593071946144465447d583ba076c54c8aab023e01345698c9928fe156400283ed07be0c9c09d850122f632a208fc0050006076c1ac816b030e323a026cc97000a077418181391916047c933804c823f0774092811f1555013600281dd060604e46459483192e29d464e9487046607d46308c87028a0134566872b021a1f52a43c1dd14ea32741f683e707e20f7c6498c87290a520456d810d22bd521608481072445520e0ee8b6d02362afaa3ec00303be51f2a40c5f50bde13daa3fc1dd1556001400181db0312) (ReplayFast.packedGroup 6 0x70454b828b292a15041a086d903b60efc578858103be29040e8869714de16ac41585df10fa1d1c90381f10dda0f04a518b471776010c3088b6a8d2f1b640e08a97051652542a081db077e2bc42c081d10fa2177c9038747105621741a081df14821a5c5df8bc30c82523c5c886b127ee0ac405c86652946039c5e0887b17752f0e1df86d903822a5c14594950a82076c578858103a21f444158845178e525c32a4b47a40e1d1ca504b1f8de217d42f485208fa30efc0e085a9177e1a5e31f81f1877e525c5e381c1152e0a2ca4a85410682076c578858103be2904a47885f27ee211441e83850e8a219c42a88210cca199c30f862117822e845de81f11ad50a2e36c83bf0382076c3e886970516169c2d58bc30d2229ba36cc3bf07ce17bc37f86d88d2f0efc0e08a970a7614fc5e08bbb10f61834a4b8bc70fa2077c520861316d6010c07587450d2d21ee0ef8a4103b62bc42fc85ef00ee01ec3c08bbc8fa3077c52084c1097e2f1c3068bba851707040ed83bf15e216040ef8a41152e074441587cb0bbe21bc3ca91990e8e481c1458bc70c1e18345b58bbb05760cf4a51428b8382076c1df8af10b02077c5208a9707ce17e42f7864f057e21ec37393f71042187c3108bbd1ad61f445e081f117420ce492494a300ee1e045dd41f183be29041f683e7051601dc0758043060207c45b5428b87ce17e42f783f10516124c0f884050c311f460ef8a4103b62bc41f383f1021219ac3e88ba100ee0a2c0f281f116d6010c19e823090f7076c57883e70bde047c36cc6e717951aae37692f710f50efe1df86a9a91e1b421dfc3bf03be076c0e0816d144a16b42fa83ed03a24a2c5a186410c7e523c58f8b3d01ae2d1c9fb82b1016a12d466786ff0de2334c35c8cd1292a1aa435586d8a51707042fa83ed25165274a4a528b83be076c0b68a2509820afc38185ad152e07442a0928b168f076c1f385ef0afe1b9c5a3528b90561a5e4228654877f077c0ed81c102da289454b83c1075e06f40dc83ab074e29bc58f8b330c8252945a19495098214ac0218b07042a1bc448541c183b60efc5e281c1188e1a5c5bac3af075629bc3208c2e8d2f076c1df8b41178a0704623948f27ce0e142c681dd15b21a5c624854106822dd40ef8a7d03a24a2c53785b90dda21f443f882b252a12d41588c439886190c617528b83be29f45e281d10c8218fc6178c43056216dc25a87ce97cf16e4945485590aa1ac20e0c1dd077e2b6434b8c4916ea076c5a081df14fa2f140e883e70bde524ca44419b8382130415f87cf07ae065c0cd8745247a2f9c0db815283830afc0e05493857e15041a08385293e07060e081bf03760f5c3a2923d2925527e1c2858d09820afc2a083410f9e177c0de81b90e8e2f9c0ca87428d2f2dd41df81dd15b2076c5a081df14fa2f142fa83ed03a20f9c2f78697067a0ccc5f88c3b0c1e52946238a6f09821b9c35c861327ce19d461f858d0a7e4ec25bac3bf178a076c1f385ef0dfe522234bc3bf2956527c34b81dd15b2076c5a081df14fa2f140e883e70bde0fc41eb87c724861d145b188670f2230fc5ba8bf100861b9c9f3860d0b1a20841188c4703ca130431080eb182601dc1454b75877e52aca4f869716e952ae5e281db075e0e9c53794a51875527e0ed83bf16822f141f385ef070a522637393e696eb077456c81db1682077c53e81d107ae2d8c3098c3e96c748f43a2853f29451a5e0ef8a7d05760afc5f8860f188d0efe0ef81d103b6522c5b1816b06ee29341df85cb0bae14d429f854117be2f3c5f186970d2229bc5eb9241252a0aec15f8b750c222f82920c33d0c262dd25ebc5f507da21fc39cd19b0cea1ae2348c5f507da1a4435c469783b60e741d18bb7294a29ba1dfcb6302d6077c526837729160fb40e881db07ce0efc5ba804305760cf434b8a6f0e722f8438184c116ca0e745db94a517c62f5c92080eb020e1d045d68791243649525ebc33d0576010c0ed83e707e201dc03c81951ad6055c145875f03ca1e4c92a4b65867a0aec02183d715021d14a4f473983be29340e8863f0c822f5c06b8b99096a1ce41cf8c5529111a5ea45833d03be05ac52682bb00860ddc0e886fd07462a0494a83d7032a21fc3a280eb0b9a1bb21dfcb6302d6077c526948b03a2076c1f385ef16ca1a5c1df833306822edc5f1860f17c21304a528a6f295219d434a8bdf0b62466c43e882b0dce5232a54c5f526b952962fa869326b91a5e5b1816b03b652941cf839d07462e645db8a6f042a1a5c485c3ed07be0c9234bc90912161a5c30154a79082217aa52cb6302d6077c52683e70bde529415882bf17322f84320944aa94b2d8c0b58b6503be29341bb948b03a2490c1eb875d0e8a528c5e794a50c262f8aa52cb6302d6522c0ef8a4d03a22d941bb92430eba0f5c3a294a3179e18445f0929510e20f9c2f786e716c60ddc0b581db291a2f9441086db0cce18845d691b71ad5528e02284bf2943055ca4fc19501d52d96381870117c2183c5f14a8180860aec540815696c7076c5b1948f16c919de33b919aa91f17bc1f386e696c7076c57e83a103be28c4a4586d706f2527c5b186d1291e0ac415f8b290c822d82a47c6d70da20d0437f81db03be28c457e81d1252a4a5c40088470f52523c8cb8b610c7e19045ac8b290b6e02dc24e86090531)) (q (ReplayFast.packedGroup 6 0x196430a4a818de21b5251ac6450da11aee32c86030f3e1aec31a4a0f8de235da431c6bb26511e7e32c86488d530afc2609195051518ae32c814a8783129c229428b857e194a0f8c2bf0982218a0e0c06f08fa11420a7c3f92645052e0ed818b0382053c0a5825d03be34dc1348d19003a07c4050414b87ce0fc414582830382076c0c5814b1a6e053c22a8b0903e301bc1e08d2c833b17e42f783f907ee12220a5c19d0d52052c0ef81c103b6062c1f683e707e20f7c3788d3b1a4e2c7c548850f1a6906760a581db031607040f88a3503be076c5128d3704b21e64419819d070a18aa0cec1df03b628942c081dd141e16b468e82590f3e45b416d929b020e0e9c08d819c946b07c42d6814f00ee052c0e081db031617d42f483ed03be0f7c0ee83a1146a281c2c0837703421dac3bb87c1102e072c1b48567022e1aa43788d3b0a4a0c9c8e74a3583e216b40a783e700ee052c0e085ef1502512c51a858106ee06842b488170ed528d61d085ad07da077c0ed83df146a15a440f87250396045c08e811b145e288c34d8326946b077c0ed83e70bde15fc3738a349503076c0c581c11a6e0f061e086a88517053c03b814b0382076c0f885f50bd2077c0ee8a0b14be29a450e83a10b5a16041bb81a10ed61ddc0e58117023a299c35486f10a49053e0a581c103b6062c69b81df07ce17e42f783f1191e0a1c136814f091e521c531414f83b6062c0e0814b07e20f9c1438d37191e09b40ef8a5f14d228741bb858103e216b40ee8a0b07da10ec2b4881f0eea067c08382fb14b5052e0e081db031607c469b814f08aa052c69687df00de0a2c6478c6b08d2489c69047df88aa1142145c06f00e6323c06e8cb48297115469b81df03b60f9c1f8843b08b6521c69080a7003e097414180a300d6102c65a80b504ae1e6c3ef8d1d00d632d405b80af016a108c005801f1a4e108430485011a36052c11a81292621053e0ed818b038234dc0a7825d04d209b468c8c8f003a07ec11a8d1b0c12349a0a7c1c103b6062c0f881df0bf217bc0a78a811a5a123c69f828b19691b6636c8256974b077c0ee8b9d84920182540c1db0316070454081f0973701146074a8196262a025a3c03b0e2d2c4e0398ab9894e29ea540ccb5016a02bc96443bf849207ea0a7c1c103b6062c0f88d3718b207441f383f103ba2a04647828716262b146108c110b0216b41d08377077e34b4a048569196a207c40c80df01c21dd494a87cb029e067a1dfcc5903a234fc0e687790efa1ddc8cc8721033e2ae425a83bf0e4e095c0a6879901d220cc15f8628957310fc92b87eb0fe60ac4419871b0c5200ec26080e89503077c0ed83e707e2029c1418b0900d601bc65a8d3f1a59294619e8a8092170ce441c41f1a91e07c23e8c29524ad0f0637880bf1a750a2e0358a7b092a1b6492b41f1851607c435483c103b6062c0e08d370bea0fb43788d3b0d7234e41bb864f03be077430b861512161f445f18ab9176229442c0810710be4f340cf490b87da0f9c17c82350c0e346a3e8c1df03ba1f445f28a5315762ecc42f8107108a1dcc93247d18bea17bc30f86670cca2e948dd8ba883e31aa41e0864f03b6062c0e08d370bea0fb4378948f179618845be86b91a722f2433381f117410efe14681df092a0efa1e0c6a9078207041f385ef0fa2242c31f948f17b51f4637881db031617d41f683e70d7234e43e8863f17b2199c17d8ba6878307040ed818b07821aa424a81df168e190406b8cb5291e294c05c8b9c877f035c1df4b478bde0f9c485c6e717d521ee0358a7a87831b5c36884950382076c0c585f507da077c3788d3b1a3a1ae41e08cb501ae19041528d1b12160c345dc43c183b6062c0e08d3907da0f9c1e087d10c822e6c33382fb171d1f461f683e717d2199c17d8bae87830fb40ef83e70172294433382fb147d0a2e0e081db0316077c50c828b15fe523c36886410c7e0f0236cc28d01a10a2e0ed828b291e2c0a1e0caed01ae2bdc1dfc0b919690a2e32781db0316070469b85f507da1b5c3108aeb0da21bc435c8d391602199c57781f1a36e185a0e0c1df03b607040f8817102de28641458aff057e13041df83c114de0e8c35543c1877e076c0e081f102e2077c0b78a1905162bfc260870303a20f9c2f7869710be2114415857f07811a5e0ed81dd152614d42a08afb0d222c021dfc1db038207c40b7817107ce17bc1df837907831b9c58143bf83e207040b8816f03b616ac53785a915ee1914576839f03ba2a4c2d38afb0d222c041a081df14320a2c57f84c1057e07448cb428b838207c40b7817103b60a2c2d585a914de18fc57b428b838207c40b8816f077e0a2c0ed948f16060de42bf86ff03be28640ee8a930bea0fb40e8882b0f9a21bc3ca87e30db60f045798045085a0fec34b8b010d721bc4368469783b617d42f7866509fe2be21e0c1db291e2c0c0ef8a1903ba2a4c1f683e70c1a18445808ae90cce010c15d925524362bba1dfc1dd03b62a4c29f854115e61834580428b83e207040b8816f03b6523c58183790dfe077c50c81dd152607442e684b5097e2bdc579863f0c8618345378aed16020e8c1588341238507c60e081df03a2076c1f385ef152e0efc5788a410db20a2ca4a834103e2173426084b5178e2efc31f86430dce29bc5c893f7075a0ac41c291c283e3) (q (ReplayFast.packedGroup 6 0x77454f81df14622d045d883ed07ce175c0dd81b7016a02dc5948b590c8a0d7c1e3837506e62c6459885d11766150429581550086485c585452b83b606640dd8afd03be28c405a8b29016e2d643228b41176229bc0df83a123fe1d621afc1db176206642eb81bb15fa077c51880b5165202dc5ac864514de1bf40df81b716820e840ee8a9f0bea0fb40e8835f0a562ecc315929710e61ce2295c541068249121afc1db03322bf40ef8a3103762ec40df85d716820e840ee8a9f11b623740e88043008a2c2c5a6861317661c041a0929710e61bb459941bb83b606645a08bb106be07740ed8199153e175c0ef8a310376010c5858045169a184c5d983410e022d0457e83a111b623740e883d70efe4bc40ed819916822bf41d081dd153e2ec41f681d107be29bc6bb85b9039e4ce408b85da837717d41f681bb0a561ae45d9452b83b6077c0cc8a310b962bf40ee8a9f07da0f7c29581170236176e1938b368377076c0ef81991462172c074873d10e61d145a08afd0742077454f8bb10cea176c5d9852b023604740dd8b3716be466c34d8a6e8bb7175c0ed819916822bf41d088db11ba0744315868b07ae0dcc59885db0ba11a2e0ed819911b623745d886fd166518ae0ee81db03322a7c1998339166e2cc4a5285d08baf1b440ed819915fa077c518868b16b2175c05a86451651175e0cc81db17b2175c2c28b5b176216246c285c916820de437f85cb15fa0e840ee8a9f03be28c40e8862a8d17076c0cc8bd90bae16145ad8bb10b1236142e48b4106f21bfc2e58afd0742077454f81df1462074405b862ba6722cdca528bb306821c3439080e9007201148f08b4c8baf175c5ec45db8d16180a2ebc1db03322d041bc86ff15fa0e840ee8a9f1762052c30e85f507da074436e886510e221cc94a833306822cdc5d994a514de16e439c45cb83b606645a08afd0742077454f81df14622ec40a5861d03a2176c2e984bb098236145b086310c5a2f6458d86dd10e24a5419e83411616066e3078bb283332ec40cc85cb0bae0d940cd45d783be2ec40cc816b149a052c0ed87030dfe2d845f2862d0c5e2f4c053807b18a5172e0ef8bb1033205ac52682b1057e2e645b0864103be2ec40cc816b149a0afc5b0814b03b60adc6b5862f0da1066e5d8819902d60ddca4581d103b6066c2e585350a8214fc5ef8bb3179e1a449208a6f252a2f5a0cdcbb1033205aca45814b0c3a076c0cd833306820ce45db8bb3175a529453785d117b25234410886f0bae16c45ef86952951175e0ef8bb1033205ac52681d1105613043158b608ba317d46bb927a8337077c5d8819902d629341bb948b029618740e881db0e1a4a543e383d70f4a1fdc420887123322d8c0cd8b650ba21f3ca46858b1b0a18b43548b608ba32ec40cc8377029618742e4865316c2174436e8bd88ba3077c5d8819902d629341bb948b029618740ed862f0c5a35ac5e9807904e24984a42846e8337077c5d8819902d629341bb814b0c3a076c25d84c11b0a2d84316940117b106660ee8ad910962ecc2a087010bae06640ef8a7d178a26ac4d68bb103a2076c2e88c472926066c62583af16674bc453745d1978a2ec40ed8b7510962ecc38085d70ba206640ef8a7d029618740e881db16664a545ed8871182601e465680a70c5a2f642c686de9667077456c884b1766150438085d10332077c53e8bc51762052c30e81d103b60adc1588c13185e2fa4318864117b23104537858d0dbe12ec2dc93ce9097175c2e8819903be29f40ee8ad91762052c30e81d12956317c3548c470c1e18345f88069008631fa2ebc1dd15b20d045d98333166626ac4d685f5280d17460ee8ad9135626b42fa85d106660d045999407176517462f781dd15b217d42e8810909f231122e8c1df14fa303c60982b70332077456c8bb103a2212c2eb85d10a8249845d9877329560f5a425c5ef03be29f46078c1303ba2b645d885f503b6212c61f8c110b16161c6c291bb188930460ef8a7d03ba2b646078c13109630fc03c82b703322f145d881d124c248bc3b7877300861d745f881530c2606e45d9870107ad303e0ef8a7d07da0f9c5f48bd917b60aec15f8bf1188e183c5d98667242e30d25edcbe917b2077c53e8bc502962f6c6238631188212ec03d8c0f0e42039c05a80b71885303e0ef8a7d02962fa45ec8bdb188e18c4620807b03ba2b641f683e70ee2492417d8c3497b7163437f819903be29f40ee8ad9178a2ec40a5861d03a2076ca4984c1176652ac9078845108e21043a2929517b60ccc5f88b330c26529461f8a6f0a7e16e44114be98332077c53e81dd15b2052c3178633188e310403d858b17d21dc40d18beb020e30d25f5c3ed07ce0bea5f4c1df14fa130415f814b0c3a2f8e420865283332ec40ef8a7d03ba2b640a583c9070206641be8385182630d4625862f188e2f8c02191b717e12f8e0ef8a7d0982052c30e80eb0e8a21143294be183b6077c5188b411762052c15b82bf163218bc5b0c1db16c205ac5f04bdb80860cf4075819925292ece5d88bb318912f665d881db27f12f2e1d1919a978717d41f683e70bde042408382fb09f230ca5dcc74900012ed60b58b309767076ca484b339762076c61d8bb502da2cca5d8ca0f17611c66175871909b52ec60ed818b00992ebe0ee800502752c7e03784509523) (ReplayFast.packedGroup 6 0x174633194128b971634410455d872a4c02295d42128a914962a39404879b135493f43c986aa49b21e3c55327790eb626480fc86eb196430b435f800a474a180c3dd07d60c8a15bc29d04390ace190821c851714f435741f185820aa20dfc34d05f506f600e827d03f506ee159865483730b0c1db82150551066e0aa83130f761d620ccc6c7029505461a086ae8297076c0a5861d176206640cd816f02e206ec53781510b9217342d48af703722c0c1bc86dd10da21040ed81df143218fc1458afe8373076c5d881bb14de06640cd817102de230c46292f082a32ec40cd836503b62ec40a88199033605bc0ee8171152615040ef8a190e02052c30e81bd108e06fc6b58375056e06e42e9857f0afa2c0c57a862d0ca62bfa0dcc8710c3a07440ed85df0dba06e458141bf83b6077c50c81d1037e177c25d84c115ea18c457f41bf83b607c20dec151176206640cd816f03ba076c0b88a930682077c50c8701029607440df8d6b037a07c62bf857d160618cc57a41bd9762076c0cc819b02e207440a8870102de077c50c81dd15260d040df8d6b0a82052c30e81bd160618bc0f88afe837f0dd415b9294837b05445d88199033605bc0ee81db02e22a4c1a0854103be2864380814b0c3a07441bc86dd252a21bc15f82b710562bfc6b584bb0c622bd20ddc151176206640cd816f03ba076c0b88a93068215040ef8a190e02052c30e81d10b560e8c0dd8b030afe0de436e886f10e220ac94a84bb09820adc57a8aff0c6235aa0ddc19b074606642d58151176205bc0ee81db02e22a4c1a081df14321c040a581d1037615f457a862d0c662bfc6b582bf06ea470a0ddc14b176206640cd816f02e206e41d185ab02a207740ed8a930a821c040e8872710e619da0dcc1db03be286425d84c115ea18b457f419b83b606645d8819b02da2a5c0dd857d0af6157459f81bf02962ec40cc819b02da076c0ef8a2503722d0c26082bf02a22a5c1a085410c3a06f40db815517c61d7a0dfc1db1676077c512804500762ce496684051b5106f60ef81db144a130415f80e90e8a211490741bb83be076c0cc8bb1033605b451281b9168616b40a88a970a821c040a5861d03a207c20dcc1db03322ec40cd816d0b5a054454b85410e02052c0e881bf03722c1c0dd85df10561d1c437835f16220c040de8b3a86bf06fc0ed861d07da0f9c31793f7103a485c595430183be076c51282b700fa03ac0228611167106f60df861d03b618c43168b1b0dba4fda0ddc1991762066c0b681db03be28940a88a9706821c040a584bb096a2cec59e8631162218fc15b8a6f075e06ea0dcc14b176206640a88a9706821504380816d03b6077c51281d1152e16b40df81bd09762cec31693f70c622c6c02182bb0c3a06ec36e81b910d61d740aa41bf83b615fc2be93f70c5a2cea0dec043057606fc2ef874701d106ee0ef81db144a18740e885d309762cec318862d16364fdc94a88710db9066e0ef8a411762052c0ed819b292e0adc1588d6b172218c45de84bb0c8206ea0cdc19903b62bc42c081df148205445d88a9706821c040a5861d03a2066c53781bb0976130425a8bbd178e2efc318862d0c8635ac9fb8b9107021b741d693aa83772ec40cc81db14de16ac578858102a22a5c38085f50bd20fb41ef81dd1aee2f0c3a18117064e14948f9419b8332076c578858103be29040a88bb1152e1504380814b0c3a07440cd865903e22f1a0cdcbb10332052c2e6861d0336194c32c8bc68337076c578858111ea23cc30e883d10ce208497893f682a32ec40cc815102de05b45e488f511e617d41f691b90d7105460cc8bb1029618740ef81db06be066c0dd8a97144a05440de84c1097e2d0c3068b38837b077c0ed8a25160e010c15d83c701d105460ef81db144a2c1c02182bb067a2bc41f6861d03a20f9c0db81bd0cb22d0c381920f0d522114423923d0f2e054411881e505de0c0459543c783be076c5128b0700860aec57885ad0bea07442f781dd0e821d143a387e3108a194c5a1860d00d22ce4628853f085a177c1fd857b09fe2cfa0ddc199037619d45d8814b03b605c41e38ae90792196457f43c983ba076c5d8819902e22a4c0ef8a1900860aec19e814b0c3a074438184c1241e20ec422884710e61d143cb80e901d608c4117802d0e2a1c443a6872f07921a5c5e58a6e879348f419e882b02ae15f42bd917503ce021a0cdcbb103320d7c0a5861d0336184c1e481df03a2076c54b8a2515e22d0c59c85ad0e060afc260920f0a7e011442287450f8620ac074842d0afa15ec0579354879306645d8814b0c3a077c0e881db03ba05c450c8a9315fe2bcc38182bf0982483c29f8045108a21043a287c301d210ac216802f0e361f741e388230afa4d921e3c1991762076c2d585a714de1a4457d435f83b652540b88b00837717d41f686b88337076c0cd860f1689066e0cc8bb103b605c43078b0083332ec40ef81db03322d0451881bb05760afc5858b61033606640dd8bb103b62d040ef8a31057e2d841af82bb16160ac459483cd15fa077454f83df0a820f1c0aa811702361ebc59b43c7833206ec5f08bd903b6077c51882b71632052c5d88b41057e2d843188b530b120f2430e93ff0eb506fe0db81bf246605521afc1db03be28c415d8b0b03ba2a7c0228611169906ee0ed819915fa))))) (q (q (q (ReplayFast.packedGroup 6 0x533e7e8830b206d52ee38b94ba950315d454054cda00a040c82854cb85da426a518c5631461532613491f3805a47ca9d4c4e3167d1d7e10f93a905b9065e27682ed05b61ed43d6874f0fb6010441291750226045420084030ce2065c29f84b70682055423687f70ebd531e6de918ca98b084438b45f786ce17daa61c35905b95306016871aa97f0c2c97e54bd86164da2a5dc7b526c12fa603d8b2e90b71abc42d842a88ff11fc5f454b985e613b462254af828a52bc34454b784d2095a622c45d18894586a08916126d552d63c587b7168552ce0a28112a9631f8c3b754af8e9a044aa56c45507fd52ae38b91e6a95315d40e054a588aa5272a51c28d0c9552861ee8282a5830974960549f963a172aa4ec57508a1525e23e87c6a54f09a4953549590164d543ef8beea3e71c5c8f94c419882100aa49c3970d9d524607680a2a91f0cdc3e4548d82f204a416e4b9190a6100c3ee87510f6e2e42a45c3b70551516e08b945aa913044c09184daa90f129c7845485801651ae3ed917f28bb100c3ef84dca8b705a4082545984de4ae2a2ac5eb0be21224a07544989ce1372a09c45b2349318624c919518c150367f9810320794d062719340a80f0bb45e1487590ea106c221540584d24b149655337851a4cda3d9c7b322dd1ea63d48298a8031c7c0a84b3ba2fe2cea9ffc4e50fd913c640784f0a34b158c8d293e389c64f8a622cc4522e9212e378884aa7fb138c98844138fba1fcc22d843f08260ffa9fcc36727ef09b412c53e784ce0b5e1b382d6a7c3099c8ad53dd8846019a9b3c47326cd4f3e2cf81aea79b0bcc88553bd84ce47ea9d8c4e509c63e6a9d5c32125794e3e271945ea6cb11a49aa535f89ca4d065949339a6221c6a93dd27b0db94c5e3a487aca623107c20c9184a60f13942718fbea6031f9c43752f984ce089a97bc2e91d094bae952947ca56f139ca2f528b85d62cea93fc797108d2c6e2718b1aa4f7219440b8568a4db13945945261851a50b292ac54b0a9e176a924c367178549161768b98a4830bac919c02f245f1c5c59d522588462cc2911c60920e948862ba8452a4370ba40f65217806a00a47214d37805234da2fbc5f704b547fe13492b6a3e71e8498b51eb805e00d478951e785d22cea8edc02f0e2d473e28891b7806648028bdc36722de1ecc8bd519f81da02828cac02f0e3545e61348eeb86ce0962774c4e326a937be27293549b0b08fc68d4d8386ce35de11f821b26be08626b9c32127d5353e28e85d0977f00a45df4d378066386259bc4e3166d34b603180610846087c90e4827904e18a268dc3210435346627282e92449333e1768112995b18147994c938e36324c40584dc991f4b449014bb9828a009417984ed1772044a635c427284d317e01985111615316621384e316732ce42004c5789da4522628c5630f75312e38d8b289893108438d87e0988f0bcc2768113188b51742014c4389da4d52620d2210fad30fe16282fe8f8f001400582f30f8d30ee2718c3589ca3eba619c25d252130c636b86cc985f139c3f64c2182c2058c2a98064982317842f58522981f0284052859f03612fc617f91db0bea148a5f4c48707dd2f9616682d301492f8e134915a97c3076c0ef80a097bf1ed48b74bad87220e3c5d683e507220e3c07f80a097b700cc38b4bd9847a085a5ebc38705f12f4e2b191a6904f209c3c24bcfa2f2136a5e5c42724452f263048f36978f47ac0544bc58c123c225e1c45f05b52efe21392cc976f0c74151821c976b0d9c13492bd06064a6a5d9c36713552ec61dd869e975b02a426780a090930ec417f447188e221225d2c21d25f20862595c23f043520c6051940d0149201e403883095df2cac5d28aef02de2eb25d2c17117692cae5958c3502da2e825cfc38b03612e661b382da97230b64091811296eb17842f184fe96c71bc4366423b8476086a565cc31173e04745654ad196c62eac08d8ad096cb0d1c0b14b638252048c5534b6181460e540524b5f858a03fa5a2cb451dd60ba47924b5b8fba100a5acc1ed0f0f4f743c34b5384fe09dc17f4b4d8f161edc5994b4585d60bcc7714b4385d62cca5a0d2eb0ce52cfe2b1836723012cf6378869e96771e243da8b33966607b259cc7d922fa517a59bc2eb09b61c6440187830fa607bc312840296371f6c8bf8b1a9667087c9d482d8966308fc0334b2990161f7458dc4db082e100258cc42708012c462c7859708a12c2e38d880b10e92c1e2b1844295fb19ec3384af38c0e3cf256cc2eb1bdd2a7e037849f08e2113a54bc7830f5a45ba53ec56322d529be018845f09fb0bac9a044fb89fa17ac27d4a5190521e1a518d36b08b64e3c3eb4a2586ce26b622f916e935709a46c1917a91bb140418186a70d4121463da85590fb6507c228484b851a1932424c47b07dd20c677484ed1e8d2086227845308aa1564a0e480789c6139477547df8ab21f7a3f6c0330a224b723e3c11523f6064c12e80a88f77201c26e47af83b229423d2c54f23cd1d8e0e993b08eb7162c6b9474780da353a3a1c1d70ec51d062d588508e7300645d246d183ae4f82363c4b1260d1aa6a2d81df28b11a5ea24844e8d231c043a1468b870a212233bc34528d5194e0f08c568c570e0c9fe45db802e1fb22ebc6ff106105462a08150823f163408f4279805e09e22e9c663233d) (ReplayFast.packedGroup 6 0x4c008860723720fa6805810320ad065e21b83e8820b065c3e3810510a61394518935f21e5214e0cb87c7020a3e54a098f9a832f4a7c0cb42338a1e46120cbc19704661f1c0828f9309ca52140cb91ff20fd065e0cb935f2319065e0cb918c8f8f04149d881050f8e214ca99935f1f291f1e3e3918d020a00146c593f08f8f04147c984e510a641fc879856326de2fbc22a845d10063ae43a487830f8e43e28c6c105179e42ca429c85326be4632429c85323192f1e002800b178d46368f3918d046704147c98005001647dc96f84a704663c740118e48a31b04147c9800b23ee4b7c8c690b2a5bf1394005871b2929479e8f3929f820a4ec499c9530a3cf041483f90f7020a3e4c272953121f21e2c3a893bd292e3ae28c6c02d094e3c7259dc6052179214e008801323720414aa04197aa5e04160028169020a065c5cc918d0022004c8dc88531676065c0f280050c0e4df486593e32a39214e59d819710a60014898856326fa2fba8c6d35f10a52e669f8823524ea0f9c5c8c2fb03f92cee42984e5290a1ed43d08197000a4a7a58dc55917dd065e429935f1636065c42984e5212a532c59f4b1b90a64d7c0cb8b1b20e2214c27294850bed2c6e0cb8853001647dca7f9486832f2e645c8885305d22c6c0908b3b05d20d9c5d98197225d2e66a9c88529677158c59d8bee9723214ca9c885305d22c6c272801300222e643038b9097332cfc8654b91967e46e48984b1b90a60ba427294850f6a2e62429c8530c0a46340098011000a46e47db8b1b1efe4df49f18fc296370d9c4298b1b172146364298605231a214c9e28013002200148dc86091f1e33dc9f846c588a61b14323518d90a618145c8836709c645bc3db95309723004c00891b91f85214e4298f75000a2e447d4937d187b4f8c7d74b9190a63dd40058b911f0a53ec7d78bdf90161f74271945c97235344a8f4853a9a23ec44298fa90c0e3e142fb8faf22fe4f8a429c8531f0a54d47d74853a9a23ec49ac87b5290a138c7d7412182424ffc429812129a25502429c12127fe0484304860529a2045c5ef8f8f296a3f0a090c1211f262e4487984e529a243ec28984db10061f4c96f90f7187a42cc4128783022e214c200845508464ecca8d4c3d82422f3ea68952082430484a688bcf09ca00141fd918d187a479c289830f258e54728f3c0052aa130f608b852721a60ca4289830f09f630f28c6d4d1179e0c2c30386d122790486a688bcf05d204843da82d923ce0c3c18590d2824313941748120979f53445e7953f1ee92e465c894d128b63e4c005903b29be43ea5c8cb912a7a002c08b81050aea114422a8013002246e48c688530a2644f2a9ec1171eea004c00891b92a792e465c88013002246e45e74b91822e002c27282e9020a52945c84bcf9f622f3c7d7550980665422aaac6052111554e0129508aaa337249f8909caa9f181c898554d88461a9c30d554b8e2e47fa090c74f22fe044c26d81210e2d552681d81031fe1551e80f81031fad55167f38103205d0a86803810320a5087618e82a10439550e0e981d702595476868951d21351b4627282ed258e463497a850d0f6a1eb43a787db104a045408984010ce2162c25b86d0aa2300c4185951097bf550c7c74b1b96362f7aaa1d3b31efd55063028f9ca96b4e3ca5a880aaa7f045ca9ecfb10c0e4ecc7c2546ba8d61ed2a9dcf6502063d5aa9cc4e505d24c4464955378ab20702a9ac4e3296a54c2a99d31118a154c63ee880b00165172a97c6091f0154b643386deaa570bb47b75529894e47daa93c2a522cd54968049523a9764342a90c60721f5547e3038fb0aa3b37149f84add861e2b72a8dc6590c32185431c8635043e1a9c12e86d703d619b484d54e58cb218d23b2c80510161d94a72871aaa33181c3048fb0aa2f18147c755158c0e3e025e3c1c108fa09f45e39470aa27196430c551185d24bf2a87c4f704ce2b065608c02aa1b0d14192550ba83e18ea5e7c51309c62f3c9a255098a260c3c38a92010eae45b40998171269d48b618785132459541e12e950588aa374aa81d17f0bed40667e981032031540636686d3076a0dbaa7fc4e5001600b4a609494a3ef1394227845308aa15648fb54fd8d8218ea8fbd1f717dd53ee3db871d000a0d9c16e82db06060b7c10e81ff051a09741294131804a051409854f9a06e040c7f653b3800a4ecaa7bc577029553d611a81faa9e70ba45a654bf806252faa78c7170bed52f601894bc8bef1ed43d085f6a91b009496b871524021d948b6948ca88351045d682faa7530bac9d454ef9022146aa76c20d05b953ae0138c50904f209c0f554e98fb647faa73c3210209533e18794cea4370c2c18790de8f0f1e1c90d54e5824e05e2a6ec02b036e537438a52ad84d24ab212ac28d04a95316134917906ce1e84a62929aa9c7213c8f254e1a082040c7fc54df8aea144c228845510a53db67b681031eb953763ab8132a9b740a40818fe0a9b3144c5e7934e84675084119518d89ca4632a6bc1cf28771c9443f53c5a9a23dfa8c6c2ed172117ce3d0918c846750ec9e282330be6086c0fe82c1076e51cc17f54bb861600c4a5d53f1a6f208d40fe93f103f50f86a3983e0a9ab08d4a6a542f804a50baa6ac1fd03f650d410d821928e60b0414383b7165a09caa69c4690805534600880132371)) (q (ReplayFast.packedGroup 6 0x1bb4a01951d157935660e981d715460d0c9858aa71a2f079c68b83671a811e9e04b92848127075c0e980930573094455242718132525a049c09303b2074c0eb8a09058a513c03b809904e22ab2049c1d903a6075c50484c907ca0e541c58399072203f45518aa915762a9c049809904a22ab455286250372190c55081f70c7a3562138c5dd07a60f2c0eb81d103a606e41db82a90c862a8417f9473156e2a9c31182b903ce211c3d38270aa3f0e2c0d64d5983ce35629c6d38d10d554763208ab6aa3700ac982550b84320c8aa46c4d5291954260ec81d30b3e16545228a4d1b5b0ff426b8da699eb04d400a4cef826a3082672cce51b4e33bc2768ddc99cb33d467284e71b5933d627184e519e953fe1c882f68e971cbc3a554fb805a1c5a9dfc2c9277d53ce2cd84f8a9c30e2c8d95305a60a550aa6fc395011a06b264ac1d703a6325455354dd872249e2a30c1d703aa07640e98a93009e28629acc3ab039921261a1884888bf117c9ac42a385465182568c5b707ae1dfc0e54acb95a22b2a528d20314a219c2a6cd2e30a224272a5ac02103f952961a7869ea6ff4dfc86190c709ce3e0a9bfd4a526fe3e22a52c4ed09ca4372a4ac3732929527633f8fe0a92f167c0d95495866e4a5aa46c2d301f9521e1db82c705fd52162c785430b760fbaa2ec4e51285516e22e844082bb056c0ae94378c364f2e30a82d123a1338667091f908a54c962e186d4a30b138c8c25313869e186a986d1d30816150ca1b528994a219ba37cc6f90d3d48860f082fca34311dc2054d7183c60052428d1a12511143613391f282571824185835d006210ec09584e30e361c549aa880b0fba1d5c22a84dd09b61004aa185590afa143428384b708a215a403a88171a521c9a095c12b06160d7401894bf0e2e0b7c3c688511e76129c6b8905490a30a548f9821304ba087c0fc4719894e2082095c60902560d74303909d0cc62142095c12b00061c62095c2010c1204aa3b1c6fd0ec5483600293caa0130fe48dc468b8dfe1a2a76ac075293935c603a9220986b005c9894b6789c6409a095c35d0256041480f807507f22d9c4284a8180ea5172537c359032104ae09582250616009496994bd0f121e3499f82510425142e3038ed482570d74095807500de40bc1ae901f06ba142c747412b825641c409583f9020a00542ff835d10a3407ca5e860706b22a0484e412b82561c6478a802b0e364ccc8f34719806229bc38d8c3523cd142e0188d7082571c6409594630a16115420187d922fa4022095c8512666479c3db920d02561c6a906d30d05b1214653794bf05d23eba38cd3250e322144838471990a23ab472080ed21a2138c59b8719241a516c86786d708aa49ac31a545ba3ce4614906878b0846115430d93d7a7ae4a42428c03110a24802992d45b264a1c6ca4284e3213635c600087830e224554397826727c251f4a3b825704b20b8417282af040a0e7c6b887c8a90b202c8045325806204ac83882672649516e1ae810528b600c4a5e871b24020d64405855909b648142728f64a8b70d74a2d902ea8bb129c910545ba666529490653ff87120dba62fc42329591b46023808488971814851435d86ba542462f86d108961fb42728fb688971b441ae93ff2a1200cc288871b0fda48043f084e30ab239b4213844b25991b46368835d18be00cc28893ff17b61c6c3f687a10fc2138c7308367084e108424a884b04b5112e22a8421092a112a368c3f927b61b429ffcd830da14fc6302907aa78b0d9c16d87b122aa3baa428c55907811b461ae87ed09ca138ca5d8f8c86c738ec64093f086bb0d74289830f29ba0d8caa988511cb90d8e1b1823f0da2214627188508da34b3c79d435d86ba0d8c89e86d106ce1c5c3da82db05da3ec2368c0251cbe08fc10d8fb106061b429d4c49522cd1d968ae933e86c70d8c271835d0eca21461b394d88ecb52ec869436386ba44f430390d086bb0d7442883632752078c10086630ac6180c004951d0eca4f8a1b1c56306c54ea61ae88511b064ea472e436386ce52321aec85106ba548c271941327c631444018031004a1f4c83890cf1c82100c124845d037a3ab21aec563278a138c9f182eb18a2200c8c094bf004a1e0c412836306ba35b46b881ed03de19c419f82b50f914f168688031187631423b2c3670eca4afa9d9c29526e54ec616f92df849200640fe485190a24b7c84a94bb219614ac72b802506ce1c448aa825b051a4de29bec00927e14b7e428912f2976432c1b384e305d645bc51287b50f5a00943ed88251cae1004338823f2a99237627182eb0ce2136c46e82d8a53f0b6495987b504ba1f6ca8548518de20fe433181172372078400681e32a4a138c08b952510a252ec838485185d621441ac86d50d9e156436b8808a4771704352485185d64604428916ea3cf202c3ee945ca013129c26e855908a53db63538374973313942718fb487d3078c090c3f924750416082812123ce53441f481050242001430486051eda53e42728b2929e62e64a6d43e982420414a6883e92a8e4a7c8049544a53f00149f893b30206349a804c121020a1f1a1f4c105024254ec17484e529a20fa4303954529e6202c42784db0cf619c480451e7aa92534430294e0a01340240819054a31b18244294b9997324eca429c013002218148dc94f88f8f) (q (ReplayFast.packedGroup 6 0x1ee4138800d001e05fc03893c3157a188c1fe8730813f09740fb81d3013e033c5bb409f871609740fb81d3013e2dac067c1e719b2033c6a0409f84ba07dc17a81690baa0f2c1e182510dba21943e08369013e079c66c80cf85da356a04fc1d316da2da45b9944f16de023e2088ca104ce352202bc08d24e20d1c04481d903a600e45258057147a023c1f281a9072a0e641c88a3b14a6027c2a78163019e006c27b40cf83a6076451f8a3b076e221444185d507a60f3c1e5921503720aa451c81f70402079c17a822b0f1e1b7204fc1d303b228fc5298885110605a42ea83cb149219ac067817d149a027c98086da82fb06040be8014819f074c0ec8a3f14a62924335801900aa28e40f38d5a813f17542e784d70acd023e1db81d303b2292c0e89279288a285ca4382ff0b3616845228a4d149e0b045248a530c3e356202bc08d24e202240ec81d3019e027c521805700be023a04fd2790b3651142118cdb013d033e1ca838b14760944520409f83a6076452592790b365424524408f83a607649388a4b110a220c1a381690baa0f2c2e7817b1842290409a8251089a28ec03a8181072a15745269279148a166c2d08a4914a6135c6538dcf0ace118c40b88650db90236044834724e20234047801703b2074c04f8883110a491c0bd8c211482210c1288a3c813f02241a39271011a023c0d281d103a603b402c805b01ee02641fa82ff076e027c47a825111d9027e0e98abd0c4601b400b83470606027c398854f02c604d492788f304a223aa04fc1d309c20ff42048cc3019e23ac923809e819f0a5410c8d64813f340ca8d8cc2811f01b400b81d903a628ec47388e9170e016c04c924f002a2dfc5c0817d27462e245c284091b590236044801724e20d1c0ec81d3013e025c5228883110a292c92781630aa6153c521840914920ff46818da70a22367a044c1d903a6022404680cf011e06b400b80ed01a228ec14682c1072a2f720d6c08d019e023c1a381d903a606b40d783950bd628ec47388e902c6013c67a408f819e075c0ec81d314122a8c04b808e819f022412e80cf072206c40d6859f2521033e046808903ae07640e980cf002e03b450480d1089a0d1c09a88431841033e06781ae889b07640e98883110a0052067c59f0b3617ac0678347011a07640e9927102c604d41388883110a292452580150036015ca848a4284e309740e9804f00b2016c0fb84090f7203cc0d983fd11f623f400a41b39206240400a40f391ee23e400a40cf811a02240eb81d903a6282455380f32a3e2aa41288aa5076e513c06781af0b36167c5588aad03a6075c1cc8abb0c4a497c432886d102e1fdc0d7845503a6075c55785dd0baa173c2ca844d156a10f4675856509ca11aa067c1d303ae2abc0ec8a0903a209c4a3a81b305fe2ab42268ab50b420d2421e8c951ba9023604481d703b2074c035808d019e28240648aa504a2547c55440cf811a0974044806b0006074c1a380cf01e6032402c805b07ea4f3c31181ad035e0e442cd81f708121cc43dc83fd157b2eec1288b928f73326c1338d448e632f041288b968c472e541288bbc85eb09a41368c90819f022403581d903a6033c9e78a44819f074c0ec8089011a01ac0d6838b1482094451e80cf148e01cc93881af1496166c2ca8a49149a135c21e8dce82eb21ac3dc82f4811b022403581d903a6023451d808f872a06b2046d4df0112032c079806b03ae074c551834700b60fd49e781d316fa2dfc5c181d715460224039806b00060c0c5c0817506ce02340478137170e10446c4408d83a602345c14175991a34ac22e840b1a3d023e6448d0b08ba102c681408da60a00cc0469477194102360ea81d30e621d9c0ba843d1b61022655e808f00b2013c046834703a6188c04480f707ea2dc45cf83d9036217ac0b1813511e6094465bc8e711d20052479c8f311ea00525cfc28d068e0fd40e881d306060bfc1c881f7196e094447988f516d62e7c5d04cb7868e074c47388e9002a04d4a854b71811e188c04c80f701122af402d804f011a0d1c0e98bdd07222dc447388e9002a04d49d18b85081233925b8c08f0c462af4027808901ee2dc45eec34703a2074c0d882ff0bd60edc0b188ed11d633d25b8c08d157a023c02c804f03ee188c04c80f70112016c0e9830307b206ac5b888ed16d223ac5c78b9f802a079c09a8cb72a3633ea5b8c2a916e2153c20584f696e349c40e9840919ca2f744818b711ae204d4a738b9f03ce2ea25cfcd5725c6357a311c1ad035e0f942f680fc811f2af40ec81d3011e49c40d681af14960e641c8859b0b2a294c51f8a49149a19ac26b8ddc811f07640e98623148a023c2cf8017011a28ec4428abd068e303c5cf83d907ca29041288a3d03720aa46778d708c4707640e9862329c2290268bc38b06dd188e0468017157a074c0ec8a3b04a228f40dc8a39068e49c43118391147e07dc68b462383a60764525845514760744a4381b1149e166c2ca85a10c4629245268d598c7a135c6ed408d957a0d1c0ec81d3072a35644418885035a005c04681b10bd633d40b14abd83ae07640e98a09157a35661ca80970f4e17b40d94abd83b2074c0eb8a090bba0f4c1e783c30b9e074401c8aa329c22aa41288aa503720edc16282a9154208046ac82ff07320e4455d8aa703ce08ac3c88879107e) (ReplayFast.packedGroup 6 0x35ec8f98ccc879f0fec55c8b2c875b07dc04e823504e32fac0fe41f7813a09c422a83e707e20a0c23e863103ed09c61fd825d08aa17a42fc85ef08761224245827d0c6202740488271075a352c1e58cb909561264a5192568797077c1e143ad83be06d41d683c3854a03421d6c5f907f617d421c843b0bd212ac32593630c310da62208259065715641ac814a85eb0ae42f481db0bde15dc3658186857317d42f483e70bf20f7c0a5874706dd09c62f785f907f610ec245809d091218c413e825d08aa0f7c15c81f10c9612541388d3d0fa232e2138c3ed07e209c4127843f0fd61f4c9dd83fe857317bc2fc83fb0876122c04881df01a611542fc85ef07f610ec245809104ba12541f9941884e309740da41f784ba354c0da81f71aa508c61b7814a83ef31ec1fd85f50bf210e46d98427243a087c30c41b583be077469641858bea17a41f383df03ba0dbc0c28a830d0d06be3df86ae835b165c27c418188ba4dba0bfc749296505f62a8935c82f70b3c08041378a8616641f7412d8986122c246859d0c6d032e1fc921081271f2c044c8190ad1014e049808900a607540ec81d31432518446288c300b2032c0648015259e04d41db83470645032e0ea805303a602240ec8a1900b22ba404980ed118651ec46294610bba17641e983cf0b9e00e4576817b0ffa04b433a817d043204dc57b80cb002a04d4194417d91862314056834708561fa43cb822f046208040f2849d15ee032c00a813506560f641d8818115e20944575412d82f621ac0e981d500a600e4044809328c251ec0ec8a1901da03d402c8ae9025a2bfc46188c5068e17742ec85d5079e0f2c0bf8af70196005409a93a315f205f421683fb07fa2bd41e48b65160217ac249861d0c5a2c0c33286de82fb04d43e1885d02f905fe0bd87fd00a607540e98089012651ec05685dd0b9e04dc24e417b83a6075402980390112024ca30947b03b2286402c8ae90bba17643f1817f02f62bda0bfc79103aa074c46188c503b228641e983cf0196005409a822f02fe080433a832882ff1c7c0ea81d30bb20f3c0bec6af07922c020bdc42b026f0d1c2088afb026e4962096c1d503a62bb41e983cf02fa081411740938112014c0ea81d903a600e40498a1928f60164a468ae915fe04b457b83ad289e0b2c5768aeb02f605f63c8883f22a105ee1e983cf045e08c414a8267190504b60e981d50bba17641e983cf025a2c148a883b9068e211442387c30f2e10ac117841104022bec09b869b065504b62ee83d3079e0f0c2e786551076211c43987972336181c11740cf8bba0f4c1e185cf0d5502669e386ec8127075402981d30112076450c805915d203dca3d8093007202640ea81d315d217742ec83d3079e08bc3ca87c3082e10aa049c0930112014c0ea81d315f604dc2a485c10a450266100948b040a2bb2049c09303aa074c029808924e22bea049c08900a607540e9947b15ee1044663808903b2014c0e981d51432016404988c3118a0c0c04c802b1a0e493c69293731b11026604481d900a6074c0ea8a1900b2024c46188c50606030c39d87570ece02649278d251b120d9c0b9409983ae074c0968d0681270a3414a82191ad9022602981d703aa074c549405783c60c8a029c1d700ae074c0ec8a0900a602645568097154603dc0768089034a005c45188a103a205f40bd8ab5155209440498aa5155e496c1db808f055210f41a1930b19d6364455382e91aa1014e0e981d700ae014c00c8677019e2a8c1ca8b910492014a067c0530032074c0eb80571146228404480cf02f62aa40d782b8819f097402980190cee07640e981d700ae282445188a1011207440fb8391011e2a94128817b1551014e0e981d700ae228c450808902fe027c5518053035a0e2c1c88aa9154e094455281af019e2a820d7c1b9242a210a0d6c08900ae074c0eb817f013e2a8c02988a3114205ec044805703a6075c0bf809f1546014c0ec8a09114622840e88aa904a22a940478343068a2a9c55081e727ba2aac93e817d240a355c0829279288a1ee42cd840e813f0e54140405383a6075c0ec8a0900a22a840298aab0036001400181d100720bd43dc81ad07160e445548191154e09440f38aa519b2027ca278ab7155e13540d78ab1290a2acc2088d48835f13946ab41ad83ae074c0ec8a0900a62aac90f9445035905fe0ec81d303ae015c50483e505960b145518aa504a22aa40bf801b00a6487c3dc9445155606b62cd8aad07fa2ac20bfc08903a6075c02b88a3114205ea04fc3d3079e195c93f8230811f0edc61f408d899e122a02bc08d25de015c02d8059009e0234044808f013e06b40fe817e835b49c41a381d30a9e166c0b19279026a0f941ca8cb7170e2e345bf807101fa52341d684cf171618f45c18b810c3e10446df417f811e015c02d804f011a022494c81d302fe49e41ca8ce5170905fe938859f0b2a06a40bf818185960a020bfc1d3170e2dfc5c08b891b5a2e1204fc05700b2013c046834701120e44a6e81b50bda058c17b81d103f649dc3d38275076251ba047c05700b2013c1a3825d011e0e440fd82f6811f097402b805b00b2013c04692710112074c0fb817f0716027c5d18bab174209445c7944f011e2e9a0bfc05700b2013c12e81f700b602341a3808903a649e4a2285eb0bda166c0b18cdb026a)))) (q (q (ReplayFast.packedGroup 6 0x156422087f30e3a095c65f8d3f01722e048eb8b8289b304fc1188103103232642ac81dd1b26117422087ef22fa04ec28084d8836b06d463944d99b2e338c27284d890d317bc2fc881907f6122c6c980b1193215640ed818706b21b0c64b863b1b3120662ac81df03b6365c2ba8ce30162364c27280a708aa4dba118c13f03be076c235823100ee01bc9288d870d0e005c6398d8b007b17d42fc803c8d0f077c0ed819d97c206740514231827e20646c3813f1b16365c08286870462505a40cc13f1932365c235855910d220646c5486984ba099c1368d431b32008423a81ff249a18ec16f84e10dae20246cd4819827e20646a1846b07ce0fc4423828708ea4934270813f1b2e1374589880b232a32fa423c02107da0f9c6bf4819827e32641f383f103ca0a040f2813f1a3a0fb40ed83e719c60bdc0ca8b0f05e6366a01ec43900791ff622a92cc893b12746ba478f87ce0f7c03a836e8f0f0ba43c3473188ea102a09fc7310f1e04fc1188a748fd308948af479789c62f2a398c13f0f2e004439847c1a01211aa3cbc78f0f821e5c09f81dd02720c843048cde8fa3480438b85590f6a530c0a547c1827e1e3c564823183ba078c1908731027104fe3c785f50bd207742908baf027e0c0c34381030fa21fa408282310c0a37a2118c7e90bde17d427c85e904620b7497a835919ce052c8e0840e84630f9c1ef87b522fe08c43e047e98c0a378a3e8c5f50f1e07742f48521027e1a1c005830303be034c3e88ccd1bbe33c497a91db0f691f463c781dd0bea17a4290813f0d0e040c0058303175e1fa422784530ab21f043e8880b0f6e0d9c69c92f519ad1fa63c781dd0bea17a4290813f0d0e17bc08183030aee052c1ac82dd0f6a45fc3e086051a76158c6ec47d183be076c1f382dd0fa21ed49288c0f22fe07cc3e08da88fa30fb41f383f107be0b743da876922fe1f046988cab230633c23e0c4df09ba143c6f484e719ed1a1e2fa85e903ba1a1a3dfc00f001a46e23dccce705d2351a3c7cce90f1e36e46e281030f2f077409c923902751e3e6938db90f1e0bb46e242318ab208c23c7c3e707da0bec2f785f509f21cec3b2c4e71b891cee0ed8b2f175205b40b591808e730d649b44731a012188a36cc005000617a40ed85ef0296061c2bb465788ba310a2b2cdd719da310c6d2444d83be11342b2865700fe28ec0608a588caf077c0ed8a1f018228622b2c1db00fa02dc03d8aea889b061403d86d8830b077c0ed8a6500fe28aa058c5650162061422683cb0cc61d92226c5e90bf212ac05881850aca078433187652372467400483f70cb25352138c66326450616058818508d601c41e541b980e206220c2c1b904e202c40ed862308d6061c0c2818884e3159405883ed07be1ce20dcc56501624de41468731089a002c12e81dd04ae06e465981390276333418185010cae32c20dcc7a1089a002c001856501621cec0dc82708ecb003c991473b83ca077409c92ff28451ce6193939a8e63113400581dd1a0204e439881b90bea0fb41f383f10aba0a1c35c83748e6315949bc80b0889b0fb41ef8117064e15949cd80b18162002c2f483e70bf20fc41ef873103e212ac8b3844d050d1cc6058807108d5127624c8cba83eb11548b140b183be02c424e80d114f6125414681f503b6188c235818718e2062224ec49d07da0f7c1918d6f07ce0fc45f885d315991276058825d03be182468480310e2e1272365c14b0ab24802355c103031102c605881f583ea35d2058c5e90bf212ac1ef81f10aca02c45138cc881630974058849923e635ba058c25d0d961aac92b843f016245a2355c3e707e21aaa36cc1db164a02d457b46cb83be0f9c1f88a73148e02ec97d86ab88aa2c248b382868cef4e7c3f94657a58e334231ec07101a111ae2f483e70bde0f7c23546238bd20f9c2f783df020611aa04ec1df03b6002c590409181220fc41f3828103be076c04e844d01450276003800907e20f9c14080030139177643482568bb3093c30c45d5800e002430145cf80821e222b2c09107e20f9c140836986d21576005844d80da0ae42f485ef0aed0da60ef81db014600140038009013b0bd4301409183e60fc41f382830502121404e81df03ba024463a8369047e01821b4cd670c123682048c1f307e20f9c1408283090a024412e81df06d211346b3802723e61c5c662849d8f421b621b4c1f304ba11541f383f105060a042428d051b4a009438d87170fe61e841b4444d83c617a41f385ef07e20f7c1418281013a11f4226924708d70dbca7b444d8bea17a40ee8013027204ec1908520889300b40158cfe888f47ec27692090805105e1938b2a879f009c3b242558cc62d8a0f9c3fb04ba11540ed83e70bf217bc1ef819d09160f3c0f98445088e052c1e9814b06b20fb40ef83e707e20f7c08284170206343c63e8cab004a4ae438b8ccd0f420954068441782960f9c1f9c3df06dd07ce1e783e707e2067412e845507da077c1ef81f3001604140698c7d199a4ae465541f387e60fc41f3819d050207cc1e785f907f60a1c31885f508721862204c04914290fce2f785f907f6067424583f907e20f9c14081e107be0054065844904610f4e0c4836e879f06741f883e70e720a021d6c1df03ba018a0fbca11259906760fb83ad012209f40ce809d04ba07841e78015020a) (ReplayFast.packedGroup 6 0x141e1ae8cbe8657035c195885100760fb41f383f107be4d4c40585070ab232ac5f78c868a0f052c3c784508657035c0ef81db07ce0fc4053806f163e1a1c1f980070506035c1fc860302331b04a7240d781ae0fb40ef81db07ce0fc41ef80b1014e321c65581190e3649b4651411983be076c053803b0066328a06bc8850076074406b845d08ca119c62e8ced01621e6c2b2871b1bae202c2768dd109b62fbc2d985070125035e442803b065602c406b82310aca046408e811b0e36310c3f98d3903b601c442381050fa221a40c4484794f6125421f8dd08acb23a4423423183b6077447a8a9a81af02c401d81db19ae33b40388cf1020a06240c3855906b24b6411880d7024e23a2195c03b065600ac38d87f30162159421f8441092a1564226814b051a0d648c7432b996223b401d80b1065600c40128cbb18c6508447a8cb90232099c42348f583be07745628079142523b601d81db03ba2bd454d81190657310c6684173836e05cc195844891d3077c0ed88e915ea01e452248e983be076c03f807d143123166218dde914711749aa479b83be076c05880a70076009401881dd194a31ec6ba94211aa6099c42381190f3522160b4846a90d700940158c6290a31cec642479b8f36282a06bc1df0e36463c3f9828d0886125406b484783be076c5c08aeb00f628ea118c03b03ba09645628b8104621e8240cc1df03b62a1460f8079169d1e6e0ed81dd152a01ec56246d9892a0a346c746ab84ba4e72311c1df03ba030405c8a088b9f00ec01880331add112601581b72605101e38d8bde8463046438b41c790a21c4201dc0c50076344a0dac4e1080d06761338256827f005c36c813e822300340038be0815f003c0048be0813b008405881fa80770f9c01d83ed05f502460ed80750aea062201dc0c50bea076c2f783f107be00ec3558111196602bc0488c8b013a079427f819d00f6037457c9423016a0aa4593419d818a17d42f78cd509fe188a04ec0c519fa03140488c8b015e1aac01d85f503b617bc66a84ff05e62fa43114091807602bc0488455018a1aac68281df03b601bc0538cd507e604fc12e8cfd18d20bcc2e791fa812311540628d0503be076c686845d08b6322c68880a7013a51c404840af818a044465986ab007634142fa85f90bde067466a84ff0c4606d4201848909161f74a388cfd05e62ea4057871a833b1aac062803b1a0a17d42f781dd19aa13fc31181b5080607cc3ee878b033a322c0378be107e6005c67e8c6905e6480c0218ace833b031466a86ab0bea17bc01d84ff0c46044465980dd0e3611240578231284504460628d09033a04420dac1db03ba30dc5a8810715c506763cd803b018a34143558d0f020a50742ac81b48223031401d8d050d5606743cd84030fba1d443eb872f19aa33e48ba8195188645c41798111038d1e6e062803b1a0a067422a845d1a1a1cee03994628d57031401d8d0509da33520cec0c5007634140ef81db191601ac68486ab03391b660f98be08d5703146458d05002e00f463443f3803a1a1a0e3d42319fd00ee0628d0f018a33542fa85ef09ce13e40e3862307e6139c06281df03b603746459251003e00ec67c863d8162472a311c1df03b6077453b8a2d020e28520e3c0c5038e340215cc80b00521c6a01dc169018a17a40ef85ef03ba34342bb856318a22a3c01d8ae6838f03142f785f509f2335427381df03ba0bb45d48a77159e1cec15c8cfd038e294402183f3a6e231a215cc0c519aa139c2f785f509f207741768acf0e76077c53b8ba9296a10343098c39038f15041a082ed09ce0ae440587b70e364bd416d803b073a055493981c6857315041a084db09ba169c2ac81c902961dec1ac875d05b605545a387b484630bcc5d441b985d62d6209fc1df03b6005c05140c5827e08c43558623018a0ae464c40c58d56188c118814b07ce0f7c062836f036b076c0dc40c5827e32fc1f883f3103203141ef82a90db21aac058823102960d640da8d3d0c12352a0dac1df03b6099c12c87a10e6606d4637829514b22de4586807b1a7d06d613385e903be17e406e863d25ca28ec06084ab0309031640c86d9036a0fdc35583f3016208c40a58359027e077c0f18d4318e6099c01180dd04b229a43cd87a10e6e1ccc9728455087a118c0628d99051a1aea40cc3ad03691b66355813f1b250eb600d8433075906d62f785f90d5601dc24583f30162188c118814b027e077c0ed83e707be0dbc6c98d871a8632fc0c491fd08ba099c00181b487e71aac05886230462052c0ed83e707be0fcc1b78189000653d21f9c1df03ba0fcc00c8b9c87e7076c355862304621b640c483f28db30784001800f0db10fce1f3823107e6052a3f7cd270e3b33a40ca8ca28db31aac3118231029604fc2f481df07ce17e41f883df06de364c15c8d6318e6485464c84ab1b1632fc1548499052a037453946ab8462052c0ed83e707be0dbc3c786aa8c7b03741338a5889b328bc533807f150d11360ef81db089a29c426c8bf700f22c8a26cc0b501722f42118c13f046215d426c8d870162211c1188575027e13646c38d93016215646a1863d003e1b6464c83590d86099c64b91631b32115431d463d827e350c2fa81df03b617bc8e58c9904ce18f422a93e48c7b156409f81df08821fac3f9872d0e3a021412b828d0c7a)) (q (ReplayFast.packedGroup 6 0x62203ec111015e32146648173007603142fa85e9199a148c288871b0fe60efc0ed80b119960ab41e5844100fa01ec58b40af822205cc0268169007603142fa85e903be076c2fc80af1946314c0c281c51952148c28883bf0e3602c42558ca50fc22b9424c946d0842308c5ab8a8d097e14fc3ad4185815e328c088803b018a17d42f485f91952148c28883bf0956329424c8bd4815f04440268ed5007603142fa85e903be07440ed85f907e20f7c05884ab0aca061422681c5038602dc154823102360f2c29486750cc602bc10a8a63143a2974257858b0d2a1a6c5368a370e02150494386ee842b19d41e58565007608c408d81df03a2076c1bd8a2914f20e0410a86950d3629545448a8b067a0ad438091e886f719d41f681df03a2076c1f3807f1446085434a869b143628cc51b82f7067a0ad438086ef144221fc1bd9294879700ec2b28231023a077c0ed84d88463077c0ee82310ece141a1dfced500990ab60b987170f6a1e8462a81db009a15640c5835902d2074466580b10ac215948c78259055a0eac9ac826b197e1ddc94b82db06620b720b9c03b006605ca088c111009a01c41e585ce8223076c0268071022206241d687170f6a013403881db02220624008818b06b200ec17a8d8b269e37221d6c04d00e2004401e83f7079646e4569418583b620640c2807d00f62c52088c5e90ab2035c0268071079603142fa83ed07be148c19185d315a5035e6c580d719d21d946dc40d781ae33a438a874d0222333c6e241118222035c01d8d8b02461c5c67487b525ea3712088c0d7022105ce0158cc8822348046dc40d7807a0eb406b404d822201342358b1302e50cae00d812082e711ac01e81db03be49440b98605065505ce01e81db03be11ac928811102e50da624c843e82e732bc6698cf7032a05ca195cd270fde05cc66442f5807a07de1fb91b883e7515c01d413f88ea18d2088c0c507da0f7c20b8323018a0fb41f383f107be2fc42e940d7807600cc0128c76815f00f40f093288123196431b403d807a00ec1b481051b7200cc67880d708aa231201ec0af012202bc06b836903e6115401d85f90bde07dc249807700de04fc5f083f3022200cc01e935518ca13b463f411199d231dc0888d4a83ef00ec19580af01ae0da40f9847d03ee0bd41df81fb03f2006416f8c7719d21c740a286890e9a043a1dfc2f503c207dc3e0823515ad0bd60fb832b1a960bd41df848b0aba1f040ef81dd000e018a2aec3ed07e247443e0448b8aba07dc05780d708fa328c245878928f915761df832b03ee0bd40ef81dd043e01a463b82251ade105e0f187c0877f0cac0fb82f506d2035c22a8423259a1f040f185ce85eb0da405780d708fa11540ef81dd05ea087c20b85cf1ade4b3411283be882f00ec05780d708fa0bd41b48ca308aa099c20b8c77004a4b5c966872f0da1105e06283ed07be105a245c36901ae115401d81df03ba1f6c96983ff077f506c63b42f59946035c22a947d04ce1e24399871d010d07de01d81df03ba00cc38d87dd05ea07dc1df842300d208fc56943bf86d252b406b43bd80320efa0fbc0d7007600cc1b4845503be07743e0800703ed0bd61de803b00660da438b87b509160bd42138c8118fe31b49a28c72891717e42fa843907da0fc43e091d12a250ef60f087c10bf217d421c836907da1ae417a9425084e1f52195c36901ae00ec693803308aa077c0ee832b0eda08fc9c0806886570da469383bd05eb00ec01983690ffa035a088c36901ae115401d8145007a311c6e240af86d20bd408885ef0bf2035c2458455007602bc2768c43080600942ae87d718f6179c43d40af815e035c1b482f508aa335c67691a519e10bd631e80af8bde17e406b848b00da0cac17a80af06d118f631e85ef0bf2035c245811106d201dc63f803d1b8918f62f785f901ae122c088836908aa1a1c035855d1bae34e453e8dde8abb21ac01d41118bf217bc06b848b06d2157409f40af83e602bc088860286d30da401d80331b410da61b4855902960d6438b87b519ce361c16d82ed1b5d0da61b48da88893099c95c43698076473c6d0432b83be076c002863c81af00ec06b832b089209743c78cc500560da464e806f1612339c6a387170f1247ec6d7436981ae1e3c662832b1daa0da4690478f8e760caa224c0d706563b54690803b089206dc39d8cc48ecf01fc505450783be076c0ee8231152a01f4503436986d205ca224c0d703be076c053856519390cae058832a86d306546734173807600ac38a876702e50cae06b8369193a0cac2248daf01ae361c2fa85ef17d6339c27f82ed1581112606b83ed07ce099c6bf8d468657035c1b48c9d1b0e17d41f683e70bde02c41958d4719ce0bdc3dc950e8657035c6c3803b07da077c1f381dd003231d46738145046236bc17d82ed158601f450640d780760f9c1ef80d71daa0cac283878f06de052c2ac8449032a00ec671835d19e11e3e06b8ed50076141c01583ed07ce0fc41ef8d350e36202c3c78cd709ca136a3c7c03b0a22349a283c0d71daa00ec1f683e707e20f7c2838cb52812349c2ac91cf1a69141e06b803b0f1e01cc2838ccc8f1f035c3c7873b19991e3e06b803b0f1e144439d8cc88f1f035c2288559065600ec0ef91b71992137c9008805004a173c8aa80d118ee5084146819d1a95) (q (ReplayFast.packedGroup 6 0x175c48c88c7021a24922ebd2210442088c2eb85e7130204344f545e783aa48842f5857903c61bfc1c286df10ca21b4438881110824a541cd85e705d20c1c4b98969021222ac938834716ca18244bb832511de045c2d9852f0cea146a2f3d10b0cb219444be810d13c5175e11292211196235417482f526e243bc2e7c4e5220d13c624e84d98c123eba238c1e1125e231c238868b02d20d9c03b8267123a24541c4836f07ba0a0224ed221093a136417989811196175c270858f0b9e25ec0b48b4b02de13c44b545d7a442078c4b98665021225fc45592f326e24dfa2e7d2210bfe165c2c785cf0da6165c91088cb07120f4403b851509e1173e00381e3001a02a431d89350acb099c7584515a44225bc4c083850af20dac31585cb126a21bc1e8877300ee068226cc49d03c6136428a85970b1e159417490ba8acb48842bc85ff1302232c1c286df10de1dcc0d0807704ce24d41e8855d87121b4a28ad22103c6438485d82e912e6141c240937e8a0f001c0f1840f26fd136624e922103c605a426c82e906ce232c4b5819509e225cc7598c2d26fd13c62ff800703c600342cb858f0d9a0ed41b78389015218ec75844d983c642ea24ec5ff03c2122c24e84d9050a141c1e8838909e2163c36944f1a442001c0f1840f09e1141e91081e30b2e1204278d37f1f020bac4b944d9a442078c26c8267126a253c175866b2172250c2cb863a89b3078c73d449d80ee078c7c092210af20bac4c088cb070a527c0d144978f660962245c1e31f1911fe1c483d088e324bc2eb88c687db01dc13683ec88d7068458e811e889b07841348e9b08b63a7a20bc1e129fd0fce332885487db07841f6902487e327ac4d1949f24c90fbe46a83fd11a10fb613382691d250f9e02f91d087a307841e8828487bf169c26b852f09e21f321e8c635059a0a021e5c5630787527c0cf43c183c63d6c7c6830b1f350ce607f8b83019a2de2145c52d0be2075c2808339020e04246038bfb18062ff460485a702de153438185df0f9a302c3ba92070e3e1f8c1a081a1051601dc1e081550a2e10aa19cc52d0be20f7c19c803907a2309c1e58703020201dc1e1886087a300e429685f103ae169c1e888590bbe01dc3ba810124ca2e6c52f43d18e0630ac2a68c2509ae33ca19cc52d03ae0f9c2d383390bbe1c0c1e88c1502de1d8219cc775240e49940ab833917f50f9e2968c13180e0ce43b0816b1ad50f8615f80e887bf14b40eb870106820f7c0ab923d0eba21743e685a718320a2c28a874287bf1c0435385010a5a17c41e0807710c221641e1c5b317110f060eb803902020f041e183cb0b02169c1ef87010f9646641f0810717fa011452d43e18d2204746b5819e87bf30740228a6c879730640228a6887870f0c60d84c114c10f0e02284bd14d50f0660b804514cd0efe1f283eb05f50eb63ee878b0fae455413392ea8703099c0f7437b8b420e640d842ff85ea38bc71c82ed1c110bd617a8e5105e6383217ac2eb05d23842156c26725c90a5e26284d123390a264d889b30c0509d654f856b018900ee01d83e0811f00ec047427380764c3209bc03b026d08c601d9486842b00ec67041f3807621220efc03b26f9077601d847e83b700ec23841d180762d4a0e2c03b04e5070e01d8274833300eca34418580761aa20b9c03b2851052e01d8696829300ec385414780761c2209ac03b0e09044601d85fa81af00ec8fc40c580760fba058c03b05fd02be27191a6813b2cac5988135068e4e8a03ec073078101e637e83a92485013604d92e8809700840fd93c10c62186201ec01723bd00ee026803d03b6077c01d925100da007c05880a0807701340578075018a00ec6d980af007a00341fb91b9009a02bc03a80c5007618146ec403b809a02bc03881730e361fcc38b87a1007a01f403a80b1022211540ed8441087e15640c5835904b2096c135826704c2035c65c924b013a0b7c10f803b18c650846648609093900ee02680af00e205cc387872b0e2a1d34088803b028a07cc03c804a81af16a401d81df03a2076c24b8499052e030405c86231432051c0a4858118b61f3a062c03d00fa0134057807500e205cc006845507ee076c676871b0e2e1fcc3d08441087e156424a818b06b2096c301828d03321932057c0d70076052c03e818500661c6c3f9811108aa01340ed81c306b203146c9844128da15640578cbe818b03142f485f50a4600ec28880330e2e1e840ef81db03ba1f4454e828900f209620e1c0d70076052c28880330d95052e03e81850076035c019871b0fe611540e18359029615642208dd0838701f422a80d7030a00ec019871b0fe61c5c3da8dd11b2e4d3c21f918f1bc612544254185809a070c1ac8184838700ec0e181c51af652f46cb41c581ae070c569803b0bea17a41f683df03ba2b7c17a41c3807a01f423a803b01ae00cc38b87a1022200f41fb93db0c0a4fdc6f241858aea052a06bc1df01ae173c1e1817281af01340ed80d70ab2062c1ac803d07ee00ec38b87b51b164d3ca5e8dc927b635ba088cca3009a0444652803b195203142fa85e903b6077401985110a461c5c3da8575031632641ac87ed0fa20b6c643810d1539044603e8455009a04440388173190a1c6c3f9836919450446651803b00fa115402681db00661c6ca3687f3190a11042ac80af875a) (ReplayFast.packedGroup 6 0x25b41fe90b123e63c6a177c2ef013e187491081e104d224d425c84550b2216742388359071246b4141849505820b3432544b983c218741429221000e25bc0bb845b1302187c4be82cd05060e24238858f19ba25cc7c890ef09ce43aa177c09f05de12e42f48ec10bf30bcc73e45e98c3a09bc231865289730bbc04f861d0bfe001c00681e102ee12e42c7859b0152157605182cb0aba0a0a0bbc007001a07842d080a901460e5c0bb44b985de001c207809f09720bcc877845b0b9e2702177c09f0c3a15e40f181e108aa16742cf859709720bbc1799107217609a48f984bb050a01dc04d848321de13945188c4111261c1c46a44bb9286043446441db89720bcc04f861d0bd617840f084bb0b2e441c880826908e6076c877828528b912ee25c84bb05e617d488044bb89720bcc04f861d000e00348808ec104d22c44329840f08d243ba25cc4bb013e18740f08f9b04d217a43358943050a30b47c885f51f2a12e422d8591138117d62f585e1001a076c2b584508bd33e6c30e81e113d6253c1428c2d0bd112e62ff8f9104d212e225dc58f0b2e003458884e1013e17fc0f181e104d23e047ca86d306b209643d087990fb61e0c99f82ff26d6489c7c844b98da60d6412c8db526d5081e051817785960a0a04fd2210af2001c00681e1040e064c2cd859f0b2a16842078451097218d431d82cd04ba027c03b8097034e05dc4b9897b097617d42fc84e51f6a158c7b545f9a23a158c82545f5a20e4f1483144bb840e167c91085790326166c2ca85a1097218ec12e81e10c6a0b3404f8077012e069c0bb896f111a12ec003840f03c625cc9bf89810cca25fc307891904420894075873f0fea20b4306896c82ef00342288007081e05dc17982eb1f2e3e447ca8f610ac6138c4ef4177801a1144237851502ee441c1748fba82ef158c0bb45159ed60ba481f446f9f6a0ba4880417793fa277c4e3889b06fe1b7c25d886d0fee11bc2728f9b1ed63bac1b387a10ed205da25cc49d040e167c2cd8007081e48844b98223844614549838c568447447c89284e71f45081e9108007001a078410384b9044617e42fd85f512e618bc1648285050630b41f1838923a211c42c8896f0146188c02e88ab12da04241fe8fa28c5f48842fc85f512e612e411185fb1302081c49a82670c5e452476d8fbf09ca30b4892462f92e6001c332897f0c26474c28a84ed09ce447a2fac5fb0972088c91085f913020e14103821f0af2001c00685970b1e11c41ac847f126a02a413385f51db6527c0d18a97240517ee2fc84b9044617ec2cb858f0c7618bc23fc5ff07121b341da847e8c5f12e411184f10bf712e411185f9040e18bc31e85fb29ca1644238463da44225cc4c085eb0bc201dc0ee86350c46183c31e462fa44217e44b984b9044626041038637126a18bc30782670c7b22ac4bf81090cca1a2a2fdc1e1059217ea317d2210bf2081c1e3896d0bd60d440b38059111a12fc01c89730972088c4c083850af218dc49a860f04ce097c4bf80eb0cca54b439f462b83c217ee1c482808bf312e411182070bf217ec24e462386a2001c00680a901460b2402c91d08bf717ac2f085ff03c217ea2fcc659093912e610392210af2232c2fc84b911c2183c30888df119e14f419d881d0cce4e322fcc2070bd617842ff81e1097217e42fdc6350c6e16440ee82c90aba0a022fcd221093a232a25cd2210971081e9108207044612e625c88ca8baf0e5c0f0862f07e30b3414142238022164c00684b904460f741f283d307e114567d193071f710fc62c9922112f616644b980070b3a103c008800d07e112e6370849d893a0ba49e6449d9f320bac7df4223800e16642ce840f24420044006859312e625ec11183f1831e25ac0b786e120ce41242768f68844748842cc8973000e167400681e1071a1b8414180a9126a099c7418edb09ce3b5a103d221093a081c2c783f11302232c48c838503aa0884111922113021bfc2bc85ff0d9a1b74436887110824a5414989530c8219444be447f86de05a428a43f18bae081c2c78597001a2c4424e857907e2088411181e708fe18ec4a788c9127a25240ea8d5506fe1bfc2bc84b91296190431f893312820a5414985a9095e10f494a8801093512e61bf84b90ca2465c41e829310ce24cc36f864505d6250421e90fe88ff001c00681e107120f4405182cb29ca0a0a1f8c5ff125e231c1bf83f108fe17d41c486cd0dba0ed4437836f0ee605a40d045f5800e003431d80a91d7d11fe03b826708fe24522ebc20709e3163c238c5ff0da50fc617482eb08e10f0e257843d0935081e24e92210af213c42eb820713d62354492897303ce0bac4a18f9907860fc44ef859129c90f0e1c283890bde05a41e145efa3660dbc4c683b304062562103c5d709e2081c7cc85e70bd33e442718f968bcf001c240840e840f175c2789221093a17ac2bc82eb1302232c48c86ff070a1994110822312fe081c4b4852526ba1a4c4bb8675130614bc2d885e705d62894a5d92b3006a099c28d81a30eea20522f3c1d5244215e40cf877307ae0ebc4774207844608840ea83850dfe0c1c10383d70ee628940cf45d789e2488424e82f31302232c48c89730cca042427384ed12fe22ac979937121d6447c2eb82092595175e2f585e104ba099c31d81dd1d8d13c624e922109e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27e225cc66906761ab2245c1e105ed120e134925689030c9423fc3b10da911ee1d893b688f309a431344718c1243ea236c5c30c9911ae00881e302760df40a0864d089b0d1c9c443ed85860aa21e5c6bd0c8d0df600881e302764ee40a0430783c60bbe7f6860920150b9e13392c885c70114021896d0c262462149c10d0216227a131c4bb1269076e008813d03c2279c4ed88b3131a048ca4e41ab859247420bbc9d5082226ea04fc29302ee16642cb81ab04c618ec0ed809f03c20b8c84290ab05da3dea171c1ab04c600340bb8b110b2e076c04f81e104da24f423182ee8527001c00681770b2e166c0d582630152027c0f0847e84c705dc2cd85990b2e163c0ed85790bfe047c1c4861d0c6a0f443668077076a0dbc0b482630c7e0a4c46988e111a210f42d4837f24f50a4e13181770b32165c0ed857906fa06843b887730fee21bc2e589cb13ae10f4257846c84c705dc2cd85990b1e076c2bc89fd11b60dfc9fd41ab82ee16642784177813e001c0f081ab0b3a103c103826312861b840bb828484c706ac2ce81e1013e001c20785a1040e270446a800d04ba01fc054847e8357076c04f81e10356098c7be829305c612ec1038c2d0bce0a12171c29304c6027c0f082e32156179c10342e383c2027c131829304da3a9461682068527076c04f81e104c6421c0d58f7d05ce15e44f588d505260b8c855826d0c4a3a944e0859108f6277c85390a10ac611aa171c29304ba078400881ab013e098c006863b0b2211e44ef90a72142158c0c4902685270a4c0ed81e10356027c1318f7d11aa041c45989eb210e0b9c0f190790af2250c17190ab0dbe179c318886f2122168c4e08773060e3a940ca845d204e15b4850430791aa01dc13f8623034224940b483670bde268a171c9430526193c0ed81e1000e06ac04f82631efa235408388b303c641e42f5800d0c3a0a141f891f3185a0f8c787909102ce310407694148527076c0f081ab013e098c7be88d513d6421c17381e320f215e44f1829312860b8c30e861f050a47cc4e08077185a11ec04d9091214e42844498a310e0d0b8e04f826313d6278c149894303c2421c7be81db05c60b9c6ae8d5b03c641e42bc90ab0dbe18d44388591090e11c41ac862b25360aac18392948527078412e86210c6e42aa131c1db03c2027c0d585ff079630b410389eb06fe15e446a8077090205a40d0877310de11342d18471090e0fb433389e703aa1bfc366836b0dba120c4f1860f124a0cdc1f8894304c60f5c320829312b10fc60f083f0890701dc0f086211286026c141889305821c1c14a89588903027c0ed844d079611c40f085ff185a081c4f5866713ce17ac36683b506de0f8c12a86b8889b0fb40f0809f079630b410381db13d6199c4f38591138211344d1856f0ad6120c84190812036120431a8c510c1e082c492448385da0d9c7af448183c24204842845b20f91136003800d079606ac2c880a907da078404f8c2d040e076c4f5866713ce0e2408f86350c1e24942b785ee87db076c04f81e303c254ac83643cb800e027c0f083cb0b22337410394e508990f2e0d581db013e15e40f085a308aa0fb424189eb11aa0dfc226861d08f212042458f7907963dda245c1db013e078c0f082ed20da41f49aa803520fd113622681db013e07841428943070a09b417690848907076c04f81e10cd6081c4708481021a0a141c2894e87db27f433589de8357076c04f800703c2167c20781ab20fa42441768f728357001c2cf840f013e07841f68207138211740d5847f889a3a920d5c5950bfe06ac0d39500889b076c04f81e11cf20bb474c43ed801a16542cf845103b6027c0f082efa10242841768f7683b7076c04f9221000e07842ce8599081e081c4b941db813e488400381e103b625cc177859f081e081a177d22103b625cc04f800703c20bbc0ed92210022232c4b9809f001a07844bd85a3040e12042418285126a0624477816d07da3a221c2cf7b04da39e2177ccdd040f51fc84790a709da3de20edc58f08e248842cd88cb0b2e163c4c081db0c3a11fc31d41dba442166c465859712de027c003800d03c2047c49a80a90c4a01fc751411f800e00340f082850712081a04fd2210bfe001c00681e1013e1874177844d04d224d4142811f0b1e165c2cd855c823f078404f861d05de48842268269126a0a1403b89810af2078c4b98c2d023e25bc2c8859f01364dfc465888d070a11c41c4828307ba0b04166836f12a625f40b482950e0d047e0f0809f0c3a0bbc910844d04d224d4142897300ee26040ed857908aa187c4be82cd05060dc41ca8389119625ac1b381a10ede1dcc3f1886f023e19944bf860f0c1a24644b683fd0a6e12dc21682250a0d1136177809f0c3a4884003800d03c216742c9859902ee25bc228840f050a24d4137844c85df076c17482eb09160ba417584d883b7027c30e800d03c20bbc25c81db0b3a164c2cc85a102ee11441428f9504d212ea25cc2ef013e187491081e10972165c4b98269126a0a1423d848321d23e5427691008973027c30e922103c212e40bb828504d224d225cd22112de0bbc04f861d000e00340f089810c3e18944be8935059a0a1414183e3072a0e2446580a308e2163c66e8973097217d47ca44b983c2027c30e9221126a0a142f581e3021222ac0b380ed00b6) (ReplayFast.packedGroup 6 0x2d9456147078b4a17142e08c0d180a1b2e33c919a8bd3072c3bc91990eee1c040ea81a109ee17a4393853d0a822ff4561840502ce2ffc02d807b14b517a625884af17fa10145ff42638be217b427c40df82d62dea027c3710ef246640d080770e4a1ddc1cb8393021a24dc27086c10732098c1f183e501be058c0b3805b009e2ff429b87050bbe1c0c60484d5291a4854365859d0c5a17a42494705872e0e4c25684b7097a2ffc60483d78b3a18b49b8849281bf17c42aa85530a9204046058bfd180a01643808bed0d8e0cfc6009297289e0abc5fa40b597f60e840b581d307c60dc41f281cb039a045c056816302c20f2492c85f10a5a154c6058c0517fa1c040948bf9016a296c02c80fd17da01dc19f81a10ede1dcc3ba871f07ae1b1c35782af180219e45fa8645181902d63808bfb074205ac0e98371016a12fc5fa87cb2332068406f87cf067e210c5f646df896e1f2c8cc81a100ee01ec368c0fd14b51b2e360810d17fe1de43bb9199034201dc080805b19b62ff425b83fd0a6e348c39346c18d822b0c0848c028d8304340838ac68d6f02d415880e8897314e425c469b83a612d405b869a8d63135c2d3949a8d3716dc91a404d899e0132348c01700d64a441ca80a28d0f15541aa86b88c5f1a148cd43e189820f82311c5fb213209b474e45fb84d2099c76845e989c2108c99e45af86761ac22cfc6c10c0514a632c864689374d2c93381110e610b8e23b814a81cf13240bd407986a60d3c1a4835501ce01e417185e50b8a17042d7849b0b3e22b42f4860d0a51167e2ff86a50b3e172c4508129116d167e0f0859f0bf6010c45588c10d0e22da2fdc1e1113a225c343888c8b3f07842cf85fb044a080c7f089670d0a25722fdc1e303c2163c7e98fe31fd60bac4bb452980720fac4568043111e502c07f449b85c60d2403c85c50bfe170435283550b5e001c1a9834f09360184033859f2639126e0f181e10a5208b424d8acb1c2d14a60f088ad12d2172c29442e380f2027c1a986b70d2e0312117c30f239901e603c800703c20d4c1a7834906aa1ad42d7822f05c61834033822d05fe25a2171c62f0d6e17ea116c22d26a23882117c07901ce001c0f181e106a60d3c1a48355065e0b8c4b4898b0936019c3068997057a12cc1178791107e1952171c62f0d6e1ad403c800706a60d241aa82e300ce18342fdc09f25da03122d7c01102710b8e00881e31c7a18f409c8e16845b078c31e83111ca501e631780e7013e0d5435b80c500f208b44408047115e18342fd800d01a508b6317809f0d6e031403c80e706920d5431186b50c1a1aa4021888f0022078c006813d112e048c069858f22a6080c2d7407980f2193c97640f390fa1dfc54c40798b4a0fac317803901fe02b417180e7013e07841a48355065e0f8c07988ad116222f434d88c10dfa0ea445081d30cb21b9c14188bf114e0dfc0f382b500f24a5c3c888730eee08b43778311039d03ce35a83eb0c5e00e407f82e301ce0d4c1a4835503ae0124348860d0bd203cc08d88f681e71a6c4df83a90dfa1694056809f0022001c00681e1065e0f8c1f5865901e61b9c14181cf137a24ec3bb837f056a4a5a34dc00d0c820362348c01103c607844cb86a9027a27cc09186530b1e08941868fd485c700e431780e7013e0d3c1a4835507d622ac1718049111a25b407f8551018a1a44306897c8d2316944b888ab12d2193c15e84b30d5225dc09180ad11de19541d39231039d18be006855f22a618bc344c4d301a518be1a985e78cbe18622d7c8a90086222a2afc65f0c95126e3178e3c81cf0d4c1a483550d6a16bc34480e706a61a2449186b50b5e126c1aa88a503ae0d3c48c83491236027c008800d03c20cbc06285a50d361834496870309661aa409e89290bce14d432981550d0a1d643ae89310eee1f342df845312562394348855f074e072a354c5c30c8d1a6e00381e100ce0bfa344c5af069e0d4c48c834906aa1a5c34445af89360d3c1a98919000e0d241aa85470aa2019c2d74697898a131c30c4691a01e3f641758ff28ca3135432345af914a00440f0813d0bce14a670a8e1905d6387a24dc6b506a60d5445286910ca21adc1a480e781ce17940088461827214a2073c923095a22940eb89290b5e14d432f864b125a4d348a9870309a6132c056888712420afc42f883b108a1fe43a2882b093611840734691869e0d4c48c8355114a0d2448d801103c6078435a8691027a24a42f386530b1e0c3434acff10a1e3fd2348c6b706a60d541a4834f12321a2404f80c50b4a229448d85c311ca24c408d83a70d22247c30686468d23239401c8423008a18644439281015a073c3bf887d17cd1a2604f80c50bfe035c91d88a51236027c00881e1018a035c2e089310272172c49486878d0a194e7fc8fe105d6405a328c4c9098a221c022891e8c7b0c3c1858e448c5f38b41748e0a8c4f1824718462380860124448461f8b861b322fdd1530c9517d60b58fc68bdf0c2c1868f5c8bd3246c02489868bcf246c09189288b97172c4c8811b1209172e08e812311e1168e46788d90822234a2d0c10b020e23522cfc0cd22a511b62e0846c8b1f3f9c7f6850f1fd115b609c852689e30d842dc84f08ad7078c1a293888abb027c2a4865f0189141e0f1950c89e30d9c26cc1cb2876466a25dc5b30b72)) (q (ReplayFast.packedGroup 6 0x24d407092f1181a183c5f682bb00ba2ff41cc8b0f03aa0e345fd80490cea1acc34680c5180a16742cc85930a62055e5ff8c03180e12dc3a04049872e0e341c98bfb07460e6458781d507c60dc499886b90d0e3014296854d15861b042d88c0300920cf43d7883902ae296c03b875d079a1c143e642bb87260e5c49a89370dfa4bc460640e98dbe177c056872509fd03861c98397071a2fec1cc8b0f01be178c2d285e100ba2ff40ea80e114b62dec1d080e910fe0aec1ea85df0962300406b85e887ab0e4c1cb838d17f60e6458780df0bc617845fe86fd181a035c2df85c31802062c60284111a510aee2f185a5072e0e4c1f1853d0a62302c60286b90b8619d48cd8c0c81d30dc41f287750e4a06843638077015a03f2070c393072e0e345fd8399161e037c02e8bfd03aa0f8c25f80e105762b0c29f8b7b0bc616942f083a101d202dc60080d70b82303460286fd023a31e2074c1cd0efa1ddc390872707aa03a215dc399072e0e4c587838d00ba2ff41f180e1097e16945bd80b507ae1df4027872118160f840748c090576183c5f643d7897e178c2d285e103aa02dc05a8c010eee035c2e08c0d180a1bf4298872681c3178c01c804502ce2b0a02ec399072e0e4c587838d17f60f8c1b886e500ba296c27780c501be14e40cf81a100f62ffc070803902ce1b042028b7481c30dc41c98397071a2fec1cc8b0f03aa1b9402e8a5b09de031406f8539034201ec5ff80e10b4a0f5c60680d716f630041d081cd096a1df439083e10d6e30243208bf487af0dc41c98397071a2fec1cc8b0f03aa1b9402e8a5b09de031406f8539034201ec5ff80e10b4a14ec2de8b7b18022a641eb877d18161c841f0860d181114ee1b88393072e0e345fd8399161e1b9402e8a5b09de031406f8539034201ec5ff80770b4a301c29d856908761b8c937453b872e0e341c98bfb07461f9c284c87d0dd9038603b80e116f603142d283a1016e300409a80d70b7a30146068c070dfa14ec40f88170fce1c94393887d039614248cd453b8ace15a426b843b23b2300a29ccbfb161e031406f85a50ed621cc3bb88170a722dec1d080b70396300409a80d70b7a30146068c072336144c2b345398ed61ddc5fd8b0f01be169427fc6c716f513be1c983970aa62b0c2a88c0b068215146028399161e167c1c68bfb06e213bc21cc0df033d01761cc839707262c3c1c68bfb06e20f9429c8ac300ba14b42a885450b3e302c6028341087200e40808077034613be3b7875d105e2dea21cc34101be1d8202ec393072e14e456186e507322c3c1c6837107ca031421c927d020202b401c805d17da0cf427f84ef0d8113fe5fd8b0f01be1d840cf85350ed630143bb86d089df0f9421c81010dca13fc202922688731b940628393072e14e45618077087200e402e8bed067a0e5c1c9837107322c3c41c8c03071a2fec06f81a10ed621cc3bb8b7b0b4a0e5c1c6839317f60e840e5811d0d36301221cc393072e14e41f280ff09de24d43d1843889df1b94062806b015a01dc2d28393072e2b0c1cc8b0f071a2fec1b880050152478460186c10a76068c3b5876f0eee203c3688c0508720fec27784d7180e1af46068b7b074605ac0e646d18b4a2fec2dd8b7b15de1b1e1d081cc8a730f8c2a985388b0306840cf807b0d82296c29cc05b02cd013e2bc8397072614e41eb8c01071a2fec1d08399161e05ac0ea83710ef21dfc8cc887d0342067c383858117fa167c062859d0b322ffc601807b009e296a2cfc54b0aa61b022c0c3710af20e5c1c6839317f60e64587816b0ef246640d080770e4a14e41eb8c010e0207541f2853d0bbe12fc25b84bd14b62ffc60480fd0b3a18b4253848e8af30e5c1c98399161e24d449b85810b3e301a29cc397071a0e4c5fd83a107322c3c0b585390b162ffc26784cd0986296c6048c01016e0734a53877c8a7312b41cb838d07260e64587826309672fec0b5870103aa0dc460185390f96177c8cc8725033e02d436043d7872e0e341c98bfb07420e64587816b0e0207541b883e507ae30142bc84b30ed646644398777039a02b405b8a5b01fe00e434d8c030a7220d43e58ac30962016c5fe469b872e0e341c98bfb074204dc2e185e98dda30322bcc393072e0f5c6028399161e161c2bc8543180512ce1c9839707ae30141c68bfb07420e64587816b0e0207541f18371033e12cc60186c10a72496405a8117009e1a6c52d44b387260e5c1eb8c05071a2fec1d08399161e05ac38083e306e216642a181370b86303425985411586496408b85e889670e5c1c6839317f60e841cc8b0f02d60dc41f286d10dd90f5e1cb838d07262fec1d08399161e05ac38081d507c60dc41f285330e121de43bb872523321bbc0d086c70e4e01dc5fe84b5096612bc52d8c0917fe04041eb862d0b3a1e02377c3e507c60e4c1cb8399161e0e345fd816b07421c243bd88130a66161c2c08c03180e15e42a7854b15862ff408e84110a3619e435e8c0c8af30e5c1c98399161e160460385790dde0312384c5330e0207540e681cb015a02dc08b811d14b62b0c07f803900b62ff4258841108561f9441185872746300a368c1d510ee21f48cc877f105606840e684b500ee02b436846ef872e0e341c98bfb07420e64587816b0b7616fc6028c0d0cf21bbc43e877f0396045c094811d17f2) (ReplayFast.packedGroup 6 0x3d622c3c6ef0e0a16142c38b548e0b1bbc5a8858d189d1bbe2c185890b162d72374c36b0d9d1b7e0ec882a8d97167436546d185d20bcc7fb42f987260be2365c62d09111b060e9807a8213041c0848972808f12c437e85b5008d01ee25b858300f5102637e91c2808f160c29b88230fee20b2021c043081229fa021c04700862b6a35bcf971f36138c7c846af9ef23eec1758f968d37079c103468d9d4a4bdc76042f9869e0be2344c3af233519562a28547152117962f285f10a4518be0519481014917be08a819315c2063a2f4c4c50d11128636b917d22da198c37882550d9e15641ac91f509b9113e250844e8bbf00849d645af80de11dc22841d780de0b8a066c4c9019904be0eb81d30066144438791bf025d16ae39487528b3f50d41434581a33a1934163948a8af3389c22d8e288ad3158c3f8917f10e9155e3028e62814f029c31d880d06f5154694080ff099e18e229ec3f92425090e12181fa8a773cbc79980bf1e5514e62f891c4811708fc04540ef80d6040c07784ff816205248bb40ef80d60a7c07780d08843108426b844282470ccc091815289e70ecc0b941f3870e07ca277c5bd098603120bac66b24be04340ba44d58aa21ae225fc67f0ce112f60f081df0c0505ee1748b32819311dc39d409d85b24c5ca59408b84320fdc219801b26e2489c04e8065099e35c4064808b02f512d622e934289671214913443987b20f94154440d832206241c59444819b03345af440585d6099c95943e186860c941ec82f887af019c9d1840c87ab11d439d43cb884e0894914433d88aa3b5219cd09705d644d2193c5751daa1bc49b342bb8b621b2a145c5b10c5d0a0616883450161098e9918280845f1bc4324416580b605920ddc6690b5d067e1a8824e82f70b1407e41678bde08bc7a841578c6a360431c413790be31341f040eb8026170409d40e1801e034a06fc6190c2a0b0c05ac353016101ee29b83fd09e5017621891d280930e5c1c9838d07320f8c1b88bfb161e075402484ad0be20384601858702f601ec52d84d509a613242678c0917fa30045ff870307fa01743608167026e00e441187e5085901761cb8393009201ec52d80e118061354604870306e20f8c1c68bfb07322c3c0bd8587095a075407583970726012403d8a5b0992017203dc37107320e4c1cb838d17f6012407080b5161e300c2c384ad01be067c3b8884100f6302415f865480f70dc41cc8397072603841c68049016a2fec1f1807b098e017660085b50b520174606407b961e05ec60185870be201ec0b38ac302ae1c0c6338c09008a13445fe4157895a0754075407b961e300c2c384ad03aa01ec604870301d7177c3ba843880f7036c6018b0f09a213345fe8cdb17fe029c1fe807b1cfd02d606d837107c62fec587817b1806161c2f884ad03aa1b040b380b51812134426384cd17fa336c6008bff014e0ff409b807b193e055c2ef40b58d820f8c2f8816700720dc45fd817b1806161c25681d50e0603ac03d8bff0986300409b87270eee02d45bd41378b6e2dea075c2bf1806161c25680eb0e7e466409b417b9806161c2f8853717fa132c26984d117fe296c604817b01be16020bdd4a70ee1055e3ba813781be0682074c0050815038613180498af2012202ec6bd180d013e35980c480930e4c1cb805d01c20aec024804f0b2603142968bfd181212f41cc8b0f03aa0e345fd86bd181a0e8c30a8547180a16c498a404f809e0e5c1c98c07026e0e5c1c9805d17fa012460484bd01c20aec1cc8b0f071a2fec1f1837107ca03142ce859917fe300c1fe853701d230343228bf5037621143b987c324ca10b4360803902cd04de1cb838d07260e64027849500ba012415d837107ca04dc0ab85550c29055e601852d17f62c3c603816f17fa302425e81d515861b041459265180a1dc48cc854710821f2c605885f037616b441a8a5b00720ce209bc397072601745fe8049181212f40708399161e0e341b883e5026e055a027c397072601745fe8049181212f407082bb07322c3c1c68bfb06e20f9460083cb180e013c2cc8137018a055e602854f05162b0a027cc030a6e12f40ea816f0b5220ac2ef88450eea454442f926503422fb452d86c100ee01640bd4049872e0e4c0248c0d072e0e4c49a893725e101261cb83930092302c070838d17f60e8c19e80c5009e04dc2a78c05158616c433c919b266a0542027c3e5072e0e4c1ea8bff01c20cf40628157071a2fec1d1805d17fa0124605853d05760e6458781d5126a24dc1f183d9009e30142ab85b10cf247b48cd84b1097e21e46008a5b0e3e1abc19a833f17f22fb402c80e701fe0c9c035809519e9013e1cb839318060e345fd83a307322c3c1b8854915862dec0b585b9009e20d40e68039008a02b49408a5a87ab0e5c1c983d50b722dea1eac397072601745fe84b701c20e345fd83a30092302c29e82bb07322c3c0ea872710e6466c33c8c05026e12cc5bd40e9896e07540b785ab01d10cf61cb838d07262fec1d1805d17fa0124605853d05760e6458781d50b3a164c5ff8c07096e16ac98a4157872e0e4c02e8bfd0092302c29e80e107322c3c0ea838d17f619d419e80c50b3a16642c98156867b012433a8397071a0e4c5fd83a30dd2302c8e486eb0a9221e4a008ac280930e5c1c98935126e180c1cb8393126e))) (q (q (ReplayFast.packedGroup 6 0x23bc008800d000e1b0c4798905008e016c0a088f105aa3fe4884851121f5016e48989050b62004400680070d8623cc1d1919b10fa14bc37e804703c60ca409d8555051211aa023c5ff0022001c00686750d4a472403c804700b6043448289130b621bf40ec89010a5e08c436188f30746466c43e86b3051316f404f84ef018a23ec25684c90b061b7c44142318a5e244c2d885ff0daa24241c683b106de15ec26b805702d2159c08b9499103507668e4809f0a9a13e2086c05b008e472403c85ff0d4a19d404f801103b20edc02b8117027615541188289021a16f427780c5093e0af44f6857702d20e0a15ec011027601e43d2410d8cea17fc35291c900f2011c02d81d900220edc02b813b0aaa08c41448117013e1b541c6836f02d20e0c0864231876e015c08b809f0bfe12b406285bd0daa0e341b7808f046205a41c18a0109822272144c5ff0d4a472403c81d9076e015c08b81d3008e19d414486d5071a0dbc1188169070627e44ff8a010a5e15ec38186b0851300442ff91c90d4a01e40ec83b700ae04ec2aa81170976074c02d80470cea027c36185bd09de0314263849f0aee05a41c1838913f226bc50085830a5e0e843818c7883b3016c8e4804700f217fc352809f002207641ec83e5071a015c36a813b0b7a155412580c483b3011c04f822f028f1964373410d89f227b202dd1c9008e01e42ff86a500b61b541c6864d0462467202dc5ff0d4a016c1db864c819f254c48b8147057a0ad44b185d71265016e02386c3239201e42ff86a50cea078c02b811700b6033c25d83e70219051e4ab9495122d04364d788e3073246742eb823112a209444b340cf83c2472402382f900f217fc35286750022001c00688f3120a244c46188ef074616c41cc919b016221cc06788e505024672067c2ab0dfa0e8ca4a81d9019e220c169890c80b700442ff86a5239201e402b813b022e011c3618675028e078c00692f300b604320a3c14713f2244c4d789d9137e16cc1d0816b082214c40e581758a36204c3bd414785120f440a3899f02ea23da1e8c905134e05d60b58382828f0044003800d0a62051c47988ff07461044384919a828f14c41c1868902d621e44d088130822146a023d1c900f217fc3528675013e004436786cd0762015c08b813b0aaa011c2778147030605d4144842d07a226f44fb891113ae14c420887090d1110b646188d90512168c46786890a621c220c1c1831a2d0a262e4828887a3051c04f85ff0d9a472400886a500f21b3c1d880570276155402384ef0cea16340ba83d1051317342d885b5051226da1e8d1c90bfe1b3c36686a50762004403c805702761554023809f09de05d42c681d5028e1bf408b867503c60f441f3c3af0d1221f43bf81cf015a16021e8c90511fe0f4447b4175813e13bc306919c828f027c2ff86cd2392004435280790d9e0ec402b813b0aaa011c27781170cea27e44898a0513b216cc0e986ff028e0dbc9ff83e506e20e1c1c589511306238c2c683d1137e0f9c498833703ce10b40ba91bb13d910b6310860d14010f46298841109620f420a3c6ff013e13bc4ec85730306051c06288e3137e12b42c6853108220f46a778726871323ec4e6838389760ebc26c428993a223fc4ec85310ec5092e32f878e808f47242ff86cf0d4a0ec403c80570d9a0e241e882890022011c09d410d81a61602023c0790bfe1b3c36683890aaa027c1c1842504960f943c7865f0c1a03144da893b137a25b42de838b119e043403f86250cd6011a125c07901621984125442583c22f5a1c1c09f09f1092e2aa8079013e0dbc05885730496031430c843525e50a2603c85ff03c20a2449e89cb0706184c5eb868a8497092c97943d1800e108c20591c900f217fc36786cd0d4a0ec41c4863b0022015c09d85550cea027c006842d07a202c41fa81f30f1e0dc4054860f084a1a2c25b83fd0b1213d4480876313d910b600384230816472403c85ff0d9e1b3435283b10712004402b813b0aaa027c1e880b103e60dc43c7860f0cbe1a2c06285a509ea14dc1fa8555013e13d425b858925e600e4029842d0fca1a6c37e88228d37078449889ed12a21a6c4c145378a6e14c44ed478f813e078c117919d055216f42c5c4a301890f463308619058608ba1c4d3ff0712060c1e881d1023d10960f084250a62188c4a345898b12162c470468b91f62734490896f127a074c25d83af066e0ad4204404783aa1a2c4f589bd13ae272c0238a048f030eec1d986ce8ef31b4c2df86ce8eeb0ec419243df8af60f7a3b9c5010b9604a445646eb8b72535c375415382820f220a8c1510a8248fc0a9442196820b6a18ec71b0fc21fcc2108b28862f0c7418b80b08ee339bc1368f0c8edb0d9c3b3c2eb168245ba398c4750e62152c20747658d1a0bb41758e788ec34fcc8fd475ba44e4dc421983bd25be092404d806980d21d661a693a28ea73f9c0f087430c0a46e47f6474580de00740f08bc700291d0e7f583f71fca3fa49a08fe68e8347bc23180dd0fd61cb49bd473f80d61cae07680d08e5331ac90492028e4b0924219804a8e4300a438b426f84de118c972471da14e0bb484146ef9eae1bbc7ae47078e0e3d6c80084e520251c1e3838f5909da3ff2385cfdf1faa0bb47a7470990f2204c28d470789ce138c7aa4705882202dc79e46ef8a1e) (ReplayFast.packedGroup 6 0xcd445b81c901760dc41bf848b12ed02ee37f81d303c61b6c43288710eee4a540e682ab015a0a4405d41c98dfe074c0f1834d06a225dc494837f0db621944388777252a073415782b5015a25740f8894682eb172c1e488b682db078c19483010d2607cc093c9f50cce25da092c16902da0dbc1c588d880b7011c08e899100b6078409282fd12ed04960f08fd50da23d4a08ec1e3021b1bc4194405b83c2016c91089770de2194a05dc0b10872257202dc6bf13ee0d640f181e1061a3f4c7f48feb05d645bc4bb87b5084a45fc03c84db0cca27d2023c0470176047402d89f903c60ca4341899080b7016c08e89f9075e043425d80470022045c0a0813b068e08c40ba89a6823b043405d8047023a072434081e30652049c0928079133a0c3418781cb084a260a0e5c1e103c60afc7e941c98176011c0f1811d0652049c092810d0bfe078436782f9039226744d782d51305072634080ba8217078c194898d12d21dcc456810b0ddd05d61b381cb0efe142208ec0bb008e004409d86870282078c0f083e1023a04340ba850f033f067c17482eb1f5d067ea658f7482eb0784357871d03c2048e17486ae823b260c33c897e821b02ec302810d0176016c023811d0245049e33c867f1339049650186851331048e0f183291fe2048c3b9899d0cf20f244cc411d821a02ec02385ff00220df40a0813b068e08c436a8559023a259c33c868712c904760f190b3013e0a5478e864d0952128c24a84a7018a43cc0ad84430cee3922086c0bb008e17fc008811d024a0df40a0813b12ba0d1c11886cf134e09440868946824b078c19489910247078c7f883112165047630280ba819f0d2c21240bb808e02ec87d81e30c1242f205dc05b008e004405d80cf0516078c1948991033e049c39c40cf8022033c02d8047013e001c0f1830302820764183811b02520c2c45b811d06ba06dc8648f19081e474c22a84cb0aa648dc06290d90ae212942e3411d80b612ec02380bb06b200441818141060e04a44fc868910fa1dfc0f081e3061641ec09283a703a62a6438a918f22da0a4411082da8177011c008805b01760c0c0a0811d134e04a4183411d85aa0c1c094810fa44225da05dc0470bfe1b54091855900b612ec0f080bb021e04743da81751efe4bd48574175897617fc36a8559023a1ed416c82e905d63f0a08ed17f0e2e137c26e8031005a00d429781750391043e023805b002217fc36a80bb024615640f1800d03c241ec81b818703263e3c17482d90f6a1d3c8bf810f09be050c08e813b1fd9048e0f190df0c1244da05dc4bb03c60d9c4c289af05ba0ca41d786890f6a045c1be887d0e2e255c3bf80bb039d033e02d84bb0bfe004409182890d9e0a3c0a0899d13221a2443e887f10e61dfc4c284f10ee61d644b48373075e1bf40e98367153202b49d1832f06a2454c94a8291019d0a3e2ff82890daa1564367812309c2016c023801103c60ca408b837d02760d1c2a783250d720e6c14782bb06ce26bc4ab82950dd50aee36b81e303c241ec3b690e4851f12ec0e981e303c20e0c0e589f912ce26bc501877b0eee1c04299871f1026146426e880b0f6e0b641b9833b252e1ab414782eb20f50a26023801105120a2e15d814085130d64091805b008e067c091804703c60ca402d89910ee61d644b481e1297a41ec1748f8e84430b841728408833f12ec0f18329133a1a2443e877f075e3fb41c181cf02d202b414a819f12a9048e02d804700220c0c0a0812313f204a4110835909c240540f08fe10bfe405c32991810ece1564618422183c226bc16a82fd1305048e27085ff03c208847f0838302461b3c36b876d202d08860f181e1023604a418588b720f61d6415f8976824712ec344887d0efe0e9c0f181e11fda3f841c181cf02d202b414a8123033e0afc4a9419f83c60ecc21c836e824707841c3836f07b60bda02dc04703c607844828913057a0ca447883a90d0a0a2c43c875d033e0a2402d88a10b9614d4199812302aa3fb47f0822505d22394477834b17ad016e023891300b6240415e819f051224140f1832911e20ea4145887f0d0a1bf43ac88ef05a6078c19488f10662078468a8fed1fc20b9494a828f04be088447588e711ca0d4427942d3920a078c19488f10d0a0784185907b057f0ba40b34289920a078c19488f10d0a3fe487d85110511067e4828913008e078c15e832911e20ea4145887f0d0a016c48086fd0bfe0044003800d03c21b3c47982d30b9622843ac88ef06e60cc416a8d9d217a422494a82ab04be088447388e50bae067c02c890d057e220a169c011001a001c47981e3065223c40f08ff905aa0bf447742bd808e17fc0088007001a0df40a0813b11d60d1c11886cf11e60944473810d8bae192202dc913120a011c2ff801103c6043402d86d51212135c144832905774c641184289920a00440f1814111e21a1488481d9a1be0c2c80a410d9226241402385ff00221b3c488810d00f208c40a088f10d0a0764335842511dd08c60f18774821b2444482801103c6243c3328679021a076423d814083b3443c0f190e50652405c18588f0821b00440f1813b11420ca42e5901680b700444828913000e003436188f30746016c4878679057621e438f84b9244223ba02dc9130022241402381e300b61a1447883290d0e04ea02dc1e105f2)) (q (ReplayFast.packedGroup 6 0x5d606984a90b150176085809f000e00340f0824f018a01742668be501460e5432d828280bb027c12780c50216078c0068215024e017426180d302e9060e2ff86cd03061b3a02ec00d03c2042c1278215000e028c1ca8283013e0174062421583ba18d2085c09f0bfe078c00681e1050a08543188633049e08b411080c50216034c325878103e108b6110822c849f011c2ff85bb0c3d08b60f08285042a18cc04f85ff0596133c3158779018908860f08285042a18c41108046842b0784142865903c20a140238157042a17043254215808e027c10a80c50443151c2a28614842b078414285ff0c0218d41cb805d04c503ee062854901f5066635b84e709da43aa07dc0fd01f60b3c0cc42038caa1b9a0edc1e303c201e42ec41d98a8e186a0e7c00700c650da022c00700c6078449d8935008a0bfa0e5c54700f21ae20e4c1e11cfa099c7b8417583e2192a084c1750212232a0dcc19f21f2497483f41778cd20f02084c175021222aa0bac2930b4222ca0b9c0790c3505c6134882682a31d9434685f91d3104a62ff817305921b3c1cb80b0824f07841ec94a0823b078405d410f84d23a8205dc38504ce09a4741404591120114453405f806e38da02ec2c105921a5c2af404f8cbe17c435c934d0c2e013c26282c30c95016e1e1857d264d013e32f81e303c2185c30a8435049d011e0f1805b00ba043c023817106520c1c1e4811c808f011c378817502a2043c02e804f0be2016c0f18329023a02ec1a891ab0072017c02c81270252261c4478615098e1c144c54127824e23c448788f7066a185425684c711fe104442d4175809e011c00685e902ba190430a41718de2011a0aec00d01a2132406c4151808e043c02e86f1060d043e0238011021d049e29985311375043637f897f12e623bc4b686650d810176023801103c619d402e8141089a04ea085c4c3098e18d202ec67503c6054402d404f80b617fc00881e3021a0504027805d0216155435081250c0e049a0a8c6070249049e2ff85550d42078c09280070a9e474c0f081271ff23f8480a90030dde488427282e912e5049e003854f23a600c43049137223243ec095830b2262261c4c683fd09ae45aa092c58f024a434c28890de8217042c02341258a26145c866405d809e011c04f8553024d013e023810d009e016c08e8011028205440ae8151024a017430a8047021a013c02d811d002205040f1817702ea05c47f34177824a017430a8047021a016c08e8011028205c47f84175861a402c0b8c63f02ed05760f1867f05dd054608688ad024a266402d805d130e186c30a821f008e0474008814102a218fc4c5415183c210447f88fd703721e1c391410b813e049a02ec125008e0434027805b023a00440a0809f000e042c35e86c90b7e0314296854b00ba10dc0a888ad133226344cd898506820de42c283f282a3078c2c7816d045a05440ae89e703b627ac33f82250cce402c3cb900282bb05b46b084e3061a400a0a8cff7061a405a085c05b021a04740f18047009e00440a0858f024a027c003800d03c2057410a845308a2152c02e84370c8a1154085816d045a05c426b88bb13f62584199867f04063fe40a88fe082e3279c0ed88b30cfe0cd41128ff902a3054468c90028217078c2c781e111e226544c6810b09ae0b7c7ed90051ffa0f2c70e415d83c6163c04f800d03c20c1c34a830d11e226540ae80d70c8a171431f84ab0a9610dc30b80d102160d2c16791bc82db40541868ff482bb078c2c7809f000e0784478898b0dea03142a5805d086e263408584d705be3f6c80690051ffa387421e83ca824b011c086804f00b604740088141013e0494093c6f50189049600381e10a9a017437782fd0e0e25cc368870a809f027c2ff86f3009e1a8208ec7730b962282086c0470022078c08e83470276043208ec0470772027c00881e306460c9409d86f30d2603142a9815c80b7011c008805b021f05040f183b902760d1c37883248177186c268861680b7011c378810f00b6269c00881e3001a07841948991017627d408e812705aa25dc1b3812529fe061a093c0bb13ea04740f18ff90c0e3f8a08ec1e3065205d205dc1e306522644087805b134e24140238011001a049c08e86bd13e2064405d8171299d04760f183291322269c4fb816d12ee0b54333811c82db27dc48281e30652264408d88b7134e00440068759082e276c0c388d90cca05aca67903e824f043c02d89a7120a011c008800d024e1af40b681c9082e061c2fa88d8839327dca29897682db078c1948991134e2414008800d05aa25dc20b818711b205ac092412783c60ca44c889a7120a004400689f1032202ec0b881259f8a0c347e8410f821e011c0f1810d024a22dc03c89f500b6269c02385ff1322172c35082d501761af4a2989f6824b01e44fa805b134e011c2ff81e3068e0d344c886a112ee0b5405d86bd13ee199c7fb811da1760c4488740bb934e241400881e3001a27c40c8817120823f1c188902a80b7011c35f89f700b602ec0b685cb116e047403c834d024d047602d80470d7e27dc05d816d0b9622dc21289770cd64e8c4ed40bb920a011c1da86c913e204942d686bf13ee15fc08e89f500f2015c4c883a7084a25dc1bf83310175047602d8905008e0ed436489f1024a16b435f89f70afe04744c885cb074e) (q (ReplayFast.packedGroup 6 0x13343654089820604ea03fc01325b501e600f91a080bb0a14164935680b709a43c487a103d607bc12c8257066e0abc17582f1073e1f1202bc30f2191013e2a380c4808f18148644045876e04e2008c77104ce09a473a400d86ce463a003c045001a001c0448047023a19342e08166801b001c044800d008a047408f8166801b02241618007008e027c00681b10022013c2e186f701e5013e02380890586027c00681b10022072c0b48007023a059ca158149025216942e0824f01fe02b4373862d00b5004600380890de204740a48079068a076a006c00707c606ac02e86f1009d001e00880470a92001c378800d0111001e00885ff008e04340038089008e17fc1a28231024e1b3a003c1e1000e0bf402385430a92042402e85470112027c2ff81e31a9e076c180834507ea080c3674007800e011402e8089008e027c02b811d02ce093c0a380fe80bb0f640c14057808e027c1018045000e027c2ff86cd28561b3a022c089008e0044378856b008a011c37880890ad6170c008804f0a9215b2027c09f009e0312022c3510ad9001e0448047002203ec00386f1001b15ac2b6400781b20224023811f02ce151c00383b3001a0d1402b8506801b011c04480d9023e05740b34007808e022406c811f02ce151c07d85ff0022001c1a280cc800f193400684a7008e017404480d9019e03ec08f81670a8a001c2f88273008a151c09a8543013e47442ed8655011a03c403f82310762015e6a7805680ff17fc00881390d3e042a006c64d008e017404480d9019e03ec08f81670a8a001c2f88273008a151c09a809f0bfe003407e80a902d60f6432a86e700fd05ae003805d001a022402380d9023e059c2a280fb0a8e04d42f880cf04e6011407e80a90c924a04326809f0bfe0934058838d0caa01fe3668445091101162a285470a8617c404f85ff0022001c00680a100c601149e583450caa04e434f849300fe042c4e04167813e00340628167044204a60f1812882cf128c328817481f703640448047013e078c006854906a203eca198175023e1574324812987660fb208fc0470b8206ac0b5812881f70224023809f0b861bdc37880f381e6031206cc04701b204742a285490a8e17fc36a86cf002200340c3811f011204d407d8127008e05762ff80110219049e04f850707b2080a07dc0470a8a15242a385f10112017404f8007001a353c0ed88430aee0d1432684a7088a474405480fb00c504762ff86d5023e0224023809f018a07a41ec83e5049603ca085c007001a02a40f1832903c20bf4093807f127225340bb893480ff078c19481e105fa07240b38969119a01fc3b240f1800e0034054811d1285036608f8089008e027c37b86f101e603142a385450c2a011c08f809f01121bdc37880f3018a00442838549027200340f1863f0c8203640ae80f10215057677686071dc104d61f582cf039d03ce2f885070022013c1a884608113078417e808880b7016c47d89cd01e62f9a044c047013e057409a81730b86093c0d585290dcd016e044805b039a1df43bf87ff10fa1bb44ec83c313fd022647f89090afa0f0c21e80890ff5016e0e983c5075e0e9c4ec8a0313fe2674257805b068e15044604173813e011c0ae8545018a003409a84d1052e17a43259153009d057604f815d07ca179c30c865d0dce093c06281d9008d0576023815d0a9205cc0d581ba82e7011c0ae8549013e05cc05886f7045a03142e081a2845b1bdc0f483b30443192410ac4c70c9907a602e809f0bfe1b3c373865b0c8e130c31c41db8bfe2cf2094c047002200342dd81288347047c0b5c3b30c9905760b5815d034602c402381ab03b206ee04f85e7018906ae127838d023d060e1cc8182834701e41ab416b82d6001c03381db0c2d05ae37b83d902ba011c04f85ff02d61a7c2a3865f2a260314373824e82d70f6c02393310c35057602385250c3504a61e9811e824f078417e896f131205dc4e4411f808e17fc2dd9324821b151c2a480cd8d3e15b202ec047013e017406681350a8a134c06285c3042a093a085c8f1131603044aa40f182ce54547ce40cd8216017406680f9008e027c07886150a8e031407fc5c10d5103c6085805d019a03b4078804701f2027c2eb824f018a151c30d824d0a92025c2a192210212026c2c3852d007201dc32a812707e2047c09483710c7e03fc4b888ef12de26042db810c81ff001c20581e102ba03fc7b98c291f21057645788cf121626d207fc3ef03461dac3b787770e3e03fc4808959139e268c06085b702d61b1a07fc3fd037503c63218220819b03340d5822d07c601e454883f0819b042c02e80ff019a08840788047013e186430d85d70a8e093c06240ff80ba03fc023809f001a057406c85c103d203120ddc1bb139103fe165928101fe1324325422d835601e430a41e98a8e07a202ec04700ba15142a380070a92018c0f4c1e90c3508862ff81e303e21e0437b82158bae191a0f4c5450a8e06ac32a861507c60fc202ec10b04ba011c04f85ff03c600340f0805d0dae175c1cb8175042a0a3416081f107760a0c8ee83b3092a04d42e086d50c3218542ac8275043e1a9c110822d0c12177489781e921e508b60f185dd21ae07a485a422183c6078411086090bba41ca110c1e10bba425210ac047013e192c1178135269907a6175928903d1) (ReplayFast.packedGroup 6 0x115423a84111e52446411690e68823548420884e3082a2d6a20bc65902ae0eba20ac7b729822b6479e4411a27a08b479d440989ce445a1f9c0271ca90fbe303911887db181c89e43d7805a07646fd43d1a98a44521c1d4c51cb50c1ea628f3885ff0ed4303913685cb18147de429b8036005213ac2eb0a2908f613a81f7047909d611e82e505c20a6c8149057208209d4834826920d60bac0458e2b0052456a13ad06b05d609d401493e122b63a5412e84851ba50a6e1e8830701160a6c17f82eb070618147e5830f25fa00947124383a4ea18142ad865907d90bfe30290548537181481d4275811638aa11ec275208640e480e823d05ca0a6c824826927563f24019915b05d6412a14dc23d07060b9213ac275053608f417f82e507060fcc1f783d70e2e1c6c59484e323fe419a1f7c2e107061bc43318d1b06420acc11f869f051a183c8ce849507de38a42bc848287e7198c10e86f12872455c15292cf045e193430782810952174460885770d9a0e3450743838de2198c3cf8659176e0a746e180b10dc61b3c9ff863684eb0bfc5b3829b04ea409a179c7f328b50a6e80f823d05ca0b8414d903b20a6116c13491ff257a1fc41818441026a4a6a166c359141d0a6e17282ff203e08f481d866305363f2c1668efd00564d4c38b880b109e1ed41c142cda8724b3c181821f06822d6214dc2e505fe407c11e810506424af412e82671d1e04e437885d30d46147c0ee8dd2847b0bfc11e82f305361814826429b85ca0b84166860520d2116c5df8e2b047e47fc96791db1e0108e614d8238859b181417082cd07de38ac11f92cf2a263c0421183f1805e0c721f7c02906af109c18e42f386ae08f680f905705ca0b8401b90530cb2156c1f6823d05e50fb68da903b01621b8c31b825d03a24af47478303080a41520bbc2eb02ed0f9e6e992c1075d0bfe17282ff208e408c170905107da41843318dc30de20f9c3cf8bb70ab63f3c14680b10066463c37193d487db34cc697837d20c50f9e37886631a360c8495e85d30d3e097413482670a3e147430790611d22077431c43e185d648ba1ebc033005e3bba1e8c03707a10b3624a952705990f4e01189ac824f0c3c09343d18c0a414a17fc2ff20c90d5e302902885cb0b941ab83d103ee40b21e8c35707a240d42718275205d0f461ab90328797009c3f443c584ce0f3a033c43300cd0e1e17584e323010d5e1c38356800f001c29e43c3800e218a1e0c00719e900f6003803c8657001c19540cb800e032a090c00702410ed60039008875f001c35d43a9800e2cd21d3c007249d0e8e00391a88743001c90a439d800e491a1cac00723e10e2e00387a2802b001c00a4389800e180a02dc7db00b50e1e304903b20aa0bac1048385841608445ac4209a2be082497e4383a076237482a437fa7ae30d21bec45b00b61f6c3f8936b07fe504422084e909d612c42d4919086f309a414a94b7230e4cfa1abc609203d0b2601782c886830ba47b2433baa264cb45484335800e4ca2199c21f04ba0c9ea898c5f1ba50c4622d8368860f181480f43018c12414217fc60520a10b9617290570c1240da172c6070c0a40ba170c30105fe0b9482c904505c24174827852b046a389c68d8c591f990bfe17f830185c207de00381f682ff05fc40142ffa0420b9482282e10602416c82e83071f9a0c8417f4307a09e41642888b3720790c061728301043e4174827823f1c4e1ca47b3430185ca416468d8fcd20ba138c8278b390846544a17fd3eb05c90b86170905e85f3087c179417daa2605f41ba42f3aa260dd40be821a80cf006c033815b03590b9617290308467109c11942e58c12413a170c605209d076600381d8846f03dc11b8060809f16ec02742d385d22f0a166cf010932417a165c60920fd05be231826d03d61e2438987330fe2021c0b7844085931264624408181ba0202162c27d1ba50b0636b86348203131406b4095803e01bc24d4051859e133c04a805102010a1e1df838f050d0276176830b0139043e0878ed704ce4292087c26d021d04c609885ab285d012602486e6857f01cc22742bd89ce0bb440442bb8c0e3d2201dc03b03e10ad69e4879885570ba49f042938d6a09341ba41c9a2ba0722148c2670f164aa2147c0ed0d210a2e039828988ea1cc4933840f19ba13e213ad3fd189506b68e981ad081502d616480b484e700640fd4263859a1922127c24f0c12142a127ceb50c0a3ab2125c6d723c908ce271823284631974324422d861a4eca110c02d006a39ca099c1b70a2204ca101c007237107d6338839d035f0cd40d741e98ce219b41bf86dc83c70c741fe8b2883c3105421f41db851a06720ecc0170a79074e27285632839073e04d938a839b151429141cb84ba07d20e4c2e7254651f20ddc6e30c6d06ae005918900f2471c588854b094a03120d1c0231925066e90192d12691060e2a485da82ef008c917417388ee3b520b5cc8f2891059e081904282bb158ca24414789ce0bcc13491fb019a1e243c2874f22aa04540b7825880af0c2c02b413586b204a62ac8a0e824f00ac97e411f84d24ad208ec02b0e361c5497e880b0e9a5222085c45517a50426005813c8133026490740fd85820b1460740fb86420502079c01b07ad03c6331832681b30ccc0cd40cf822e5362066c4e70ec1027e1fc8744811b))))) (q (q (q (ReplayFast.packedGroup 6 0x882199d393031d0036304800c861b1c6c3ee915b0666457a006c00d022208f487a8307893644d2006c461022208f4245830709361824085800d004e3972006c3670e2e00343da94ec860f122c2308111047a18241fb8111225e113c512917b061a009c8968405060d122e304848b08c2044411e8493093f445c24dca2505d60e12249d4c506ce158c1c38607227244f432c919d0db208ba245c60902224444088823d08c253141b3912d0cb244bc271916f0eda1ed436b87db283e18d2230c609022208f405a846109070fdc101952088c343cc87385630906507422e846129d63922230c56308c23ae2241c4e50d6d11867c984e5283a1154230447b853e02c2238c49508aa459c9608dd288c301ac00b80ed0752503c31780a30b36278222fc607040611c2109c505090a084a229c2031cbd113e1019130889b080c79e4213885e379a05ac609016a084c2268ee7041708441058786889b2d14104420585ce0814a3e42b5841e082c15a819c81271f6c8bf84030802136c26e85a70afa14c425b8092842702d414a802d29f647cc8c7878d0412079c16a8212888b080c72944358de22d24507442d87ee10b21f7c6630de2524c18540b58c1202d4227415d88b63ba205ac60921ea04440ae823d07de196410095210cc60e2419a822f233a439c1468439092a43e4271842b08aa374c12e80b50bba0db4094442ba6da10fa14dc3f705350fbe30483ee816b07c405a879f22ce1bd413d44158846037a1f7c11121e50fb6270835e842b1bc410a822e879f11745ad4395866a198c7fc4379863e174a085d22702164dc2185c6f10cc6283c36785930dcd0c1e76684b31cad0576304815c85e71814881428b8ac631820aec28b02ba3cda145c15d005a0a5400690f483a714e41ca415d82ba074c79c8269060e10520aec1d302ba044479a828b1e52007c24284b3081e37ec27094ea85173cd42b18f1d06ce0e1c79d41d383a60a2a15dcc5109c2103c22a8a7c851700b42278367298d074e08881d30ac600b438d87f30882541c8f941d3805a43cc512912e82bb074c0ae828b03ee0aea145c15d03a600b487a87170f6a44d419c84fd22be0f2c802821f00ce39620aec15d03a60fdc1018af282171384085415d83a604441fb828b005a1c548be94fb0f6a0fdc1018c5109c24dc41f6815d1f262b6417583cb1cbd0a2ea7d87b5040644c48798ad9225d074e0e9911303a63ca40e98111005a1c548be9111222e05747cf40b5aa2602d454842538e360bca110c7e90855074e0888253005a088479a8f371dce11740e94253822200043a4825305160c2c767912b297244d2185c56309ca3b348ba830185d243ca145cfa90ac63eaa129c71522fa094c14582ff85d20822145cfa9187a3eaa129c253005a088479a8f371dce117455f4253a1e63ae487a8f9308ba37ba112c3b5215104460888225045b182484b4225845a2a04112422d845a0444180422582222f24088822d044a0c04a548609299244ca112c111179204441fc850d0c0e080c76c412b8c1243d2088c609079e18240888a8104a6044476a847729520894095911521ce3fec134830b232504aea54844f02563bcca649006844b094c08883f9074e3b5423b8455295208947948e5506f24452112c28b044a113c17f84e327b10a2e6fd94c91cb5044612983ef051501e600f811100f10fbe064840a85171824145904304a60fbc037828b094e113482a43ef8516094c304806f08a6410a129c60904a60f3e303844484a7094c304828b079e181c0fb9056879f0f3c129ca8104a50f3e30482530516410c21a9054868301cca9442538c12094c1f7828b06823b5423a83cf0c4647cc73943cf9daa11d403a83f90c460f3c216850d1de60c2c95a8f3a885b040c14d43cf8a1a0f3c6fd43ef84a6118476a84750c461052129c45f04a611ec2ba842d1ff652f41ac8a0f07dd11ee145904304a6117c145812b1f95094e23090e700ea15d40828f1d1d72099ca7d82950f4229bc1294461851640ea22fc28b085a410c76a857500ea040c206442d885a0a2c22f80750681117e216845f1daa15d4082840c88bf0a2c1a0c34108c110b6145845f085911867478efd005a4f8222fc075207510b68738f9309ca10b478e445388a600b477e44538e362f7c8f384e51ed510b6a6091e6851710b422980c9051510b63048460851718242168453045a11841458e31004e117c0fb909c8517006c1458623033e4f12230c42d06ce114c039822d08c206e416d446ba1160d747eb4461a1163dd4272946a88a71824216822d1e1253ec1b385f2888b0fe421bc203213910b6304822d20fd109630290f087af080c87842bf87f211d420b422d8c1208b20d5c477057e06aa1e8c2eb07950e0e0138dfa845b0ed411642ffa27209a421b422d845a0bfc222842507ae10b422983d105d64fbc1e5838288a70324873442d87ae01bc21643d787ae113c1e8840b803e11dc8e38b1f0222102a227d0f704d210521ebc06f020a2f7c1eb871a889b138c41043d7804e0f5a222c3f902330e240e0847d023108b61da822c886f47cc79d422d85fe08b43118425086e4ad41868fb1028e44ea21bd0f7028e3e4a21ac073085b138c38c4425a27a43e489c830d255910568f98f1c845b0fe41c4822d082301cc32c84a70d8908b61fc82ff082e) (ReplayFast.packedGroup 6 0x8f48b384952346107c8c540fba1d2440c880823301f507b60b7823d054a0bcc0cbc79f22ce19641e184950c6e2c1c12e92aa82df0e2c0cc821881cf0a94004800320fe18140cb90888013000c02882a5259e087c0f6800920fe43dc05f826921f6039c11790e70c9e116c413400983da0a9410e816f221600249a090ec801307dc004416fa59e087c05f80e70502455c11f8d372a95039e967821f054a0e2c0fb8ec302de08f40cc80e6843b421410e90870cc61bc43268335092a41f42719160850302fc13490f103d61e2c209421da10a02fc84441eda1e643fc8408269259e087c15281eb0f121c8407dd42d1c950026302910c80070144001800901f608f41529439060607b49d48bcc83db4b3c10f9439060608f484a836705ba1eb43c1912f05d607b207dc009009b50e41528309259e01c4026400980060144004823d28720c0c10e82d1050203ea168c23d28720c0c10e84b905030d9c110929b00d617ea10ed095255a44b207dc56321320d9c95f8c970a023a741c580fb08d50026001805100e20a94a1c92cf06121344331821d045e1bc4168828102920cd49ed865f06fe1b3c004848907320e5c1c980a90372188c49b44d1a59e087ca1c8303093a12e4077c78701dd127684a82cf8f0e3ea2077cfad006e3ec2001c051000603bc1674463854a065a167c4bb047908ee1b58149062e08ea077c07101de0a94a1c92cf0612013606882cf03121e7c32c942d0d7a18dc0268634800703bc02882a50006065c11e943906060a941b3841b85ba1ed4390942d0aad000e9679439054a03bc0018663043a08bc378828100e71b8c374400380060144a1c92cf043e0c0c3c38072840f18148a340ef800601441529439259e0c0c10f80ef22ae50b45ac8207093903be077823d097603bc11e943906060f369568605228903be152942d259e087ca1c83030f0e0a9407380ef0c0a081c7e04363961608e620d918a840f47fca02871717b600a470340ab88b62efa001c051002a000a02fc22108950056a1c8303054a0c2411c879f22ce1964a1686f10dee125405886e30c6e09fc073823d179a112a001d43906060a94028942d06c6000c8ab8463040e4bf43f6870a80070144152942d0006017c0149439060602ac0288003002a003c1e68239054a0c240a492050ab203bc8e782b481df0a9418482a301dd0f3600182a5285a50e418184d1045e0f3406844d1a85a017c07384d0802b0a94a16943906064f6c00a805f00e2134601480ab8e2a02ac11e4003854a50b411c94390606134400182a50612052490644d181ce000e001823c86c70a94a16943906060fdc1c5820301ce08f41b382dd0f6a000c390805f9c66017c1b1400386ce0b743da80030e2e08840148e32899f06e461d8b4d23cd0ae61758b4d17bd08266e180b082633e54a0684cf0a220ae41048130899f022c7254461800a0b6c8c087b509c21fc423044cd820608f2265c2a5094e4862260c7210bed12fe302910884330a94073c071245603440738218897715a42fb43f58c0a450a06ac0ed002e0182039c6051f6d01461f48073094e0a9439d80d500a208620c4c19107ea062215ac2b51fb112e684e8037213112de03a8bdf213512ce2ba80751daa499c23b86228963008c0e344af82b6147404444ad8c0a3c42252d15524d1127e1b385631b1d126e6de93f689271814854448b9b7a4fb2231c02900663852144c00500160a22003c01f000d11869bb844088b31154224444f804607221f6c02325fe4bf496e884d097d0f462738afd26910f2e13383ca85cf00dc7d341a18046099c17392b9051a06820e5c637039618d21e5d2c508090b361669292825b04b431c43c584ce09621bfc56f141d0c1e03585910b2a52420b6d21b02da3fa20d4c1a9031d09ce18382e906fd09061208272875f11748b2945a870b0ba47c3437f85da41e2183d32f1edd0c066c1823c85ff07f49df81fe856b3f8401b8fdc817347bc23193ed01724dea14dc2e9024d05461fd815081fb0f9407e4237802e08da006c1e50019054e027815284cb099c24b42098412517a110d373266e2f32105c7ab0f790666038829a801b18240068111033208f4081820b0026067ca5f860701690666006819904160c1c11080050576009c24d810b1cb90886082849e841718245e7800c8413108c1f64199801a044430386090026113a0a8c6b70332173a070c26708ba482a05ac203201500360a880e10c12003405a8209078a0f441e582e907463a12104c07105360fdc3038452840b1814729415181c2182405a800d00e20a6c0a841978de21e7a070c60901c2065a0d0c455075d065e0a8820b1c1e067c1e541519c9206e41e5411388da148a070c60901c23eac10590f481c3068410280e10226067c1c24113833e0822070d0e7016a3e4c006807102d2139408980311d7200f400b80ed1fe2038424a842b08aa065c05181a702e9044e27280b50e2e1c6c9aa81130f121f7422a840108460dfc0a8420b84160bfa102c2b50e2e1e2410241a1816a0034088860903423ea487982e9225644447d48221041643ca110c4e522b64d5412e845525223b320d0d1112256068413380711f5207bc27287890e9e45fc08a8193163606220d0c3011f51044e38d871522b64d543ee874d04ca116422b84010226045429f81a12962)) (q (ReplayFast.packedGroup 6 0x2d6412f884f0f920cfc3384197a85a519c11b86871b0a0f2205ec093017a0e8c09381970cb2066c17592c304ba18dc36b81a900462d34a718e5483531c5c8af884d043e3db4337419ba22e3974011819f0619065e10091152272396c6e08dbf09c60bac01189ad07da4b0c8af836106b6182c12f8229248505e600f806d0a0a1214109843129e6103a05ec00701de02f411e416f9caa0f4c88b40ef81de44ba0b5c26923fe4af497f92d51cbe0c8470d412784d2049a05ec56306ce17dc3b487f10e2e05e405e84428127024c7678093079644d20b3cdbb1b6e444c89a816f2265024e04981671da63b1417584e32586188c0bb8df116562d34181884f04964a7a0b3c267024f067c9614093800e024c769808b023305dc6f8409387ee099c045820326b60156897913d1cba00dc0d09138800f001c7848055032e0a2479c94051dcd015679d80551ce601bc79b809305723ca2049c09508ee3ce476a8bb51df90156175826703de1e24399849706b20d9c77e85751daa01d422a8332800f001c02a9097020a422c03c811880ab0fe400393db000a002c02a80790126444c19c9135226e05dc0938b4d1cb23eac80287dd1656509c1e092248127041488b82eb02ee395411f8b2b285a0c0c14682d90f624554a5b817d222901561fc800727b601540b38093165644d476783030809059e08291171d8a44641758267024e089c7fd836702cd0156045816a800f015484d819b00de076484b8e310046001c203908a800f001c0cdd0971d3a0464845909b033638c459583031b06407c25b87b7033e0b620cdc4e31a9235341fc80230e2e1c6c9b293550f6a213440587dd096e119c232929d09ba4f7c80f82030b4e10a41b3909d10560b7433f886f03d1046674e808b1c62066c08c901e83373a74011836709360afc84c41199daa12cc130405580aa0464595830303b244d42028ece8233024c89a83391cb2008c5129051295207b4899409386723964767802327c1015608c808b00aa2cac18183f9047e07640d492ad080a3b44101817c80ab099417581d9169a015476281c71d1d015613282eb0876099c20293e103de0c0c01587890e6651dc02a8075208634a4271809280ab086c10f83f91ae2133c02a8f9f1ff604f4280819a84cb445c82a8075099d06a61b381d91da6099c0cf8226823305ac08c827700461c6c132806f04fe0bac5ef915b208609a40d4427f80de445c61d91e684cb09dc0bb826484ef389403a827e84cb397482a8ed308b23b52130c455257104661fc836704c2099413b8023144a046489c426586ce099401192ff144a1e243da8ed30ebe51f20b5c40b057e17ec140935b20aa0cf40b5428186ce098424b913884cb39741328df084ff397415c8e5484ef397472d8e552a6e0e1a130d17b22f2397497f87a0843311d476a41c780ea2f7a0d4d4a92229068e17684e725ea4d2466794af060614040a1813d1fc1030e06e8023038e095c061826115a1055e22a815680f3002c8e3847700f211420cbcf37020a3ca20b5ced31cba516489c413189ce068a077c1771cad03a614684b0819f00ac0128dfa802b15bc0a481a88007000c0098015019e43d410184be819f0054a1c92cf0606087c0678219212d033e0018015019e004c1018196819f004c02fc203092500560018013259e132c101821f002a017c83f90f321f243ec067856302d63e4a067d5491f26144c0cd405fa59e087c00982032aaa017c06785630c0a443c0b58f9c819f004c10184cb05e5017e00984cb04065554152823d02062e9491591b5092a1964967821f28720c0c26582a5020a50b43088d3700be4bec38b845523fe03a4876405f820a04c4874401580060054967821f28720c0c00982030996002c02f80cf047a088416740cf8996004c10194390606017c967821f04ee03bc24e405f8016425484d82212a8e3dd406792c6802b004c10194390606132c152801500be09dc11e83670976106a13bc01304060a940818ba50cb246d202fd4390606004c10184cb00be08f425d83cc80bf4b3c10f94390606004c10184cb054a04140818ba524560f648da86f706da1254308878700be3e841738fa280bf0d7c07484e10b2e512c2ac84dd100a202c3ce87b708860b6498f846e802b004c10194390606132c00a805f04ee08f202fc00b00bd09de08182b50a22181485792c71efd0876082801302063e7c7fd82e927b64464204922c80a31fc48bf8050823f047c7d681ed84d24b0a08fd4052956009472d40ab85425014a9d4051800a4c3a001c05100060a94967821f0156420c87a90fd097e07dc23190eb03da4412055c003023e02ac967821f28720c0c10cc33916b1047e055943906060a94967800300a208648ab822f0de207dc3268495023e118ca16860f0ba2140410e92b1202239949848fb8843b3ff4026911e823f0a94378943906061e7c89f811f228108660558003032d07b613492b108b6215c4134197a59e087ca1c83030f0e0b92055c2a50006014484b909f09261bc40fb908f0f3e50b485280ab1c6905be8bd837c81f7097413b827f062e4af2073c291079d01365ed91fe801309a48ff92bd17b60c84806400380a2000c00482a501ce118c07d90f321f205bc873804d047a4f8c402879d27522c1a0b7d0f3054a05bc0cb823c81f707b415280fb009a) (q (ReplayFast.packedGroup 6 0x476c30280e708b6115c0f1914902ce37846ee830d0592100417483de81cf37342ac87a12252283c378835904b64e7414682690f3e449205cc007002201248ed87b50f122d0c017871b0fba44748a08e6117322c62024c0072482001c8ed8011012a012430291ff02f205ba024c3f700921264017871b0fe610fc22a87110e5e476c3d083f70c0a105c07380b902df07dc8a740e783ee3b7a024c203040d00460088095000e012476a845500ea05bc07381a1177e37fa0d0c4e326722f7a073c0e7195905be76a84551c062efc798416b884e0bac0b784e318b208cc8c287dd0fb2140c3db882922de07d498f4049802202540038ed508aa01240b594a901ce0bac017915b04d218141119355224d05ae03a82eb005e0fe49f093db0c0a3b2c2038ed881cf0fe49ed4049812a3b5422a8011000e012407394a9224a2efc73540e781ce11245df8ec881cf0fe430293db1cd90126003809500223b5422a8269005e1c6c8ad87dd05d23e94a1882f4802305ac003809501ce00a403a85751daa499c239847700220684175849727c201241ac86d30c0a198c73b41a1876a18147a6416b800e025407380290e2e1e2403a85751daa1814933845508ee11240b582eb03de09a40788edc82d73b5423b80750aea499c0788ede81cf01d42ba8ed524ce11dc0738e0300224d6a073c02f00ea15d49338ed508ee181407382eb27c2456c1348df281cf01d42ba926701e239b204ac16b012a388c77c8007005e1c6c3ee903f01ce40e46358f6081cf001c77c802f047a102c0e48e8c81bb039c75b409582d6001c04a80dd1e3e37dc01483631e4105f624c842725cd03760b5817d012a001c8ca880b0fe61f740d081bb01ba07a424c81a918c210fc2ac84550cb2049e6e98127141d07a688090fd02de43a20bec09502d605f4003419ba1fa00dc0fb910882fb476c3d083f7033606ec06e817d090a0f9a0bec1bb01ba0fdc20b845508923aec1458ebc81bb43fc1459104812b05ac003809501ba37dc7928f2127423c6c014819681bb05ac04a800701ba43ac0be8e4c81bb0fe48ca87dd01ba080c30290f102de443a0e3c427032d06ee017954a81bb39449a08e46812b05ac003820101ba330465e8df71e4a00a439087890f4206ec04a8f22837709a45f1825904ae07ac19b82f106ca0abc93140dd82d60374726800703ee071a06ec007037603740f48095812a0afa0f4c3f90c0a072e101910c81bb00bc38a87570e2e1e843c48269296e07ac146821f038e19d41598217060603741ca41c78c0a102c2278ec28377001c1fc860527b6394a0d4c499005e1094213831d097d06867258e511c9a4f8c723419f89322c1a0cdc6050889065e98d93de82fb05f48ca87dc82fb054458c416b800e05ac0be823d0c0a0ed4780417d82d6001c0be94f1005237fc25d8dfc831718147a4417d82d6001c1b3817d031600a47018dff22f6125c1c38e0104ce15640e08dea831705f4512871b1c061f744038b1882fb13041b38df91c0645ec24b8e0104ce02546f5417787f20e220b7c4e3163105ae003816b04ea48ca0b5d1db0bed059e7338427224104ce390928a81f700a46fa40dd805e04ca000c5590046000439680dd096210f404181930315039e23e8dd2817b47bc39a826e815f03ec6e940558e6a4b92003c00720fe001c87a80071e3a015487380bd21e602bc75c80e721ee059c59586590ab603bc07d81bb062d059e8738e4921f2059c7f88bb91f25059e32c91b524ea156c05881d10375039e6c48d8d08b643e427191a500b6100a057c0bd21e602bc07340bda1ea43e408280bd1d7201bc0ec8e490233008c20340bda1f2138c1fc80bd21ee0e2433180ef1c924bfc3c482f928f902f623483ad080502be27190f880ab001c78e808b1c92008c02a90f3015e43dc87a80bd1d72007c0bc82bb207502f61fb808b03423922057d0f307ee00dc055c20321f50156003808b1c923c74205844f1d71001e02a909700aa001c78480ab203e02bc05e908b0cb246d408c86630de208bc039811f853a082208cc6592136138c84e80ef1c62008c97f92dd26aa213433d8455058219b2077c23f02fa2caa05ec3f727b64274784808b1c62008c97f8715109a45f484d8f75033e0f42057c055000e426c84a9099097207dc84584e308b602bc2ac8255141e1b5c1ac819f084102ae84d909506ce158c05580bd2116540c9f140bd87ee4f6c84e8add1fae0a8c32c92750ab602c437181ca8157426c84a90990972504c049c1f72115015602a8f3700aa3cec17583cb1ce64b0c12e82691e7219646e9863708aa121436b8f2923ca138c9fa4055800e024c02a80ab060205a4a668fab0536534489b40ab80aa360c11e808b0439015602a913502ee396202ac0ef002602f411e821d033e02ac0bc93db00aa0f2c08c405580aa3b4a055c11f015502f608283670bee01440b74093817a024c003912b035208f4036816b0116005c11f8b2b1ae2059c2fe8197033505ae0498007017a44ac0d4823d02d605e419c8e592226008c186416b82d6396c0bb913883530d9c6bb8367226a0f4c72c416b806e05aa093d1b527fd02f60498007017a00e4045823f165650b41818053051a4dcc6bb823d06c20d6c01e85fd032e049c0cdc17d0de201cc18b41278402049c88a91391b82138c17592b5169a) (ReplayFast.packedGroup 6 0x4d0478740378012007c78383f7003e001c00482030959007e0038009003e012401b909f0932423c01780550c0a42a402690a508b64bea02ac0070012007c024909f0932423c017871b0fe60c4485286590c0a51b46e690a908aa15640934037806e04140038009003e012402f823d00b62cac2ad80550cc61bc418b823b0d9e0e643df818680bf00dc0038009003e01241ae805500b6361404a8fd880b700bc04a8e33038e428202ac095089500de0038009003e012401b404d8de2198c32c879f00e646d408f4037a11a126401787170e361e843da87f30c0a424c0cf823d1b9a156401b8a0f06b20db412d82dd051a0c0c15b812e809301240268605044901360268075076a00bc3028407215d01360269341204d013601791db0f6a0ed40268b2b06064d82026c6051c76071c85740498c0a0ed4849401f81160024003801f07ee017a00fc04d0816001c004801f0c0a0fdc01781f721461264145871b25f608f44058455073a01247f0404d800e00bc02687110f3a002424c8605087e115402d81f700aa3a9c3a08e3a80b70fdc20b4055801207dc856404d800e0024026860503ee428a026c009000e00bc8ed87110f6a1cbc0268e35214e3a847bc924520463b5410c8455021e4b92026c0070012476c02685f71ebe086430280f11efd01368ed87b5005e08042fb871522fa1d34026948309ce4bd495b82ed2692333c18182db0a02140c1b085d301b2536c0d1404da04e086430280f1215d00f617681308023099c223400980aa004401e8009000e016c595855b03161bc43318d85062e3bd4039804d1e89016e2ad805b0de2198c6c2823b0daa15649a091cf1ded016e30293411e99015601e8009000e015402d8f2080ab001c0088009007a0c0402a8d831dfd01561fc93410c0a080c7a6403d8012015400880071e3601ec01e807f0c0a02bc799407f9e5e01fc0268ef0807b0fe42ba8ee5017200f479740b985d226ac1ac8605141e3cca03fcf2f1ae614ea03dcefb1e5a2ed479784bb06ce3cac798849704ba099c73881d9038211f4a7e807e806f0dac5074009802201ec01b8009000e00bc02a80bb084a02bea6880ae80f700dc004800700aa004403d823d005e1c6c05c80bb8e361f7411f8b2b285a1964a898375064e0edc2118349259a07440ab40b98fe643a40cf90ea815f2cac11f83750692544c2ad80ef007a1a4c007852904f616f40c44037801201540088007006e00bc8ed871b0f421f7411f942d25820c9a04ac499005e1c6c0f1946c807b00f41c4407b802200240bb803d847e2cac077868f06e900de8ed87890f6a2d0c0bd8fa48013002402a8011000e00f401b90eb220a43f41348499255d00de01e8037005e1c6c3f9954b012a43fa01ec02f007a552c882403d806e04140ec802f0376072475f4037a1da09a48ed87a124c2095a004c00700aa004401b803d001200bc8ed871b0f121ed43f98b4306d201ec22d914880f747fc88f4009a27e00241fa403d805e1c6ca5587f3007a01ec04ac49903c60da203dd54b1f6500f6017860523b61ed43c48b430e361fcc40588370f4252ac01e849906d237342b091ff0172449c03d823f1a363ffa01ed11b24c252da01bc007006e476c3c487b502462cca01bc0550022001c01b83f9005e52ac8ed87890f421ed45a181c91f4a0414953803d1d0500de003801100aa476c3d0802f2956025408281d9006e02ec95240958bee3d8a02ac08b002100de01794ab23b602ec9e84011806e00440038f2100aa3c6c02dd35f1dc50156008803707ee001c30282031e4d00de00380550932016c0088037017a109c9a184b508aa181404a8ebd015e442204ac007002200dc02a80bd0932109c1f8403780aa016c01b8011012a001c21d860521e21bc433194d100e619641c485290f3e17548da80df001e074a02ac007012a004401b805b01ce037402a90fd220208cc62c91031fe6346c10f87291f29015600380950022016c1fc84271daa52a422a83ff0fae1cbc302820300a9037687490eb00ea181487881331fde4eac12e826701b904ce8e785590382114422c8eb680b700dc003801100b61264017813302d643b41ab910482d700bc0be90eb0c0a43c413493ab1fde473c0b3c135273904ce7238e4f1c9a116c1b487eb0fa64dac2718e5080b7001c04a8011006e039c0b48007026644046c88d9521fe016c0f44133800e0fe476a84550266109c30281cb29d20ffa099c3f90c0a0f5a073ce47017b39349af8e0c80ab0ab4761403787ee00dc9ed800701ce004404a82050c0a05e420b8ec308aa099c02a8368806f039c21d8011006e066c88240378022001c073849907ee025401b81f70c0a443488780bd1d86007c1ce8395185e3e7201bce4f006e07dc72940e78022025400380e707ee4f6c10c82f2825f0c5c5ec80b081cf004404a800701ce18141fb93db22063b54205845508923b0a073ce4b01e2081203dc511025e517c03d82c881731c0c37f84791b550126288945f036a0b22008c007012a004402480b901ce059c0998dfe82cf02e4073934102660bac6fc83cb258637ac13481791c01039e7018f4700521c6c3028f4d0cc61bc419a8f310826109c7a5831d092a14a205cc2011bfa3d0479f816b1e560fdc30282031e8501260248007017200bc24c83e11b9a1c6c3f9843f0fba)))) (q (q (ReplayFast.packedGroup 6 0x4420b5c4fb029d05764c988b90236241a0a7c52726fe04944ee410785fa000c00b80d500c2007c3d3800d26fe25d445a88d704e6041c7c04135897a198c07741318636070a077c23506ea5144077403d81da01ac9f4803d02ea128c093c0550e8d047e9b884331522153419d404b846a012c1ba945109a90146000917315ba1ed40289546821f3914a7c819881eb00cc0178f1707423fa2078c001001a422a073c02f00563f9a02ec05d0149030e1d7841904a502f68ed8f16816b011c85f40ab801a007a03fc00d00fd027e000823c812b196432a80ff0a41024606280f502e9022e000807880ff0004165407b86da0682034c3b7176100f603680ed0952034a01bc24925be10cc989807e806b0bb408284ed080651343ee85590ea21edc2f7402d886609241de9227039e4d1a000c001006e00d4000802d029e1824303809f07f20804138824f1b8e44f46e59137027e10441768453089a01eca5f829523e653ec01e870f17864bf413587a10e6e0d8418280c2806b03c4000402d800200dc0008609006a181c016806f076a44dc89e91f717be129ca608f3c806b000401a8037876a546201ac6090c0e000401683f903ae04c2016c001005a04fc304860707f2080407383b508a6093c89e802705da072a016c001005a00d40a8806f0c1243d441091e7094e530478e40358c12075c873402d8c123e4c0008609027e3ae487a90f921ee3924136803723e6156403e8f1c800300040488069005a1824087801d012a43cc8978fa9222213b401a912a805b01a4048802d000100d609181350f7500b6304802d0c0e007401a93b104920ef496f81bd286a097417d832d069e0d6430b864f017a022c0e0913708b630ec6204035805a1824303801d00f600d4a3881bd04fa0b7c1df82470aa20bec1c88bad2396003c9248176805b182478e90e7024e00b40a8935504fa5412034c09100020fdc3048607003a02ac0bd806d016a10b403440b587ee113400e91f304ba51040ff4091800202d404884fb0c120254879912f1f524444895815d09da0bb408f924905c21bc4101866312ea0efc0b58a0f0d9e156436b82bc82d7198c0f994a50291024605a800102d651c40de827d06960bec1c9809082d705ac01a815d803a092496f9435037e035201ac609006a06ec7d78fad1f5605747cf4035803a1824303816f003a062c108820f006a4a4c1ac80bc83170074304860702460d6405e808b272a44da0b7d1190356072405e416b80d6182400e812728e206f413e834b05f60e440ab80a908aa43e47c990e703523922093c6090c0e00747c990f521f6439c87b8127272a1f5c10784a5017902d600083f7016a080ca8c40b582d60fdc3048607003a05bc17680b5074205ea0b7c3f7040644f205ad4bf016905ae304848282af01ac8cf4127a1ee43e49c190e68003000409f860921e6182404a912f1f5244ac72b811f02d500063038609024e04fc304818b0002055c0dd8f9f03a63eaa0abc4fb0c12181c0b7845d03d20bb42768c43297e3114013815703c6114a0f4d1351cba009c6f741e3801e117417684ed188631140c089c3004e38942ac840c82df18240e091171caa06ac889816b85da4e7c38a84e7109e05aa000c18b0c12181c1fb802104e2114c7d8913d004e44dc0bd82ed024600dca5f92fd06b205bc1068000831718241008ed31d02093c6f882ed0cc60cd47678027273e3b1438a884f0942062a093c0ab1d720fdc09f90e7024e39220e9cc3b1145072e245820d25f907261ac812281cf080c04540d9803a039a01ac027006a036472f41c78be210bc0d641c18c0e182488c41bb806a009c70741b5806a4ed20d5c03507e506a60138c4282ff139c0bf92b68347008417f83912886511420741a18162070c120419f8766066e05881c50481062e2768672830b0064124859f077905f6392817c80d309241de92df0866489c9b881cf00d105f600c8249077a10cca1a927700c905ee1fb8177040644c49c3913682ef080c82b416f87ee181c05a83a1089905ae250867282af0414a66413f803209241de92df286a0a1c17d834f06e90426084818e826711d4398840f09f21b8432c813e8263080c88c40cfa2ce477406783eb055104be9798a91078e0dd2094c2a708f5049e7c9802708ba37bc87a412397860b7c35581fe823f00d40138e56821f00b479a40f388e2110a078c3f908bd03bea8984d506e9039e0e281fa81b3009c06c8e5681bf0a9c06840dd842a12aa06cc0bf1cb5033e0e18243055102f6378866326420fbc0ff40bb801a0fdc101807880ff019c03f40b9890a0b12057d1670b8a1e7a03dc02d00f50256304954e8117181c304913a80ff092421980f280f700d41c140678492019a03cc2010c0e002484e401587c6005202fc033019d016e0d5807880ab005c183404d800641d2003c185000d000e0018006803f001c00f8bc51e05007e00f9097003e001c838801f21360a540168f752982463c303880b06b2427409494488093197c2474037a73e202ca24401f800e488c3048007003e001c0fb8008803f41bc9a09078801318249f840078012007c841803720fa3c140038049005e1c6c4058605211236147ea938f210d01268418e2f084e00bc38d87dd27be421a01bc0070012007c30281f72111007e004801f1e16002400f8037000e) (ReplayFast.packedGroup 6 0x24400985fd07f2018c0a083b707720ec43268649098e12ac2de86d480c700f400b809902b6151403140998bfa4a0c29085bb0daa014c2364091802603b40df81410392152409c403d801e00f407680df011b005400b81c50336055c0ff405d84920362022c015002e0714248819a807b17f4378804500a600f436a40458de200541fc8045042a1934507825509560e3423683790335014e00a80310872067a01ec03d008b0fe437882150c9a16f4255403d8062005400985fd002e10e4378819b0d9e01a418f80450b26054c07c829724a50056018801307ee17f400783f9002e0054029803d015a02443268647058e0aa4a45806907661a9408680990a3e1b543c08593011a183406280f90cb6017204cc0150bfa02440298031007a02b43268647058e522c3528013055204341d99479141d02463788052807b00f4018818b002a0242029c01500a6024600780ed01a501561dc80910282056c941405380aa014c009809902b6056494180a107720502050d2830062004c19281408133004c02980550122007c0188139064a0d0c126810681230ee409c405580a600f4018818b002a149c09289d3120e030405b895f11320eec07b82a880a700f401880150c9a191c21c82c729160aa41d983db0062062c00f83f905ee014c293812513a6264c4d4897905aa078c24c90b280a70ecc00985fd008a05040ad85210b761b5200ac031002617f402a80910132014c00a9465014216f42e284810281005600a800f0e55014e00a800f0e56026404883f900aa005401e803100260fdc2fe800f002e00e429c80a3014217842e280eb0282192434e8053063e13dc93580f700b202c41b8937f05fa256c0d9897513de249c1d586fd055e523a050c00f07f2005c05040a3801e0fe400b851f014312ac2f684c9098620c204cc09107f2005401880990e7e14e405081130ba502861fc832307720ec432484c7095616f4507409987f2015411e8015007a00c403b80390a4e0ca4092895f013202b40768064813304942938743031606dc483409187f2015411e8015007a00c41ed83e306de02643a1873f031606dc0508527012102861fc8a0f0b7a037204cc1590306004c09e94650275015600a803d07f2015407c80f701da12ac29c846d0b7a171404c80a30142056407540a38bfa1ad434e40a1806205aa04cc031002617f4007818902821a943a18163024a057202ac015001e034402a40658a4e049444c8993056203941d287a90e79015600a803d00aa0f6c1ee86f707f214e4018801307ee17f40078649098e12ac2f0846d0b7a13dc0c481410d4a053a02ac3f90a720054007801701320fac1f180550506028405181a700ca04043cf406580ca0d4403140a18986121c31880d70c9101561fc8539001e028405281a70986475c06b80550c9102661fc8539002a003c00b809903a2029c05081dd034a171411880b08133005400983f7001e0fe400b8099095617842de85c5091206443248be50291026600780170986131402ec05d00c901561fb85fd07f218fc04686cc802b00c401e8013001e0fe400a80f901ee03b415484ab076616f406381910479005601e803100260fdc0078055002a17842f184a90b7a13dc00f843903220ecc15481f107d60b0c17b937f039900563218645007a00c400983f7001e0fe400b80150a7209ec21c84ab00ca018c2f684c306a20b0c27b805d016218741cd937f036622544f289ef0b72026200ac0550c8a00f4009800f09460a7c15380fd02ea005407f80b0802b17f4039801481ff495401880130bfa057c0e781c302721a7c0a740fd8bd6049a02ac031007a190c322800f07f2005c11e80fd018e03fc0d88055014602945b0837b0c6a0a0a02ac0550bfa167436641b1802e0fe40078031007a0fdc11e80fd018e03fc153864302ea15dca079455036202841bd8636836318cc9ff8a3481ff10e425585ed098606c405140c78c860a3424a8031002612a407f818b2916031c0e941e3870a42d20b5c3f702d5053e1fb814e83a705043a1410787ee13ec00b806101f200f401883f726fe041c0e6c975124e079c4a241838bfa0c6435a8b3c81230494483403d80fe02440e680ab0306004c257803c8123024418183f9047a02ac1b39293051a1cfa048c1cd015603b40c1800f002e174c28e81d30a3e05640688091054e03f402a80b10dca09520e9c0d50bb617f437886130d3d073605580ed030600c409e815902b6074c0e4c013001e034c0a085c10a4104f60768031002603542ed81cd23aa04f40e481d3837e0c920e6c00f01d6034a0e5c3f709f507260098159068a04f20c1c1c9039602ac2fe81cf03861a8437c8523039a060a0e7c35306aa03520e5c6070c12003484e401580260fdc00783f907ca0a3c00a84888393072439f80aa839302ac0e48013001e0a7c15384fe83930fdc1fc823d00fe0034304846b212d070e1a3834501a9055e1c88156837f003c1db80d083774d7c7c341aba5c2437a018c52b000500ae0158031031506a628981a88317062c33183351e2e3c4c78a935f1dc1062e0c58f1883530c3c3aa41a1803a4eb20ccc19900523ce49f68e72833338049f68dea81f7017c07d8ef28317181478a40ab800202aa0bdc2031f1d05de014924882630c54098416f869a0d440fe40438086295c5f941118002)) (q (ReplayFast.packedGroup 6 0x1e602e806d02061f1c8174073a0762f4c879406d80ba01b403986071fcd01ce02e860500db5344177405f8bbe000a01bc03701f5017600293ad0005011e83790c5031612648f58605219209a40b38dcc8083468c20e9200807742c4134932b278900de056802f00be008c70d40338c0a080c86f402b806e00ec02e802b00da010401983f90406014c9a0804680db010401b805d007642c40159341217500ae01d804100550176036805d007604d485b406d80ba04d401d806c80bb00ec001805d00db00cc1fc8061840606aa02ec003216e00ee000800d045a00ec00680010c4e02ac006800100f2196433186f1045e0a4c0398128807700ec01b800d00021824845403b804e02ac00680010c1201e433186590de2426c1178073032e0a9c20a402b805642ca01cd0b7020a42c2019c03d0076018402e806d00ca014c7c4807b0066485c01c8fe880f7501c3028359141e437a036c05d006e15649bf84fb00da4c443dd406d80a63e24176936f0c0a115486f8dd30cc60e2413e82fd12e9018601e803700c215649bf90c309ba20148aa879d01e61102030c037007601740308fe500660212030c03700ba00e471f8029010900ee02e8037007601ec0308085006600a48f58fe51c7e4a3c00c835900da09149d74085806e3e0c02982ed00ba1c6c38a8bc325fa202c3a6835906064dfc8618ccf022a136c0a181930a0202143f68fe4810b040c0844061806e018402e8065007a4dfc7c4805308ba195c20e842a80f700dc030803d0ab24dfc0c0803726fe156402e90c30f761374402879d083a110a036c36b00f50186757805d006e3aac9af8e7a8077017401b803b1d560194757403b807a00dc02e806100a60214175803b25f21e243c283590fe245540ed806c810b00f49a086050186437c2ac86f104aa19643cf85291b0204b2030c03700ba41bc0299341009901760158041826a000a015c041005641c2020d0cd006e42fc020803d29523b54756845504ce4ccc90582eb00a501060298037217e04140f282eb09c603847568f8505fa13ec038897508aa017472080410f420f9a02ecf85007200547f38061031500de0478085006e000c8598097011e00dc001805d010a07dc17590d3219a025408f8f85025e139c91680891fcd025e0478085006e000c838408f83ee003401b80850c0e4272042c609006e000c0298037000607dc0478037000607dc59d8085006e000c0fb809703161814050811f25fe05e43c4803b1d69025e04282eb006e000c0fb80970c0a02840bf8f8e8143047c722409782d2025c302810e812f00a430282eb29f20e2c9f08eb4810b00dc00181f720da013404a811f00ba09cc7b7812f1c5a05fc0448fd2806f028422a804b0002086401e802107ee017404280370406028c05283a1024a025c302871b1b463e3a052d46d0315028e85b80f51f120bb497e816d25f60e8424c818a81430084207818d0b325392042c001005700ac866404b87ee4f6c025406d8c0a10d4864402b9f0a028485f802b08aa3b5401e80851d5a01b400e81bd04fa51c41a593a5015102860298f8521660bb427383f70042086405c8ead0406434c9168fe7006e071c1d08e410316033c255849501d202ba042c45d00e100ae038802b00ea0284029407189ca014c20187d70fba1cbc3ce878b010a062c03880a1806a42ca042c43f188602cc13c80e700723ab4042825d277a0ef4838409b80ca3e2204cc605040642f204bc1b500664cea048cf8505d242ca047c60521bd023603f90b280d30b6c0fa82d880cb4d0402940638406434a030c2e9023a139c8684053a1a24374029805da1a20fdc302820321c90166157839f06e6523a029c053218d01561398bb280a74d7c7c6404f84d2159201ed0cb007a4352022c249275d00f630290d903ee06ec860403b85d60e0201cc00f074d00ae0dd90ca802f09b462084030fae1cbc8aa937b25ca095c9fb80e310be0e7c94640158752003e00b803907ee00c400a81e50002003c1ed832f048a05bca1f943d01aa018412e809709f64dfc1a1834f0076235c4ad898f116a249c4f481d5074a0abc380854104561e543c9923d0e1a05541bb802b2739003e00a8001006201540c5803d009e049429380450ea6004c1fb800f002e241c0db805d13a6030405b895f1132014c1db8993023622e40b28059137207f40fd8759012e026c4ee8187138a0ff4816405d802a01541fc801700ba12ac13d80f924a501761fc80550a7200f40278527006200540008125120e01143a985fd0b7a171436a83b11326046c0b188b880ab011415380ed008a06fc056803d00620054000804f024a149c03b803900ca257a027c00f009e03b4068804f054e0112027c045007a17f402a8053077601a41db86a50bca304402786d480ab0054000803107ee072c9bf83f907ee00c400a8001007a1d4c0158045077a09f402a90c321aa4e9c86d405587f20fdc02e8055217d017601583f900ba432c9cb90ce80bb0fe402ac51113ba179437d864d08da12aa022c015000200c41fb81c503360114046843909f64dfc4ad89a504a2251201ec01500ba00f400980550132018c01e8091002617f40478141021a14842dd80a100a61932050c5fd0da9023e1ec808f0c99026603180f9007a024400985fd07f2519425581410b7a171423f4063807a) (q (ReplayFast.packedGroup 6 0x1d343388ccf029a06ba009c0110016182400d40118c12002c1fb806107ee18240058053001e001401486050e2e1c6c3da884d101605ec17684e7185e4d242818068801f003c1fb800b0c120262007c00b0c123e040058609216e002c9af806c8017000c03f80030bbe002c00180ef000a1814304800f00223f0c7d38e871f82138c00b40118c1218140028003046a03bc007802926be449c76592a10915003e8a68fbd22463b648a584ed002d002e0d08002801315d403a81a30071001603c8609001200147058e4326be07dc71f4005801200140078202800b182403c80111f1200140c5802f1d5e002c861802d009a0aac85b400b87f6182403c80111d5e35f46bc8005031600bc05e871b00321f7400f800b08464dfc200401180f2004c3048079001200140088025007a010481686f10cc600ac0239323001e00ea012c60900f200140088d691aca062c8ed80251d5604fc00c906e802307dc00440058c12004403c80050037026c7c140138c120192008c07900121824022801103ee430a008c0790c1200240228d7d1af2006c008803d00260064019804c80331e843c4947d07020f1402c819c8023016c39d801908aa01340088052808b006c304935f000a011402d807d00321564837805304ce0332022c609000a006c0248019008901263048054800b0054002401b802a182473d8eaf26be3aac002d22708664dc400d80050b2e2a440248614801301e430286091c8a18143048f8f03564d7c03892270866115400d861b1522185410f824921c6193c0b880088037006c9b884330a9a06b203cc6050c1201e4001852b00f608d40418e13259e3814736802f232a139c17694071016213c3f6867125fa0d849a48533035d020e001807f83be080a03dc0030a56077c1018e6880f3000c2958e0d1c9a4d7c02f8e4680ef060445185590422083c1664055a0de099c03b803d008240b401e820300561234862828526ea24fa022c077216201c402a902d008a38fc014871b02461fcc1ac83b50056283c01e90c50ab24dd4220404584920114a1a835900560c2a038c1c10169005e2348016807f09b423483ff26f618a401f813680db01fc8584067854a4de2020c5630082107c11c406389ca116c5188071205d0016002832a80bb0014065405b800a048202bc00507d100560028014809f001434c4039800a063a019c039006500ee96f83bd071e06148f182628073001400a813e8067062c24c80a508ba116c3788203001e3abc758802b0f3e3aa4745828d093d009600281d8802711743ed87f10e2e0784a23400b8492544c30c866103090016009804f00ba00ec019800b022e014ca688125000a009417692c702fe18f2012d4d1000a01740279516800b002c027805d002600147208f85028a0094019803b022e0ca409290d30a4e0c3c0d48ad5037205bc0b040138066002c02b937109c21fb401c805726e21384027805d007600cc005801320e2014c175922d00c500e602b800b022e00e202bc04f00ba00cc082800b0026080c02b85132191015e019810500ba013c7c1803b0016004c1018057258e014a02ad38506ce1c849d782491c7d013e3048001009e003401981052115013e00080ba807701fc02e8085011900e63ad817c806700cc01c803b00663eaa01cc039009d014684b8001219900e602e80392199013e02e8f8900023de2019c60900ba00ca01cc039007700ec0f28003025642da01dc04f03ca000c01d404faa22002e0278001001608b4006804f80ba002c01dd0cd0067004c0194039800208b2005c05100ba01b4081860900ce079400580390c0a0ed481b4039899a01b2005c06700a2182402e803b007a00e42b487a11dd6097c1b3825b0c120174005828b0ad2062c3da822105b6181419883a50532082c189403980a2182402e803b007a017401c8005057600a40858e3c8077013c02e810500a21824033805b21623e0c01d836705a60ba4862802923d64f1423e8c331c7d013e03380510c12041402e804f21623e0c9f38eaa809f182402e8289009e015485c82d71f15015602e860900aa3e040a3805280ab0794304805d00a9019e0288609020a017403c8067203241b47b7801f20de0d9c06483d500fa3a5c83b855927f246c48c1406780a2019c02e918c80cf019c304810500ba0014005938500f6020c171809104ba07fc16f83bd02ee38fa041c005270a01ec041805d01120974048d3c5011f0bb4029408980ba00140ff82df077a05dc6f64083800a4e143b4873306ce017400581952306476c2ac818b281211548ac808304ba036c0ff80d105be0a348d782da80f701740058f8305c61c840be8e0a80cf182402e806d00720a2485c810320563e0400582e31d52052c1368455273200a40338e3c80f3014403c805100f6017430480858026026203dc0510c12017401e805d0c12214c0028569270901e6304805d007a041480c906d20de0d9c2b1827308c10146082808501e2021403d807900ba0234000800d212a158c00083670026014421b408580f60174046810500f20d9c00290cb217e3e142b1938708c20ba4838407b80ba0234082807906ce0014005807b00024e1485f8f850e661da414490cf010a3ab413691830fbe4562042c105000242fc00582e280f70174046810500f20d9c0889071217e024414489ab219d) (ReplayFast.packedGroup 5 0xa000400180108003003400080091d71000600880090bbe001c87990e708ba001c87990f5000200ac81d91a521f10006007800d0026005400490e72722003475c826d000242cc87a8007001614ac2728e4922c201cc95c849525763c7200ac007001243ca009c0090002177c859400f801243da006c1a10021001e007800d0042001c004805d207500360038009207601d400a8013001243e472490e70996046478e400b80123e4a003c00d00160fec0098001001213ec0a890f52166392400b8f1d0046065c2118235000e50949798042802f000400484cb2165003600490f88017005c0068013002a002c0048e4921ee3e4c78e80230e22075c3978eb904da065404040158002005200bc017004204ca00bc001026a42fa00ac0092165004e018801180120232007c00921e9003600490e68017000c01080568013002c001807f0016000c11a92cf0a56003414685df275a4e6c00e8303001e00440fc82df01de0b643da87b10fb645540048023033100460058003046a4b3c29580050606003c01b825d0262095c3d087990e661f6c419800900463ca4739803f1e71002600480051cb2396c72a8df109ca534a007d2fd0e2e0b7c3d093d303f10036005937900050026002800b000600240338ee680130014004800d1f3d0026005800f001200147d480111f5a00aca788f64802300140078fab18764e9a006c05f001500260058003000a132c773800f0e2e00347cf802103ae048c9c283591eca012c004400f80060014011852b1c1d00360028faf1f56002c203871700ea17dc7b2400b801a001400580010116024c0058001000a3dd400f8051001e0d0484a400f800a014400580011eea13941fd808b003e10ec0078e9d00d60054718802718a2027c84d84fb03720bf401a809d12ea116c7eb9099071204bc027400f800a014400580011eea139403b808a801b0034005c00b000a3e1486690bf001e40bc01590cf00c600f403a8ed508aa00d4029400f800a3e14047800506ce3e14866800b217e139459f82db007a1ed43db874f23ce45d40378eac801700140298f85219a0bb4273800b007a003c2ac8011205e49143da874f22ea16bc7564011801e1564005803d000a43340298f8509ce0bb403a9267219e05cc76a8ead08aa09b419683590072064c043874b0229003e005803d000a43340298f8509ce0bb4a2482bd2302200c40586d706b20d9c41287b7205e19c497a85750cfa1b4c33190d2801700140298f8505da43342738b3f205e00ac86780bf03ee434a002c00b0c12003c00280290c0a014c008937f00260bb4a0387170e2a4bf4a578361109a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36374 : (runProg 6 (evenMask 217) (s36374,get4 s36374 0) p36374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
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
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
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
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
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
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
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
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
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
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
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
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h57 h67 h74 h79 h85 h89 h99 h105 h114 h116 h119 h122 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u125 (R u119 (R u113 Z2718 113) 119) 125)
  have u55 := (R u119 Z2787 119)
  have u61 := (R u125 Z3105 125)
  have good : Claims4 f s36374 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3688,(R Z7359 u122 122),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z936,Z4718,Z936,Z936⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5435,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2520 113),Z6743,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3974,(R Z7514 u89 89),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1142 u85 85),Z4863,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1967,Z6022,Z1967,Z1967⟩,⟨(R u51 Z3016 51),(R (R Z6908 u74 74) u99 99),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z405,(R Z4226 u79 79),(R (R Z7709 u89 89) u122 122),Z405⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z5070 u79 79),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2189,(R Z6250 u89 89),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7080,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z653,Z4462,Z653,Z653⟩,⟨(R u32 Z1533 32),(R Z5213 u79 79),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),(R Z6438 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3467,(R (R Z7216 u74 74) u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,Z7403,(R u65 Z71 65)⟩,⟨Z990,Z4755,Z990,Z990⟩,⟨(R Z1787 u33 33),Z5476,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2749,Z6777,Z2749,Z2749⟩⟩,⟨⟨Z294,(R Z4054 u79 79),(R Z7543 u122 122),Z294⟩,⟨Z1191,(R Z4921 u79 79),Z1191,Z1191⟩,⟨Z2007,(R Z6065 u99 99),Z2007,Z2007⟩,⟨(R Z3049 u115 115),(R Z6952 u105 105),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z521,Z4278,(R (R Z7751 u105 105) u122 122),Z521⟩,⟨Z1406,Z5105,Z1406,Z1406⟩,⟨(R (R Z2236 u99 99) u105 105),Z6310,(R (R Z2236 u99 99) u105 105),(R (R Z2236 u99 99) u105 105)⟩,⟨Z3335,(R (R Z7121 u89 89) u105 105),Z3335,Z3335⟩⟩,⟨⟨Z695,Z4522,Z695,Z695⟩,⟨(R u32 Z1575 32),(R Z5236 u79 79),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2390 112),(R Z6534 u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3524,(R Z7249 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z150,Z3829,(R Z7442 u89 89),Z150⟩,⟨Z1027,(R Z4773 u79 79),Z1027,Z1027⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5720,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2822 119),(R Z6809 u99 99),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z320,Z4118,Z7589,Z320⟩,⟨(R u96 Z1229 96),Z4945,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),(R Z6127 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u125 Z3137 125),(R (R Z6989 u89 89) u122 122),(R u125 Z3137 125),(R u125 Z3137 125)⟩⟩,⟨⟨(R (R Z564 u67 67) u79 79),Z4338,(R (R Z7800 u105 105) u122 122),(R (R Z564 u67 67) u79 79)⟩,⟨(R u32 Z1432 32),Z5143,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),(R Z6357 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3394,(R Z7149 u122 122),Z3394,Z3394⟩⟩,⟨⟨Z740,Z4594,Z740,Z740⟩,⟨(R u32 Z1629 32),(R Z5261 u79 79),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),(R Z6583 u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3589,(R Z7285 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3866,(R Z7469 u105 105),(R Z188 u67 67)⟩,⟨(R u21 Z1098 21),Z4803,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1933,Z5954,Z1933,Z1933⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z6860 u122 122),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z357,Z4182,(R Z7624 u122 122),Z357⟩,⟨Z1309,Z5020,Z1309,Z1309⟩,⟨Z2136,(R Z6184 u74 74),Z2136,Z2136⟩,⟨(R u125 Z3192 125),(R Z7040 u74 74),(R u125 Z3192 125),(R u125 Z3192 125)⟩⟩,⟨⟨(R Z612 u74 74),Z4402,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u21 Z1477 21),Z5183,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2306,Z6396,Z2306,Z2306⟩,⟨Z3437,(R (R Z7191 u74 74) u89 89),Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4656,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1647 96),(R Z5303 u79 79),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),(R (R Z6643 u105 105) u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3651,Z7318,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3704,(R (R Z7367 u99 99) u122 122),(R u65 Z23 65)⟩,⟨(R u51 Z945 51),(R Z4734 u79 79),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1760,Z5439,Z1760,Z1760⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6750 u74 74),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z275,Z3990,(R Z7520 u89 89),Z275⟩,⟨(R Z1146 u85 85),Z4873,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1971,Z6037,Z1971,Z1971⟩,⟨(R Z3022 u57 57),Z6932,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z472,(R Z4234 u79 79),(R (R Z7716 u89 89) u105 105),Z472⟩,⟨Z1373,Z5078,Z1373,Z1373⟩,⟨Z2199,(R Z6258 u99 99),Z2199,Z2199⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7086 u99 99),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z666 u79 79),Z4478,(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R u96 Z1547 96),(R Z5217 u79 79),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),(R (R Z6497 u89 89) u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3495,(R (R Z7220 u74 74) u105 105),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,Z7409,(R u1 Z92 1)⟩,⟨Z1003,Z4759,Z1003,Z1003⟩,⟨Z1833,Z5500,Z1833,Z1833⟩,⟨(R (R Z2757 u50 50) u53 53),Z6788,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z298,Z4066,(R Z7550 u105 105),Z298⟩,⟨(R Z1195 u85 85),(R Z4926 u79 79),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u119 Z2023 119),(R Z6074 u105 105),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3055,(R Z6960 u89 89),Z3055,Z3055⟩⟩,⟨⟨Z531,Z4290,(R Z7766 u122 122),Z531⟩,⟨(R Z1410 u89 89),Z5110,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R Z2240 u99 99),(R Z6315 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3351,(R Z7128 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z707,Z4532,Z707,Z707⟩,⟨(R u32 Z1579 32),(R Z5240 u79 79),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2403 48),(R Z6542 u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3536,(R (R Z7257 u74 74) u99 99),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z161,Z3842,Z7448,Z161⟩,⟨(R u116 Z1031 116),(R Z4777 u79 79),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1906,Z5744,Z1906,Z1906⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R Z6830 u89 89) u99 99),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z329,Z4130,Z7595,Z329⟩,⟨(R u96 Z1238 96),Z4969,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),(R Z6134 u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u125 Z3147 125),(R Z6998 u122 122),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z569,Z4350,(R (R Z7824 u105 105) u122 122),Z569⟩,⟨(R u96 Z1446 96),Z5147,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),(R Z6365 u99 99),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3412,(R Z7156 u105 105),Z3412,Z3412⟩⟩,⟨⟨Z746,Z4610,Z746,Z746⟩,⟨(R u32 Z1633 32),(R Z5265 u79 79),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2456 48),(R Z6594 u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3616,Z7297,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3875,Z7481,(R Z192 u67 67)⟩,⟨(R u21 Z1102 21),Z4808,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1943,Z5966,Z1943,Z1943⟩,⟨Z2962,(R Z6867 u105 105),Z2962,Z2962⟩⟩,⟨⟨Z378,(R Z4196 u79 79),(R Z7689 u89 89),Z378⟩,⟨Z1315,(R Z5057 u79 79),Z1315,Z1315⟩,⟨Z2150,(R (R Z6198 u74 74) u99 99),Z2150,Z2150⟩,⟨Z3211,(R (R Z7046 u74 74) u105 105),Z3211,Z3211⟩⟩,⟨⟨Z618,Z4422,Z618,Z618⟩,⟨(R Z1489 u61 61),(R Z5194 u79 79),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R Z2319 u61 61),Z6411,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3447,(R Z7197 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4664,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1651 96),(R Z5307 u79 79),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2476 112),(R Z6702 u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3660,(R Z7325 u105 105),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R Z7378 u105 105),(R u65 Z31 65)⟩,⟨(R u51 Z956 51),Z4741,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1770,Z5455,Z1770,Z1770⟩,⟨(R u116 Z2673 116),(R (R Z6761 u74 74) u122 122),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z283,Z4010,(R Z7528 u122 122),Z283⟩,⟨(R u21 Z1151 21),Z4889,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1975,Z6045,Z1975,Z1975⟩,⟨Z3031,(R Z6939 u105 105),Z3031,Z3031⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z4246 u79 79),(R Z7733 u99 99),(R (R Z481 u2 2) u9 9)⟩,⟨Z1380,Z5091,Z1380,Z1380⟩,⟨Z2204,Z6274,Z2204,Z2204⟩,⟨Z3321,Z7093,Z3321,Z3321⟩⟩,⟨⟨(R Z670 u79 79),Z4490,(R Z670 u79 79),(R Z670 u79 79)⟩,⟨(R u96 Z1557 96),(R Z5224 u79 79),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2376 112),(R Z6501 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3510,(R (R Z7238 u74 74) u89 89),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3787,Z7415,(R u1 Z102 1)⟩,⟨(R Z1015 u52 52),Z4763,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1858 116),Z5592,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2776,(R Z6797 u99 99),Z2776,Z2776⟩⟩,⟨⟨Z306,Z4090,(R Z7578 u89 89),Z306⟩,⟨(R u32 Z1209 32),(R Z4930 u79 79),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),(R Z6102 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3078 u52 52),Z6966,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z536 u9 9),Z4310,(R Z7774 u99 99),(R Z536 u9 9)⟩,⟨(R u32 Z1414 32),Z5122,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2247 48),(R Z6322 u105 105),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3376,(R Z7134 u122 122),Z3376,Z3376⟩⟩,⟨⟨(R Z720 u74 74),Z4554,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1599 96),(R Z5244 u79 79),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),(R Z6569 u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3557,(R (R Z7263 u74 74) u99 99),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z179,Z3854,(R (R Z7454 u99 99) u105 105),Z179⟩,⟨(R u21 Z1044 21),(R Z4781 u79 79),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1922 u117 117),Z5875,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2862 u52 52) u55 55),(R (R Z6836 u89 89) u122 122),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z347 u67 67) u79 79),Z4154,(R (R Z7602 u99 99) u122 122),(R (R Z347 u67 67) u79 79)⟩,⟨(R u96 Z1245 96),Z4985,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),(R Z6158 u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u125 (R Z3155 u117 117) 125),(R Z7004 u99 99),(R u125 (R Z3155 u117 117) 125),(R u125 (R Z3155 u117 117) 125)⟩⟩,⟨⟨Z586,Z4366,Z586,Z586⟩,⟨(R u96 Z1456 96),Z5158,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2285 112),Z6369,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3420,(R Z7175 u74 74),Z3420,Z3420⟩⟩,⟨⟨Z777,Z4626,Z777,Z777⟩,⟨(R u32 Z1638 32),(R Z5277 u79 79),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2461 48),(R Z6602 u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3620,Z7305,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3879,(R Z7492 u99 99),(R u65 Z231 65)⟩,⟨Z1121,Z4817,Z1121,Z1121⟩,⟨Z1954,Z5980,Z1954,Z1954⟩,⟨(R (R Z2970 u50 50) u57 57),Z6891,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z383,(R Z4206 u79 79),(R Z7695 u89 89),Z383⟩,⟨Z1325,(R Z5062 u79 79),Z1325,Z1325⟩,⟨Z2159,(R (R Z6206 u74 74) u105 105),Z2159,Z2159⟩,⟨(R u125 (R u119 Z3248 119) 125),Z7058,(R u125 (R u119 Z3248 119) 125),(R u125 (R u119 Z3248 119) 125)⟩⟩,⟨⟨Z634,Z4438,Z634,Z634⟩,⟨Z1519,(R Z5201 u79 79),Z1519,Z1519⟩,⟨(R u125 Z2335 125),(R Z6415 u99 99),(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3455,(R (R Z7204 u74 74) u89 89),Z3455,Z3455⟩⟩,⟨⟨Z920,Z4674,Z920,Z920⟩,⟨(R u96 Z1655 96),Z5368,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2481 112),(R Z6722 u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3668,(R (R Z7344 u89 89) u99 99),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3735,Z7398,(R u65 Z64 65)⟩,⟨(R (R Z985 u67 67) u115 115),(R Z4751 u79 79),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u51 Z1775 51),Z5468,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6768 u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z288,Z4028,(R Z7534 u99 99),Z288⟩,⟨(R Z1173 u55 55),Z4911,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1990,(R Z6058 u89 89),Z1990,Z1990⟩,⟨Z3041,(R Z6948 u89 89),Z3041,Z3041⟩⟩,⟨⟨Z517,Z4262,(R Z7739 u99 99),Z517⟩,⟨Z1396,Z5097,Z1396,Z1396⟩,⟨Z2212,Z6294,Z2212,Z2212⟩,⟨Z3326,Z7105,Z3326,Z3326⟩⟩,⟨⟨Z679,Z4502,Z679,Z679⟩,⟨(R u96 Z1561 96),(R Z5230 u79 79),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2386 112),(R Z6514 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3517,(R (R Z7243 u74 74) u89 89),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3823,(R Z7434 u89 89),Z141⟩,⟨(R u116 Z1022 116),(R Z4768 u79 79),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1866 u99 99),Z5635,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z6803 u122 122),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z310,Z4100,(R Z7583 u89 89),Z310⟩,⟨(R u32 Z1216 32),(R Z4934 u79 79),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),Z6114,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3101 u122 122),(R (R Z6983 u89 89) u99 99),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R (R Z559 u67 67) u79 79),Z4322,(R (R Z7788 u99 99) u122 122),(R (R Z559 u67 67) u79 79)⟩,⟨(R u32 Z1425 32),Z5138,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2254 48),(R Z6338 u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3385,(R Z7140 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z736,Z4568,Z736,Z736⟩,⟨(R u96 Z1605 96),(R Z5254 u79 79),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),(R (R Z6574 u99 99) u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3566,(R (R Z7273 u74 74) u105 105),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z184,Z3861,(R Z7461 u105 105),Z184⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4799,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1929,Z5895,Z1929,Z1929⟩,⟨(R u119 (R u116 Z2867 116) 119),(R (R Z6849 u99 99) u105 105),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨(R (R Z352 u67 67) u79 79),Z4166,Z7610,(R (R Z352 u67 67) u79 79)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5007,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6177 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3176,(R Z7020 u105 105),Z3176,Z3176⟩⟩,⟨⟨Z599,Z4394,Z599,Z599⟩,⟨Z1466,Z5167,Z1466,Z1466⟩,⟨Z2295,Z6381,Z2295,Z2295⟩,⟨Z3432,(R (R Z7181 u74 74) u105 105),Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4646,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),(R Z5289 u79 79),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2467 48),Z6622,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3637,Z7312,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z261,Z3883,(R Z7498 u122 122),Z261⟩,⟨Z1138,Z4840,Z1138,Z1138⟩,⟨Z1958,(R Z5996 u99 99),Z1958,Z1958⟩,⟨Z3005,(R Z6903 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z392,(R Z4216 u79 79),(R (R (R Z7702 u89 89) u99 99) u122 122),Z392⟩,⟨(R (R Z1355 u89 89) u122 122),(R Z5066 u79 79),(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),Z6234,(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,⟨(R u119 Z3254 119),(R Z7071 u89 89),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4448,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),(R Z5208 u79 79),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2348,(R Z6421 u105 105),Z2348,Z2348⟩,⟨Z3462,(R (R Z7208 u74 74) u105 105),Z3462,Z3462⟩⟩,⟨⟨(R Z931 u114 114),Z4690,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5431,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2485 112),Z6738,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3680,(R Z7351 u89 89),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3697,Z7360,(R u65 Z20 65)⟩,⟨Z941,Z4726,Z941,Z941⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5436,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R Z6745 u122 122),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),(R Z3982 u79 79),(R (R Z7515 u89 89) u105 105),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1143 u85 85),Z4867,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1968,Z6029,Z1968,Z1968⟩,⟨(R u51 Z3017 51),(R Z6912 u74 74),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4228 u79 79),(R Z7710 u89 89),(R u65 Z443 65)⟩,⟨Z1360,(R Z5071 u79 79),Z1360,Z1360⟩,⟨Z2191,Z6253,Z2191,Z2191⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7082,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z654,Z4466,Z654,Z654⟩,⟨(R u32 Z1534 32),(R Z5214 u79 79),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),Z6442,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3488,(R Z7217 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R Z7404 u105 105),(R u1 Z89 1)⟩,⟨Z991,Z4756,Z991,Z991⟩,⟨Z1818,Z5482,Z1818,Z1818⟩,⟨Z2750,(R Z6782 u89 89),Z2750,Z2750⟩⟩,⟨⟨Z295,(R Z4056 u79 79),Z7544,Z295⟩,⟨(R u119 Z1192 119),(R Z4922 u79 79),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2013 119),(R Z6066 u99 99),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z3050 u115 115),Z6954,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z522,Z4282,(R Z7752 u105 105),Z522⟩,⟨(R Z1407 u89 89),Z5106,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R (R Z2237 u99 99) u105 105),Z6311,(R (R Z2237 u99 99) u105 105),(R (R Z2237 u99 99) u105 105)⟩,⟨Z3337,(R Z7123 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z697,Z4526,Z697,Z697⟩,⟨(R u32 Z1576 32),(R Z5237 u79 79),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2399,(R Z6536 u99 99),Z2399,Z2399⟩,⟨Z3525,(R Z7252 u74 74),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z158,Z3830,(R Z7444 u99 99),Z158⟩,⟨(R u116 Z1028 116),(R Z4774 u79 79),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5727,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2823 119),(R Z6811 u105 105),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z321 u5 5),(R Z4122 u79 79),(R Z7590 u105 105),(R Z321 u5 5)⟩,⟨(R u96 Z1232 96),Z4953,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),Z6129,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u125 Z3141 125),(R Z6990 u89 89),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z565,Z4342,(R Z7801 u105 105),Z565⟩,⟨(R u96 Z1440 96),Z5144,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),(R Z6358 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3395,Z7150,Z3395,Z3395⟩⟩,⟨⟨Z741,Z4596,Z741,Z741⟩,⟨(R u32 Z1630 32),(R Z5262 u79 79),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2433 112),(R Z6584 u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3613,(R (R Z7290 u74 74) u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3868,(R (R Z7471 u105 105) u122 122),(R Z189 u67 67)⟩,⟨(R u21 Z1099 21),Z4804,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1934,Z5958,Z1934,Z1934⟩,⟨(R u125 (R u113 Z2930 113) 125),Z6861,(R u125 (R u113 Z2930 113) 125),(R u125 (R u113 Z2930 113) 125)⟩⟩,⟨⟨Z365,Z4186,Z7625,Z365⟩,⟨Z1310,Z5022,Z1310,Z1310⟩,⟨Z2144,(R (R Z6190 u74 74) u89 89),Z2144,Z2144⟩,⟨(R u125 Z3193 125),(R (R Z7042 u74 74) u89 89),(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨(R Z614 u74 74),Z4406,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1478,Z5184,Z1478,Z1478⟩,⟨Z2313,(R Z6406 u89 89),Z2313,Z2313⟩,⟨Z3439,(R Z7192 u74 74),Z3439,Z3439⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4658,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1648 96),(R Z5304 u79 79),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2473 112),(R Z6646 u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3654,(R Z7321 u89 89),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3706,(R Z7368 u99 99),(R u65 Z28 65)⟩,⟨(R u51 Z946 51),Z4736,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R Z1761 u114 114),Z5440,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),(R Z6751 u74 74),(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩⟩,⟨⟨Z277,Z3994,(R Z7522 u99 99),Z277⟩,⟨Z1147,Z4875,Z1147,Z1147⟩,⟨Z1972,Z6038,Z1972,Z1972⟩,⟨Z3026,Z6933,Z3026,Z3026⟩⟩,⟨⟨Z475,(R Z4236 u79 79),(R (R Z7724 u89 89) u122 122),Z475⟩,⟨Z1374,Z5083,Z1374,Z1374⟩,⟨Z2201,Z6261,Z2201,Z2201⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7088 u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z667 u79 79),Z4482,(R Z667 u79 79),(R Z667 u79 79)⟩,⟨(R u96 Z1548 96),(R Z5218 u79 79),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),(R (R Z6498 u89 89) u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3496,(R Z7222 u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R Z7412 u89 89),(R u1 Z99 1)⟩,⟨Z1010,Z4760,Z1010,Z1010⟩,⟨(R Z1843 u52 52),Z5503,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6791,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z299,Z4070,(R Z7558 u122 122),Z299⟩,⟨Z1201,(R Z4927 u79 79),Z1201,Z1201⟩,⟨(R Z2025 u99 99),(R Z6076 u105 105),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z3056,Z6961,Z3056,Z3056⟩⟩,⟨⟨Z532,Z4294,(R (R Z7769 u99 99) u105 105),Z532⟩,⟨Z1411,Z5116,Z1411,Z1411⟩,⟨(R (R Z2241 u99 99) u105 105),Z6317,(R (R Z2241 u99 99) u105 105),(R (R Z2241 u99 99) u105 105)⟩,⟨Z3352,Z7129,Z3352,Z3352⟩⟩,⟨⟨Z717,Z4534,Z717,Z717⟩,⟨(R u32 Z1580 32),(R Z5241 u79 79),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2404 48),Z6551,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3540,(R (R (R Z7258 u74 74) u99 99) u105 105),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3847,(R Z7450 u122 122),(R Z162 u2 2)⟩,⟨(R u116 Z1034 116),(R Z4778 u79 79),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1918 u117 117),Z5745,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z6831 u89 89),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z330,Z4138,(R Z7597 u99 99),Z330⟩,⟨(R u96 Z1241 96),Z4979,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),Z6138,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u125 Z3150 125),Z6999,(R u125 Z3150 125),(R u125 Z3150 125)⟩⟩,⟨⟨Z573,Z4354,(R Z7825 u105 105),Z573⟩,⟨(R u96 Z1450 96),Z5150,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),(R Z6366 u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3415,(R Z7164 u122 122),Z3415,Z3415⟩⟩,⟨⟨Z747,Z4614,Z747,Z747⟩,⟨(R u32 Z1634 32),(R Z5266 u79 79),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2457 48),(R Z6595 u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3617,(R Z7298 u99 99),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3876,(R Z7486 u122 122),(R u65 Z221 65)⟩,⟨(R u21 Z1103 21),Z4809,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1945,Z5970,Z1945,Z1945⟩,⟨Z2965,(R Z6875 u122 122),Z2965,Z2965⟩⟩,⟨⟨Z379,(R Z4198 u79 79),(R (R Z7690 u89 89) u105 105),Z379⟩,⟨Z1316,(R Z5058 u79 79),Z1316,Z1316⟩,⟨Z2153,(R Z6201 u74 74),Z2153,Z2153⟩,⟨(R (R Z3233 u55 55) u61 61),(R (R Z7050 u74 74) u122 122),(R (R Z3233 u55 55) u61 61),(R (R Z3233 u55 55) u61 61)⟩⟩,⟨⟨Z621,Z4426,Z621,Z621⟩,⟨(R u125 Z1502 125),(R Z5197 u79 79),(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u125 Z2329 125),Z6412,(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3451,(R (R Z7199 u74 74) u122 122),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4666,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),(R Z5308 u79 79),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2477 112),Z6713,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3661,(R Z7329 u122 122),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3719,(R (R Z7380 u105 105) u122 122),(R u65 Z32 65)⟩,⟨(R Z957 u17 17),Z4742,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u51 Z1771 51),Z5459,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u116 Z2674 116),(R Z6762 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z284,Z4022,Z7529,Z284⟩,⟨(R u21 Z1159 21),(R Z4904 u79 79),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1976,Z6046,Z1976,Z1976⟩,⟨Z3032,Z6941,Z3032,Z3032⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z4250 u79 79),(R (R Z7734 u99 99) u105 105),(R (R Z483 u2 2) u9 9)⟩,⟨Z1385,Z5093,Z1385,Z1385⟩,⟨Z2205,(R Z6282 u122 122),Z2205,Z2205⟩,⟨Z3322,Z7097,Z3322,Z3322⟩⟩,⟨⟨Z671,Z4492,Z671,Z671⟩,⟨(R u96 Z1558 96),(R Z5225 u79 79),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2377 112),(R Z6502 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3512,(R (R (R Z7239 u74 74) u89 89) u99 99),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,(R Z7416 u105 105),(R u1 Z103 1)⟩,⟨Z1018,Z4765,Z1018,Z1018⟩,⟨(R u116 Z1860 116),Z5601,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2780,Z6798,Z2780,Z2780⟩⟩,⟨⟨Z307,Z4094,(R (R Z7579 u89 89) u99 99),Z307⟩,⟨(R u32 Z1210 32),(R Z4931 u79 79),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),Z6106,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u116 Z3086 116),(R Z6968 u122 122),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z538 u9 9),Z4314,(R (R Z7777 u99 99) u105 105),(R Z538 u9 9)⟩,⟨(R u32 Z1419 32),Z5127,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2248 48),(R Z6323 u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3378,Z7135,Z3378,Z3378⟩⟩,⟨⟨Z721,Z4556,Z721,Z721⟩,⟨(R u96 Z1600 96),(R Z5245 u79 79),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),(R Z6570 u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3559,(R Z7267 u74 74),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z180,Z3855,(R Z7456 u99 99),Z180⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R Z4782 u79 79),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R Z1923 u117 117),Z5879,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2864 u55 55),(R Z6837 u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R (R Z348 u67 67) u79 79),Z4158,(R Z7603 u99 99),(R (R Z348 u67 67) u79 79)⟩,⟨(R u96 Z1247 96),Z4992,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),Z6162,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u125 (R Z3156 u117 117) 125),(R (R Z7006 u99 99) u122 122),(R u125 (R Z3156 u117 117) 125),(R u125 (R Z3156 u117 117) 125)⟩⟩,⟨⟨Z588,Z4370,Z588,Z588⟩,⟨(R u96 Z1457 96),Z5160,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2286 112),Z6370,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3422,(R (R Z7177 u74 74) u89 89),Z3422,Z3422⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4628,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1639 32),(R Z5280 u79 79),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2462 48),Z6612,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3632,Z7307,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3880,Z7493,(R u65 Z233 65)⟩,⟨Z1133,Z4818,Z1133,Z1133⟩,⟨Z1955,(R Z5986 u89 89),Z1955,Z1955⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6892 u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z385,(R Z4210 u79 79),(R (R Z7697 u89 89) u99 99),Z385⟩,⟨Z1327,(R Z5063 u79 79),Z1327,Z1327⟩,⟨Z2162,(R (R Z6207 u74 74) u105 105),Z2162,Z2162⟩,⟨(R u125 Z3249 125),(R Z7059 u99 99),(R u125 Z3249 125),(R u125 Z3249 125)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4442,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1520 32),(R Z5202 u79 79),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u125 Z2337 125),(R Z6416 u99 99),(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3456,(R Z7205 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z921,Z4678,Z921,Z921⟩,⟨(R u96 Z1656 96),Z5375,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2482 112),Z6726,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3670,(R Z7345 u89 89),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3737,(R Z7400 u89 89),(R u65 Z65 65)⟩,⟨(R (R Z986 u67 67) u115 115),Z4752,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u51 Z1782 51),Z5469,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6770 u99 99),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z289,Z4030,(R (R Z7536 u99 99) u122 122),Z289⟩,⟨Z1180,Z4912,Z1180,Z1180⟩,⟨(R Z2001 u55 55),Z6061,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z3044,Z6949,Z3044,Z3044⟩⟩,⟨⟨Z518,Z4266,Z7743,Z518⟩,⟨Z1403,Z5100,Z1403,Z1403⟩,⟨Z2214,Z6298,Z2214,Z2214⟩,⟨Z3327,(R Z7118 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z680,Z4506,Z680,Z680⟩,⟨Z1572,(R Z5232 u79 79),Z1572,Z1572⟩,⟨(R u112 Z2387 112),(R (R Z6522 u89 89) u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3519,(R (R (R Z7245 u74 74) u89 89) u122 122),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z146,Z3826,(R (R Z7435 u89 89) u99 99),Z146⟩,⟨Z1023,(R Z4769 u79 79),Z1023,Z1023⟩,⟨Z1871,Z5658,Z1871,Z1871⟩,⟨(R (R Z2785 u114 114) u117 117),Z6804,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z317,Z4102,(R (R Z7585 u89 89) u122 122),Z317⟩,⟨(R u32 Z1218 32),(R Z4935 u79 79),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),Z6118,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u125 Z3132 125),(R Z6984 u89 89),(R u125 Z3132 125),(R u125 Z3132 125)⟩⟩,⟨⟨(R (R Z560 u67 67) u79 79),Z4330,(R Z7789 u99 99),(R (R Z560 u67 67) u79 79)⟩,⟨(R u32 Z1426 32),Z5139,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2255 48),Z6342,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3386,(R (R Z7142 u99 99) u122 122),Z3386,Z3386⟩⟩,⟨⟨Z737,Z4578,Z737,Z737⟩,⟨(R u96 Z1607 96),(R Z5258 u79 79),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),(R (R Z6575 u99 99) u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3572,(R (R (R Z7275 u74 74) u105 105) u122 122),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z185,Z3862,Z7463,Z185⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4800,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1930,(R Z5919 u99 99),Z1930,Z1930⟩,⟨(R u119 Z2869 119),(R Z6851 u99 99),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z353,Z4170,(R Z7613 u105 105),Z353⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5014,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6178 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3181 u61 61),(R Z7028 u122 122),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z600,Z4396,Z600,Z600⟩,⟨(R u21 Z1471 21),Z5173,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2300,(R Z6389 u122 122),Z2300,Z2300⟩,⟨Z3433,(R (R Z7185 u74 74) u122 122),Z3433,Z3433⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4650,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1644 96),(R Z5290 u79 79),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2468 48),(R Z6633 u105 105),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3639,(R Z7313 u105 105),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z262,Z3884,Z7499,Z262⟩,⟨Z1139,Z4849,Z1139,Z1139⟩,⟨Z1959,Z5998,Z1959,Z1959⟩,⟨(R u51 Z3007 51),(R Z6904 u74 74),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z401,(R Z4218 u79 79),(R (R Z7703 u89 89) u99 99),Z401⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),(R Z5067 u79 79),(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R (R (R Z2186 u74 74) u105 105) u122 122),Z6237,(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122)⟩,⟨(R u119 Z3255 119),Z7072,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z650,Z4450,Z650,Z650⟩,⟨(R u32 Z1530 32),(R Z5209 u79 79),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2349 48),(R Z6422 u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3463,(R Z7210 u74 74),Z3463,Z3463⟩⟩,⟨⟨(R Z932 u114 114),Z4698,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1712,Z5432,Z1712,Z1712⟩,⟨(R u112 Z2487 112),(R Z6739 u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3682,(R Z7353 u99 99),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R (R Z7363 u99 99) u105 105),(R u65 Z21 65)⟩,⟨(R u51 Z943 51),Z4730,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1749,Z5437,Z1749,Z1749⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6746,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R Z3984 u79 79),(R Z7517 u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1144 u85 85),Z4868,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1969,Z6030,Z1969,Z1969⟩,⟨Z3018,(R (R Z6914 u74 74) u122 122),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R Z4230 u79 79),(R (R Z7713 u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨Z1362,(R Z5072 u79 79),Z1362,Z1362⟩,⟨Z2192,Z6254,Z2192,Z2192⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7084 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z663,Z4470,Z663,Z663⟩,⟨(R u32 Z1535 32),(R Z5215 u79 79),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),Z6444,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3491,(R (R Z7218 u74 74) u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,Z7406,(R u1 Z90 1)⟩,⟨Z992,Z4757,Z992,Z992⟩,⟨Z1820,Z5490,Z1820,Z1820⟩,⟨Z2754,(R Z6784 u99 99),Z2754,Z2754⟩⟩,⟨⟨Z296,Z4058,(R Z7547 u105 105),Z296⟩,⟨(R u119 Z1193 119),(R Z4923 u79 79),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2018,Z6070,Z2018,Z2018⟩,⟨(R Z3051 u115 115),(R Z6956 u122 122),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z529,Z4286,(R Z7760 u122 122),Z529⟩,⟨(R Z1408 u89 89),Z5107,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2238 u105 105),(R Z6313 u99 99),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3339,(R (R Z7125 u89 89) u122 122),Z3339,Z3339⟩⟩,⟨⟨Z705,Z4528,Z705,Z705⟩,⟨(R u32 Z1577 32),(R Z5238 u79 79),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2401,Z6538,Z2401,Z2401⟩,⟨Z3531,(R (R Z7254 u74 74) u122 122),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z159,Z3831,Z7445,Z159⟩,⟨Z1029,(R Z4775 u79 79),Z1029,Z1029⟩,⟨Z1899,Z5733,Z1899,Z1899⟩,⟨(R u119 Z2833 119),Z6816,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z323 u5 5),(R Z4124 u79 79),Z7592,(R Z323 u5 5)⟩,⟨(R u96 Z1235 96),Z4957,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),Z6130,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u125 Z3143 125),(R Z6992 u99 99),(R u125 Z3143 125),(R u125 Z3143 125)⟩⟩,⟨⟨Z567,Z4344,Z7810,Z567⟩,⟨(R u96 Z1444 96),Z5145,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),Z6361,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3397,(R Z7153 u105 105),Z3397,Z3397⟩⟩,⟨⟨Z742,Z4600,Z742,Z742⟩,⟨(R u32 Z1631 32),(R Z5263 u79 79),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2435 112),(R (R Z6590 u99 99) u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3614,Z7294,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3873,(R Z7472 u105 105),(R Z190 u67 67)⟩,⟨(R u21 Z1100 21),Z4805,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1937,(R Z5962 u74 74),Z1937,Z1937⟩,⟨Z2958,(R Z6864 u105 105),Z2958,Z2958⟩⟩,⟨⟨Z374,(R Z4190 u79 79),(R Z7630 u122 122),Z374⟩,⟨Z1312,Z5030,Z1312,Z1312⟩,⟨Z2145,(R Z6193 u74 74),Z2145,Z2145⟩,⟨(R u125 Z3194 125),(R Z7043 u74 74),(R u125 Z3194 125),(R u125 Z3194 125)⟩⟩,⟨⟨Z616,Z4410,Z616,Z616⟩,⟨(R u21 Z1480 21),Z5185,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R Z2316 u61 61),Z6409,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3445,(R (R Z7193 u74 74) u99 99),Z3445,Z3445⟩⟩,⟨⟨Z883,Z4660,Z883,Z883⟩,⟨(R u96 Z1649 96),(R Z5305 u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2474 112),Z6682,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3656,Z7322,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,(R Z7370 u105 105),(R u65 Z29 65)⟩,⟨(R u51 Z954 51),Z4738,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R Z1762 u114 114),Z5442,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u116 Z2671 116),(R (R Z6753 u74 74) u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z281,Z3998,Z7523,Z281⟩,⟨Z1148,Z4877,Z1148,Z1148⟩,⟨Z1973,Z6041,Z1973,Z1973⟩,⟨Z3028,(R Z6935 u89 89),Z3028,Z3028⟩⟩,⟨⟨Z478,(R Z4238 u79 79),(R Z7725 u89 89),Z478⟩,⟨Z1375,Z5088,Z1375,Z1375⟩,⟨Z2202,Z6262,Z2202,Z2202⟩,⟨Z3317,Z7090,Z3317,Z3317⟩⟩,⟨⟨(R Z668 u79 79),Z4486,(R Z668 u79 79),(R Z668 u79 79)⟩,⟨(R u96 Z1549 96),(R Z5220 u79 79),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),(R (R Z6499 u89 89) u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3505,(R (R Z7224 u74 74) u122 122),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,Z7413,(R u1 Z100 1)⟩,⟨(R Z1011 u52 52),Z4761,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1844 u52 52),Z5511,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2774,Z6793,Z2774,Z2774⟩⟩,⟨⟨Z300,Z4074,Z7559,Z300⟩,⟨(R u32 Z1203 32),(R Z4928 u79 79),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2030,(R Z6090 u122 122),Z2030,Z2030⟩,⟨Z3075,(R Z6962 u99 99),Z3075,Z3075⟩⟩,⟨⟨(R Z533 u9 9),Z4298,(R Z7771 u99 99),(R Z533 u9 9)⟩,⟨(R Z1412 u89 89),Z5117,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2242,Z6318,Z2242,Z2242⟩,⟨Z3372,(R Z7130 u105 105),Z3372,Z3372⟩⟩,⟨⟨(R Z718 u74 74),Z4536,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1581 32),(R Z5242 u79 79),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),(R Z6557 u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3553,(R (R Z7260 u74 74) u99 99),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3848,Z7451,(R Z165 u2 2)⟩,⟨(R u116 Z1035 116),(R Z4779 u79 79),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1919,Z5746,Z1919,Z1919⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z6832 u89 89) u105 105),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z336,Z4142,(R (R Z7598 u99 99) u105 105),Z336⟩,⟨(R u96 Z1242 96),Z4981,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),(R Z6142 u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u125 (R Z3152 u117 117) 125),(R Z7001 u99 99),(R u125 (R Z3152 u117 117) 125),(R u125 (R Z3152 u117 117) 125)⟩⟩,⟨⟨Z580,Z4358,(R (R Z7830 u105 105) u122 122),Z580⟩,⟨(R u96 Z1451 96),Z5152,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),(R Z6367 u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3417,(R Z7170 u122 122),Z3417,Z3417⟩⟩,⟨⟨Z748,Z4618,Z748,Z748⟩,⟨(R u32 Z1636 32),(R Z5267 u79 79),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2458 48),(R Z6596 u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3618,Z7299,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3877,(R Z7490 u89 89),(R u65 Z225 65)⟩,⟨(R u21 Z1105 21),Z4810,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1948,Z5974,Z1948,Z1948⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6881 u122 122),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z380,(R Z4200 u79 79),(R Z7692 u89 89),Z380⟩,⟨Z1317,(R Z5059 u79 79),Z1317,Z1317⟩,⟨Z2156,(R Z6202 u74 74),Z2156,Z2156⟩,⟨(R (R Z3235 u55 55) u61 61),(R Z7051 u74 74),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨Z622,Z4430,Z622,Z622⟩,⟨(R u125 Z1508 125),(R Z5198 u79 79),(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨Z2330,(R Z6413 u99 99),Z2330,Z2330⟩,⟨Z3452,(R Z7200 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4670,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z5314,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2478 112),Z6718,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3665,Z7330,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3724,(R Z7381 u105 105),(R (R u65 Z34 65) u67 67)⟩,⟨Z967,Z4744,Z967,Z967⟩,⟨Z1772,Z5460,Z1772,Z1772⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6765,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z286,Z4024,(R Z7531 u99 99),Z286⟩,⟨(R u21 Z1160 21),Z4906,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1977,Z6048,Z1977,Z1977⟩,⟨Z3035,Z6944,Z3035,Z3035⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4254,(R Z7736 u99 99),(R (R Z484 u2 2) u9 9)⟩,⟨Z1394,Z5094,Z1394,Z1394⟩,⟨Z2206,Z6285,Z2206,Z2206⟩,⟨Z3323,(R Z7098 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z676,Z4494,Z676,Z676⟩,⟨(R u96 Z1559 96),(R Z5226 u79 79),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2378 112),(R Z6503 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3514,(R (R Z7240 u74 74) u89 89),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R Z7420 u122 122),(R u1 Z104 1)⟩,⟨(R u116 Z1019 116),Z4766,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1863 116),Z5603,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6799 u105 105),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z308,Z4096,(R Z7580 u89 89),Z308⟩,⟨(R u32 Z1212 32),(R Z4932 u79 79),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2039 48),Z6110,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u116 Z3087 116),Z6969,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z541,Z4318,(R (R (R Z7779 u99 99) u105 105) u122 122),Z541⟩,⟨(R u32 Z1420 32),Z5128,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2249 48),(R Z6324 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3380,(R Z7137 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R Z723 u74 74),Z4562,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1602 96),(R Z5247 u79 79),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2409 48),(R Z6572 u99 99),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3560,(R (R Z7269 u74 74) u122 122),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z181,Z3859,(R (R Z7458 u99 99) u122 122),Z181⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4790,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1924,Z5883,Z1924,Z1924⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z6839 u99 99),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R Z349 u67 67),Z4162,(R Z7605 u105 105),(R Z349 u67 67)⟩,⟨Z1255,Z4996,Z1255,Z1255⟩,⟨(R u112 Z2076 112),(R Z6170 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u125 (R Z3157 u117 117) 125),(R Z7007 u99 99),(R u125 (R Z3157 u117 117) 125),(R u125 (R Z3157 u117 117) 125)⟩⟩,⟨⟨Z590,Z4374,Z590,Z590⟩,⟨(R u96 Z1458 96),Z5163,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),Z6372,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3424,(R Z7178 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4638,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1640 32),(R Z5286 u79 79),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2464 48),(R Z6617 u122 122),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3633,(R Z7309 u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3881,(R Z7494 u105 105),(R u65 Z238 65)⟩,⟨Z1134,Z4828,Z1134,Z1134⟩,⟨Z1956,Z5990,Z1956,Z1956⟩,⟨Z2999,Z6896,Z2999,Z2999⟩⟩,⟨⟨Z386,(R Z4212 u79 79),(R (R (R Z7698 u89 89) u99 99) u105 105),Z386⟩,⟨Z1333,(R Z5064 u79 79),Z1333,Z1333⟩,⟨(R (R Z2183 u105 105) u122 122),(R (R Z6221 u74 74) u122 122),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨(R u125 (R u119 Z3251 119) 125),(R Z7061 u105 105),(R u125 (R u119 Z3251 119) 125),(R u125 (R u119 Z3251 119) 125)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4444,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),(R Z5203 u79 79),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u125 Z2341 125),Z6418,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3458,(R (R Z7206 u74 74) u99 99),Z3458,Z3458⟩⟩,⟨⟨Z923,Z4682,Z923,Z923⟩,⟨(R u96 Z1658 96),Z5418,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2483 112),Z6732,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3672,(R (R Z7346 u89 89) u105 105),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3739,Z7401,(R u65 Z67 65)⟩,⟨(R (R Z988 u67 67) u115 115),Z4753,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u51 Z1784 51),Z5470,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨Z2734,(R Z6772 u105 105),Z2734,Z2734⟩⟩,⟨⟨Z292,Z4046,(R Z7537 u99 99),Z292⟩,⟨(R u119 Z1181 119),Z4915,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2002 u55 55),Z6062,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z3046 u115 115),(R Z6950 u99 99),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z519,Z4270,(R Z7745 u122 122),Z519⟩,⟨Z1404,Z5101,Z1404,Z1404⟩,⟨Z2225,(R Z6306 u89 89),Z2225,Z2225⟩,⟨Z3328,(R (R Z7119 u89 89) u99 99),Z3328,Z3328⟩⟩,⟨⟨Z693,Z4510,Z693,Z693⟩,⟨(R u32 Z1573 32),(R Z5233 u79 79),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2388 112),(R Z6525 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3521,(R (R Z7246 u74 74) u89 89),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z147,Z3827,(R Z7436 u89 89),Z147⟩,⟨(R u116 Z1024 116),(R Z4770 u79 79),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1873,Z5687,Z1873,Z1873⟩,⟨(R Z2786 u114 114),(R Z6807 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z318,Z4106,(R Z7586 u89 89),Z318⟩,⟨(R u32 Z1219 32),(R Z4936 u79 79),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),(R Z6125 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u125 Z3134 125),(R (R Z6985 u89 89) u105 105),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨(R Z562 u67 67),Z4334,(R (R Z7794 u99 99) u122 122),(R Z562 u67 67)⟩,⟨(R u32 Z1430 32),Z5140,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2259 48),Z6350,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3392,(R Z7143 u99 99),Z3392,Z3392⟩⟩,⟨⟨Z738,Z4582,Z738,Z738⟩,⟨(R u32 Z1627 32),(R Z5259 u79 79),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2429 112),(R (R Z6576 u99 99) u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3577,(R (R Z7276 u74 74) u105 105),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z186,Z3863,(R Z7465 u122 122),Z186⟩,⟨Z1095,Z4801,Z1095,Z1095⟩,⟨Z1931,Z5923,Z1931,Z1931⟩,⟨(R u119 Z2870 119),(R (R Z6853 u99 99) u122 122),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z354,Z4172,(R (R Z7615 u105 105) u122 122),Z354⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5016,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6180 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3182 u61 61),Z7029,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z601,Z4398,Z601,Z601⟩,⟨Z1472,Z5176,Z1472,Z1472⟩,⟨Z2302,(R Z6391 u122 122),Z2302,Z2302⟩,⟨Z3434,(R Z7186 u74 74),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4652,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1645 96),(R Z5292 u79 79),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2469 48),(R (R Z6641 u105 105) u122 122),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3641,Z7315,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z263,Z3885,(R Z7512 u89 89),Z263⟩,⟨Z1140,Z4854,Z1140,Z1140⟩,⟨Z1960,(R Z6002 u105 105),Z1960,Z1960⟩,⟨(R u51 Z3008 51),(R (R Z6906 u74 74) u89 89),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z403,(R Z4220 u79 79),(R (R Z7705 u89 89) u105 105),Z403⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),(R Z5068 u79 79),(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),Z6238,(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7073 u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z651,Z4454,Z651,Z651⟩,⟨(R u32 Z1531 32),(R Z5211 u79 79),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),(R Z6423 u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3464,(R (R Z7212 u74 74) u122 122),Z3464,Z3464⟩⟩,⟨⟨(R Z933 u114 114),Z4702,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1723,Z5433,Z1723,Z1723⟩,⟨(R u113 Z2518 113),Z6740,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3683,(R Z7355 u105 105),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R Z7365 u99 99),(R u65 Z22 65)⟩,⟨Z944,Z4733,Z944,Z944⟩,⟨(R Z1759 u114 114),Z5438,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6748 u74 74),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3986,(R (R Z7519 u89 89) u122 122),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1145 u85 85),Z4870,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1970,(R Z6034 u74 74),Z1970,Z1970⟩,⟨(R u51 Z3019 51),(R Z6915 u74 74),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z471,(R Z4232 u79 79),(R (R (R Z7715 u89 89) u105 105) u122 122),Z471⟩,⟨Z1371,Z5077,Z1371,Z1371⟩,⟨Z2193,(R Z6257 u99 99),Z2193,Z2193⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7085,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z665 u79 79),Z4474,(R Z665 u79 79),(R Z665 u79 79)⟩,⟨(R u96 Z1546 96),(R Z5216 u79 79),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),(R Z6494 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3493,(R Z7219 u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R Z7408 u122 122),(R u1 Z91 1)⟩,⟨Z1001,Z4758,Z1001,Z1001⟩,⟨Z1822,Z5499,Z1822,Z1822⟩,⟨(R (R Z2756 u50 50) u53 53),Z6785,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z297,Z4062,(R (R Z7549 u105 105) u122 122),Z297⟩,⟨(R u119 Z1194 119),(R Z4924 u79 79),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2019 119),(R Z6073 u105 105),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3052,Z6957,Z3052,Z3052⟩⟩,⟨⟨Z530,Z4288,Z7761,Z530⟩,⟨(R Z1409 u89 89),Z5108,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R (R Z2239 u99 99) u105 105),(R Z6314 u99 99),(R (R Z2239 u99 99) u105 105),(R (R Z2239 u99 99) u105 105)⟩,⟨Z3340,(R Z7126 u89 89),Z3340,Z3340⟩⟩,⟨⟨Z706,Z4530,Z706,Z706⟩,⟨(R u32 Z1578 32),(R Z5239 u79 79),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),(R Z6541 u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3534,(R Z7255 u74 74),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z160,Z3832,(R Z7446 u105 105),Z160⟩,⟨(R u116 Z1030 116),(R Z4776 u79 79),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1901,Z5743,Z1901,Z1901⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z6829 u89 89),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z326 u5 5),Z4126,(R Z7594 u122 122),(R Z326 u5 5)⟩,⟨(R u96 Z1236 96),Z4959,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),(R Z6133 u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u125 Z3144 125),(R Z6994 u105 105),(R u125 Z3144 125),(R u125 Z3144 125)⟩⟩,⟨⟨Z568,Z4346,(R Z7815 u122 122),Z568⟩,⟨(R u96 Z1445 96),Z5146,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),Z6362,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3399,(R (R Z7155 u105 105) u122 122),Z3399,Z3399⟩⟩,⟨⟨Z745,Z4602,Z745,Z745⟩,⟨(R u32 Z1632 32),(R Z5264 u79 79),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2453 u79 79),(R Z6593 u99 99),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3615,(R Z7296 u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3874,(R Z7480 u122 122),(R Z191 u67 67)⟩,⟨(R u21 Z1101 21),Z4807,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1942,(R Z5963 u74 74),Z1942,Z1942⟩,⟨Z2959,(R (R Z6866 u105 105) u122 122),Z2959,Z2959⟩⟩,⟨⟨Z377,(R Z4194 u79 79),(R (R Z7688 u89 89) u99 99),Z377⟩,⟨Z1313,Z5037,Z1313,Z1313⟩,⟨Z2146,(R Z6194 u74 74),Z2146,Z2146⟩,⟨(R Z3210 u122 122),(R (R Z7044 u74 74) u99 99),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨(R Z617 u74 74),Z4418,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u21 Z1483 21),Z5186,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R Z2318 u61 61),Z6410,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3446,(R Z7194 u74 74),Z3446,Z3446⟩⟩,⟨⟨Z894,Z4662,Z894,Z894⟩,⟨(R u96 Z1650 96),(R Z5306 u79 79),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2475 112),Z6684,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3658,(R Z7323 u99 99),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,(R Z7374 u122 122),(R u65 Z30 65)⟩,⟨(R u51 Z955 51),Z4740,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R Z1763 u114 114),Z5454,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u116 Z2672 116),(R (R Z6755 u74 74) u99 99),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z282,Z4002,(R Z7524 u105 105),Z282⟩,⟨(R u21 Z1149 21),Z4884,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1974,Z6042,Z1974,Z1974⟩,⟨Z3029,(R Z6937 u99 99),Z3029,Z3029⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z4242 u79 79),(R (R Z7730 u89 89) u122 122),(R (R Z480 u2 2) u9 9)⟩,⟨Z1376,Z5089,Z1376,Z1376⟩,⟨Z2203,(R Z6266 u105 105),Z2203,Z2203⟩,⟨Z3319,(R Z7092 u122 122),Z3319,Z3319⟩⟩,⟨⟨Z669,Z4488,Z669,Z669⟩,⟨(R u96 Z1556 96),(R Z5222 u79 79),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2375 112),(R (R Z6500 u89 89) u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3509,(R Z7225 u74 74),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,(R Z7414 u99 99),(R u1 Z101 1)⟩,⟨(R Z1014 u52 52),Z4762,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1856 116),Z5537,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2775,(R Z6795 u89 89),Z2775,Z2775⟩⟩,⟨⟨Z305,Z4082,(R Z7564 u122 122),Z305⟩,⟨(R u32 Z1206 32),(R Z4929 u79 79),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2032 48),Z6094,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3077 u52 52),(R Z6964 u105 105),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z534 u9 9),Z4306,(R (R Z7773 u99 99) u122 122),(R Z534 u9 9)⟩,⟨Z1413,Z5120,Z1413,Z1413⟩,⟨(R u48 Z2243 48),(R Z6321 u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3375,Z7132,Z3375,Z3375⟩⟩,⟨⟨(R Z719 u74 74),Z4550,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1582 32),(R Z5243 u79 79),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),(R Z6558 u122 122),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3555,(R (R (R Z7262 u74 74) u99 99) u122 122),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z178,Z3849,(R Z7453 u99 99),Z178⟩,⟨Z1036,(R Z4780 u79 79),Z1036,Z1036⟩,⟨(R Z1920 u117 117),Z5800,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2840,(R Z6834 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z342,Z4150,(R Z7600 u99 99),Z342⟩,⟨(R u96 Z1244 96),Z4984,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),Z6150,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u125 (R Z3153 u117 117) 125),(R (R Z7002 u99 99) u105 105),(R u125 (R Z3153 u117 117) 125),(R u125 (R Z3153 u117 117) 125)⟩⟩,⟨⟨Z581,Z4362,(R Z7846 u122 122),Z581⟩,⟨(R u96 Z1452 96),Z5157,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),(R Z6368 u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3418,(R Z7174 u74 74),Z3418,Z3418⟩⟩,⟨⟨Z749,Z4622,Z749,Z749⟩,⟨(R u32 Z1637 32),(R Z5272 u79 79),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2460 48),(R Z6601 u105 105),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3619,(R Z7300 u105 105),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3878,Z7491,(R u65 Z227 65)⟩,⟨Z1114,Z4812,Z1114,Z1114⟩,⟨Z1950,Z5978,Z1950,Z1950⟩,⟨(R (R Z2968 u50 50) u57 57),Z6887,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z382,(R Z4202 u79 79),(R (R Z7694 u89 89) u122 122),Z382⟩,⟨Z1324,(R Z5060 u79 79),Z1324,Z1324⟩,⟨Z2158,(R (R Z6205 u74 74) u105 105),Z2158,Z2158⟩,⟨(R Z3236 u55 55),Z7053,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z628,Z4434,Z628,Z628⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z5200 u79 79),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u125 Z2331 125),(R Z6414 u99 99),(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨Z3454,(R Z7202 u74 74),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4672,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5342,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2480 112),Z6721,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3666,(R Z7343 u89 89),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3733,(R Z7395 u122 122),(R u65 Z62 65)⟩,⟨(R Z984 u115 115),Z4745,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u51 Z1773 51),Z5467,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z6766,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z287,Z4026,(R (R Z7532 u99 99) u105 105),Z287⟩,⟨(R u21 Z1162 21),Z4910,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1981,Z6050,Z1981,Z1981⟩,⟨Z3038,Z6946,Z3038,Z3038⟩⟩,⟨⟨Z512,Z4258,(R (R Z7738 u99 99) u122 122),Z512⟩,⟨Z1395,Z5096,Z1395,Z1395⟩,⟨Z2209,Z6293,Z2209,Z2209⟩,⟨Z3325,(R Z7100 u105 105),Z3325,Z3325⟩⟩,⟨⟨Z678,Z4498,Z678,Z678⟩,⟨(R u96 Z1560 96),(R Z5228 u79 79),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2385 112),(R (R Z6506 u89 89) u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3515,(R (R (R Z7241 u74 74) u89 89) u105 105),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z113,Z3816,Z7421,Z113⟩,⟨Z1021,Z4767,Z1021,Z1021⟩,⟨(R u116 Z1864 116),Z5618,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R Z2782 u114 114) u117 117),Z6801,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z309,Z4098,(R (R Z7581 u89 89) u105 105),Z309⟩,⟨(R u32 Z1215 32),(R Z4933 u79 79),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2041 48),Z6113,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u116 Z3098 116),(R Z6982 u89 89),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z548,Z4320,(R (R Z7780 u99 99) u105 105),Z548⟩,⟨(R u32 Z1424 32),Z5133,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2253 48),Z6330,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3384,(R (R Z7138 u99 99) u105 105),Z3384,Z3384⟩⟩,⟨⟨Z735,Z4566,Z735,Z735⟩,⟨(R u96 Z1603 96),(R Z5253 u79 79),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2410 48),(R (R Z6573 u99 99) u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3561,(R Z7270 u74 74),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z182,Z3860,(R Z7459 u99 99),Z182⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4792,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1925,(R Z5887 u74 74),Z1925,Z1925⟩,⟨(R Z2866 u52 52),(R Z6848 u99 99),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),Z4164,(R Z7609 u122 122),(R (R Z351 u67 67) u79 79)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5002,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2084,(R Z6174 u74 74),Z2084,Z2084⟩,⟨Z3158,(R Z7017 u105 105),Z3158,Z3158⟩⟩,⟨⟨Z591,Z4378,Z591,Z591⟩,⟨Z1463,Z5166,Z1463,Z1463⟩,⟨Z2292,(R Z6373 u105 105),Z2292,Z2292⟩,⟨Z3427,(R (R Z7179 u74 74) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4642,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),(R Z5287 u79 79),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2466 48),(R Z6618 u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3635,(R Z7311 u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z247,Z3882,Z7496,Z247⟩,⟨Z1137,Z4831,Z1137,Z1137⟩,⟨Z1957,(R Z5994 u99 99),Z1957,Z1957⟩,⟨(R u51 Z3004 51),Z6899,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z391,(R Z4214 u79 79),(R (R Z7700 u89 89) u99 99),Z391⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z5065 u79 79),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z6226 u74 74),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨(R u125 (R u119 Z3252 119) 125),(R Z7065 u122 122),(R u125 (R u119 Z3252 119) 125),(R u125 (R u119 Z3252 119) 125)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4446,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),(R Z5206 u79 79),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2343 u105 105),Z6420,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3460,(R Z7207 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z930,Z4686,Z930,Z930⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5422,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2484 112),(R Z6737 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3675,(R (R Z7350 u89 89) u122 122),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3741,(R Z7402 u99 99),(R u65 Z68 65)⟩,⟨Z989,Z4754,Z989,Z989⟩,⟨(R u51 Z1785 51),Z5473,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨Z2748,(R Z6776 u122 122),Z2748,Z2748⟩⟩,⟨⟨Z293,Z4050,(R Z7539 u105 105),Z293⟩,⟨(R u119 Z1184 119),Z4916,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2006 119),Z6063,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z3047 u115 115),Z6951,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z520,Z4274,(R Z7749 u105 105),Z520⟩,⟨Z1405,Z5104,Z1405,Z1405⟩,⟨Z2234,Z6309,Z2234,Z2234⟩,⟨Z3333,(R Z7120 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z694,Z4514,Z694,Z694⟩,⟨(R u32 Z1574 32),(R Z5235 u79 79),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2389 112),(R Z6533 u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3522,(R (R Z7248 u74 74) u99 99),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z148,Z3828,(R (R Z7441 u89 89) u122 122),Z148⟩,⟨(R u116 Z1025 116),(R Z4771 u79 79),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5712,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2821 119),Z6808,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z319,Z4114,(R Z7588 u99 99),Z319⟩,⟨(R u32 Z1221 32),Z4942,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),(R Z6126 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u125 Z3135 125),(R Z6987 u89 89),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨(R (R Z563 u67 67) u79 79),Z4336,(R Z7798 u105 105),(R (R Z563 u67 67) u79 79)⟩,⟨(R u32 Z1431 32),Z5141,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),Z6352,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3393,(R Z7145 u105 105),Z3393,Z3393⟩⟩,⟨⟨Z739,Z4586,Z739,Z739⟩,⟨(R u32 Z1628 32),(R Z5260 u79 79),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2430 112),(R Z6581 u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3579,(R (R Z7284 u74 74) u122 122),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z187,Z3864,Z7466,Z187⟩,⟨(R u21 Z1096 21),Z4802,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1932,(R Z5943 u122 122),Z1932,Z1932⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z6854 u99 99),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z356,Z4178,(R Z7616 u105 105),Z356⟩,⟨Z1307,Z5019,Z1307,Z1307⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6182 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3184,(R Z7034 u122 122),Z3184,Z3184⟩⟩,⟨⟨Z611,Z4400,Z611,Z611⟩,⟨(R u21 Z1474 21),Z5178,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2304,Z6393,Z2304,Z2304⟩,⟨Z3436,(R Z7188 u74 74),Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4654,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1646 96),(R Z5298 u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),(R (R Z6642 u105 105) u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3644,(R Z7317 u122 122),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z267,Z3886,(R (R Z7513 u89 89) u99 99),Z267⟩,⟨Z1141,Z4861,Z1141,Z1141⟩,⟨Z1966,(R Z6018 u122 122),Z1966,Z1966⟩,⟨Z3009,(R Z6907 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z404,(R Z4222 u79 79),(R Z7707 u89 89),Z404⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),(R Z5069 u79 79),(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6242,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7075 u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z652,Z4458,Z652,Z652⟩,⟨(R u32 Z1532 32),(R Z5212 u79 79),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),Z6432,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3465,(R Z7213 u74 74),Z3465,Z3465⟩⟩,⟨⟨(R Z934 u114 114),Z4706,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5434,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2519 113),(R Z6741 u105 105),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3684,Z7357,Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36374 ok36374)
