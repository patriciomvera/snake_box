import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s31383 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 3228003) (lf 2113546) (lf 2113546)) (node (lf 97318121824393) (lf 8855401018067335692328) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560226109437932765320) (lf 1157560359734657128) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792233005) (lf 9076843001849941131286) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112709673787525) (lf 8043483056850111528976) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702673) (lf 8043735281518988918842) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 7231763265011608305676) (lf 16174948553) (lf 16174948553)) (node (lf 140204310421719) (lf 1126027463748436072) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118208171532435) (lf 7526983236581629083676) (lf 118208171532435) (lf 118208171532435)) (node (lf 8254906427) (lf 738678858970333196) (lf 8254906427) (lf 8254906427)) (node (lf 138003542139083) (lf 135249460641806) (lf 138003542139083) (lf 138003542139083)) (lf 9445881521099733975230)) (node (node (lf 52228882915343) (lf 6715425577628246376478) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515697) (lf 1125988427595989014) (lf 1515697) (lf 1515697)) (node (lf 1810593) (lf 135250265948186) (lf 1810593) (lf 1810593)) (lf 3326245))) (node (node (node (lf 10134560903) (lf 3506545) (lf 10134560903) (lf 10134560903)) (node (lf 12550791341) (lf 8043618181331607306286) (lf 12550791341) (lf 12550791341)) (node (lf 114912724082829) (lf 6124958618387998687240) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399170220) (lf 8560036937906308562980) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 43433863553039) (lf 9297915697060171284496) (lf 43433863553039) (lf 43433863553039)) (node (lf 12617973941) (lf 9372026963314640552008) (lf 12617973941) (lf 12617973941)) (node (lf 120960776315076) (lf 135249326424076) (lf 120960776315076) (lf 120960776315076)) (lf 136905775456441)) (node (node (lf 101715094462601) (lf 9297933718055750565916) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107741) (lf 738678859104550926) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 6125057700878335901710) (lf 6241820701) (lf 6241820701)) (lf 3260675)) (node (node (lf 270367) (lf 7822257243650597011486) (lf 270367) (lf 270367)) (node (lf 125907840344261) (lf 1157562553523453978) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 137450094542886) (lf 15638241477) (lf 15638241477)) (lf 3162419))) (node (node (node (lf 1188989885655154697) (lf 3195259) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 15906349229) (lf 9372080995515052818484) (lf 15906349229) (lf 15906349229)) (node (lf 8707854109071898083468) (lf 135249057988616) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577380161132188794928) (lf 1107996570014367780) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 927837190414786694) (lf 6862891440528599253016) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 105015642742935) (lf 9372081028500401651824) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 9076536751577721241612) (lf 135804116066455) (lf 135804116066455)) (lf 13946297033705294348346)) (node (node (lf 10404368998033204142090) (lf 7822257242551085383708) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8523341879) (lf 11007172644) (lf 8523341879) (lf 8523341879)) (node (lf 8523604059) (lf 909834886398377998) (lf 8523604059) (lf 8523604059)) (lf 3244303)) (node (node (lf 125906229502117) (lf 9371909846634584522782) (lf 125906229502117) (lf 125906229502117)) (node (lf 113812943986823) (lf 111061815795750) (lf 113812943986823) (lf 113812943986823)) (node (lf 1908841) (lf 129757942218856) (lf 1908841) (lf 1908841)) (lf 3293509))) (node (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 12819226767) (lf 8855401025763917086774) (lf 12819226767) (lf 12819226767)) (node (lf 14966972615) (lf 7231871349203642138632) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 1126010968658100262) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252850316) (lf 6715425574329711493144) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639513) (lf 1157516372826439688) (lf 8120639513) (lf 8120639513)) (node (lf 14564384969) (lf 9076689873965052117004) (lf 14564384969) (lf 14564384969)) (lf 8389615677)) (node (node (lf 1286173) (lf 9298140883638609985564) (lf 1286173) (lf 1286173)) (node (lf 516145) (lf 17248993398) (lf 516145) (lf 516145)) (node (lf 778333) (lf 90170020102166) (lf 778333) (lf 778333)) (lf 3277083)) (node (node (lf 1035927981531660455) (lf 7379517376979811090472) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912455614661) (lf 1126007669787672644) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052579048063176) (lf 9224110709665224228886) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195219)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 9371927866530652176424) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410416455883) (lf 1157562559026380908) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057823949) (lf 8560027925209495666714) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112711552966797) (lf 6862900443329807499280) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686381) (lf 9371909862027747311674) (lf 16174686381) (lf 16174686381)) (node (lf 185823505596500) (lf 8707502790911056789516) (lf 185823505596500) (lf 185823505596500)) (lf 9372063017957968363734)) (node (node (lf 6715326495144419672198) (lf 8043492070646436053020) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16845873339) (lf 882794047046451212) (lf 16845873339) (lf 16845873339)) (node (lf 138003407790235) (lf 6124994650483552600078) (lf 138003407790235) (lf 138003407790235)) (lf 1056889)) (node (node (lf 86441664369572614550798350) (lf 8043591150937750011934) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105521) (lf 747686059164614682) (lf 2105521) (lf 2105521)) (node (lf 2105553) (lf 108862657576996) (lf 2105553) (lf 2105553)) (lf 3260711))) (node (node (node (lf 11208351879) (lf 3309941) (lf 11208351879) (lf 11208351879)) (node (lf 1523884) (lf 9150485876150976970798) (lf 1523884) (lf 1523884)) (node (lf 130306960629963) (lf 8559928836122088685576) (lf 130306960629963) (lf 130306960629963)) (node (lf 17114734767) (lf 7305793448880598712356) (lf 17114734767) (lf 17114734767))) (node (node (lf 43433863667727) (lf 7896026197850478526480) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 9150548947436481200212) (lf 1499191) (lf 1499191)) (node (lf 6376054855) (lf 909809597496344588) (lf 6376054855) (lf 6376054855)) (lf 1153058409375531192)) (node (node (lf 972878685320454294) (lf 6862999529118679597084) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16980091067) (lf 891801246435426318) (lf 16980091067) (lf 16980091067)) (node (lf 14832853205) (lf 8560027918612425900046) (lf 14832853205) (lf 14832853205)) (lf 3326211)) (node (node (lf 1319071) (lf 9150422816960100646942) (lf 1319071) (lf 1319071)) (node (lf 7822338331541218279556) (lf 1157532867380150308) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 129755526299716) (lf 15369543845) (lf 15369543845)) (lf 3326259))) (node (node (node (lf 110510650499205) (lf 3375485) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739076749) (lf 9150422830154240180278) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322848423588720590862) (lf 7231799291609604079624) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16175145137) (lf 909834888008990758) (lf 16175145137) (lf 16175145137))) (node (node (lf 26939175854089) (lf 6420178589958019465240) (lf 26939175854089) (lf 26939175854089)) (node (lf 855785096552431766) (lf 88520216551438) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1108004270018969750) (lf 909818393589497868) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 140204578857179)) (node (node (lf 102814874558611) (lf 9150422815860589019164) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325111) (lf 13154656324) (lf 12819325111) (lf 12819325111)) (node (lf 6375989279) (lf 9224254820455253835790) (lf 6375989279) (lf 6375989279)) (lf 3490065)) (node (node (lf 1026915284316102788) (lf 9371927861033094037534) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7896134315035445444742) (lf 1062940782329954342) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500509225) (lf 137454792163436) (lf 66527500509225) (lf 66527500509225)) (lf 3227975))) (node (node (node (lf 15944059559947) (lf 981891933633462330) (lf 15944059559947) (lf 15944059559947)) (node (lf 12819226791) (lf 9150666024534118629430) (lf 12819226791) (lf 12819226791)) (node (lf 5436465169) (lf 8560172030501967134728) (lf 5436465169) (lf 5436465169)) (node (lf 69826975031351) (lf 8707755023276515573828) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10335994003) (lf 9150404799263056248856) (lf 10335994003) (lf 10335994003)) (node (lf 16711622839) (lf 111059801481224) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 1126010966913269772) (lf 16711885013) (lf 16711885013)) (lf 1153060609606910140)) (node (node (lf 10478164982626875817996) (lf 6715371534432717832222) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 466993) (lf 738678859641421846) (lf 466993) (lf 466993)) (node (lf 761937) (lf 13557219350) (lf 761937) (lf 761937)) (lf 3440925)) (node (node (lf 1384489) (lf 9150404808059149271080) (lf 1384489) (lf 1384489)) (node (lf 128107132035271) (lf 1062958374515998790) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579047833768) (lf 9076545764274534137878) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342675)))) (node (node (node (node (lf 9463472261) (lf 3359083) (lf 9463472261) (lf 9463472261)) (node (lf 128104447385737) (lf 9372062974519473537064) (lf 128104447385737) (lf 128104447385737)) (node (lf 119860593516738) (lf 6051162634893771505672) (lf 119860593516738) (lf 119860593516738)) (node (lf 132507057627309) (lf 8707745992987516633114) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828892453732493) (lf 8043492064049366286352) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 20535754804) (lf 9371927876426256826426) (lf 20535754804) (lf 20535754804)) (node (lf 1744981) (lf 84671790792716) (lf 1744981) (lf 1744981)) (lf 9372063017957162926262)) (node (node (lf 7896026205551489900678) (lf 9371657643955939688476) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1126004373065261210) (lf 111060070703116) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956933029609626) (lf 8707538820807587446798) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105593)) (node (node (lf 105014031999119) (lf 7896026205547059920926) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630403) (lf 1157533966220705818) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 135250937036836) (lf 1892581) (lf 1892581)) (lf 3457321))) (node (node (node (lf 13356032135) (lf 3277175) (lf 13356032135) (lf 13356032135)) (node (lf 11068532865974057410572) (lf 9150666020136072118318) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306155323533) (lf 84671522357256) (lf 130306155323533) (lf 130306155323533)) (node (lf 15503843503) (lf 9076680879959936892964) (lf 15503843503) (lf 15503843503))) (node (node (lf 9961593105864873598986) (lf 7822320286348798918672) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4228309015) (lf 9371927891819419615318) (lf 4228309015) (lf 4228309015)) (node (lf 7986667543) (lf 7305604284502109274124) (lf 7986667543) (lf 7986667543)) (lf 69827377979451)) (node (node (lf 32437673631771) (lf 6863008536317934354460) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 1044923633766301710) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 7231871352502177021966) (lf 14832804045) (lf 14832804045)) (lf 3514795)) (node (node (lf 1351717) (lf 7896107270340352737310) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1107975679092113444) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 127556637229126) (lf 15638257863) (lf 15638257863)) (lf 3440961))) (node (node (node (lf 110512261177481) (lf 3473789) (lf 110512261177481) (lf 110512261177481)) (node (lf 11142112670088899641358) (lf 9150485880549023481910) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912858300559) (lf 7305604282303086018568) (lf 114912858300559) (lf 114912858300559)) (node (lf 16779231475) (lf 909835987520634918) (lf 16779231475) (lf 16779231475))) (node (node (lf 82209907429036952849072140) (lf 7379409281792660979736) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651826838) (lf 725157614459142152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401673) (lf 9224119711366920847372) (lf 5973401673) (lf 5973401673)) (lf 1144052860663513306)) (node (node (lf 120407194820755) (lf 8043681221830785957916) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819292335) (lf 1654945) (lf 12819292335) (lf 12819292335)) (node (lf 17114587355) (lf 9076689875064563744782) (lf 17114587355) (lf 17114587355)) (lf 3293463)) (node (node (lf 30239724216359) (lf 9297942731852075089960) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 1125991177113255974) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 9076491721079005593622) (lf 132506789388489) (lf 132506789388489)) (lf 3424585))) (node (node (node (lf 42333143932939) (lf 6715299469142098378768) (lf 42333143932939) (lf 42333143932939)) (node (lf 7583703087) (lf 8043681238323460374586) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 8560181037701221892104) (lf 7583965201) (lf 7583965201)) (node (lf 140204444672243) (lf 1044946177512767558) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 47832447000599) (lf 7896161310237346398232) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416524441) (lf 1107974028146950152) (lf 12416524441) (lf 12416524441)) (node (lf 16711884953) (lf 84671925010446) (lf 16711884953) (lf 16711884953)) (lf 14093889002893577470046)) (node (node (lf 990895282853224602) (lf 8043537107742221467678) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564857) (lf 891801246972297238) (lf 1564857) (lf 1564857)) (node (lf 1827037) (lf 137449020801046) (lf 1827037) (lf 1827037)) (lf 3408159)) (node (node (lf 26940786647049) (lf 8855274917277769089064) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 1126008769299300422) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 9224254824853300346902) (lf 1941613) (lf 1941613)) (lf 3408225)))) (node (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 8560081976655523119240) (lf 9150548925446248644652) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12249124504285802504204) (lf 909804099669688328) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104127393965) (lf 9224416956638909235226) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 25839664226315) (lf 7379454313390888255504) (lf 25839664226315) (lf 25839664226315)) (node (lf 4094074917) (lf 8855401035659521736776) (lf 4094074917) (lf 4094074917)) (node (lf 120960776315076) (lf 108861046964236) (lf 120960776315076) (lf 120960776315076)) (lf 8121147481)) (node (node (lf 10330428900450345598984) (lf 8043537106642709839900) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389107771) (lf 1125988426924900364) (lf 8389107771) (lf 8389107771)) (node (lf 6241869901) (lf 7231817309306648477710) (lf 6241869901) (lf 6241869901)) (lf 3195139)) (node (node (lf 8191210140627843104918) (lf 9297978755151535980574) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 178125984563269) (lf 1062938033081122842) (lf 178125984563269) (lf 178125984563269)) (node (lf 1892547) (lf 13557350438) (lf 1892547) (lf 1892547)) (lf 3506477))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684992677) (lf 7822338320538517733428) (lf 12684992677) (lf 12684992677)) (node (lf 8117504253868195217548) (lf 108860778528776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131956832059566) (lf 9076689887159191650340) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 113810124955783) (lf 9371846788543219826704) (lf 113810124955783) (lf 113810124955783)) (node (lf 65424633159703) (lf 9372063002007264231514) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 7305649320498383061004) (lf 119311441649815) (lf 119311441649815)) (lf 69827243630683)) (node (node (lf 32437673615371) (lf 9150404801462079504412) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228341791) (lf 1125988427059118094) (lf 4228341791) (lf 4228341791)) (node (lf 14832738461) (lf 8707610878401625505806) (lf 14832738461) (lf 14832738461)) (lf 3293449)) (node (node (lf 160532187676709) (lf 7896161313535881281566) (lf 160532187676709) (lf 160532187676709)) (node (lf 179225630408775) (lf 882796797234806822) (lf 179225630408775) (lf 179225630408775)) (node (lf 1892519) (lf 15570911336) (lf 1892519) (lf 1892519)) (lf 3547567))) (node (node (node (lf 7379454313395251101828) (lf 3383707) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879702695) (lf 9150512902146787754038) (lf 11879702695) (lf 11879702695)) (node (lf 113813078204559) (lf 8560027915313891016712) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389304373) (lf 9224263840848648126502) (lf 8389304373) (lf 8389304373))) (node (node (lf 97316510998665) (lf 6715371531134182948888) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639543) (lf 1157509775756574728) (lf 8120639543) (lf 8120639543)) (node (lf 5973385241) (lf 9076680866765797359628) (lf 5973385241) (lf 5973385241)) (lf 1144052310303523002)) (node (node (lf 981871590655615122) (lf 8043735265026314502172) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114325151) (lf 15838576673) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 1107996568537972750) (lf 14967038111) (lf 14967038111)) (lf 3473689)) (node (node (lf 161631833538599) (lf 7600869298665473605672) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729259986953) (lf 1044942876494856260) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803273) (lf 909817294748942358) (lf 136905372803273) (lf 136905372803273)) (lf 3490125))) (node (node (node (lf 9887652997286160605194) (lf 7895891089861657165840) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583703081) (lf 8043699252721969889338) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 5534662810227242549260) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672215) (lf 8707908146763358076998) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1252047979033116695) (lf 6641539521041959993372) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1531963) (lf 725157614727577612) (lf 1531963) (lf 1531963)) (node (lf 67626206978075) (lf 108861181181966) (lf 67626206978075) (lf 67626206978075)) (lf 17114816759)) (node (node (lf 17044242358287) (lf 6862972508620426952734) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548473) (lf 1157552657650221078) (lf 1548473) (lf 1548473)) (node (lf 1826977) (lf 108861986488346) (lf 1826977) (lf 1826977)) (lf 3195173)) (node (node (lf 97318121824421) (lf 8043681228427855724584) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595131529) (lf 141303754604662) (lf 128106595131529) (lf 128106595131529)) (node (lf 59930564993069) (lf 1062960572801056790) (lf 59930564993069) (lf 59930564993069)) (lf 3514795))))) (node (node (node (node (node (lf 1106053) (lf 3260771) (lf 1106053) (lf 1106053)) (node (lf 128104984289447) (lf 9150548923247225389096) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262138234951729288) (lf 1157562558757945448) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429734148749316948012) (lf 9224416954439885979670) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 112710479126669) (lf 6198817656675055681552) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686383) (lf 9371900854828492554298) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 7305550241306580729868) (lf 14027399313) (lf 14027399313)) (node (lf 140204310421687) (lf 1108015264262176876) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118209782145171) (lf 7600770212876601507868) (lf 118209782145171) (lf 118209782145171)) (node (lf 67624193450011) (lf 1157515273583230988) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510733373595) (lf 137448483930126) (lf 121510733373595) (lf 121510733373595)) (lf 2105473)) (node (node (lf 52231030431771) (lf 6862999530218191224862) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515681) (lf 1157562553255018518) (lf 1515681) (lf 1515681)) (node (lf 1777873) (lf 137449289236506) (lf 1777873) (lf 1777873)) (lf 3162407))) (node (node (node (lf 11208302727) (lf 3539313) (lf 11208302727) (lf 11208302727)) (node (lf 12483674284) (lf 9297996778346138517550) (lf 12483674284) (lf 12483674284)) (node (lf 121509793849541) (lf 7231763262812585050120) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135037413527748780) (lf 8707610890496253411364) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 25840603750411) (lf 6715398548333900709904) (lf 25840603750411) (lf 25840603750411)) (node (lf 12349513892) (lf 9372062992111659581512) (lf 12349513892) (lf 12349513892)) (node (lf 1761367) (lf 137448349712396) (lf 1761367) (lf 1761367)) (lf 1153058410315186392)) (node (node (lf 119307280507017) (lf 6862972507520915324956) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685107381) (lf 747686058359308302) (lf 12685107381) (lf 12685107381)) (node (lf 8389369933) (lf 7231862345302922264590) (lf 8389369933) (lf 8389369933)) (lf 3285391)) (node (node (lf 270365) (lf 7896044219945569435678) (lf 270365) (lf 270365)) (node (lf 112713432342661) (lf 747687708901818404) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 108864805060676) (lf 15638241445) (lf 15638241445)) (lf 3195187))) (node (node (node (lf 1188989886728896521) (lf 3219847) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 15906218125) (lf 7379535399074901999670) (lf 15906218125) (lf 15906218125)) (node (lf 1695823) (lf 137448081276936) (lf 1695823) (lf 1695823)) (node (lf 13577380161131920359472) (lf 1126010968523882532) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 927837191354318991) (lf 7895909108658213191704) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135802505322663) (lf 9372081032898448162936) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568621101254) (lf 9224110704167666089996) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 140204713140467)) (node (node (lf 10404369013426501148682) (lf 7896044218846057807900) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228243487) (lf 17248321572) (lf 4228243487) (lf 4228243487)) (node (lf 6376087583) (lf 8560172033800502018062) (lf 6376087583) (lf 6376087583)) (lf 3375377)) (node (node (lf 125905692565637) (lf 8855419026968287068190) (lf 125905692565637) (lf 125905692565637)) (node (lf 118210990497927) (lf 141300801519654) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642313) (lf 135255500439656) (lf 66528037642313) (lf 66528037642313)) (lf 3342661))) (node (node (node (lf 1812045835) (lf 878288799225069596) (lf 1812045835) (lf 1812045835)) (node (lf 1564847) (lf 9150548930943806783542) (lf 1564847) (lf 1564847)) (node (lf 13893165199) (lf 7305658325498614562824) (lf 13893165199) (lf 13893165199)) (node (lf 69827109511255) (lf 9076861025044543668262) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7674638256168252850312) (lf 7896017195049270280216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639157) (lf 882794046778015752) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 9224263826554996965388) (lf 16711885015) (lf 16711885015)) (lf 8389500989)) (node (node (lf 33537051025421) (lf 9371927859933582409756) (lf 33537051025421) (lf 33537051025421)) (node (lf 1056831) (lf 16778535034) (lf 1056831) (lf 1056831)) (node (lf 778329) (lf 91269531746326) (lf 778329) (lf 778329)) (lf 3293467)) (node (node (lf 1035923583082487942) (lf 7600878305864728363048) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 119310502125765) (lf 111063963279430) (lf 119310502125765) (lf 119310502125765)) (node (lf 9150666052579048063144) (lf 7231871356900223533078) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227987)))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (node (lf 97318121808009) (lf 9298239969427482083368) (lf 97318121808009) (lf 97318121808009)) (node (lf 981897982156300482) (lf 1157562559697469558) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132507057823917) (lf 9076536759274302636058) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 774704907479523460) (lf 7379409277394614468624) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16174686377) (lf 8855419042361449857082) (lf 16174686377) (lf 16174686377)) (node (lf 22683500628) (lf 9076437672385918910476) (lf 22683500628) (lf 22683500628)) (lf 9372063017957968363702)) (node (node (lf 7895918115861830975622) (lf 8855148809891132719132) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819325083) (lf 891801246301208588) (lf 12819325083) (lf 12819325083)) (node (lf 1126021967399051466) (lf 7231799294908138962958) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 1056881)) (node (node (lf 86441664369572614550765582) (lf 9297969747952281223198) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105505) (lf 1157516374034399258) (lf 2105505) (lf 2105505)) (node (lf 1712289) (lf 13557334052) (lf 1712289) (lf 1712289)) (lf 3309863))) (node (node (node (lf 13355835527) (lf 3342709) (lf 13355835527) (lf 13355835527)) (node (lf 1523886) (lf 8855401021365870575662) (lf 1523886) (lf 1523886)) (node (lf 121509793849485) (lf 8707502788712033533960) (lf 121509793849485) (lf 121509793849485)) (node (lf 16174932143) (lf 909834887874773028) (lf 16174932143) (lf 16174932143))) (node (node (lf 9961448981879765196810) (lf 9150404794865009737744) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3825655847) (lf 9371909876321398472788) (lf 3825655847) (lf 3825655847)) (node (lf 6376054807) (lf 6051225687487578062860) (lf 6376054807) (lf 6376054807)) (lf 2056315)) (node (node (lf 972878685320454280) (lf 7822230220953321111580) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058221) (lf 1157533965415399438) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 8707601871202370748430) (lf 14832853197) (lf 14832853197)) (lf 3350935)) (node (node (lf 1319069) (lf 9297996769550045495326) (lf 1319069) (lf 1319069)) (node (lf 8412634141899923931268) (lf 891802896977936420) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1062977070777794724) (lf 135253084520516) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3350935))) (node (node (node (lf 92919001325701) (lf 3391869) (lf 92919001325701) (lf 92919001325701)) (node (lf 8707709976289488437388) (lf 9297996782744185028662) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322848423588720590862) (lf 6051225685288554807304) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16174948529) (lf 8560172046994641551398) (lf 16174948529) (lf 16174948529))) (node (node (lf 44531361898505) (lf 6641539518842936737816) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107989974287311014) (lf 1319041) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9076798002144061472918) (lf 8560036924712169029644) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204578857147)) (node (node (lf 120407060603027) (lf 9297996768450533867548) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325103) (lf 13288874054) (lf 12819325103) (lf 12819325103)) (node (lf 8523603999) (lf 909835985910022158) (lf 8523603999) (lf 8523603999)) (lf 3522833)) (node (node (lf 1026919682362613892) (lf 9372062969021915398174) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486430125394151096454) (lf 1157554857747251238) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621357445551554600) (lf 137455463252086) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3260743))) (node (node (node (lf 24740152582155) (lf 954875284275494988) (lf 24740152582155) (lf 24740152582155)) (node (lf 11745419407) (lf 9298276005921082507318) (lf 11745419407) (lf 11745419407)) (node (lf 5436448841) (lf 8707745983091911983112) (lf 5436448841) (lf 5436448841)) (node (lf 1684415537923153974) (lf 9076689904751377694788) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1237015) (lf 8043618169236979400728) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 111059802267656) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 8707908114877520871436) (lf 14564368537) (lf 14564368537)) (lf 1153060609606779068)) (node (node (lf 10478164998020239958042) (lf 6862945487022662680606) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1056817) (lf 747686058896179222) (lf 1056817) (lf 1056817)) (node (lf 1056857) (lf 127553416003606) (lf 1056857) (lf 1056857)) (lf 3473693)) (node (node (lf 22542605918217) (lf 7379535391378320605224) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 1157554859894734918) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052578913616040) (lf 7305793441184017317910) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391835)))) (node (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160329) (lf 7896026213243641315372) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679437) (lf 6124949611188743929864) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 9224254827052323602458) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828892453707908) (lf 6641584550441164013584) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 20535787572) (lf 9150666026733141884986) (lf 20535787572) (lf 20535787572)) (node (lf 761941) (lf 90169349013516) (lf 761941) (lf 761941)) (lf 9372058511608756486326)) (node (node (lf 7896026205551422750854) (lf 6641584557038233780252) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094124085) (lf 1044923633632083980) (lf 4094124085) (lf 4094124085)) (node (lf 1126020867820175514) (lf 9224047654872394416142) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2105585)) (node (node (lf 122606218043535) (lf 8043600158137004769310) (lf 122606218043535) (lf 122606218043535)) (node (lf 1663171) (lf 111061480194074) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 137449960325156) (lf 1990885) (lf 1990885)) (lf 3506473))) (node (node (node (lf 7305658333200028598407) (lf 3309943) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879686309) (lf 9372062977818008420398) (lf 11879686309) (lf 11879686309)) (node (lf 130305886822541) (lf 90169080578056) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114456239) (lf 9224254832549881741348) (lf 17114456239) (lf 17114456239))) (node (node (lf 96216999387271) (lf 7896107262643771342864) (lf 96216999387271) (lf 96216999387271)) (node (lf 3691307031) (lf 9150666042126304673878) (lf 3691307031) (lf 3691307031)) (node (lf 65427317907479) (lf 8559982881516640485388) (lf 65427317907479) (lf 65427317907479)) (lf 68727732002907)) (node (node (lf 50029859676187) (lf 7379517370382741323804) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 1062938032275816462) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 7305658328797149446158) (lf 16980353237) (lf 16980353237)) (lf 3547567)) (node (node (lf 1315079681447624741) (lf 8043681222930297585694) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 47834058006599) (lf 1157560355171254308) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257831) (lf 129755660517446) (lf 15638257831) (lf 15638257831)) (lf 3473729))) (node (node (node (lf 110512261243017) (lf 3506557) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702695) (lf 7896125297933001785398) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 6125057697579801018376) (lf 14027448519) (lf 14027448519)) (node (lf 8389599317) (lf 8560181054193896308774) (lf 8389599317) (lf 8389599317))) (node (node (lf 82209907429036952849072136) (lf 7895918115857467949080) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107989974220062870) (lf 10805641224) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901719) (lf 7305793435686459179020) (lf 8120901719) (lf 8120901719)) (lf 1144052860663513274)) (node (node (lf 120409073901723) (lf 8043699236229295472668) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325175) (lf 1654913) (lf 17114325175) (lf 17114325175)) (node (lf 14967070879) (lf 9224263827654508593166) (lf 14967070879) (lf 14967070879)) (lf 3326231)) (node (node (lf 1324087980348211239) (lf 9371729708147047514152) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259987013) (lf 1157562554328760358) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 6125057705276382412822) (lf 136904835899593) (lf 136904835899593)) (lf 3490121))) (node (node (node (lf 24740957921293) (lf 7379382255796850196496) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288703017) (lf 8855337977568157040698) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 1044946173352017928) (lf 14027448525) (lf 14027448525)) (node (lf 136905775538391) (lf 1062960576022282310) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 47832447049751) (lf 6198817663272125448220) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622825) (lf 1157560353292206088) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 90169483231246) (lf 1794139) (lf 1794139)) (lf 115457138711704186634616894)) (node (node (lf 8117414157133615939724) (lf 6862963501421172195358) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564849) (lf 1157533965952270358) (lf 1564849) (lf 1564849)) (node (lf 1827033) (lf 90170288537626) (lf 1827033) (lf 1827033)) (lf 3440927)) (node (node (lf 57727112224777) (lf 9150422822457658785832) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 1157562556476244038) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930667) (lf 8560181045397803286550) (lf 68727060930667) (lf 68727060930667)) (lf 3440993)))) (node (node (node (node (lf 13221798021) (lf 3408241) (lf 13221798021) (lf 13221798021)) (node (lf 8560118005452542083208) (lf 7600878309163263246382) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827939109294114897932) (lf 8559919828922833928200) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135039063399366860) (lf 7231871364596804927524) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 43431850270731) (lf 7527028265980833103888) (lf 43431850270731) (lf 43431850270731)) (node (lf 434213) (lf 9150548940839411433544) (lf 434213) (lf 434213)) (node (lf 14765719765) (lf 13557137420) (lf 14765719765) (lf 14765719765)) (lf 8121147449)) (node (node (lf 10330573028833030774806) (lf 6862963500321660567580) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094074909) (lf 10805690382) (lf 4094074909) (lf 4094074909)) (node (lf 8389369947) (lf 7305604285601620901902) (lf 8389369947) (lf 8389369947)) (lf 3219847)) (node (node (lf 8191210140627843104910) (lf 7379535385880762466334) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178126521434181) (lf 1107974029354909722) (lf 178126521434181) (lf 178126521434181)) (node (lf 1990851) (lf 127554489745446) (lf 1990851) (lf 1990851)) (lf 3522861))) (node (node (node (lf 40134926016521) (lf 3473785) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611185293) (lf 8043735278220454035508) (lf 11611185293) (lf 11611185293)) (node (lf 8707800064226900869260) (lf 13557104648) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654084542638) (lf 9224263839749136498724) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 113811198828687) (lf 9298122862643030704144) (lf 113811198828687) (lf 113811198828687)) (node (lf 101717107859607) (lf 9372081016405773746266) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 909817294077853708) (lf 135804250415255) (lf 135804250415255)) (lf 69827243630651)) (node (node (lf 50029859659787) (lf 7379535384781250838556) (lf 50029859659787) (lf 50029859659787)) (node (lf 8523341883) (lf 1157562552718147598) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 9076545759876487626766) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 99517413531813) (lf 8043735266125826129950) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167279687) (lf 1157532867514368038) (lf 179226167279687) (lf 179226167279687)) (node (lf 16577781959) (lf 15839346796) (lf 16577781959) (lf 16577781959)) (lf 3178821))) (node (node (node (lf 7379454317793297612932) (lf 3441023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819226791) (lf 7896161326730020814902) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 8707601867903835865096) (lf 14966972619) (lf 14966972619)) (node (lf 204517485248596) (lf 1044946175365283878) (lf 204517485248596) (lf 204517485248596))) (node (node (lf 114908697043081) (lf 7379454317788934766616) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825639449) (lf 738678858701897736) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 9224254819355742208012) (lf 5973286937) (lf 5973286937)) (lf 2072701)) (node (node (lf 981886983952629915) (lf 8043744272225569259548) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9371806279240076607646) (lf 15839010924) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587343) (lf 1126010967047487502) (lf 17114587343) (lf 17114587343)) (lf 3490073)) (node (node (lf 100617059377319) (lf 8855247895680004816936) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874309) (lf 1157552660737228868) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803241) (lf 8560027923010472411158) (lf 136905372803241) (lf 136905372803241)) (lf 3359055))) (node (node (node (lf 9887797121270329483274) (lf 5829873768000938803216) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7583703057) (lf 8043708259921224646714) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 5682236762817187397644) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672183) (lf 9076843028238220197958) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 87421443301523) (lf 6715326497336932417564) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094124059) (lf 10805673996) (lf 4094124059) (lf 4094124059)) (node (lf 67626341195803) (lf 13557153806) (lf 67626341195803) (lf 67626341195803)) (lf 140204578889951)) (node (node (lf 34636696870935) (lf 7379481342685233922078) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548465) (lf 1062938032812687382) (lf 1548465) (lf 1548465)) (node (lf 1810649) (lf 13557252122) (lf 1810649) (lf 1810649)) (lf 3227941)) (node (node (lf 101716168335525) (lf 9298059825442386935848) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906121) (lf 137452510781562) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930637) (lf 1107996569074843670) (lf 68727060930637) (lf 68727060930637)) (lf 3539297))))) (node (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 101716168335497) (lf 8855419032465845207080) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443769480) (lf 1157560360003092588) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788191944845393964) (lf 7231862351899992031258) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 112711552868493) (lf 6346391609265000529936) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686313) (lf 8043744288718243676218) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 909805199449767948) (lf 16174948497) (lf 16174948497)) (node (lf 135805995245751) (lf 1126035160329830518) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782210711) (lf 7822131141761518780444) (lf 118209782210711) (lf 118209782210711)) (node (lf 8254873627) (lf 747686058225090572) (lf 8254873627) (lf 8254873627)) (node (lf 138003676356811) (lf 5682272792713718054926) (lf 138003676356811) (lf 138003676356811)) (lf 1056895)) (node (node (lf 34636696838159) (lf 7822230222052832739358) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105529) (lf 738678859909857306) (lf 2105529) (lf 2105529)) (node (lf 2105561) (lf 91270471270436) (lf 2105561) (lf 2105561)) (lf 3211559))) (node (node (node (lf 13355786375) (lf 3178869) (lf 13355786375) (lf 13355786375)) (node (lf 12483674284) (lf 9371783754641110941742) (lf 12483674284) (lf 12483674284)) (node (lf 130305886871749) (lf 7305550239107557474312) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175128751) (lf 9076545771971115532324) (lf 16175128751) (lf 16175128751))) (node (node (lf 43432789794827) (lf 7379481334988652527632) (lf 43432789794827) (lf 43432789794827)) (node (lf 12617949348) (lf 9150539935839179931724) (lf 12617949348) (lf 12617949348)) (node (lf 5973401671) (lf 6051207673089068548108) (lf 5973401671) (lf 5973401671)) (lf 1153058410315055288)) (node (node (lf 119309428007063) (lf 7379481341585722294300) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685107373) (lf 1157516373229092878) (lf 12685107373) (lf 12685107373)) (node (lf 6241755165) (lf 7305649321597894688782) (lf 6241755165) (lf 6241755165)) (lf 3293443)) (node (node (lf 270361) (lf 8043618172535514284062) (lf 270361) (lf 270361)) (node (lf 125907571875973) (lf 1157516374705487908) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676933) (lf 13557596228) (lf 15906676933) (lf 15906676933)) (lf 3277107))) (node (node (node (lf 92918464454791) (lf 3244411) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304007577765) (lf 7896044233139708969014) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104501263) (lf 6051207670890045292552) (lf 52232104501263) (lf 52232104501263)) (node (lf 111225898279994892218925104) (lf 9076843009546522525732) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 927837191354310790) (lf 8043483061248158040088) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 135802505322647) (lf 88519813898248) (lf 135802505322647) (lf 135802505322647)) (node (lf 999917878962077846) (lf 7231871351402665394188) (lf 999917878962077846) (lf 999917878962077846)) (lf 139105067229371)) (node (node (lf 102815008792731) (lf 8043618171436002656284) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341871) (lf 11141390374) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 8707745986390446866446) (lf 8523604055) (lf 8523604055)) (lf 3440913)) (node (node (lf 810742502202318980) (lf 9150566932148176764958) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 118211393151111) (lf 1044926383820439590) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642281) (lf 137454523727976) (lf 66528037642281) (lf 66528037642281)) (lf 3162439))) (node (node (node (lf 1812062219) (lf 981891931620196380) (lf 1812062219) (lf 1812062219)) (node (lf 1433743) (lf 9298122883533751631926) (lf 1433743) (lf 1433743)) (node (lf 8191291231262545068174) (lf 909818393321062408) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69827109511223) (lf 909835989533900868) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674638256168252833928) (lf 7379517368183718068248) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639145) (lf 891801246032773128) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 1044946173620453388) (lf 14564384921) (lf 14564384921)) (lf 114852675792889672121417788)) (node (node (lf 51129237069837) (lf 6420223629252828135454) (lf 51129237069837) (lf 51129237069837)) (node (lf 499769) (lf 17249026170) (lf 499769) (lf 499769)) (node (lf 778321) (lf 107762206408726) (lf 778321) (lf 778321)) (lf 3375389)) (node (node (lf 1035927981128999046) (lf 7896026211044618059816) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128106595147973) (lf 1044943976006484038) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855486620552901755048) (lf 7305658333195195957270) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3277139)))) (node (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 101716168319113) (lf 9372026945722454507560) (lf 101716168319113) (lf 101716168319113)) (node (lf 113263389532354) (lf 5239505895649074839560) (lf 113263389532354) (lf 113263389532354)) (node (lf 139104396091597) (lf 7231871359099246788634) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918820095555379332) (lf 7600770206279531741200) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174686353) (lf 9150566947541339553850) (lf 16174686353) (lf 16174686353)) (node (lf 22683533396) (lf 9224011624975863758860) (lf 22683533396) (lf 22683533396)) (lf 9372063017957968232630)) (node (node (lf 7896026205551489900690) (lf 9150296715071022415900) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16845889723) (lf 111060069916684) (lf 16845889723) (lf 16845889723)) (node (lf 999920078253801626) (lf 7305586271203111387150) (lf 999920078253801626) (lf 999920078253801626)) (lf 2105599)) (node (node (lf 87421577519247) (lf 6863008537417445982238) (lf 87421577519247) (lf 87421577519247)) (node (lf 9445588753034933305504) (lf 882794047985975322) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9445732885817342951584) (lf 127554355527716) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3326247))) (node (node (node (lf 11208417415) (lf 3211639) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 9150548926545760272430) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 9224011622776840503304) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114652879) (lf 8560172045895129923620) (lf 17114652879) (lf 17114652879))) (node (node (lf 9961593097067841052682) (lf 8043618164838932889616) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3825655831) (lf 9372081013107238862932) (lf 3825655831) (lf 3825655831)) (node (lf 7986667591) (lf 6125012663782550487052) (lf 7986667591) (lf 7986667591)) (lf 69827377979499)) (node (node (lf 1269787) (lf 8043591149838238384156) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 111061480095758) (lf 12685058205) (lf 12685058205)) (node (lf 16980353243) (lf 9076536752677232869390) (lf 16980353243) (lf 16980353243)) (lf 3449251)) (node (node (lf 1319065) (lf 9371783745845017919518) (lf 1319065) (lf 1319065)) (node (lf 8412670170696942895236) (lf 1157533966891794468) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908967) (lf 137452107808836) (lf 1908967) (lf 1908967)) (lf 3375425))) (node (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 1433647) (lf 7896107283534492270646) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 6125012661583527231496) (lf 114912858300615) (lf 114912858300615)) (node (lf 9445818463007429755056) (lf 9076680881059448520742) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 26939175837705) (lf 6715326495137909162008) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107989974287310998) (lf 141303753916449) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1108007568553853078) (lf 8707610877302113878028) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 140204578660539)) (node (node (lf 120409073885339) (lf 9371783744745506291740) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 17248600134) (lf 12819325087) (lf 12819325087)) (node (lf 14967070935) (lf 8560181040999756775438) (lf 14967070935) (lf 14967070935)) (lf 3211543)) (node (node (lf 1026919682631049348) (lf 8043564134837543878696) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8486466154191170060422) (lf 1107976778603741222) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621361843598065704) (lf 6051225692985136201750) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3293511))) (node (node (node (lf 42332338626571) (lf 5829855753602429288464) (lf 42332338626571) (lf 42332338626571)) (node (lf 12819226767) (lf 9372062982216054931510) (lf 12819226767) (lf 12819226767)) (node (lf 5436448785) (lf 9076680864566774104072) (lf 5436448785) (lf 5436448785)) (node (lf 1684412239320891446) (lf 1062960575888064580) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 30238650343447) (lf 7822320290746845429784) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622745) (lf 1044923633363648520) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 9076842996352382992396) (lf 16711885001) (lf 16711885001)) (lf 9445872513899808129212)) (node (node (lf 10478164998020239958028) (lf 7379454321087469649950) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 96718788214909369626001440) (lf 1157516373765963798) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056849) (lf 129752439291926) (lf 1056849) (lf 1056849)) (lf 3490077)) (node (node (lf 57727112241189) (lf 7600896320263237877800) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 1107994370789785670) (lf 119310502125705) (lf 119310502125705)) (node (lf 8255283307) (lf 8560172038198548529174) (lf 8255283307) (lf 8255283307)) (lf 3318163)))) (node (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 6789194545579406164104) (lf 9150404810258172526636) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551661581) (lf 7231754255613330292744) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 1044946174559977498) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 6715371526736136437776) (lf 1171471) (lf 1171471)) (node (lf 20535787574) (lf 9372080998813587701818) (lf 20535787574) (lf 20535787574)) (node (lf 696389) (lf 91268860657676) (lf 696389) (lf 696389)) (lf 2039929)) (node (node (lf 1253401) (lf 6862945485923151052828) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 1062938032141598732) (lf 4094124077) (lf 4094124077)) (node (lf 1126021967331803290) (lf 6051225688587089690638) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3162371)) (node (node (lf 7010483411371519295630) (lf 8855256897381701435422) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1613893) (lf 1044923634571608090) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 107763280150566) (lf 1876163) (lf 1876163)) (lf 3391789))) (node (node (node (lf 1122313) (lf 3342711) (lf 1122313) (lf 1122313)) (node (lf 11879686285) (lf 7896026217641687826484) (lf 11879686285) (lf 11879686285)) (node (lf 130306960629901) (lf 91268592222216) (lf 130306960629901) (lf 130306960629901)) (node (lf 139654084739278) (lf 909835987386417188) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 113809185431687) (lf 8043681215233716191248) (lf 113809185431687) (lf 113809185431687)) (node (lf 7986405415) (lf 9298276023513268551766) (lf 7986405415) (lf 7986405415)) (node (lf 65426780905495) (lf 6125057699778824273932) (lf 65426780905495) (lf 65426780905495)) (lf 68727732002875)) (node (node (lf 50029725442059) (lf 7896026204447548293148) (lf 50029725442059) (lf 50029725442059)) (node (lf 4228341815) (lf 1107974028549603342) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 909818393723715598) (lf 14832803997) (lf 14832803997)) (lf 3178761)) (node (node (lf 160531650773029) (lf 8043699237328807100446) (lf 160531650773029) (lf 160531650773029)) (node (lf 1468220762757857351) (lf 1125990077601628196) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2023655) (lf 135253218738246) (lf 2023655) (lf 2023655)) (lf 3506497))) (node (node (node (lf 6198790635083801870468) (lf 3539325) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879702671) (lf 9150503894947532996662) (lf 11879702671) (lf 11879702671)) (node (lf 122609439695047) (lf 7231862342004387381256) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389599285) (lf 8707755006783841157158) (lf 8389599285) (lf 8389599285))) (node (node (lf 82209907429036952849055752) (lf 8043492068447412797464) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1515577) (lf 725162012505718792) (lf 1515577) (lf 1515577)) (node (lf 5973401625) (lf 909834886264160268) (lf 5973401625) (lf 5973401625)) (lf 1144052860663316666)) (node (node (lf 120409073868947) (lf 8043708243428550230044) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819226783) (lf 2105546) (lf 12819226783) (lf 12819226783)) (node (lf 14967038159) (lf 1044946173754671118) (lf 14967038159) (lf 14967038159)) (lf 3408153)) (node (node (lf 161631296618535) (lf 6715425583125804515368) (lf 161631296618535) (lf 161631296618535)) (node (lf 40136939708425) (lf 891820489163980868) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899561) (lf 7231862349700968775702) (lf 136904835899561) (lf 136904835899561)) (lf 3375437))) (node (node (node (lf 42333143965709) (lf 7526956208386795044880) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288702993) (lf 9150485882748046737466) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 1107996568135319560) (lf 14027448521) (lf 14027448521)) (node (lf 136905775538359) (lf 1107996572296069190) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1252047977422454807) (lf 6346391615862070296604) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16711622809) (lf 1125988426656464904) (lf 16711622809) (lf 16711622809)) (node (lf 8255152219) (lf 91268994875406) (lf 8255152219) (lf 8255152219)) (lf 14093889002893577273406)) (node (node (lf 990895282853224588) (lf 8043555122140730982430) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564833) (lf 111061480161302) (lf 1564833) (lf 1564833)) (node (lf 1827025) (lf 91269800181786) (lf 1827025) (lf 1827025)) (lf 3490079)) (node (node (lf 89464347826477860678582280) (lf 7822320299542938452008) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107668906181) (lf 127556906131560) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792478797) (lf 8707754997987748134934) (lf 68726792478797) (lf 68726792478797)) (lf 3473761)))) (node (node (node (node (lf 882795696314450053) (lf 3457393) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 8560118009301034123400) (lf 7896026214343152943150) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912724082885) (lf 78074452492296) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135039063399366828) (lf 7305658340891777351716) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 25840603766799) (lf 7895963147455695224848) (lf 25840603766799) (lf 25840603766799)) (node (lf 103366442524836) (lf 8855419050058031251528) (lf 103366442524836) (lf 103366442524836)) (node (lf 14497259716) (lf 127552744914956) (lf 14497259716) (lf 14497259716)) (lf 113643749955258445145505848)) (node (node (lf 84628054252200188107210760) (lf 7895981168451274506268) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094009373) (lf 725162012908371982) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 8559982882616152113166) (lf 6241869853) (lf 6241869853)) (lf 3227907)) (node (node (lf 8191210140627843072142) (lf 7527109338470707314718) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 178126521466949) (lf 1157560354500165658) (lf 178126521466949) (lf 178126521466949)) (node (lf 133056343867586) (lf 129753513033766) (lf 133056343867586) (lf 133056343867586)) (lf 3359023))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218149) (lf 9298122882434240004148) (lf 15906218149) (lf 15906218149)) (node (lf 8707854109071898132620) (lf 127552476479496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139653413453998) (lf 1044946175231066148) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 783713206245908614) (lf 5829873772398985314328) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802102669479) (lf 9298276037806919712880) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 8560027917512914272268) (lf 122609976533143) (lf 122609976533143)) (lf 69827243499579)) (node (node (lf 50031738740763) (lf 7527109337371195686940) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309039) (lf 10805755926) (lf 4228309039) (lf 4228309039)) (node (lf 6376087639) (lf 9224119712466432475150) (lf 6376087639) (lf 6376087639)) (lf 3293453)) (node (node (lf 95119098552453) (lf 8043744273325080887326) (lf 95119098552453) (lf 95119098552453)) (node (lf 179226167328839) (lf 891803996489564198) (lf 179226167328839) (lf 179226167328839)) (node (lf 16577781927) (lf 16510435446) (lf 16577781927) (lf 16577781927)) (lf 3195205))) (node (node (node (lf 7379454317793767399558) (lf 3473791) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11745419407) (lf 9371900852629469298742) (lf 11745419407) (lf 11745419407)) (node (lf 122609439694991) (lf 9076536749378697986056) (lf 122609439694991) (lf 122609439694991)) (node (lf 204517216518196) (lf 1062960573874798630) (lf 204517216518196) (lf 204517216518196))) (node (node (lf 6493974569610265067656) (lf 7895963151853741735960) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825541145) (lf 1157515273314795528) (lf 3825541145) (lf 3825541145)) (node (lf 8120901657) (lf 909835985775804428) (lf 8120901657) (lf 8120901657)) (lf 8389615725)) (node (node (lf 981886983818403986) (lf 8855419025868775440412) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 516157) (lf 15838748780) (lf 516157) (lf 516157)) (node (lf 14966972575) (lf 9076842997451894620174) (lf 14966972575) (lf 14966972575)) (lf 3522841)) (node (node (lf 127005875314855) (lf 9150395800859894513704) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 1107993271278157892) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 8707601875600417259542) (lf 132506789159081) (lf 132506789159081)) (lf 3457359))) (node (node (node (lf 9887797121271134789642) (lf 6862891436130552741904) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11879702701) (lf 9150512904345811009594) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 6051171644292049518604) (lf 16174948557) (lf 16174948557)) (node (lf 136905775440055) (lf 9076861042636729712710) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 118207768879251) (lf 6862900449926877265948) (lf 118207768879251) (lf 118207768879251)) (node (lf 8254890043) (lf 725162012774154252) (lf 8254890043) (lf 8254890043)) (node (lf 8255135771) (lf 127552879132686) (lf 8255135771) (lf 8255135771)) (lf 17114816703)) (node (node (lf 52228882915351) (lf 7895990176750040891422) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548449) (lf 1107974029086474262) (lf 1548449) (lf 1548449)) (node (lf 1810641) (lf 127553684439066) (lf 1810641) (lf 1810641)) (lf 3260709)) (node (node (lf 92919941079177) (lf 9371846801737359360040) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 1062977066213671016) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68727060930605) (lf 1126010967584358422) (lf 68727060930605) (lf 68727060930605)) (lf 3162467))))) (node (node (node (node (node (lf 1597573) (lf 3342691) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 9150566937645734903848) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443753096) (lf 1126029660020228204) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104396091621) (lf 7305649328194964455450) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112711552835717) (lf 6715326490739862650896) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 9298122885732774887482) (lf 11879686289) (lf 11879686289)) (node (lf 6107619413) (lf 8559928838321111941132) (lf 6107619413) (lf 6107619413)) (lf 140204310192311)) (node (node (lf 118209782145159) (lf 7895918118056491204636) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685107355) (lf 1157516373094875148) (lf 12685107355) (lf 12685107355)) (node (lf 122610245001371) (lf 6051207674188580175886) (lf 122610245001371) (lf 122610245001371)) (lf 1056893)) (node (node (lf 86441664369572614550798358) (lf 7896017198347805163550) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1450145) (lf 1157515274522755098) (lf 1450145) (lf 1450145)) (node (lf 1777825) (lf 107763145932836) (lf 1777825) (lf 1777825)) (lf 3227943))) (node (node (node (lf 10134610055) (lf 3277173) (lf 10134610055) (lf 10134610055)) (node (lf 1425580) (lf 8855337970971087274030) (lf 1425580) (lf 1425580)) (node (lf 112713566560397) (lf 909805199181332488) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734799) (lf 9224119724561060380708) (lf 17114734799) (lf 17114734799))) (node (node (lf 43433863536651) (lf 7379517363785671557136) (lf 43433863536651) (lf 43433863536651)) (node (lf 103366442524836) (lf 8043744303011894837332) (lf 103366442524836) (lf 103366442524836)) (node (lf 5973401623) (lf 7231799293808627335180) (lf 5973401623) (lf 5973401623)) (lf 9445854497302006923448)) (node (node (lf 972865490711134344) (lf 8043564128240474112028) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685107357) (lf 882794047180668942) (lf 12685107357) (lf 12685107357)) (node (lf 8389369885) (lf 909817294212071438) (lf 8389369885) (lf 8389369885)) (lf 3318163)) (node (node (lf 270353) (lf 8855274911780210950174) (lf 270353) (lf 270353)) (node (lf 8412670172896167502018) (lf 882795697723179044) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 127556503011396) (lf 15906676901) (lf 15906676901)) (lf 3309875))) (node (node (node (lf 84122371432581) (lf 3342715) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304812884133) (lf 8043618185729653817398) (lf 130304812884133) (lf 130304812884133)) (node (lf 1504253957957607494) (lf 6124994647185017716744) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 16175177961) (lf 9224416962136467374116) (lf 16175177961) (lf 16175177961))) (node (node (lf 9346855575561) (lf 6198817661073102192664) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968320663) (lf 88520082333708) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568621101206) (lf 7305658327697637818380) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 139105067032763)) (node (node (lf 120407194837147) (lf 8855274910680699322396) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341855) (lf 17248337958) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 9076680867865308987406) (lf 8523604047) (lf 8523604047)) (lf 3457297)) (node (node (lf 1026919682631073957) (lf 9298140884738121613342) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8486466157489772093634) (lf 1157552658723962918) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129453998121) (lf 135255768875116) (lf 62129453998121) (lf 62129453998121)) (lf 3211591))) (node (node (node (lf 1155085) (lf 878304192522305566) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 9298140897932261146678) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465225) (lf 909834885995724808) (lf 5436465225) (lf 5436465225)) (node (lf 66528440148023) (lf 8560181070686570725444) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10403111059) (lf 7896026202248525037592) (lf 10403111059) (lf 10403111059)) (node (lf 12416639129) (lf 1157533965012746248) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 1107996568403755020) (lf 14564368585) (lf 14564368585)) (lf 1153060609606910172)) (node (node (lf 10478020867438799962124) (lf 6641584558137745408030) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 499761) (lf 725164212468531222) (lf 499761) (lf 499761)) (node (lf 761945) (lf 108861718052886) (lf 761945) (lf 761945)) (lf 3391773)) (node (node (lf 1035927981531652230) (lf 8855256902879259574312) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 110514274869385) (lf 1157552660871446598) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150634525732254580904) (lf 909818394260586518) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293523)))) (node (node (node (node (lf 106662426886276) (lf 3342697) (lf 106662426886276) (lf 106662426886276)) (node (lf 128105521160357) (lf 9298275998224501112872) (lf 128105521160357) (lf 128105521160357)) (node (lf 119860459299010) (lf 76974940848136) (lf 119860459299010) (lf 119860459299010)) (node (lf 139104396091565) (lf 9076545766473557393434) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918828891648401540) (lf 7895918111459421437968) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3959873589) (lf 9298140900131284402234) (lf 3959873589) (lf 3959873589)) (node (lf 22683533398) (lf 82472767504396) (lf 22683533398) (lf 22683533398)) (lf 9150697582724241866934)) (node (node (lf 7896026202252887867526) (lf 9297870667660967264284) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16845856923) (lf 111061480079372) (lf 16845856923) (lf 16845856923)) (node (lf 1126021967399051418) (lf 909809597630562318) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 2105597)) (node (node (lf 122606218076311) (lf 7379517371482252951582) (lf 122606218076311) (lf 122606218076311)) (node (lf 1614019) (lf 891801247240732698) (lf 1614019) (lf 1614019)) (node (lf 2900074) (lf 129753378816036) (lf 2900074) (lf 2900074)) (lf 3424553))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 9371909855430677545006) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 82472499068936) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114652847) (lf 8707745998485074772004) (lf 17114652847) (lf 17114652847))) (node (node (lf 9961593105863934074890) (lf 7527172381168909221904) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4228309031) (lf 9298140915524447191126) (lf 4228309031) (lf 4228309031)) (node (lf 5839052823) (lf 7231817308207136849932) (lf 5839052823) (lf 5839052823)) (lf 69827377979483)) (node (node (lf 17044376608779) (lf 9297969746852769595420) (lf 17044376608779) (lf 17044376608779)) (node (lf 16980091061) (lf 111060204920846) (lf 16980091061) (lf 16980091061)) (node (lf 14832853149) (lf 9224110705267177717774) (lf 14832853149) (lf 14832853149)) (lf 3482023)) (node (node (lf 1319057) (lf 7600959365160463040542) (lf 1319057) (lf 1319057)) (node (lf 8412670172895966150788) (lf 1044925284308811812) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 13557612614) (lf 16577798375) (lf 16577798375)) (lf 3408193))) (node (node (node (lf 110512261111941) (lf 3441021) (lf 110512261111941) (lf 110512261111941)) (node (lf 1360121175547961358) (lf 8855337975369133785142) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 14027448523) (lf 7231817306008113594376) (lf 14027448523) (lf 14027448523)) (node (lf 16846348531) (lf 9224254833649393369126) (lf 16846348531) (lf 16846348531))) (node (node (lf 44531361882121) (lf 6862900447727854010392) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107986675685179542) (lf 137449759055994) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1777753) (lf 9076545758776975998988) (lf 1777753) (lf 1777753)) (lf 138005018534075)) (node (node (lf 102815008776339) (lf 7527172387765978988572) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325179) (lf 1654817) (lf 17114325179) (lf 17114325179)) (node (lf 14967070927) (lf 8707754993589701623822) (lf 14967070927) (lf 14967070927)) (lf 3277079)) (node (node (lf 1368103) (lf 8855220874082240544808) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 1157560355305472038) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608430249) (lf 6125012669280108625942) (lf 128108608430249) (lf 128108608430249)) (lf 3342663))) (node (node (node (lf 24740957888523) (lf 6198790635077291409424) (lf 24740957888523) (lf 24740957888523)) (node (lf 3288719377) (lf 9372080996614564446262) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 9224254817156718952456) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537855774774) (lf 1126010970671366212) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 47830836387863) (lf 7896107267041817853976) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622837) (lf 1062938031873163272) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 82472901722126) (lf 14564270233) (lf 14564270233)) (lf 1153060608667254972)) (node (node (lf 846764701413228684) (lf 7895963155152276619294) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564861) (lf 882794047717539862) (lf 1564861) (lf 1564861)) (node (lf 106390194915959185433296928) (lf 135249997512726) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359007)) (node (node (lf 57727112241161) (lf 8043618178033072422952) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 1157560357452955718) (lf 128106595147913) (lf 128106595147913)) (node (lf 199019792793707) (lf 8707745990788493377558) (lf 199019792793707) (lf 199019792793707)) (lf 3375457)))) (node (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034123428) (lf 8043618180232095678508) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249124504285802504260) (lf 7305541231908302716936) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 130307497500845) (lf 8707908122574102265882) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 17043571204107) (lf 6862945479326081286160) (lf 17043571204107) (lf 17043571204107)) (node (lf 1482805) (lf 9298086864632337252424) (lf 1482805) (lf 1482805)) (node (lf 120960776315076) (lf 107761535320076) (lf 120960776315076) (lf 120960776315076)) (lf 8121147497)) (node (node (lf 31337759301641) (lf 7379454319987958022172) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094124061) (lf 1107974028415385612) (lf 4094124061) (lf 4094124061)) (node (lf 6241869909) (lf 6125012664882062114830) (lf 6241869909) (lf 6241869909)) (lf 3187075)) (node (node (lf 8191075032088930599054) (lf 9150404802561591132190) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1459212463857270853) (lf 1157552657918656538) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1990887) (lf 108862791794726) (lf 1990887) (lf 1990887)) (lf 3457325))) (node (node (node (lf 22541666230281) (lf 3424633) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906250925) (lf 8043618184630142189620) (lf 15906250925) (lf 15906250925)) (node (lf 8707854109071898132676) (lf 107761266884616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654084739246) (lf 8560181053094384680996) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 113810124972175) (lf 9298059812248247402512) (lf 113810124972175) (lf 113810124972175)) (node (lf 7986405399) (lf 9150666044325327929434) (lf 7986405399) (lf 7986405399)) (node (lf 135804250415303) (lf 7231862344203410636812) (lf 135804250415303) (lf 135804250415303)) (lf 68727731871803)) (node (node (lf 50031738724379) (lf 8043600157037493141532) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 1157560353694859278) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 8560036925811680657422) (lf 16980353229) (lf 16980353229)) (lf 3211529)) (node (node (lf 160532187643941) (lf 8043708244528061857822) (lf 160532187643941) (lf 160532187643941)) (node (lf 1468220762757857351) (lf 1157562554194542628) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892551) (lf 137452242026566) (lf 1892551) (lf 1892551)) (lf 3522881))) (node (node (node (lf 7379382255801213173892) (lf 3359103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1450159) (lf 7896134305132256542774) (lf 1450159) (lf 1450159)) (node (lf 13893198023) (lf 909817293809418248) (lf 13893198023) (lf 13893198023)) (node (lf 8120868917) (lf 9076689888258703278118) (lf 8120868917) (lf 8120868917))) (node (node (lf 79724190736521) (lf 9297870665461944008728) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655833) (lf 725164211529007112) (lf 3825655833) (lf 3825655833)) (node (lf 5973385289) (lf 8560172032700990390284) (lf 5973385289) (lf 5973385289)) (lf 1135045111048782010)) (node (node (lf 837756402579759250) (lf 7896161312436369653788) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325167) (lf 15570575464) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 1062960572264185870) (lf 17114587351) (lf 17114587351)) (lf 3424537)) (node (node (lf 161631833489447) (lf 7527082322370501181480) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729796874311) (lf 111063829061700) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108474212521) (lf 7305649325995941199894) (lf 128108474212521) (lf 128108474212521)) (lf 3457357))) (node (node (node (lf 42334217707533) (lf 7822104113566684741648) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288670225) (lf 9371846811632964010042) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 78074720927756) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672231) (lf 1126010970805583942) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1252047979033067543) (lf 6420178592157042720796) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 9150418326558640242840) (lf 1157562552315494408) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6241869851) (lf 107761669537806) (lf 6241869851) (lf 6241869851)) (lf 14093889002893308837950)) (node (node (lf 1302559) (lf 6715398556030482104350) (lf 1302559) (lf 1302559)) (node (lf 2105535) (lf 1044923634303172630) (lf 2105535) (lf 2105535)) (node (lf 2105567) (lf 107762474844186) (lf 2105567) (lf 2105567)) (lf 3178789)) (node (node (lf 89464347826477860678565896) (lf 7896107275837910876200) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502109321) (lf 135253487526006) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792478765) (lf 1044946174291542038) (lf 68726792478765) (lf 68726792478765)) (lf 3490145)))) (node (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034107016) (lf 9150404811357684154414) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306155323595) (lf 6051171642093026263048) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080994217999302828) (lf 909818395200110628) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 43432789811215) (lf 8043537100045640073232) (lf 43432789811215) (lf 43432789811215)) (node (lf 103366442524836) (lf 9298239987019668127816) (lf 103366442524836) (lf 103366442524836)) (node (lf 14765695172) (lf 129751768203276) (lf 14765695172) (lf 14765695172)) (lf 136905775456473)) (node (node (lf 10330573028833030774792) (lf 8043555121041219354652) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107757) (lf 725164211931660302) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 8707556835206096961550) (lf 8389369941) (lf 8389369941)) (lf 3252619)) (node (node (lf 1318945) (lf 7600896314765679738910) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 1125988427864424474) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 135251071254566) (lf 15906709733) (lf 15906709733)) (lf 3506479))) (node (node (node (lf 1188972293469110281) (lf 3187075) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12684992653) (lf 9372026952319524274228) (lf 12684992653) (lf 12684992653)) (node (lf 8707854107422429315212) (lf 129751499767816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 1062960573740580900) (lf 1974385) (lf 1974385))) (node (node (lf 927828394321764486) (lf 6346382606463792283672) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135802102669463) (lf 9372063014101892137072) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 8707601870102859120652) (lf 135804653068439) (lf 135804653068439)) (lf 67627146502203)) (node (node (lf 50031738707979) (lf 7600896313666168111132) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228309023) (lf 10805788698) (lf 4228309023) (lf 4228309023)) (node (lf 6376087631) (lf 7305793436785970806798) (lf 6376087631) (lf 6376087631)) (lf 3211535)) (node (node (lf 125905692598437) (lf 9298122870339612098590) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393167559) (lf 1157533967026012198) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 16778870906) (lf 15503777959) (lf 15503777959)) (lf 3260741))) (node (node (node (lf 7379454317793767399556) (lf 3506559) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1433767) (lf 8043744286519220420662) (lf 1433767) (lf 1433767)) (node (lf 13893197967) (lf 9224110701968642834440) (lf 13893197967) (lf 13893197967)) (node (lf 204517484953652) (lf 1107996570148585510) (lf 204517484953652) (lf 204517484953652))) (node (node (lf 7674566190327676371080) (lf 7895990173451506008088) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639529) (lf 747686057956655112) (lf 8120639529) (lf 8120639529)) (node (lf 14564384981) (lf 8560181039900245147660) (lf 14564384981) (lf 14564384981)) (lf 8389615709)) (node (node (lf 981886983952621714) (lf 9150566931048665137180) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 516153) (lf 16510099574) (lf 516153) (lf 516153)) (node (lf 17114587295) (lf 84672461881366) (lf 17114587295) (lf 17114587295)) (lf 3244315)) (node (node (lf 819750800968704134) (lf 9297969753449839362088) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 99135754527527676485861384) (lf 1157560357318737988) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835670185) (lf 9076536757075279380502) (lf 136904835670185) (lf 136904835670185)) (lf 3162451))) (node (node (node (lf 95117487743109) (lf 7379400270195359711248) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702697) (lf 7896161328929044070458) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 6124958620587021942796) (lf 14027432081) (lf 14027432081)) (node (lf 136905775308983) (lf 1108013065238921320) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118208171548823) (lf 7379409283991684235292) (lf 118208171548823) (lf 118208171548823)) (node (lf 67624059232283) (lf 725164211797442572) (lf 67624059232283) (lf 67624059232283)) (node (lf 12765696389844770185242) (lf 129751902421006) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 17114783967)) (node (node (lf 34636696870927) (lf 8043564129339985739806) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105533) (lf 1157560354231730198) (lf 2105533) (lf 2105533)) (node (lf 2105565) (lf 129752707727386) (lf 2105565) (lf 2105565)) (lf 3309861)) (node (node (lf 128104447402149) (lf 9298086847040151207976) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 1157554862176436328) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129722466349) (lf 8707908120375079010326) (lf 62129722466349) (lf 62129722466349)) (lf 3195235))))))
set_option maxRecDepth 524288 in
private def p31383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cce399874a876b0ed4798ce8b0b1d1e5679887949f6b1c3c38682b518161b4c7d9c30f0b353ec62d685e29f5f1eec1ce47fd8ffa163a7d6ca6d03691d9e3b3884d0ea92076397881c9f57004412545eb8bd616442f44fa9808a003a7d3c389070a085c10e8fa580263a527d0cfa107bd3e8e0d882a69f430e542504a5d94ba16142bf849a9f3f08440e44f9d81ce003a7cdc21d1f3300c42df8f9784be079a7cacea10f8929be13d84710c89212e426884a94db1dfc3e0c7ed0f812976387870d14de1c44536865314b91d76399875c9f2706ec14e404f809e003a7c8c3990f77163c3dd8f8f907e1ff27c6c37f06ee166c18847e5891e1c8600087e5102e1c827c5c5b50c693e26389870f0e1a18d42cb86d29f0f16dc1e74f85831a05627c1c0430f061cd641f87349e271e3478983ba9f0300bc1e74f7f8e261c3c30d4f7d8bb61aa2490c2850376085218fc31f06320c54490431f92360c7c4a544d38e12134c29e856e879f0e441e74f7188f63dc27bdc3770aee066a7bcc1ab02e13dd62b78f750de53dde2b78f3b1eeb3d5c3f7432d865a06ac0a581709edf06ac2978f6e9ee706ac193834907193dc61cf83fe9edf153c2c64f65871e11d42a78f6b1eca163420484e7075d3db62bb857907191936389864c9ed714a429583ae96872d0c5a0838c9ed3102423247af8f5e0db27b2c4751eca16327b3c38f07593d667ac836c9ecb0f8c2324f6387220f04007468d8d1a165c3484f618566367a7afc64f0d113d7639987fa906f076c164472d8e5a20da3fbc84d0f291cc639887f70add3d6e2b984648fb31fe43ec4f598f5a3d5e42c88569eab1024286474d90861d323afc1430fc620bc3af4bb78b420eb2581c5df0d512c065818b0107192ed65da8bb707193d4e327859c9ea306ec195829e9e9f167c2ce4195835206527a6cb45168e0e327a5c5370ddd231e0d481ad118d3bee77d874c9e9316e42ce4f4783520d340ca47c981623d043e44f458b6e167279cc3211e713d0e2da859c8f0f02c43c38f41905e1d0279fc39308213cf637c85b50d250f1e1c883c69e771c1437b4f398e0e149c1b6816d0f5e3cde42687669e6b1c2c3218f3386da207440f87b29e63213440d4f2f8fc63cb641788449e570e3c1f283c68fcf08ec04547db90b21f6a393c7e70cbe1c9c4144813907e204a794ced703a93c9e3ff858e9e4b1e243a7c8170e9d3c8e2c4857f0042003c00a8abb8022110254ac4fd1e0527ce1c4837f0036006412549f18b120e2c1c4808501c11ace387870d0d661ad435d86bf157527ae389871113e627ac2e189f08d671c3c3868f2315221acc54a4f238d721ab45474f099e120ee2790c7ed0f993c7e75987829e0b1c4c3888f048e571cac3c64f1d8f1a3c6e1de8f138e561f3a2cdc7110e1e1c342cd864f0b6a3c3636886d30d121a2c27982f909460aa4768471b8e363b4e3e383bc8b371c4c387870d0b3616442c986370da6093417c8ec51da53b6e421873e9da71c34389859b0b2218dc1328b9d166e0194387870d0b261b4c17c86d109e63c34769459b8e261c3c386859b0c6a18ec2cb824d0da60be439182b516c13b360f481ef03da2bcc5d9801303911c8e76381d88b371c4c387870d08861c8c36a86d105f2165c2cd8637049a09947668ec517de115c5fc4ec5856a3b1475c4ecd9e323b6c75c8ecd1e253b6e2c2857f173a2cdc0328c011d220ee41e883d307b22f7c76d8af29e331c4c38885e10bc60f440f483b91e2b0754784c7cd0fda1e2a391c443039e0ddc1c282cb0e261c442798f090726117c22b84090e463c545ce8b3700ca3a3438d87c707720f4478b8c010b5a178278bc3d107a60f645ef8af3002a0eaa78ac7130e1e1c3415a8f130e361e8c14a82f90da6165c31b824d03b21e2c39387cd1d913c4e3e38ec9895a0ef2391cbef17222cac15a80651e220be4115824d1d92076439187889e233ae4787c7a51e1b1c8c785c72100013c262bf85770a193c1e00a800e94d31c4c38885c70b9229a2782c5c70b922aca781c4ad1e030ef477fc48f1dfb1f1c77dc8430fc13be60318ef7873a1c5e3dd87170e2b1c5400047818e561e0276ac7130e1e3b5277ac3930032109c1d74ef39d421f7a76ec7130e1e3b7274bc0011d2e06e2778c2a103953bbe15a8eed895a3b42775c021001d3ba632a86531dcf0a4c767848c9dcb1fb43f34ee19dc2163a771c58f091a3b864018edf902e1f9276ec23d0c393b6e00a8ed989360eb2764c7110e1e1e943f282911d92123276bc58f0f0a210c3ff4ed5884a186a769c7a50fca12347568495176616a45ef4ed1891e0a54767c7e70fda1e9a766c8430f453aa62c78ea905293b2e00c800e9d93195c32c8a6a9d8f1e1438d87a305293b160ec8ec39d121e8a760c2911d7f1e8c75ec71b0f0a075a75dc2b316fd3ae615a82949d6f200c2c74eb58f423ace41f87769d633ab4757cea90b1d3ab614d82929d57163c1498ea990063a9e40b87a48e3b20bc38e4a338cd228ca5edcba903da2f6a752c02b001d3a8e38e80009d4320fc3dd4e9f83b23a3e74787849d3b163c40287258e4e1c940004e9b804e003a74cc0011d2f1ddc41f87149d2b007c0074e93877a3a463e38e8f8e363a3638c80009d171ffc400c8430f8d1c7e38f88010b1d3a2642187849d0f1c4c386825f0c6d) (ReplayFast.packedGroup 6 0xf5e52e8047012a1c4c387838b0b120e2450e8a6114ca26443188a57013e22a407083d704523e2452289f104861ac46048a5287af28743878a650e2629842c882f90442187450985fd0e462f2a0dec5ad06ee0e141658047012a1c4c38685890aee0dfc126863b044e08ac2218465140603ac5338311145a039c51581bd144e134c4f383d70cd22f3a269cbe7095a30021ebc545068a04b402380950b321644381857713ce07443348acd17de1bdc605885710be21643fc87ef0eea061c1eb84d31ed2054c78b896c89a71c444fc43d78e221c3c35784f513f6283c1eb84d294cf165c387870d0da20c3c2798f8d177e3c0c5e74a2d85f20dfc1bb831101ce28ac51481bd8b320e241c28217043a06f47754a2986ee0e1416585850aee130c3878a2713ee300c7e78a290d5e2992515c5990b2216242c283fd080a281e76a89f31dd5280e1388047012a15dc1c58377033a28c4126822b05f2089c1c282cb0b0a130c2cc87130e2216241c48a6714c2298c4f880e1081e08ec2798217140628a2502c7130e2228ac51683bd0b8a3c524fcca05140e170c4fc4a01895a2efa4fbc711140227da533c8a9013a2642501c5c513c928063888a011e0a280a023c5b9008d27de5008a9b0b8a27da51fc1b90eef163c7c78776808f16dc0234a098e221c3451f8ab90b8a2822525ca4b20021c3c52e8a4b0d62299a54bd00114960ad45fc40478b2e1c3c38680470da60c3c2cd8b250e1a165c38786d3061e166c389870d04ca18ec22f8bc293ff27fc2e38a96939b1c444e64ed38036072275dc9f307552e76110861c96ff29042c74b3b8bda163a4e6c9cd13a2273a544cf1d03b12a1e78481d8908b1c3c386884520022a243578a86955f3a243de48458e1e1c345578a848e3f1c7c42240478b6a011a59bcbf31f7a2e4255bcbf3172213f45274a9d88863cfa502c7130e222a7455b85c91409273e3898711139d2ac678d87a895470c145cb4a9f8b8a29d254cc027153d29ce6058bcf03122e72508c2b503130c14391404786ee0e141658a990e261c342c2857706fe16b4132863b0456110c17c8311025a011c0738155029e132c5188a5d031209c61388a7317dd09c62568a1083132874530899114be0d1413881a10a86062412787750ff21e7a023c377070a0b2c2cc8fa72006011c51889e7178e30045bc8eb90f46210c5f384b51da52a662da8b3b16562c9438785850aee0e141bb82cb166e0ad452e84c3095a299435886ad1d512a4e126872294e712c45b94a018e262802518d00b16da0adc75d4a2997ce30047e78eec944f27f45584a0b93fa1c4c3888a0b0d6227ac54985c914e5282e38987110e1e282a508c4af16fd28065008f05153127f6388870d147e27f450885c71545274e42187e1091d27462e285c714512736387870d13a6274435789cc939f28c44e785c9144d011e0c68027008e3fa254fc0e7031a044a534c0e7031a057a528c7c7153d290635a86bb1481293e770848e93cf1c4c38889e714d2293c2e28a50a0170ad475d49e9978e3f3c39149e78e261c444f389e90b862782023c599001e0e2c2c283850212011c0954a2f8d622992508c7110e1a27f45084a1f8e221c3450f8a2f0cca198c50e4a2f8e1a1c4450f8a5d0cce28ba804c027031a0312558c38506ee0b2c7e78a5c9407170c5014aaf955e1ac45585007900e163a802c013001d2a7e25183bc94172af450585c9153d400e2cc85890b0a0ff4202801f1e0d30165e582b51809292e3878a5d148e1abc52550018d7a1adc5204e8b8b32164400c83aa8e8317b4794471d813e02844bf40b19d160ee202fc1790162000438e874080bb017c001805c9fff068c16e811e9ffb00e413a80731f9128ce14380e0943f287c5198a2c8807121414680e2880310042c184029ed311cc7b44ffb88f614ac2c646438e16190a7fcc48301c13fde29986ea9feb1c3c17786a482eb06ac0ba4ff386421b927edc64f1fb53ede00a85a11f6d3fc62d283aa9fdf16941d74fed8ae215d421e4feb89c2155423a858c9fd3009c05e4fc58ade3f140c54fe783460c74039816c8e8f0b8426e856f0e8e046a789c0271f393b7678981d6958709741154aad8b4e3b7216fc2df03ed2906387870d0e222b0c2c2857f070a0dfc1508a410cae126c5564fe5884e02327f1c2df03e93f862908fc09fbf16b431a47498ff21d227eec011001d3f6e2d7859c9523173c2ce4963872200541f383aa8edb1fe43b6494d87ce016a488ca9112c6253409e89109fa7115c79f4a919fa626b40998a90981317ec6044fd98722115c2064fd7872211642084fd5873e1102799cf330c893f4e09b813113913f462db86349f9f2f1c15a8c00875b16a41d64fcd834a149c5064791903e1e427e0c1a51f812b061b6811d0f621d5e41c8756957f1ec41b64a3f870a0dfc15087130e1a28fc387870d0e262b043888655157d3f2e15081cc9f93069408f80d51f8f1d5c41c87448eb71fe43ad4aa187a612b45ef4a0d864205b24fec7130e1a27f42e18a0c93fb1c4c38689fd15413f163b787ee9f8715bc3a3c75710721fca397c72f0e8d1dbe42c876e9f83047c3b3816c9f7f19bc3d1882d908620b27dec3051d513eee76782909f732fac2568c04941b172450649fd8b8a27f275dcebb179d3ede1fc83aa94db0e743a5ca6d036d)) (q (ReplayFast.packedGroup 6 0x125c00785c7053612540088a39082a2c1a2cdc7110e1e15fc2bb859b1f1a143c0c48bf30c622e420c4c0471e32164c0b94171808e1c34389863704ca18d42218e8702e22c940c48b8a87173a441dc418980ca2efc4b28e9282e302c4023870d0e2618dc12686350886062478c859302e106262cd878682e3011c743870d0e2618d431b82650b360ddc1c282cb07163dec12684430afe0dfc0c48a8914e605c44fe4189808e3a1c38687130aee18dc1328f8d06fe166c1bb838505960e2c7bd85850afe130c28781711f6a21144fe8b6081631c340238e870e221c3c058818913a2193c78649f189e60be476849d197161c44387857f0aee0dfc1bb883186222f4c2878631860a13f45468ee9151d062605887110e1a15fc2bb859b1f1a143c0c48bf30d662adc3348b368313166c023870d0e2618dc13280b10b1218d42bb8465049a110c38881730b2620c4251868d05520764543878510861de43188c0303122e5a318c3d11f1a08a411683930aee15fc2cd850f081e0f4c4e8863117522f6c4f4c29b036527461c9857f0b0a3b544f98ed890631c3402387130c6a110c31b824d016205cc2c4857704ca11941c9857f0b36143c2078f8d045227c4388858515120ef415487c70f9a1a4442187ed098a1f843c581d51062300c4f58b96906307a42c983930aee15fc2cd850f081e3e341148389070a0dfc1bb81ed03de20c44e88631176a27ac5c349d180420e4c76a89f31e4603f402a483195b227ac57b4173808e1c44386868b0d120aa42518a888163162438680470e2618d42bb863704ca11942218e870e221c3c2c2838506ee0b2c0b98bbf179e2f1c05885931062130c4b28f030d2e13cc5598a63156a1b54110861d143217f4602483197162a545e940b1977e0e4c023870f0e1a167405886d109e63c0a058cb8b178e2efc388870d0b1216141bf837706222f4c058830507fa2eec1e98a4314ee199453a4173808e1c343898637049a166c0b9878797de2fcc5088b9082e7011c743870d0e2618d42218637049a09943c385890aee11947c682290b360e4c41889f90b2605cc6058a7313fe0ee41e88f1707b20f4c7b489f115e62f7c3598021002a274402c4173808e3a1c38687130c6e09342cd88310b1218d42bb826508ca3e341148377070a0b2c1c58f7b0b0a15fc1c4837f0f92128c4fe8173047627a410b89fa93fb3e342cd87110e1e0ad452e86631492265c53589390d6204c45d049e9872615fc2bb89e893f3011c743870d0e2618dc126859b106218d422182650b1215dc2328f8d04520e4c2ce89fd181629cc4ff83b907a62f7c2d489f893ff011c38687130c6e093474387c70f9a210c3f687ff0f16163c0ea85ed03da30145568bb293fb011c2c4870d0e2618d42bb863704ca11941c9859d1d0e09342cd88311f1a08a41bb8385059616143e484a313fa16a40df89fa93fb16242c28389070a085c4fc89fb87fa0aaa418c831180527e61c9857f0aee0e241bf85a5049627a6213850f081d1f26023870d0e2618dc126863508860ad454447879f1a166c51887870f922fbc5f98b91060a27a23e4c377070a0b2c5188a5d1f1a166c388870f14e627a433184b514d61ac45c147878f0e2c945df8b6d17160ef403281790f911e1e5448b2b17222dcc03281790f0e07624f6c0470e261c442c4858507120e1410a83ff0bd1171e1c4838513da3c8c10a40b1978e1c4c388870f07120e142d485a5042e2f2c34b86dd0bda2af4507858f0b8e02c24fbc4b5077927b602387130e2216242c285e90bc6167c2d08f2307fd0aae15589fc93d713f424749e986ee0e1416587110b0a15dc51884cb14ba29143318a48939b0094802405f80ca017a42bc0231e0d20c655189e88e07265c04f88aa8def1a5c33642ab855627da334c4a305521a32318c5890afe2ab411d84408b331e8c75c44f5902e20c21ebcb3b17fd0aae33489e684f314242cd40478b6e16e402341bd8d1a0aa439140478b6a16b41bb83850596165c387870d0e0606f427a804709a625941eb822b0da618c44e789cd01ce28142cc8a2713ce282c334854506822b345f786f70556215c42c87ad13da0ecc4f582fd0d620db413c89fa93d71c4454f89ea93db282c388870f13fe1ac44f685c514f9273638685970e1e1b4c4e7896509a60ddc1c282cb0afe15dc2878f3f14961acc4e689d183d23ca24e7cbf3095a302a4e6ca97141219a45fc43d7808e25947d983d692cb28045e743d78b5a011c26984f501d606f41bb838505961644389870f0e060dfc188812d01ce28142cc8a2713ce19a42a28341159a2f3c60586f710be1fe43ba818707ae088430e8ecd0e823ee21ebc711139e27344e8815312c9011e27a81bd0b5a0ddc1c282cb0b0a15dc261857f13f218c450e8f89008e2f1c5e988450a1e039c502859913ed011e2c2857709860ddc1c282cb037a27e431885ad09ea28747c4870f008e039c5028599144e27dc5148c031f9e28ba023c377070a0b2c02380950b2e0e2c2bf85770a1e3dec4228fb507ad287650e830f1f1a2d1a50ec2f906fe0ddc18880e7140a28a42ccc59907120e1410b821d1427004c7754a058b3216242c283fd080a280e00a8eea93f316b4389870d143e18ec5f78bcf1802110c50244f5837a0ddc1c282cb0b0a15dc2618047012a0e2c518819d04e2) (ReplayFast.packedGroup 6 0xe441e443cb87220f2a095c1ad0255049e0d68126825306b4094440b8726102a207c393081d1a9e38786ee8d4b1c4435446a38e221a9a348c7110d4919a638886a2832f06a40cb419b8352066a318c70d0e0117a638786ec8b8f1c3c375459b8e1e1ba22c4c70f0dcd100e0d784028b0b0e3c7db432d8a5e0cb20fac1f506da1ec42bfc8390f1d15de36d86d689a70db42b78f5d0f6d121e3d6836c88230db43dc87b687af063405f43a38b6e118c1c4c02b079d0e1606b808e86ff21643ce4279884e092a0dec8010ef10626154829482e70be4116822882e3097401480c482bf0e4c20881530189041e00a8404820b090c114410384ba00a40f340b187261672027c30f0455013608486850215012e02387130e221c342c4857707120e1474386350c6e110c126826508ca0e4c058804b009a05c40738107164a040c2c985e10bc60414114815f10861cfc027821515c208ec5838061018e02ba027c021009d057e11681e90e321de44f48ba50476057c5834105808e1c44743870d0e2618dc13285890c6a15dc23280b1009601341c981070206164c2f083d1177e04145e9817101ce110c387858505f2088430e8bcb0bda1b740b988430f8e0edc251868d05520a543d487ab1056211c36084f3090e103c32f8f230b8e0a5c1ff83a3039905ce389870f0c3a2f2c36e85ed008e1c442f185e1072616242c287a310823ab414986c1174a0a5c2798211039a103c1d183fe82bf01840004107808e1c3438986370c6a012c221824d009a06245a6404d8b121c3402387130c6a15dc31b826508ca02c402581051d0e041c5e3804d17a50416387870d0a12193c368404d808e3a1c5df870d0e2618dc058804b02e2039c31a84430e2205cc0de85930d161a242518105077a01340af41bd8b121c3402387130c6a15dc31b826508ca3a1c221839300962efc0b98229016205c407381bd10861f1c1dc83d907a62b845038bba82e7011c388870d05f208840b985930d161a2415484a304e32ac414a4173808e1c4c388870f0e1a18745e585ed1d52163c15487ff0d22210c52841078162011c743804b02e2039c2c4870d0e2618d42bb863704ca11941c9824d04e2041c5f38bf302e609e40ea8785108606f213cc1ed03de2eb45098ae6837b1e8c3f087ff037905ce2c4870d008e1c4c31a85770c6e099423280b104e22fcc025824d0e221c3c17c82210e460aa434585930c3a2fac2f6858f0ffe200c42188170f0a1e940ea82931d5a07a414b81c71759041e2c4870d008e1c4c31a85770c6e099423280b104e22d9438680470e2618d42218637049a012c08388430ffe1f843d18173037b163c02580470e1a1c4452086b309e60a5424782a909461a420b9c0b1008e3a1c025870d0e2618d42218637049a05cc0b880e704ca041c42187ff0f7a1e8c2c985890aee11941c987110e1e0be4110861d07ae09e40ea878b0fda1f341de84a3037909e60f482790042003c00a801317b60dde1e982ab892a0e6a13cc1ed03de2b740e38297052505c602387110e1a16142bb838506ee0b242628690820f1c4438687c70f0a0ef433481d88097041c0238e8700962efc38687130c6e099405885890c6a15dc232839308861c3c4b283bd0f8e210c3d187e10ffe123c2798171061e1b520b8c04717a6400414a86510b3a2cec2cf8c04820f011c38687131d0e012c31a8443178e2f3c5df870f0e1a16142bb84c312ca0ef43e388430f461f84247848b09e6041c14982f920021b545e941078e221c3c34b8659156901363e384f313a5012e05885890e1a011c38986350aee18dc1328465049a110c743827102e209e41c980471e32168c2d089ed06ee0e1416587130e2216142bb84c3020e039c010800f021e012c02685e882e3162438680470e2618d42bb863704ca11940588271049a05c413ccbef17e60ad40ec878d0f0a1eac42188070f462dfc75c4171808e1c34389863704ca162431a857708ca02c413881710b2615fc1c9824d08863a1c083827906fe134c4e780e714823cc4155457f808e1c343898637049a18d42218e8715120ef43e48fcf13fe3ed21bfc5890e1a011c38986350aee18dc1328465016209c41c9824d08863a1c08380e704f230041558c0b13fe1c8a155c3bd07722a841ec8a0315e509e60b8870d008e1c4c31a86371d0e0ddc1c282cb049a110c1c487c909a60ad454383d11542279c2d4821682e3162438680470e2618d42bb863704ca1194058817104e31c3c386830f04f21b520b8c0b1008e3a1c38687130c6a110c31b824d020e039c2bb82650b1211941c982ab04e205c4269837f056a27fc1dc83d915423c5c5798ed51e450dfe023870d0e2618dc1108e8706ee0e1416585890c6a15dc1328465072609342218a4b150e3da41e88aa11efe3aea155cc0b139e1f22138c7130e1e18742c285770986011c38686350c6e3a1c1bb838505960934221817109a63ee42f6858f0ffe210c3e38785077207541e881e905563b320b8c0470e1a1c4c31b824d0c6a110c7438a89077a3f3c3e489fe820f28c41388a888163162438680470e2618d42bb863704ca11941c9824d08863a1c388870f0afe0dfc1bb80b102e2166c5c581030c9e20c2081c0470e221c342c2857f070a0dfc1bb859d0d161a242d1859f0b420b240838103174a0a7c5e589ed1776))) (q (q (ReplayFast.packedGroup 6 0x3b4461497392a626d40988a7891eb23d44ba813712e53ed606b80569f670c3c1144fad85f20a4a7d3c72f0ed53e460f781d49f1f3b942464f8d92d2279407788d89f130acc1484f7f87a20ee27bece9914853dee26082ca9ee32a3c0988960815f3b6c0574f6b89360ea21c2c01107093da675981b68eef19543bb81b69ebb1654007472d8e5a1eb27acc03103c93d4675b8f4b9d4e0a4279cc7c107353c8e7d6839a9e3b09341134f1b9d6606e278cc023001d3c5e4d1898d01e2233a4d6c6af13593c5612582289e1b109c2064f0980aa175c02b4f078dc6134a1dac66307693c1640083b69ddb00c41e64ee98476005c0e446f18d2e1bc2770c3470de93b6633086f29dab193c2634b5580262d523fec3910b3918163fe86049d9b07b40ea4b5583fa0722023c04716a93b2e0f681b51d7b3c7c0ea4ebb8e56203a75ac7a91d592b9e0f48ae6809700947ee4047808e012a5efcbdf0c8128a64ff83bc8e2728a479f470d89160a6c7dd4047808e1c4c38684570c693a4e79083b89d0f0be43694c0b88260e62604c0650e49301677287c1092a300c558cab10735300e24a8488980300941e64bff8486089a5fcc5a70b392fce012800e939f01844e7483780c220da5f7c1b51d7a1de25f5c24308712f9e74781d697bf207442e4bdb83fa2f3a5e9c42d08192f3e01181e297973e541dc4bc7877229cc3e24bc387a63e425dfc1a70f621eb4397875701a60da408f4bbb8456103405d8bb2976f006c1d54bb58062079a5d9c3550335014e02982f102552eb627384df078d2ea61e885e4974b0a040724ba18d2a19b25cbc1ff159a07940e582e306a20b325bccb7916ee0e325c8c4e502552e2e42587ae970f0aa40f24b83856a075a5bfc2b903ad2dce2d18b6d8b5a16725b2c55d03352d861bd838105412d3615b829482833c2c3b08140968f06640624b3b865609f41c64b378b6e0f2a595c2b503a52c9624a865e960f0ad41484b0383d2075257bc47d0c992bce275812895cf0a5c0e54ae1856a299e0eb81e914cd2b7627a878894cf299c0e54acd8b662b32529c4b114a52b6625683ba959b07fc0f14abd9eb21bd255cc2eb04392ade279848c956b11fc3c64ab389162ac61e884a307992ab6018802b1a4129061fc8a4095470b9437e82cc9543114c5244a9f8db21b4419486a69537145c1ce4a978022016a54ac2e90d210b4e7d68398859f0b4c1b882ce95130f4c1cc4a87849a076253ec1ef03ad29de2d083e50755204e00c83aa8ffb204c3fe4a759d66290a539cea1073129ae2d98a6a94df1c5c1cc4a6b840e0aec0f24a67852e0a42532c3d1074d298600a805894bb0adc50c4a5789221232529c2b901f1294600a83e71ecd292e17084d294930f841e54a458b620f941e54a4383d606d2520c0150dcd28b62d88a2c94670ae40ec4a318fc228be3a680f890671dd41b6480b901620ca42dc72d10b528b61f283cc94573cc41dd4a2989e6123a513c2f902ad287e14d81b8943b0e3c2d0859c94330a6c1484a1390821b4a508c3d109223d9a507c1eb1e51283633685c903ad282e1e983ba9413205437a4a0783fa0712502c80b0b1d28061dd89ff9dfa122a4fec7250f4e0a424fdc18d1fd127e617282cc901316a440449f388fe038a4f6c6c30b39279e2dc825903f2078a4e9cea1072d274614b81c4939f031c03d496587aa0eea4a6c4ad0962375a42cc47710b1248624a8d8690b30a2c326484d83e606d2423c1e903692116772877e908709ac0f1484186661a9a41fc24d107318fc31c4837818e3a8c39d807a90630a6c417c291104f3ad40dc4825871e003a40fc81d0c81205e24a848a902b1cc442f48118b52006c1d7480b9dca122a404c01b0399201e746880590020eea401c48b0fff3bcc1ce47fb87ce009402b47f98c821fd640e87b08e8f11bc7fe41a5834a1d1a3f9c4d91fc11fc60d18f388fdf13647ff47ed802a25323f5c7071fe51f9e0d18a0c8e231c447be47d385ca20da3dcc71116051a76384869c82d7068c0b541678346059a0b4c1a302d105b60d1816c8de71c1437946f58e0a1bd2378c7050de103560d380d481a3069c06846458e16191208fc1a5023d046e0d2811a8233069408c411d834a0472372c7070dc9190638586408f371ee43cd47ab8ff21f4a3bac7f90ee900063d580008f531eac3d447538f561d4a3b1c7ed0ec51d463f687508e7b1fb439e47398fda1ce23eec81f0fb91f5e40f87d68f2f207c3cb47d190721f423e6c84d0fd517be42c85ee8f93205c4134761902e1d823e3c82f10291cee417873a8f6f210c405473790861cda3dac83f10491ece41f88088bdf20442f7458f900a163a2b7c7fb0add1ec63fa856e8f5b1fcc2b747a58fe215ba3cec7ef0add0db63da836c8e531ecc1b640018e5200020d0c38f1d95061e0d0818681a7069c069418b8342062a3c7c54f1ed11c3e3878ff68f1b06bc5194787835e3fe23c2c0191fc90eb600d83ac8e7f0e3c7f84719871e3fba380c70b14dd1bbe1c78f6a8ddb139c7b846eb85d62482374c0170fcd1b9e1c78bb68d671c3c7a546a985d63d42072c1af01c9037e0d780de81bb06bc06e40e3835e038a1d5c38f075503860d780e082df06ac0b7440d872610320cec1a9033906660d4819887530e3c1d443af871e0eba1d3c38f074d0f361c883cc8793) (ReplayFast.packedGroup 6 0x1400181a902d225b404dc215225606bc0d482d301361e5e82a8b1a813706bc0d481ab00ca026c59f8b51135e44bc0ab42d3835e06a405e897b01322c6a0b4cb4906fa0e0c1c38375168606bc0d481ab0b1616048958097025e2c6c59f8169017e02f40ab876b0f2e44cc169822d063a09d40488409086e17c41185133835e06ac2098221012144ae0d781ab0e2a29bc7598413225606d2898c09d163541e60d78581085a41e224cc1ad00e22d242c3858109321254476512f84421024048512d8e2a3acc0d781ab14de06e4209912b845a0242894cf0f0529236e0d481ad12da03b446d51278b0e160424c49e1835e06b44f088e5006e229a038c01915f501b60d781ab00da01c443f512587ba0f4c5725123885a1884363840e865f0bac17181e48657164c195832f0c45448600b82490399447e1f780250795447602a805b09061e3288dccf302f235ca447c88f01da21e25b6c59f16d9446602d805509c2120c1c64fc784f611c432144cd85c2137408e8fc701a5132626685730991445e04e834303154456172827f03b608722afc55f0339444e27e848c9d17109c745511189ce137c1e6510f8a5e143a886c48b1de73bcc1cd510b865e1c3a884c4590819441e2d985e4a20b16f47a9510388be1032880c73500850b0601682c103cd43fe257848aa1fb120c07150fb802e10b4124808ea1f307f400980230b4616cc56681cb16aa43de0f2835105c6011a87ac5a9039543ce11d8228a1e3101c1e650ef86b2157c0cd50ed88f203925e3c3d5178d10fe0fd82ed05ce07140e38003087d21662dc8858a13308cc84c501784a6088480b50c3845208ac11c823304b60a9284bd0970395426611c85b303fe168c1108acd03c2000c1a481cb05c60a9280bc1ff0b46089c1149099202e096c17190c2a14f08ec85350eb88ee18ac1138233047a1932874c2e90549439e2d18fdaa14f429c11350238a6e408a872c49520ad438e11d823d088143862a886cd0c61437e1ab834f0455437627684e9075941861a89060a1b718cc86cc6a70da9424e00d85a92169408e81190930bd1435e1a78630a1ab429420650d38c6a434631e828385061932867c54d071a138426f83aca19b3dcc2aa83ad09be0e32852c01b0b524292865c40d21933cfc1e583cf2107153484150c785ca071a862c23d0b4e188a859c5591765429e13182291dd3005c11d8ee9214e42cc0e650c386460a92860c30f217f18cc36a50bd8c8e187285dc003216b08a411381c9039a42bc19190b4a1670c8c85950b98b6e18e285bc30f02b942d61a590b384fe0a92858c53902e942be0e682eb039142b6009820d039142ae009820d039542a61ee8398a14f08ec00b8ee905d60732852cbb708be3d94207503f806240fa84ec01303fa4272851c4ed0d49428601485b904d6079a84fc531071942760e4832b0395426e260810ea13307fc2d981c9212f000c0f2509580620f3a849c3290451424612f908c887f16440f2443b887e15f421d4a078026281a13cc42504f1423e1ea8398976b16fc5da5041a0821732029c4ef00a541d612e80290b7241d4561508d84560c94113508b84a60a24113508984be089a843c331045142162dc863ca10713847f5508184be013a83fc2e90d4941f6120907b861208a283cc243020a0244193814d1ef141de21183e3071941c62df803120e141d60f19073844e0d241729068a0e3078c172822b069241ae835822aa0df097c2dc906f207a0d340ce8227005a079c0f182bb20d141be2ae855f0c7941b611f8228a0d7089c834c285064a0a92833c25d005241962dc81e2a0c707fc2d985e6a0c30d24115505f8466089a82ec02920a9416e0d781ad0046004c0fe8054a0b306bc0d49054a0af413c1ce505584ba02f280dc5bb2035414e3f4848aa0a3104c1ce504f9de61232826c3d100b9412e2578f00a09307ac0ea904794ea1e0a822c61d0c3e0cbc821c5370b8d4106790880ca07f16fc1e5503d84be08aa81dc0f9077a1d4c3e74f9d80423e7281cc555071940de2da86f90d11216631b863d10b2078a81ac34d0aa6054c0cc503385662f9a1c2c0d700220e14046903186623de2817c0e5205b0a04113467d85d22a5435286750cfa3d3a815c67f15291ee617987b8a0531fdc11843538aae0d4c3438630a04f08ac1138325050e092a812c4250819408e19986190bd113c627882f502553aee0f785cd1d76075a810c4f109ca1a3280fc4e109de043a80ec4f102512a462eb8a90a03700bc26083ce8ecf1d9c08d501989e21a9280bc5a3038d04461fa85e6821b04340048110a02b193c7a1501384be2ffa409c43310254046113834b0451403e2d686470c714036049808d050e038a805c6470c3d3fee215840c9677081c15e81e4808f011c59d4feb808e3fea7b9c0471fd53d960238f649edf011c7b7458d808e3dca1c6c0470b190a96023838c85470a941bc82a2a00b004401381231f69400e11b8226a003011c11381e303ce08dc172838c9fff05e415b89909ffb3a9c7564a9d89e62a727fcc4131fef110c2064ff383d2074a7f8c2f904553fbe2798f3e9fcb3dc44e34fe18266252a512c0610e49288e5118a250d5e28827e7c65f091a3eee7728828908b2114246474b8e960e6a7dcc44307713ede0f481ca9eeb152c1a38f7492eb125440148c3920e)) (q (ReplayFast.packedGroup 6 0x15242348730876b16041be86ab0bd206bc0d481ab0b160e1c0d689110e0a45548a989a5115a2a3c4a288eb0a96149c1da827b04ee09bc54589ef144619342ed85dd0c562a345388a7b09ba00e4237809f177d0ed60d589450b020df435585e9151e149c19081a9134a152c1a381ad11d606bc4568705033e162c1c3915b06da10444308f3b0cc24574545864d076a2a342ec8a7108de136c26943b5835625142c0837d0d5617a454785270d5a06a44d2854b035a23ac0d788ad0e0a067c33184dd150a1cc423784690dba29c41da8a7b077e2fa28aec19f0822208c0d688eb035e22b42c3838308e23f1c26985c109ba1a8c546515b835226942a581ad11d606bc45687050b0e067c16e82e105b627bc5468a3722b22a2c23891390b82177c3218a711042136c39851598b160e1c2ed864ca2af034c3978728906703b416b8833031545560d481ab0d7a1ac47f25153835206ac3578fe19fc226aa8a8c1af03560df41c3824b003202328a7c42700323c3420791091eca0eaa8a6c6330db1452e0f2805b0bce0b9c80e5149872e451e3de87bf10023b7c1dc8a9d0919451613e824aa28700241e583cf221b0f44251910ca237446c6b051418a5e40c2897c721091943c689790f0a27f1534262513d87a628aa89dc55903312a5e0708a9701c542c604490b0a2730bbc3525137850e039289ac065000144ce212840ea2633e1c8418b36a25f0f3423a83ce8bef17dc32f512d8c9e1b624f5c9eb09fa1d7a895c40f08e63cfa7c2c7b70ef130061f38c0084c300147c2425584c209541525127800a05240494173837205cc14950bb85f208a2852c5a7217541e620490a4a0ab0f8c7b343ad871e0eb27d3c0111d293cbe2468f2f0d813dee2d78a1c9e2b00ac05f4c0384ca013a587c005011901b60368b50911b2cb40308b0e80db01b43b9c5810b0e126a38dc71b0fc101b603681af03561e1457d888d1806110c27987730006001478a8f01095e2cf278ac1a9035a3e9c0854773911a10240368811035e06ac3c28c030762161c1be858b070e13cc38c83a9075e092c2d084050ee626bc1148f1505f200847bd477387620e0c0d781a9070e007c3b9905d042d01b682a8c03076222342048587035e06ac2c5888b011a00441ff806d16920f54569505588be22327d3c4a31e013dee03083b10b0e15e42628b1d095e1fc47684f1587260df41c3800f0e32055478a4f23835e06a482e4ef388ae2ca2601c88d1687115c5a54acb870606a41ba81ad005e04247bd810a935f26bc030806515fd26be57c8063163d25ee37c8f8a92db076414a894f849a3fc249ac40d082613cc87249338b72097c31c42d380c20b4a036c06d00e1249624a8ef31805245e2f6858e917312c476848b787060dd416542d3966a161c2bc8383035e06ac1ba84c7163a0b3425882b705a522d624787df1d42229a446c4f3081a104c44681af03561e148728b4891670a6c36e8fce914f12541ce47f1835e06a40d581ad0fe122965858061165122363b8888b9636018457d487f835e06a405180a701322232439c3d1104f07a42f347f1918601a444747978b16160450e859d0b3e1102036c1af035601b44578069129d1dce2c381af0b1606b402a805d002a0ff23b8c1af0352099422f80c28ecb06bc0d486058056116405f42d3915201a449a41f1862208a20c3cb8f07aa2b5a0c2c827052505ae1ea807082d3099405e416784ca08aa08bceb916f9026e36e8604812f05ac0c3876f0ec901c60d781a9012e222c0d68873035621fc57d8011002e01c4002800307060df41c3837515a62b2c5a48b430136059c893811711622cf429084d9021205a416981f1030e2cfc2a58157030a22e20f8c1af0352222c0d68873035621fc0cf812f225644b416e81f106361d9e08d84998eae2afa169c7710ee63cdc3ab816d06ca046a0c2c68721c105a61ae835f0ece05b20b3c1af0352222c0d5887f02b222d40998b3e822f000c1c18afb06fa0dd41c3801716860044569809700e22d240b381eb1e9a07c40d781a9111606b44398117159606ac43f819f224e22c42908169225a0c6c0b6876d06da06143cb4169812e01c457d800307060df41ba8387002e2d0c0088ad31692059c0f58f4d03d207cc5ab85b303c605a41358b1a82d300140d581a915f606bc04b888b10fe04bc59f815700222b4c1be8383002e0e1c1ba8b43000601c45a4816703e206b443981170b0206145a887f1061e41e42f488b682cf06bc0d4888b035a21cc07688a706fa0e0c1c3837516862264895821503b602f445280a31635026e0d781a9111606b4439810b116603bc59e409795f6004400b8071000a000c1c1837d070e0dd45698b491686126401b82d302d215a428e85210e963c8c18d8275013644ac04b812f01a23e9c0b3409b95a600dc1be8383070e0dd45a18b49035225b404d89b282d3000c0028afb002e004424c82d315a600dc1be8383070e0dd45a18071169206a40d5891702d205644d98b3f026a44aa48bc003000a2bec00b801109320b4c569803700e22d241be8383070e0dd45a181a9035605a40ac912b025e2cfa169cad3006e0e0c0d481ab070e06b447f8917042a0b4c0ed8109126603b459e42d3835606a447f81af017a44c4492416995f600445698499006e0df41c18017070e0dd45a180711692) (ReplayFast.packedGroup 6 0x126419f8fe1157619e4498894301da13547e2433f89ba0cfa24cc1ab06fa160428d86a712950cfe0d781ab10fa11c413d870b0b0e067c2c587310f3a15bc41087db0e66190c22580d30b82170c1d88035080a24ea0bfc1af03560ed4099887d027623041b181a906c20d1c0bf817b06860cfc4888923126218a455d89471fc211c426680370e4a24543c581db03a62f4437c88b6876b06a40d583b5134a1d9c5458499068e0d0c4888629144112660d583b5128a06a44d28767151620547b883210a4e06b44758499151a13741708abf035e22b41b1819f1eea24442a586f510be2184398841108d209bc53dca7b0c5628827bac1af115a06a44d2819f0c52189c5108a7b04de152423484d29dc3152c7704767835a0ed44758499151a2afc0d58945035e22b40d489a5033e0df42c09157030709ec26e82e106423dd40c1817d0ecd3dd6190852708e209ec26e82e109a605ec0d24499957e0ed40d688eb035625140d788ad035226941b185870706067c1be858109320b7416b89ef148e456455d8a8b122211c435386910f723dc43308a710a4e136c7ba4abf876a06a44d281ab06fa1604383915689330ed48ae915b093206b447581ab128a06bc45681a9134a0d8c2c38383033e0df42c0838706da1ebc55f8749138a212c2bf8a711f5627bc01b86a70d4a3dc42e085d90a4e1fac0fb8a8b036211c42fe80d5142e019c1254fab876a45748ad84991f5545760d489a503560d1c19f89111576291a8adc1ab076a25140d489a506fa160419091578d4e3dc27d5c1ad11d606bc4568587033e0db44e287b914e127163ad84db12c112660d788ad04ee09ec4f7915915150ed61b181af0352067c0d5872d076a04c418b88910932158c2b584d509b613744de89b3138a1d6433c891112be2b24208827704f625c454289c29593161c0d482dd0f7225c24afc587070621843c8c6f30cc21a4233cc587070619e43484759835206ac19a833b1326151e55d8910893306a41da8131035e224418b872d033e06ac2a38971006e09dc16e895f12222b244e1870b08e2126419a8993157627142e28fc905ba09dc01b81a903560df41c3806700e623d408f824b0eb206c43c882de89330b7424c4ac9835e06a4448819f0c4e18a44db80c312fe11a438e83371592455a4afc72d05ba06bc0d4813111220c5c0cf8705067612622a3c1a9076a04c40d788910e5a0d8c0cf81ab06fa16044af854706be0b5c1708993138a45644e18471157624445fd86610cfe26f42a286f310be1cc4353883a97f7161c54a4abb8b0e19ec54a4547876a04c40d483630356151c19b8335067625fc4c9891103b618cc45b86f91e7e2fea40ac37d0b021a9a2a3c3b50262257c0d781a911220d8c0cf81ab06fa160455d826f04f625fc4e18a850c5618a44d989b71222436423785470bd21bd441d881495770ed4098895f035e06a444883170e5a161c0cf8abf0eae25844d98abb0f72271255dc3b5026206a439681af1122067c4af8317157e1d5c4b089b3150a270c208885506fa160435383b502620d8c0d481ab1076271c3f586550bfa262435488f4950b162c1c385dd0c99258601c811e92bf06a43858709138645644e243b583560df42c083b50d4e258224cc03704ee126408f46e1806a10121dac1ab076a257c0d5838306fa1954150892c8d5b193c36b43b58db61cb42c38383076a1b543528363180e06ac0d7888103522424356895d0bf617f44b9891f0dc22bd401c803712a2177c48c46e1835e162c2c081ad0dc22a142ef83f915760152542c1af06fa0e1c0d6805d00ae08447d546e1803e008459c817917011ab60d581af110206b48ac85d91232198e02e803715e90ed62c383830d221b6c0d481ab12121cb41b181ad0ce219ec33c8937021a03b436b8b8086c715e41ba86ab076a18c41b1867b0cf213f418281a9035a04342c0837d0d5617a44d28a8f150a291c07986dd16f513e60d481ab09f10d8e1da858106fa1aac2f481a90356198c1b184f9827a04dc35b890e86c71aac2bc83750c6219840d781ab1fc20d8c27c88d5026621f42388469128e189c49f44f991821374170858106fa1aac2f48f3b0e0e13ec27c81af033e06ac2c583870d5a170432686e109a6288c099887d04f6251a511c1af0352222413d89a686c716041be86ab0bd23cec460857906ea18c43308a2306c53f860d481ab135204cc4a44f3b835206ac7f04a23835e06ac46a8133068621f449184710c52251a46ac1af035222242388469134e189c4cf48c1835206ac0d688c10266233a1b1c36106c613ec27c81a9033e06ac2c5838709ba1ab439885c11042193436e8641134e04cc4a346638d5616041be85e9035e06a40cf858b070e06b4331864d177e288c4d288ad151e23ac5468a8b0e0e0c8417084dd04f611c446a875d082205ec08d4a23835e06a40cf82ff06061cb409889c5138e224451189c2977f06bc0cf81ab035a25144b0895f110223144ae82ff0606288e38382e104f611c420888d590461b7432046638d5615e41ba83b50c6219842c0837d0bd217041828662907b257c09889c4907704c429389c68e5b06a40d581ad11aa04c446246ad8e120b8426e872d0d39198e0d781a9033e06ac0d689a5115a2a3c4a288eb151a1c1c29382e109ba1a7441d883d103a3f1c545862714f6)))) (q (q (q (ReplayFast.packedGroup 6 0x115c89984430c6608f45c78b8d170a17f424b86bf0d7212545414643835206ac0ad8b93026a08a4899823d035206ac0ad8b8d170a161c1c1837d0b02125c14f8495053628ea2fec1af035a3c9c794880103d207ac1dc904d15ad17a632385ad0c6d136622f8f3e893309ec320444784f611c43fc43b589ba292a1b1c42d081d0cfe07780ed11510b7e5c685870b16061c1ff8070854f097c5e74135835206ac0ad81351726103c2098229045a08ac79f81a90356056c09a8b990c6612645cf809b8bda026a128c1a9035a235c4cc80f1137d06261c1837d054105fe0bf86b70d6227220bfc9ad134904d62c38383035e06a40cf81ab06fa16040d68363076a04d409e8137117a21ec0bf890b0e1609ec238818904a2244424c833b0bd21bd4487885d1eae146c40e879d0c8613742e086a5121909461da8135027a04dc0c481ab035205fc485813f06c607dc0d581af035221ec238870b033e0df42c087250d4e243c28d83190b1e1e942f9884b0dc907de0d581a9035a22f426a84dd120e19e4486418983560ed409a8137027a06a41be858103120c64353890e831304d41da813d026e06a40d58541122214fc481863311ee0cdc0d688bd0a7a241c33c890d05c206bc43d817f121611c413d813f06c6067c79a85c311fe0efc26c8bf11d220eda0bfc3b5026a04dc09e81a9035605fc2a0853f1222189c481417f876a04d409e8137031205fc0d481ab0b160e1c3268815121e146c38385c1035e21ec0d688bd06c6161c1c1819f0e621eb43c987d103ee23fc01c83df072a094448691590d2201743568af484a306a40d585870b02194c250890483ef06a40d5858b070e193440a890f0b8206bc43d81ad117a0e0c1be833f150a24344798655006e09dc16f8fa311f106260d481ad035622f426d84dd11fe0cfc486417f826a06a41da813d026e06ac40a890f06321c1c0d7887b035a22f41b1819f0aca11a4237890311fe189c315833f122223dc486833b04de0b8455e4135876a0d8c0d781a9033e06ac1be8581118205fc47e888904a207dc7f082e1026a15942388469134e267c313862b0d4e24444bc8f3b068a09bc1908abc826b0ed446081f71fc213741708251035206ac0bf88fd0a3a06bc444819f026a24442a0856f0eba06244b08659133600dc542896a83130ed446081f71fc213740cf81a9035605fc47e851d04a204d448885410e62208442f81af11120d8c4d386f11f8d04d612883b5118207dc7f084dd035206ac0bf88fd0a3a067c2fe856f0eba1ccc17081af111204d44cf81890c5220544bc8f3b04de0284329896101a22684331899a831306a40bf8135133e09441da88c103ee3f8426e81ab11fa14740cf85fd0ade1d743ce87db05c206bc44485870b160a9c4b08659133600d420283b1088d04d612883b5118207dc7f084dd035206ac0bf88fd0a3a067c2fe856f0eba1cc441082e1026a06bc44485870706162c1c386270c66269c51182a70c8625842e2899b12d6196401a8405043a1c945da87a7031119663ae811e8bfb0ed40d4817f0a7e267c319822a89b31be426c45fb83520efc22b899b0b862fd226cc5870af2130a153c5c102fe288c0d489a7076a23040fb8fe1035623f428e81af11120d8c2d688151f8e3cec410881b0e92212c3f586530caa17ec2fe89a11306267415388f483ef09440d4817f076a06ac32c84d903ee14f42a089a30cf22442128c1a902fe0df42c0870704a113660d4817f076a23042c3838309b2136c4d0899b0cc61a9419f8a230352269c32c81af111217042ef896b006e03543a488210c85198e0d481af111206ac47e858b0b02019c03a8fd513390cfe2c58387067d19660d481af1112162c1c3847108de269c4cd833f8bb219320fbc3b5035206ac0bf88fd0a3a06bc44488c1033e162c1c387310f4a15bc42987931e6e1ccc3ae81f7134e19348ac85d912d6266c16e896083ef0ed40d481ab02fe23f428e81af111223041b1858707060df42c585810c7e09ec35386a50d223cec2e085af0fd617ec2fe899d11ea07dc4d082a713060b6c7e6896100ce3f544cd42a7835206bc444838306fa0cfc03380d5006e0a9c0dd896a867f0df42c58581070e092c22085a303760e7c2f241f7835206bc44481ab11fa0df41c386590fce260c033824b036206ec4b5803705ba07da128c6a7135505fe0d781ab076a04cc43e833f128e11c413d81a904a22444382817f0a8623041b185870706067c1be85810dea217442f881d0c86170424c85e91e76146c39884dd0d4a3f8224cc37d0b02436219fc1a903560944488870502fe06bc1da813310fa150c46083630b160e1c0d6864d102a1bd479d86d510be218428d8c07067e3f848ac85d90cc6245219fc1af035621f40cf82e109ba1cc43718469082224fc137862b124509460bf81af03560ed4099887d0a860d8c2c383830352067c12889470c52189c40a8923127e030c24c8f3b04de02742348b3316721c1c37c8b350d223f8434c869b1e0d09460bf81ab076a04cc46083630b0e0e0c0d481ad067e09447f08abb0cf224c408680ed17021be43484251835e06ac099887d12460274238827b0e1604ec2a188c1033e137424c87310f3a1e7c410876f04a2190c88b85c501da2f9a19fc17f076a06bc0d5813310fa11c438585431182067c319893f013e) (ReplayFast.packedGroup 6 0xc6c2b085230a3e25cc4ac8321066a244436a835f092e034c3a184491eae3b6224bc1ad035623140d7888100722544537839f17c111260d580d1128a1c9c18c87070352242419c81ad118a161c1c1819f0e920db417083b58d221b8a1afc0d1035606a448481af1102027c4aa809d124e17f419a891106360c8418b8945026a17c43158ee117be1dba19ac1ab0352034448481af11020cd44aa835f013a18cc493435f81a206ac19a89550e4e0c6c28f8959035217f429189730ac2251418c8707062e242419c81ad118a06bc440819f106624dc55d86e305c21ca41b6872f0eea034c0c58035007203bc4a8895b077e1bb219ac1ab01a21c9c18d851f12b206a42fe852312e615844a283190e0e0c5c4848339035a23140d78881033e027c419893715761b8c17087290e5e1f7406980350072254437683b108910c8636f8726863706ac06889450e4e0c6438383170352242419c81ad118a06bc44085fd033e0c6c35889110306255404f854910660ed449b8abb0dc5060e355857906ea06a40d585fd0e4e03444a286b1122218c443281350b0e0e0c0c18bbf0d4a19c45b6431b835603444a283190e0e06a44848339035a23142fe81350be2161c1c1819f0dca212442a8f5708220b5c17089370dc62aec488854b0f210c5e0d580d1128a06a44848339035a23140d788810bfa04d42f88587033e15b42b4846d08e211a44b9876f12aa18443068727063e060c372885508220b7416b82e1123224dc37185db20fd060e2fe81a903561ac408dc627122103462fe81350be206a408d872d0262060c18d80d106be0c0c3ac86e309ba0c5c393883b0fd6213c3ab811f0bfa046c09881a9035e22443968183063603441af81350be20c0c18b883b0e4e1fac42989c51366214440e833712fe0cd44c98035006e25c488a85c10bba1c043b743178bfa046c396813103060c6c06881a903560cec488833712fe0cd44c981af11220c5c09a85f10c521dbc238832111ea18644da80750a4a125c41087d90831125e0d781a911220d962388498864311c403982310f321fdc3a4881b01aa191401a80370b8244544b8431b835e06a42fe811b0262224409a81ab0e161c1c3b789c70c1a183c4da809100ea2b1a0c1c1af035217f408d8131112209bc13d897f0ede18a40d781a90bfa046c098889104f61dbc09a81ab04ea23d430889b500ea183c39386d502fe041458c40d1835217f408d8131062e1cb40cf81ab06fa1604068856309aa137426d89bd0dc626cc33c8ac9122210444af86ab0b8e4552068c1a90bfa046c098872d026a17c40d580d105ae0b8416d89930dc6262455d891102da1c9c41d91550fd6214c4248f57030615144de867f17f5060e0d781a90bfa046c0988891033e1cc423886f30ede1984351416d8b0e0df42c08ff5225a171a068c1af035217f408d813111220c5c39681350be2161c0cf81ab0b161ca420887af06da207442a8f370eb627144d9816d01a2060c269883b0a4a14844b9811f1376183401a839f0ede101c2e087e6830717f408d8131035206bc4488317026a17c42b086410ede060c39386e502fe189c314871d136d060e0d781a90bfa046c0988891026a06ac3078fe711e903460cf811b062e1ebc0b68729103a1cbc0d781a90bfa04c444881350be206ac068807300ea23d44b9861109321dba0b6c1af035217f408d813111220c5c09a85f1035611b423889730ede184447a80732051046e0d688eb10d204d42c3811b05ae0b84356867d0dc5046e0d788ad02da285c13a831b035a23ac2fe819f023615ac2b384dd1fce1b8c3b6915d06d9046e2c081af115a05b450b81ad11d617f42c381a903561d1c538811b0a4a14844b98a81073e125a08dc1af115a06b4475816d142e1d1c538807304ea0c6c0d489a50bfa161c0cf8fe71f821da43b680370eae27bc08d87b902f61b8c384836c82db06bc456858707060df40b68727030609dc13d89ef15161c4437186551f2628da0c1c16d0e4e06bc45681a9134a04d40c18a8b0c2229e4236807506421cbc068809d013e29ea190c1af115a04d40b6872703062a2c3088a7900ea06b4475876b1f99060e2938707063606bc45681ad11d606a44d285fd026a17c42c38383033e06ac0c184710dc61a948ae85c10e022084411881d0e9210443b382d713de1ab43dc8abb14e2244426d854b0f6105b618d81af115a04d43078619151629e403a852506421dac0b64321835e22b4238827b026a17c440f431b8bfa06bc45681ad11d604d41b28367063a058c18d8321142e28dc547860f15161fd401b86a913dd1fd60d788ad08e206b447581350be2161c06a8fc90e92137441086e30c8a170489c47e784f611c4799479f835606bc44089450bfa04d413a827b123e183c3b7479388e21fd4380476f835206ac4ae813113851d9e01b82dd01aa058c20846a38b0e0e0c351864702691b8e2fe86e315191c9e2fe81a903563f92378c33b0de5089611e82248dc706a40d5883c8d5b17f40d481ab148e263409989308d370a6c393848a8cc706a40d68003000a042a309c61313d917f609a85fd0cc63cfc1158229081e186485f46998b3e191c5b685e90d86186a331c1a90356056c5c946538df244b2321c5ad143917f609a81a90356056c5cf85870b0208ac126825f1712190c5c98f3f0452)) (q (ReplayFast.packedGroup 6 0x6060d4811912d6034404e85fd026a235446081a9035e222401b81ab11fa147417084dd0e1217c40cf8659104615bc29f899f0302189c4d341818b8a1c0208cc1a9035e22242fe813503560464511827504de23d44bc8611133a11b4314817e823302740d481ab11fa14740d7888901a217f446082e10e1204d42f8819f023224440b6817f08da11c4234899d134e267c308860d0c5623d479d8979063a1b941a28b8a82ff17f404e81a9035624440b6854111fa147406888c109ba1c2409a85f10b0e15e41c1819f06fa16041ba81ad0e62214c3f58f3b0b8e44b40d280eb059a131c78b416d86fa160435585c722a5046604e81a9035623f428e81af111203442fe88c105c2137438481350be2067c08c816d0b82191c3c989a682db06a40d788890b0e067c2c5811f134e189c46a8629133e1e742b789790fb61d7432c80a10896258401a83b1080a266a08fc5f1033e111a08cc1a90bfa027446080d1026a17c42b2853f0a7a267c4d181190c4e269c0d481af11120b8426e85870b1617ec24c88211046271432c86e1133504660d485650be2170408c86450c8e269a08cc1a90a7e267c27d81ab11fa147443381af1112230417085f106fa1604410881b138a212c4cd87eb0b9e3cec2e386130c661a62068c09d0bfa04d42f88587070606bc0d4819f035606b406881330a3a04dc44488cf1352047c3dc86a50e22266c2e08119134e136c38587011042271439882d70a82151c356411f813a17f40688133035204dc4b585fd013a034409b81ad035204cc46781af111200dc13b89a910ce04d42f88587070606ac34886a50b5e046408f80d500ce01cc03a88f5133a18643cb8f3b0ce219d4339864f02fe3c5c0868b80823f06a40d788890706161c35281190b8206b4467803704ee16043a287490eae1f4441087ef0c8a26844d385d91336136c7d0411988e211bc4d385d91335034604e85fd026a17c42c38383035e06ac0c086a501a2047c460887d023205b4238846f128e176449d416d835e06ac43e8915006e09dc0b680d2823306bc0d5887d122a00dc16e81a911fa0e0c2c386a50b8217c40bc8647128e1c04410875b023105b60d781ab10fa245401b8277035223f42a183830b0e1a942e0819f0b0206b43a287490e661f444108645128e176402e893b158a136c1ef856f072a145c2508940823f0e0c2c3809d0d4a17040b686610bfa04d40d481ab027a060c479811f0c8e242a08fc1a9035a06ac2fe809d027a22f40d7887b006e04d42f88701103220847ab811f03ee244435e86f0823f1d6c16e811e81a317f404e81810706161c35285c1026a17c406887b9031606bc0d4819f0356230443e88fd128e24ec09d85430e1611c438084db007220843d5873107be146428b8ef683170e0c2c3809d0d4a17042fe81350be206bc0d4819f035606b409f813d10f622f448588ff0e1611c438084db0072208440e87ab07be00043e181830f62146454d4183813a17f40d481ab0a8214f44888679120d06060d481ab1fc204f4486416d8b0e0e0c34840d18b0e0e0c0d580d10e222522068c09d0bfa161c1c181a9035604f4388890c813b17f42c38383035e06ac06889451102027413b827b12321dbc0b687110dc505b609a80d1013a17f40d58945035e220413d876f02da09dc48c826f124e0da40d48909035a23141ba84dd0302047407580ed0fa624da0c0c0d1013a1e7c39381ab035e220413a891f026a17f44a2827b0ede18444a9852308da0d9c1b581a9121217c40cf87550eae212c3d686e50a92060c4aa417d82f206047e1811c82db06ac0d7888104ee2464137892704ea247c0d688c507060e1c01a8039019a03244a885dd043e0874124826b15f102760d580d1128a17f417d81a9035617f4068831b02da24240d78881013a249c04f89550c662444382817d030205e44a28339035a23142c38383033e062c0dd86e305b6121c7ab8790837713741708ac0831705f40d580d1035224240d7888102da027449385fd03020c6c4a28339035a231443281350706067c1c38035006e00e448c8951062e1b8c38482e1090e3d5c19086f512221b0c3178a9117f2087a0bec31b06fa16040be416d86360df42c0816d02fb1aac2e3416d835603444a285fd0352242409c81ad118a06bc440816d006a00dc48c87250efe05f418a8313123e06d449686eb03762b0c590417d835a06ac06888c5063606bc440816d006e246401c8951062e1b8c1708709128a06a448480350672219409a85870706067c2c5838706da1dd4190817d0d862a44202821d043e16fc5fc417d835603444a281a912120ce40d688c50bfa0e0c0cf8375122244b42a5818b106603ac0be432186fa16042e343178b0e1ee20b6c587070605b41da81ab035e03444408317035224240d688c507060dd426680eb01da05f6166893682db06ac0d780d111020c5c06987431eae1d244a281a912120ce40d688c50bfa19840b686e3099a03b4077817d126e256c3798687122105b618d81ab01a225140d489090672219409a819f05b60cd41b683150626247c496861502da19c41904335835603444a288650bfa04d40d4870b0e0a2b3c3b789110d86181c190c6770b390b6e0d681ab01a2231416b82db126e24b455d816c86370c5c0d580d1128a17f40d4890902720ce40d788810e4e) (ReplayFast.packedGroup 6 0x128c00480050836164c2c885430a921a4c34786ff21be43bc08681ad05ea13c4091827b054a151c2e985d5047e0c9c02c809301b6152e215838c8a930aa483082bf0a8e0c442c6823f211a024c126841303b22abc1ce4547845208fc1528f6d0b021516287809c8a87112c682853f8536146a28ec5930b22348414d84950a3a147e69e86f90a3e0c8434584a30d2a122c7dd865c8a3f0a6c59182a920c220c4148822d0f4e41ec77282a509160afc2578d088a3b125414d851b1a2e039c2088d088a370c1427e8ee68a2b420c79f411b86f60c9419380918b2a103c206811b0121144e2158a9e89f713941e344f988ae2f4a27bcbd30b55136e4008d2b077a110c5e944cd881a3cfc20984f320ad12661da8d24892f1fa488944719dc63ebc237c4f30826103a236c41308d30f44537444b9a2611262578447892a0f7a20dc23504ae089a208c4af07bf122c3f087df10023a841ce8ff907790ed622b836d926a3cfa13ac1a7088d01de13a807686d70e3c867436986963ba21b3c38f21990d861f09076830316b40c0417d88e605f21afc0111f390d7689b902e86b341c45da41118b4204421a3c25320bd0d160088fb4843700a4421421984360e0410c4343847a429219dd07521410ce62d78b3a866f06a483743358b46418a190c64f1e790c7e3279036863b097c842431b804a1fb209bc02d026d04762d3811c862f0cc485843158b7e4252189c5b1223d0b862d3912085bb0d642af42db8b7e3bb216bd05b21f109ee17a901884ef0e3c86e426f89c640aa135c5a5102508c617a901c83ef0d3c87041bb8b522eda0d2c02d14d5067e24a8ad9095a27fa0c5c3dd073504a6007805701ce0bc40944183872216fc2ce41818c8e178a0bfc29b036d05f62be858308ea3daa0bdc4270f0a052c207416d8a2a15c428941378b7a0b1c0f341358a5a171a08fc3290d8a171a08ec0170492072208dc47901c60384008800f012600943c741198b2210741d584750819034e7a786a681a316bc7a7409d835206ac09a85f10bfa02740698137027a0474488811901a215842b2853f1206046c48783190dca214440e81ab035e06a443d86270932242a08dc1a9035617f408e8911013a034c09e8137026a0464068853f120618b443183210d86167430a822882330df42c086ab0b8e13e2068c1a9035617f408e891101a202740698137035a04f445e84dd035e21ec38481350be2067c08f835d066e23dc0b68119121e1b94429873108e218a44854119826a034438485fd013a034c09b813d035206b40d588bd09ba047c1ae811d12220cdc47b816d02361e6c1b081af10f617c40cf8119120201dc0bd88f480ef01dc118416d835206ac431837d0b02146c28c890f120218bc30985c6823f06a40d585fd01a202740698137035a04f445e84dd035e21ec38481350be2047c411816d11ea0c5413a811b0ad2146c28c890f12021834320890a823721542f881a9033e06ac2b786e50236243a0b6c1ab035e06a443d819f02da15bc236847112021844485416d835206ac0be411f81a217f404e80d3026e06a40d681ab027a22f417081af10f61c2409a819f02da23d408f817d8a36146448786191201047e2fe81ab03520274069813d033e03443848137035e21ec0d688bd05c205b447a84dd026a17c408f890f02f7183c223890a82db0c5413a8410823f03442fe809d01a604dc0d481ad035604f445e82e109ba06bc43d8709026a17c40cf83190dca1044429827b04ea1cc448588f508da1844480411d81a217f404e80d3026e06a40d681ab027a22f417084dd035e21ec38481350be2067c35e854106760474487851b06321b9442988550e621044236847104ea2404485861111e90476069833b013a150435e80d10bfa04dc0d481ad035604f445e82e1035e21ec3848135033e047428c89010c1a186448588f504f60c5455e411d826a17f404e80d3026e04f408d833b0a821af406881a9035a06ac45e84dd0e12067c504411b835606bc0d4887b08da11c4480860d1215046630c822881a702742fe84f7035e06ac04e85fd023204cc43e80d3128e150c06888c109ba1c2408f813481ab1c943d3829281a706bc0d5809d0bfa0464099887d0a86034446082e109ba1c2409a85f10352067c0be80d3122a046c2b787b10e621ccc3eb885302da246c13a80d5127a183408e8f3b063e1abc2698911068618a4491416d83560e0c1be860f1e7619547c9892881ab06bc0d5887d0b0e162c13a807701aa106c01a8039072a24ec2ee8406823b05f42f881ab0c22183418f86e51e75046e04e85fd023204cc0d581af10fa034446082e10e1204d40d4846d08d224f449f86111236189c13a8911068e05b40bf40d3826a17f404e813302fa06bc0d5887d0a86034446082e109ba1c240d4819f01a611b4234893d127e183479d811d0d5e046a08ec133035606bc43e819f1182150c0be80d308da24f43068f3b0c220c7c01b82770be205fc372817b109e1d5c08e417d8356146c28c8f3b0c1a24f2069c03704ee05f42b7873301a505fe0d781ab10fa17c40cf856908da24f4308860d063e3cec20888550dc9046606885fd013a230417081350b0e06bc0d481ab0b02222447e811912d600dc0c0891102fe05b42368471133a269c308860d11ea1b5418e807316321fcc21984a11341))) (q (q (ReplayFast.packedGroup 6 0xd540cc43b7895e0f4c3ce83b70f8a104c53947b188be3c323d7c4af1e1a109c2218675081d1eb639090fe8f570f4c3cfc39b1f2a1e7625783ba8cb3200432c479b9ef202243cd40839ef2020c3cdc52f081d1e662b8857b09891e5e045808f0a723de23c9c2a51eda161c2624435886a0e323c8c421071a1134206478f8b2a012a3bdcf3f081a1534295850e8eeb1154210476f811627cc049476d801200141f7805a8ed706ac0d7808a8adf0f4c2b747698f4e3ab2103c20703c11b0636e86c08ecf1f1c3bd475d85661d720dec1bd07711d76148882f0f4608b47448a87044d1bb62c985910dd91d6e767848a81b70a8c06d432d865a024a06dc49501b51d661ea8a6e876f103c20684f30886123c77e83b68eaf08a43ab874b086e024a3abc2290e96024c23f808a8a9700242c8909104be106c0f3822b06920a92210c4210a951d56818808e87bf002412f83de8e970c9c7bc47498d8e0ca42e347479e7e44ac81c47458df21b423a1c02303c91cce3e1839a8e6328d44c080ef11c1065e2a981968d13167c2c985910ae61bfc349907f0d111cbe397898701da238a397c0f301e2232a396c08d0662023a250c61309411ca60f487278552078238ec1b71e961df2378c52d0b1115be1ea8c2887bf1644115822703c6079c103906120d1036e06d856f07be1bc4389cb2d0e23097c1ac46f1853600c42c886f10f861c1e3c087a90dc5188631586208de30e742098fd88c03413c1cd456f8ade33ea2bfc2f9020915be1ca849d01b60f7c2b785ab085a0d8c279857f19f117267598ea10f6a06dc1cd85c90cb915fe1ca85ab0be2073c14d8a391dce11c42468fcf0d6a0c643ef85230dca3acc75087b5109e06dc0dc839b0cba15fc13983d507a63f8a2b7c0db07be167c2b786011a9d15be2cf80db07be164414d86f1005a11c42b781e505520a44380c7a70dfb1f0477286f5873a11bc246456f83d20824536874b0ade0f5461546f1882233ba26dc6f909b51bb637c868a8dc71b8c0db4601853618041ce87c30dd71e043d481728c03104c20784f3091a3f3c3ef86011e351a6e14d848b0d361f7c7598ea1037218041ce46e383d22e1c14843df9a4e0f7c59081cf155a1b8622b8f3f226210321efcd250822341c1ef8d2d0dbf097c09b43df87be34922eac02d0b26164416386f90642079434584bb0baa0bcc35246b78df2112a354c6dd1e5d1a8e280840e8cf31dfc0db46138a5214c420745d183da122206dc0db19f513e60828bff09330be454944898572075c56e86f681b71254309849901b60e5433c8489094613e4354848d09e6103c209839d0d461f0a27cc6770b222cd46a8845709f23fec79f83c70b560fac2e8838d0d5b154431a44898cf21ab424446af87a22492356c48b0d531fa4351c7a90cff0a6c583467d89e6103a244cd5108ae3cfc20684f308261ffc24446799a762c8c69984571e7e10342099131073a00bc3df8d091dbe12c427984888c27036c24a86128cef113c210840c8ceb13cc780435b8dfa0c341ad46619e4219667728655877a191622187128c830f4c1cd8f9515b118be5e5839a8c5b089c12681d48c5316540088eea8c2733ec1ef8d008c1f0e743de87bf10023b7c1de8a9d091118360f58a4303aa181e1168f1c87bf12b41ef449981b6181c24c8d26833f0f4c0cf46079a5a125425683df1a4d17f634a831e8bf73acc3d08eac8bf30c8411f90e9063d17de01283ef0799178e14d8f888bb70a442e7c1eb1ed21e822e2c4c1093f00bc1e6449d893e15ec24e417f83da05fa2c6c2b312d9036e06d8cfa8adb0a6c2c6856d073a1f0c3df87810f9217dc0dc456d8bf217d40dc856d0cbd163675b90071f5e1f243c0865f0c0206e22b7c5f90bea06e4592856d8f921df22b5c2a909460c822b4c29b03da0f4c3a54567a00e0acc2b2c72b1d52158e4a781d88a87401c3c081b9045a08a417c8eb08a3f3eb4114415589460aa434a868e81b7147c06d8091093212542a14091883610b40828bd317fe0d8c121809106960554188862b065218822a1c54309e6103c79f841308ae0e746a98d4f0f7e0a6c36e87c91649150e24687df1d420e74209840d08ae354c4598d4e8a3b0aa4190444b86c6112a1afc4f30f82414420740db81b614741af851f892a1be4289839508362c6c26d4513820a2f4c5ff82430c56448a26dc23f0b2616442d5844b09e61404246855f0fd20be418687a9052a0a9415486a10d15112e2c98513081d0d7e24a841b0122136c225859508e2340c2f6829b0a36347c1af8c2b07aa07ac3a5411b85f23ad2048c42d020a2ffc1b18243023602441a5814d0621112e225847107be17b42578d110a8610b408283630486053404844db8b2a34bc26d84a3095e341c28f8d1506be307c2b0c3d50a93451c1cd451f8b26164418284fd22263b8c3f485ed0f5234ac14a8bd317fe0aa4319869289b7122c50287e10bda136a28ec41b0b26164469084950536147c14d84950b2a146c68b84491a120d7c61083d507361f0c3df87a91dbe1f24756848d0d6e197a06dc41b0a3a036c24a85488abf164c11481051425152611f86f9083616441ef84a306423d7c83082e916360a9211fc23f20f5036e24a80da8a8f0c1427e8ed081b711c41ef84af01b6039c22585ed1a2210b40828243224d036e67983df095e) (ReplayFast.packedGroup 6 0x22b61ef8172914f370440c8d7d1ad60f7c2c785ed0abe3712448c25f2122089c0f18285049522262f18ec30f7121f676d80ac8ec7050c3b187a68beb0f4c79087c10be9219e126844300bd218604280c08acb1594803485385f23aa20b9c29b02e520ce34f88328ebb0a6c3ae48458a123cfa2edc2b30bb520ee1ea8c3c8feb019474e47eb87a629ba3dec4b51ffd1bc62098ff7077105ce3bf87a702e517d61dc8ff9151115de2f68fbc8abf142479f84db8b26025e284883a80a301442d485a709b636a404b80e700a2136c2d3823b044e168c33b828304ca00143b5854b0836093487982f9202216a40048d950f5e1c8c2f682a9056a36b46d5823f0dda25ec35b85f90f2e0a9413d845b0a02038c1069118870b07dc37c8310836713cc2bb865e8297002440a411b8b22035e22f816704ca3cfc366863c812317b474e40838e4a207a028c09701ce0ec40488f0d0b4a109c3f58443081e1fd40d984f30a9e02547808385095a03640288d8f1b8e046c6bf80051b92143c18286131d5a0ea406b87a280a3024478680970b4a109c0d983b10fea02541c280d90886103c2798f01095a128c0a582a30fd617b40288d911b26214c19040518bda025c21381b301b23c34207854f09e600140be85a50b42039c2a5855f0f7a07b4028823f0a02020c1c6809307ee08b41d489e909222112028c0e7000a1bc4287829b0c260ea402889df0bea275a3decd9f023636822afcdc302363712048c4db1b0e157c6d48bd308be02422afc09709b60a6c0738d7716920cc46d6841b0a96365408d8dab095a1ef208dc6b70df2046c280855f09460c342fc47ff895a0ad43ff81d6903f07b43bf878b0fe706d43038ecc82a30764126804e812f136c04b85a902a235923d7c0050603401c79487a903d22744149415189b6025c2d485a707be163c6d480970b52136c2f68dad04763ecc074414b800a3c9c771880109221fca06bc8011efd025e06b8f0d0886109c20784f31e0212a43d785a501d213cc09688210a0614240a8814b107a21a4151881f0b120a6c7588ee30dba0bf418084931316025c49740918a260242427d0df06211ffe330878a8ceb110c33a47b983da219a2a5c5910012152c12f84f783ce0b940f140d781ae170426d87b887bf12bc7908ee50c8a1efa06bc4db09ee0f7c1d880d70ff3002422f87f91e7d0f7e26d83df09ef168c2d48da687bf0f7c27b47bd960e19663d186590f4d046e37c86b709e61404247855f02361fa238dca2f0f450f7e2d084db1aca361c26d85a10e3636542d08b4907bd1c6e25785e305661e8c400874d1d12183e3df80f90152076227bc4f70f7a110c20784f3209635aa26dc36d0886136c1e9871a89b7183c26d85a308be33f23e2c3d3092a1522307c7c5081a104c30783d3092a45223e2c60f07a6110c38dc3b90f963b7c3e28ea110c2302c207460f89b6168c22485a7109d18066ee85ed1bc1136e307840d08860ec43ff840f09e6180438d88691e0602541ca8767091a1f8440083b907a636342cf838503662d046c78d9101b221f426d8d928c03183c1d887ff081e13cc38d860100ca00043f4840f10c313cc24a848c8c03218424a859f0c020f4c40d48818df218da41ecd6d0bda207a38dc60f081a110c33a840e8c1f0ec43ff860f0e361d9c209883d10d121f627e85ed1dc521a66b0886581ce35ca38dc4af01d60ec43ff860f085a1254502871b0886219479f48678566075a432c0e91b1e14242f68d9290c7045407b460f8c1e10b4209886100ca00043e188a690c32174073885f902635fa42ec8131ad9183e20984af092a183a42ac2bd03cd213e40d8dc100ca212c74e84a3095a17b44278b571b863714190841b10a70b142fc484f9c022ddc701841b064241842fc484ba26a210a424c00110871f3c3f48654907b019477b483b809e0c3c8a6483389760c7a417c59121a5208e6bf882181ce35b240fcd5f0a1235c240ec4af1dfe1e7240dcd6b1033039c6be4815a0b2164412e8103043641cc56147ff8ffe035a409c4950ad91ffe22f836c8ff3059c13287f7a06a03123fad10301ad1fce7bf83a88d37125434d4767872a2482301c7670c051fbe3f08ed10fdb1d343cdc13901f1035e06d80d7070a109c67b4385800a103c20681b308f2038c806837b0296020a198c3050bda3aaa0d9c005036605ee047808d06621e6a07dcf210f7d035e07d817b01ae06cc26c80090812054405f41b3800a103c0a5808c82f703ec679829b001200141c28f0d02f6109c0be81af01b2103c279854f0296140c1c6809307ee08b41d4849109d62a5c0f4884503650e1606d8cf681f703ec1c28cf881f703ec07447eb800a45443b547d1860a17b47584385800a03a407d8cf30536036c67b8f0d0b4a109c221817d19fe103c279854f070a0ea4309849b09d2143c26f831f1e0634021c2c54f084e2c6c00283f7071a3dbc28080931a0608b42f68a3e81f7002406b83850f7a1f440d680fb024602fc22e84208fa300240028f08870b035c002840f0fa20e123f3c1f30fbb1c9433c47db87aa1e7e24a879e8fb30f541dc47d387aa18ba3e8c52f01191b5e35986d68f8f164437c90d112f51efe25783bc8f7b109c21685aa8f7313dc22185ab1aca0d8c33ac4af0ce913de78684f68f6b0994113471b895e1c6c87f4355817e)) (q (ReplayFast.packedGroup 6 0x33ea080c46304ca0e8c08080c4931b0794029810c93172d043884989856627f24c3c2b3225124de1ee8a6e886b09341548bb4829305243b7414f829e24da218c4310869260e03288d693031e9c2f1476380121b8436bc45700da3cfa2c6c50906c504a63b1829480b304a402c414b829616341da86d692ff142420746d78dae01442d38db292f3036c6424973940a1f0455847f383da1fca4b6c6070369052e4b68d8b092a052c484895092db0ed40a5457f856639520a5c6d700a215fc4b68e731c6a052c2cf88891ce125c64448e788aff1b5c028896d1ce638d42cf8e71092a0a6c46b85c900c21e8466e857f1d5925b602884951b1205ce37e817292d7018c6424961845a0934765414b80a2352c0a58e5092bf1e2c0eb495d882a018477b495b929e017a4acc3330da525560048944925316440048b571251254e1ca85f11285252e59f892e90431dd428285010f211d86032808282871d840a1414f8012059c1328463029e0312405c7c102e5126624c82268f5f12c415b880b0ded1b5e36b87af0b1b12544a589510e561ea4410858d1b3125462c880091281252e0288dae8eeb3cfc3ba840e928f05e43afc75f09191b5e1ca85f10f5e250c3d7894701d601440748d970dae36dc4a4c5ed0acd251e41087ae924f1d94493494588b21d9486549438012115c370840d0b02162c0d581af0dd21102433d0cb10ce0d624a0c7e90f8624f249fc7c11dca24f6559839a926b019446247af8be20e542d585c1127a24d43d7493d892a01442c880090d36128c0b987c10dfa0e6c1e883cd1b5d24b679f892d081924ee09d848e926f0024231816707460994062834d227524d60288009126336245a086e0925f0024370492d881240fc84183148d27418486f8692925333f488484592191249e8848459207e145418a49258b260b72491c4af12e9247e159891b8e4a232a48cc30d045524362c98a9e920b37540738e04920716847154051920a16a4028890286ef08b417c818480a30ddc48285a102e6302414d8051121a36e467d81ed036e059c3be82f91ff90dde1bb80510ead22de45b8d62922b04b4074490f85f240f22a4cec70f710dde028854906ee243a488c71b0529243e6d285a51b75242614d86ea8a93242444481b100a236642f8805116a21522486cd99029633ea484c051120a16846dc42dd832e3d1c16e86d8920b0ddc0288da48a9703e409e82948a93152c2a447af9b16168c6dc455f87a61e721bbc55f00a224143d783770f8205cc6c547af80a21eba482c0510b4e36ea3d7cdb90b3e36ea3abcd7b01ce35a22afc9050b46242402887571b720f4c2af4757920a24240968395104208ec113824d21e60be42d185f100a20ec40028d990eae1ebc39185710afa17b415a82831b7e36f44bd826508c9157e2af8c9a92171a543764909921201446bd490981ce242402884951ad2326c25784151005242648280e70b4601446b48db9047612bc7d9913d120f17b46df49059026240e0288d8a92031f0454448ff9ae6018c64948fd8e561ea44b648f985f2059a47bc1e920650d561aa80c091eb105453748f38ef21df47448ea71d9a253c75645f58bea207a471c55d0331235e39281729183018c1178e96917b363c2d48da8915b35cc2d48d76914f018468a4891892a43fa432c4151df120660318000866310547d7405180a216842d183311b0e206402883310b42168c490841111ae219407388c500c635ca0b7c16f064e421a432c00911c603a240cc0510662168c40c48218b22002445e46d78b4e164c2848fb3061e103c11c86d68e3f13f418285ed0e3e1b023c3c0550f0e016a2a4c59100122242028c54910ca16a445385a90b4e208446080e700a236a46bb8063115a3a74424878b0f4e17b425184ad12da36b4475c51d1b5523061ef8d64904316a446080e7104236546bb884b095a1b7c6d548c18b5235942d484db00c22082453c051192d21962a488a70662219446048e39a0e057e0b3826508be057a432c3df1b0e35842d288651b1e018c7468f0b1d3a21247448ea70bda128c256896d1b2614746c843df87be238615988cb8f161e9c4b648c18662232c6b08d851182219442584ad0dbe3642465c33109b60184460cd85029633ca453c33110330144649455f882a018c53745498f8a15242d388cb066201444538495118a018c2af88c101ce385a2afc063082a0e743e0858f0bda157c40c48d780c223122afc0e70abe380a453c4db00c6229a2a4c395066236341e989210a91235603188c491971f1446548cf85121932465c051193911be23787e4918b3bdc00084130fd22adc20748c19bfe169c6ed48bd84be089c0df81e2916f039c6ba48b3845e287a42fc6f904be216226dc4af10910cc626d885f0b3e0cc242fc4db10be1694198c173181201443928063193e31dc14d83310236328a42fc05102e61f0442f8377115b217464b485f80a2327442ec0630e4920f61548f96904333dc0a58d94903332cc70b80610bda347408d8e1889b720642d28051115a136c6488d7f053605cc1178a3f0bda360c08d8a2519e1136e0738821191e0a6c1178a3f107a17b479f84db1ae1206642e859f103235dc07388b2903322dc42f8818916f22b46b5885f892a05cc1e98f3890bb217442f8d7690bb039c42e88b3915a359242ec0e710ba) (q (ReplayFast.packedGroup 6 0x1f843f4882d0f5219bc35d829495370acc25788fd0f9e1fa43df86b9091e110c7f78dbc952f0acc47e87e911212a3e6cb87331b612a2e0a486a915262a3c6c481490d52052c24a8b4b214e2a2c54980eb1932018467c87f91b5d29ae2f88a6a952735e40738d6695230ed43ab4a8f829200245478d9710a617b46d985b91f2e097c848906116964002429c5b910a51ae6258848f0d7e1ae47df8294951f052424a85e30f4e1bf46d74a8b829223146d74a87895a122a53dce4714f634ba4e8c4ad056a2742354ca8715161aa46df4a8b8d52052c5458a8d892a2352545cd9316c6429c6514a878d520ed46df4a85892a1bd2430c26508be089c430840c8deb1f0c3f486f494f3224414d8a3693df429c67146a98d5204b454046eb93de3892354c4fd025a052c29f8495144217b453c83050d5213f40a580051dde1bac6c78dbb133a235464f46eb825a052c00681f11b22362c7a188d50dd6324a53ccd9d03e23612375c6eb020a0d8c296811e8dd7090c37549a78b66269a354ca7909fa05241828db30bda12543544a83a14e3382360c5ed0d8115fe2bf8df495030024848825f0b7208ac53881e68e6716cc3994a7b8b6629ce12e908d14e5040e081821b20c227e253cc14b0be2052429f8a6a929b38e44a682b70a8d22e615b88b894e72b0c0818a7186920c42356c4090d5a143a536c2b70962271a0f8ca2f047a07c2535cb4b1b1228bc6d94a4b8aa2291e3238fde947f429c64f4a3b918a23540328c8a92db0e54649892111a908c61188724860f09041838228865b0d8c2168249065a0b824aacefb091524ee1168499893208a248dc6470bc91d9e0f48ba88dd710b431146c7848604141b1842d0d8e188a1e7c1ed079d158e2b18eb8829316dc0a443cf879e3ae417c8229045608b412681b51e3e2caa1e7c7a30f423a24759896d165508c625887511dca24ea0a4c6eb0b6e0f3c11881491236255425882b311963b943b3848a92ab05241188d90923721a46c882b51b16255448d8cf2947312c424a875b14b90f3e1e782310b6e3614375c009092a0a6c3758940946b12c415b8f0b0fca1d3c75380f9027a2d324c5c243085a187a41ec30522261fa43d4883d05290f3e2df83cf0462262a504ca091ae10f3e00484950dc62502118c5b7046205240a58395079e02c24a1c06120650f3e00486e108ae250c1ba837d0af2161c1e78f3f047a131c11480e70d9e0c42118c953046236ea4efc4b109160acc4ef476d8d8a188a118c14b07dd03f611885f7042203f43b649d7856a052c00289738e4a1e2c3d389d68e6700240028b9683e30dd41be81f087df00141f74673847a42221f7ca2f047a0df41c18fca865f14b430d427d80ca261a0a4c5bb0e6603ac0748973065e00242dd8a35029600342ce80eb092a2504395827d0566075c0a481e907de17dc33985e684fb09f46cc86e385361b8a51ac5bb006a0cbc0a4c5bb001212548a189410002118c51a8953029236ea51accfb00c2326a0a4c0050836090c0a48104944712544a049738b761ccc1978953029625cc6dd8b511b7228bc6cc88891b1524f66c28b45145d09f613e8d85046230d213ec009000a09f46198ad3134d245624a893c8e6728d42dd814b001a16743278a23122a171429f83d11b7e2554399453f892a14fa51bc6eb0fd128d648a901b08ae28d2399cd03092a44d43994a3592a636ec0a58b511b1628be002823d2169245648a8a238b760cbc3ab4a21892a3b8a50fc3750b020df42a2c3110a8902ee2dd800901ce02ea50ec4290a06103a50bc7c10315180e30181b48fe71cac3c087f293370adc4cd4a13892a11c249dc93b14a5271e0328179138e3c2a35ec48f0d7a19ba237c46f14dd28260738d8292a7204c4a949ff89fa0c140a1c06502f2050c78546e38f521e0400486e293e72fdc8538ce693df2f348538cce93db2d7c8538ca093bf1f843f48e890f52275e0eb8ae7160d246e032891a93a3122c77288ca939336040738d6e938f1d3c07c49c59646429c63f49c3882a32523d7c4950f5d26f656f90a71825102e2be857508f6143c20549bb9bee039c70a49b78552264a4dac4b10eb62d324d1cd9912e72d4438841fda0b607f24a9c9a312a625ca28ac76508b2145488449b388ae1b841e7859d0ef615e42c38ed4935b093479449739346052c0028495133a040464d895d19f51d8e4b9858e846308441f782310ed90cbe00484570ec60f2c236840c84fb0fbc104914a846308c42f341fda13a2f6c0fe8b5503ca072c13e8351065e0a924d5c463062526a67db81d6934f2b340ff81cb21ee07224d2cbc1214e33224d1c00913432d043708d8a90a700247cb825f0552214c115455d9dae15724cfc53708812676853823b0ed5254682c814f84ba0d62080c101029d15761598f5115ce075a09bc2b5119502ee4a881370176406c2ae8bb2933737441598e0e93330a5c1268ff30395088e116822292970acc74f43b5892a05ca1b6c45f04ca409c060414b80a2052c1da80e71af236bc24a836d08be24d467c414b80a2052c1da8d66925f39cc2cf8e708177406c4a880bb026d0ed60a583b5125e039c4a58756925f052c1da875702962cf4497498d8b261644260868e820300240804951858e13044c685c4876b0ed44a8499385f20a524a8c4950b2225448a18463226a) (ReplayFast.packedGroup 6 0x2a0a19cc2310f161e9c18aca33129e2d320aac155000e0ce42d884950722194422583150b46167218ace41062a390a225c5b1016221a449a85a30fc634ba19cc007092a14fc51c81731d0905562d68154862b0c144da4155800e36bc1da81550b461944058415581d6253471d411f83fe086a003c11f062a001c0aa83390b46362a1f4c2110026072a1d1c031092a0a6c383894082ab193c2d783390362125448487e9105625040aa802b0f4e1c9442e806512f10ce61c88fda800f047c18a85c1000e168c49788131c69001e08f831517c616bc19c8e35074639447a980070016269a1d1c5af05663d4c00387ab0d82217417c878b0f4e08ac4cc82908673047c18a8be30c9e16bc7a9800b07460ce41338d4b00ca44d478587e910563a9c0aac4950536197424581550521099e10d825d04ce41aa1d1c11f062a1d74728431587460c541f483b50b5e21a42d18495126a2c84410868287d312dc34f831e87470c542cf85a30df2193c24a817302363494032817911aa32e411f844b09e614043af86a71d0d0c561c98fda823f047c6df85af062a125422b812d07133cfc206877b09e6104c1e3848d07a2274c3ef4315892a0c544a28e58862b0c5417c8167126a354a18ac2b30e020a5208fc5af023e168c18a89d10bba0fa218ac59f0b4616bc1d18457071240fc18a80310bae128c0f282a90a8d0e8e18284fd139215fa08fc11f0b5e36bc1d185dd892a00c441e43a3892a0c1427e9113128e1fa43d48295056634d423183a300562cdc25186ae87d312543f18463074600ac8868b3683070acc70f411f8b5e047c22b83e9030600c481f83150d0a1a040f285dd1f150fa609680eb072a0e2422b8393081a3cfc3bd89b30a560f1c00186ad07d226743238440871304b41c484950fc70c1488989470fd21ea414a82b30a7e348208fc30509fa16bc08f89c903fe419c0a18cf8823f0e4c18284fd1386167408f857f8afe275a360c063130d15fe07587e30fd23cb43d482950d8215fa08fc647047a08a430f861d0852047a4e1c30513860acc4efc2950f4e3b944ebc495222525162d78944871311643bd838893a314fc71a49c9825a29cc24a853f128e34924e1c53f1c39251e18284fd00ca251a1c4c459071126de69e84591cb125160968a73126a340a434c02b12891e7e2a3851b05520a5c84b468391aa31f20f8c1f10d061e7c3ab4733801a3f6a0d2c009000a069439945e18c8e1782208cf210de107c63cf8683136e208c0a58005076a21a44ce8411116e12540a486830f3e2a4c006814b03e244144e484ad0012001432088031036104c20a89a712fe2bfa208c79f0d06052454981f10296001420889c9092a0a3a4dbc68303e2052c4db823d145e3ecc59f49b78d061e7c1da886887f70fec802432d800a0cb24abca7f12ae04c44dc47ab933a33720d2c9a703fe06941be8ef08dc70454086468393861eac4db86830dc6052c6cc89d1033e36e24e8c009000a2d444d346e393861eac4db8683095a36646c585b9092a1b8c82949c3936e1eac24a89d0936f1a0c0f8814b001a26a680a8dbc92db1f2c3e78ea70e562b82147c4ad051d1d9e4008e8907721d9c0ea493d9e7e1b2431a46838f561a0c3f784ad076a25b449e89a907a6125450049a9895a366c24a848b0fc2200412f85b912ca2f6c61e493d876a1eac34184ad0fde25b40a58009000a125424587e11002259449e89a705ae2b4a49ec93d0f561a0c24a87ef029600144ce8865192925b60048d85092a122c3f487a904be16e47cb89b7045524f649e896c8d0724f41da814b12da125443289a90d0627b24d4c1f10296003480a8d9092db0ed40a58d8f092a23545ad8a3e927b07c41da814b0d8e052c1f7896c91fb04fc2474853895a212a3f7c4ad056a23f442147ab829605243f78a6b1b1207c400680090f56365c12f85b9159a216411586cb0b391eae0a486831b6a1fbc0a587ab00c6275c6c447ef82920ed46d747ab9b122d2c8538c988f3f1254341879f10a61fbc6cc80eb02961eac39985b3155a362a429c4490f3d1fbe54b879e8f571e7c3d58db88f3f0524341879f1b1205246da80eb0296001424a87af13be2a3a3f6c23d1f651e7e0a4875b947236d209ec74f027a03e238dc4af056e28d435e813f02761c6c5a646bd895e1fbc24746a98fda1f82341c1f10823052c0069014851f1a0c24587e10fd23a243d4828f160d07c635481f11412125435e81f1082236fa35ec14903e236da35cc2b314cd0a3e14b828f13511a0e256875b1d7119be0308ca484cf0b0c13381e683e307c4354866f104617b43548a130ead19be0f88a8b01d61a0c53c866e8d07214c0f8814b001a002435c85bd0b3a3e5c12f82bd05861a0c0f1906b10b22b345a046b990a607c4545814b000a1ae46c28d9d124626744e1466f8cde16e40048a811f2e097c11581e3061627e2337c4af1b3e367415b85ed0b1e3c9c7548ee5105a1af20f8ca8b02961aa442981f1095e1e7c53c866f127929e654d856683e321a40f88a2f01ce2cf23cfc8531516052c35c893d14f20f4c3cf4a79829600347a185b5001219cc7cb825f1b1a1a0c2f448538d5229e4548466f95620adc3378852956316e40048a8104be42441158b5f06164002556c8910dc61fa253cca7915152a761e8879c8d732a5c545466f8d72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16fc0968a72830709344a5413f830604fc0328a350386397a09fcd9903060e4400381f1067239fc6ac802b001e0bec17c822b04520934116894b1d96018c09f801719cd0bee15985490bad060e0c191350fd227fc2dd8391000e070c730864f0b3a0bec17c864f025a1be436c86d309e614b4247850d094615d423086890f8d0bee0328f0b1d4e0a54154814309e627fc730864f226a20ac37c86ed0da21a5436d84950cb5070e032891e8307060c17c816719f5060e1c882fb0c9e16ec2ce81f106b2060c69a82b30d820a5464287a30f1e3a2453e8c2683070e4432785bb0b3a0e440f8802b001e001c1ca81830b56070c3da418387222fe424a89410f5224240c1829486b3001c6dc42fb85f60be418281671ab50bee6df85bb19f613f40158c050f4e0a541598d9884e7040c6d7413d83de40ca081c13d04e6040c17d8065146a16fc5af844885f716fc4348358820709cc0818065146a36d2081c13d0b7209cc09e800701d6040c6a887af1a9909ce09e82fb04e600c42de8680889300c44334273806209cc493839303e2003c1c4806319e6005c63b4389892a2312139c92704e601941accb1b0e210d1611d908885f704f4303821b19f109ce2de82678e2a3c2c7598ea704be08ac11382f9045a0a5439481b4843716f4014825d20b22154133413d827a086c139800705f60d140328d370f5e34ea17dc3b508b221a479f859109e60d1403182fb0dd50d1651a8d9e85f712c415b88b90d52123a139c21b027a395c25882b7138e34cc0b3845f05f23cfc27988b8843704f400381f10672086c19c82b3068a16444348273123e0bec24c4345867209cc158857f05f208a448f82fb80ca018c696823b19150ac62db886884e70ce4159800703e20ac448f849900ca08b41398d5c85630acc15882d780c6247a158c393005644240078499010e08b4676827383da2fba10dc2b3123e126403280631aa2338410d823b1c7104f613982fb000e0b5c13985bb05f621a415883b5025a04f42d38495071224d44db871f1a710bee13985bb072604b47a9849508ae0e22158c273076a0acc00382fb09320b5c09684570562185c20642fb8b7621a415983931ea6247c24c806500c633cc11e823b191a15dc6444273876a0bec1a28e1d092a169c003893504e50d1615982fb0b2616441da891f0932019403183450236349411d8c82868b12640968345060a151c39184a3049a08ac846869306210d1671d823b19c50bee6cb8393202a0acc1da891f00c60bec18289de85f738ec5f889ee85af164422b86f9081a25ec31e847d0c120a0a158c59108ae3cfc206852b0d5a143c23e86ff105d09ce699859104ca117c1138639081a0a2457b421b85660e4c139829505f208a4115822d049a2fbc76581eb043509ce15987a308963a243dc821b99be3e9c63841ff88ae3e1a0aac017133904fe72083391c3d04f669089ff1c4d001e09e80070e3605546de413d84e604fc00381730b6604f40ff821b092a1f6c3d68065184d04f6139813f000e170409d84af092a22443ed87ad0fd22ba45758c57053604f2139c17303eb16cc10482a6827f0e4c0b985b3000e12bc09f85a305ae07fc873821b092a1f6c49a879f185904fe1c98173000e04fc882827303ea0ab6014881484e70e4c0b985b3000e12bc0f882090046177410d800f055200444e3849511aa31da09fc1730b66001c25785c1025a29cc09f82a90bba07d624a87db076a24d460f413f825a271c2a383b514f504f63a987810f5206dc0dc8359052609cc15682b105f607d209dc4af056604f435e813f0276244209ec2b3095e3c2c3f2813d130d05ce003834502e612bc24a88910fb61eb43f087e9089231920b9c345000e1a0c24a87db11aa05cc62985a313791a167fc83988d0712bc15988430ea61ea41ac800088931d343d482b306b31e6c14a4345800e05541ac83450022326a1a2c00702aa0d6425781f1092a22443d687e10fbe1fa4032874d1d123a843d4890907360f442248e950b2a0d1435c89a4868b007c70f8cbb0566218c1a244499a6a349c2d186b886b3018c24a87ac82ab112400341399032210a08fc5a3134d001e0aa811f000e16cc25882b7006228d424a89b5128204e43a980f8800f001c0aa811f0ca200c42d983591ab21a0689a8a228ca300c44a84359823e055400383590c0f125449a43598b6621a459a849507460d6451d8d2d202e43ca2eec5b304121d0a08fc11f09620adc51a8495136a1aa4245411f800e39d424a81550b66001c0b989351c72047c6a845d78722261c360806519ce39046ac80171d4915fe4c386c100ca2cd469690a7191514fe0328f7c889707ac3d187a11d123acc0e98607148505560aa8495000e14fc25882b7147226d42458803138e0be43f087e90e9a112c2bf85d70b4620644d245d782ce34822bfc5b110d208a4690823d0b46271420a8d388a7f125429f857f0b6239042d189f317ee219440c8e83068625022bfc5b1126a21a46968b350b46429c51d453f8b6212540b98e5f053612542f189890f5201944a0802b1ab1055624a800702aa39d425882b7136a122c4e382f90fc21d3422581671a65112e29f8a5282ab0554003875b01d6132424a82cf025a112c25882b7136a200c17c8413081e14145dd89910a7f04e451a444b800e2fb471c85a311aa) (ReplayFast.packedGroup 6 0xff402b875f03e2209a1c2c0bb076206b40d485870af2130c086813301ce014415482cb0b0213cc286840d10960be4115822903b6142c1c2484b852a1e9c7728847891e20f62568b5e8263042408584a3055204c241dd01510610b2e2c38579070606a41ba81ad09860b2c086482795b22f721d1cff1052504ce2c38579070606a41ba81ad09860b2c016810a826306a40d5815713e2056205dc587070606bc0d4837d0b02126c1508b4b005e02ec59f813102662b2c2df83a3169212544a0913520ba2c6a1d1c391107504ce1c181af035206ac1c381ad000a07c45a4855f102216a4368826f15a6104c0e6821d045a1ba482e8afb106e2c6a098c37d07060a840d781a903560e1c0d68b41053604c424a8b490abe2b4c099800504de2d5c10f81f312ce244c0db812f1d3109be1f286e6826706b40d7855f15a60a6c01781a91596042408585bf055209bc38e81e903e62d5c1f2872e817700bc0d481ad01ce2b2c084810b0b7e02ec15484a304de2d7c0998b4105360e8c1488b490f4620b437b8b570e3a0f942d0882682670e44099848b092a2d2441dc01b001d04ce0d481ab0fd21ea45138294826306a40d5892b130a04cc0988ee6906315e450f40bb806206a40d680bb0982042a40ac1a9035a205447288d101e623ba40ac815149a03bc4c7481581e203b44d8475f902a1d7c5ea482f8b722fe2415c6971d7520563af8bd907b22b8a3d5c0f101e6232236cca1b1146027c4bb4617835e06a42318f148a170e0c1be80051de111be0d781ab161d10de2bc81a9035616040ac8157061e142a163c02d0b0e15e40d481ad0722003436c810b058e130a1c2c08716922d4413cc37d070e09e205ec78516a1021e0f8843707260e542c5858121c608b420981a90356021c1c2809d02b208840d781a90c2e000c00880bd135e11bc5a046179d2a2d042378b1b00ca2cfa1c2c087045a104c036838508df06bc0d68a6f0e2a0f44759884700b90e161ca858b0b02438c5a04087886e0e542c5858121c608b41be83870f5601b420480870496185c3088ad308260e1423787250efe213452181b503d21fec40a8469220d2056589883716611fee5918837160911be0d781a920ba3df45a24385870606bc0d4837d070e0dd458088371642417405f802701862e8c0c18b68810f10dc3d5840900da0e4c1ca858b0b02438c1168413010e003c1c28031005e11bc56f85dd15a911be1c9800f005e00c43fd8e99109a290c5e285b108dd1fee5d185dd16d10e16121838500da08b45698f7d0eb22eaa1c2c393001e01b4279838515ca2b7c0168ad50fc712bc3f2438580da0e142848a6f00da0f545f4809117e10e1603687e304be0e123f1c75917790e161be858b070e0dd411583850d3d10de1ca858b0b022fac21b47ab8f562b4a3e6c2b510611eae2098f3f08ae1eaa3dcc29b16411ebe5918b6b171229b45e647ab88862f1c5a547458c9e1d123d2c1f303de2e8a3cfc6cb0c6d1e6e01e88768f23104c537477587263a523afd12515da0f545f2475d805e426a1f4c5a307d11d6e142821c8e6314c424d472f8b42179a394c5350e951c6e2768a948e27138c89c470f8b463e7a385c021021113fe3d287cd09fd1c1e2d381c88e0316a40e4420b8466082c0e446fd944a257a160c82d1d12200425682b5141a2b62134c26905810406080800e8dd71cbc398425983d63af40db420384b2080c0f0413f84c604fa36dc5b90db513f627e8e428db7422c31b46d9805a0422368c01b21e91b0672e8e49082a3322354c5b50c7105b6354816c8d7b00bc37046b9892a3652357c6ef0a1d1ab617681088d53143c295840c8d3f18f431d86938b5a1932344c0bd11c603020efc02903bd1a0e1bd8f788d0308ec0e2465b811a11e405a900c8bc3167c2f046518b3e191c30f861b06661c3a174c31f202a0c8417485a10d4914a629484df0a9a0e32305cf670756137c84f45f7884e0eaa18bc31702ad025e04b88448bbb0acc46584950df914e689585390881175e67c8061193117162dd8e4487df169c1f7440b88ea102a13ac70b04e915fe1c98f5283fb008c0fe40fd8b6203f22bbc5b91f2d06062cf81808abf00543fd454b8b6217da27dc5bb0b890cee791833a88df3cfc20684f3082611ba1acc3590a0e1dd2277c4ef09f511be3f28a6f09460f441e341d383d6112c14a82f9045608a4126822d208e074a1f5c3eb1fd50d663ba85030f21086e1c9800e820704e408183590abe1f3c38d846f226a33ec10d8dbc88df040c257835907a620742af87cb0e9e3a9c2a582b3027236621acc3590273040c1db8577027200a40118103000e11bc03287db185111be26d8102827315fc1c981f1001e004c00b81030e3615dc25780070272175c032883b08dd175e0038cfc8273086c09c8cec8aff15dc081871b095e001c2bf884b076a34a22bfc21b1b8515de08183b70206001c09d8d9a8a930e44752444984be419217dc85f05f509ce22d8f3e838743ac31b413f84ae0a92081c103027e09ca0a7c60b0c6d04fe09f80310b7e1a0409f81c30ca2001c0a787af1ab10bee12f8f9703c62a8c42c414f9cfe2fd425882b7138e053c6aa41c3827e00c42df8681027e070c1c89105055a193c018800705f617c442f42fb8b7e0e446ab83a317f2349a0e1c1c313fe36fa0e1c13f0e26)) (q (ReplayFast.packedGroup 6 0x3d4c2634071835e06b43af805d15a601341c1837500e21d7c1be838702d204f45b58b7916d2207c392806d00ca02741878b66827b1d7c1fe804d07060dd4164813d11b601341c1837505920ff41c8858706fa162c1c38189178a2e8c15b8bcd07ba193c2dd8bb90b3a1694352829f0c9a0a6c4ed85c313b904f60d781ad027906260d781a9056609c44b48895013e278a0b4c3fd025e01341c181af06ea06b45918b1d05920acc09ec9e1112a00e446c40718ebe04bc0268383035e06ac2c5858106ea1ba403880030db21c1c0c48413088210f42d48169039226bc11682c90ff61cfc58e813d16611cfe02681a9106e2bf45898aff03de05e41598968831306ec0c4873f17722c145918bc907ba1f7603088f4831306bc0d68b1317b22cc45fe80c7082a22bc0c4889a8e7f1f740d781ef102a0f7439f8898902b07bc593881516111c1e0d781ad00ba2b4a36cc23d0e0d01c60d781ad0ebe01741c8812f00e2003c41e85a903760724209822d15a62c6c0d888370db1211e3fd8ade907b06bc0d586e9035a1d7c02e87dd107a212c42a8859108e2ee40a58953039208f45e4485995c6052c4a981c9047a2bba423c1ef108d2156593814b12a6072411e8b3290972f640a58953039208f45fe48478ebe205241ec1af03561ba4584814b12a6072411e8b14902b06bc0d481ad018e220c43780ed0df91f760d781ad00ba01341c1837d070e0dd456a8b6b16f22bf458e87dd03de2052038c75f025e006c5a48b45163606bc0d6805d15a62d5c0d783dd03de01c440ac0c711311f76026838306fa0e1c1ba8ad516f20f745b7475f870606bc1c381ad043a085c012801300ad185e0d781ad002a0fe402b4169861e142404e412f835e06a4097801f02d1132e159829b0e3904be30b812e85a30e4402685870af216845168fdb098d09c60268383035e06a41ba81ad05660b2446c8969112a03bc01c89e5077e2782118c2b30931062601e8874825f04bc3b8804d16e904be3af812f0c9e08c413881af035241741c1838703120f542658f7b1772439c10a8ba703d60b423afc00b104d0b46026838306fa0e1c1ba8793095e0b42265c271046206241ec8b5685a306bc0d6889d007223720c4c12f0c9e062402685870af20b44262881485a306bc0d4905d009a0e0c1ba82c88313161c2c584051ef60ffa097c231035e06a482e804d0b0e15e4265812f0f161e9c0c482d108970acc15b8bcc85a323e414a4189835e06a482e804d16fa2dac2b181af0352417418a412f835e06a482e82711e420b4422583bd0776110c05f8009062a0e0c0d781a903560e1c0d6888f118600e401d88d311ba085439286e900da01a4097818915fd112e18a84b505662f3218ac04d16fa0ad45b542d19e4206bc0d4905d07060dd402682d1107a06bc0d688a911ce00e41dd42cb809a2d9c25a8b9a846309c40d781a920ba01341c18375177a2dc41648315013a0be41878b8f05962fb45a682310f4d0b2e0268b71177a0acc894804d16e22ef415981af0356018c5f18b0b07261e14225875f05950c56138806d1d1e1f74036804d16e206bc0d4905d177a0acc53e8be508962fb47878314889701345b882b321ce211c2258baa8fbb0e4c00684370fb9211e0268b7121ce178c5d54271809a2b540d481af20ba2b7c1c1837505920acc30b8ae504ca08ac06182f9088609c40268ad5094612d41908af0904f06bc0d48168900b12bc42147dd8af216041c9850c8f4b17b43fa473f95f6031c58d46d9835e06ac57d86e91681198e0018f668b9f3a3c0ea450b835e06ac008808c87fb0ff43d28bc487fb07ac0f78bae870b06bc0d486d882d7161c2c583b107fe05aa165c5870706162c1c38405043a27820eec8050f4506260d481ab02b104ce212873e817701b4392404d81760ec42c3838306fa16041c38375009a00b401081330936077417c809d00da06247a68ad316820b1e14d81eb0fb90776099804d004200b405d83b10b0e160424d838306fa0e1c1ba8f4d15a606245a0829b0b9e3ab20c4cad306ea0df41c383831e9a161c2c585a90b460ff43af8b49043a2d5c24a81ef13e904ce0268021005a002c004800302660e0c0d481ab070e07740ab815905f201b40c482cb1682072c10e8fdb058e2d8a165cf0f1d590b1e0e6823d01222d6a0eec00b1075013609980bb009a00340738051107504c67a98830809b04cc0d481ad021204c4418810b0d0e0aa4251804d0b022cfc0ee8b5100da018c54f836315f504c60d481ad026107763f2872509e61e9c4c9809c834b128c3f2413381760ec42c38579035206b426182cb0cc60434163802d055204cc0738051034a07c42c08587093620c42bc81dd052a0be45a4809d1eaa0eba0eec7a70f423b94759884709e602742dc825f0b3a078c11386cb03d208b431b8827159a43aa0d2c0bb07620b2c0ee85b3035a06a42c385790986043409980e71062014416381f1070a06942068f3f0b3a1b3c5a4827904510e1605d83b1035a06a42c385790986043409982cb03ba16cc2c080e710620144163850d0b3a212c04e41dd81760ec4165802d035e06b40d485870af2130c08681330b02126c073883100a20aa416386630b160e1404e82f9052a1e8c400850b1ece101402a81dd0b3a212e365831c904f27a45a0450b8762161c0d7858b035a) (ReplayFast.packedGroup 6 0x1342c385790b0220c4286897b05d2115c262406786fa160401c805f0b4a1a9c1ba809d0e8a0c4202fc039071e20ea01cc05f0b6e00e402fc0731692045c2098923169500e65a88039022e06a40d5806702b2102402f83d1022e06a40d5803902b201b4043406782922d2202fcb51078e3cfc25184f300da1f9201cc1890072017c03385b10b0e0e0c09886910bc1017e5ab8b49022e104c05d893715a6027c1e88073167e019c0d781ad00ba1d7c81f82db0886128c056805f086a271a056cb5100ce1d9458d409f822e02ec043c791169100e659f8b4916a216042c581170882021c03387650176104c53783d11d1a1d347518f410ed6000c039809f126e2d5c58d85b102f20f2c07a8443007202b207ac3d100e606bc0d481ad01ea21b4251803b079a0b6c46385b10ebd027e08b8b490b161604220809f15a5019e08b8b49010e162c2c081830882019c04f876b169605ac569418383062d2a0c4c0bb169211b408b4183817606bc0d6818900021f0c0c18131042e0f4402e8209035e06b403980bb00021f0c10b83d100ba07a47468e8904a22dfc5a24251822e2d24043862d1799085e5a48c0b022d061e009870e8307061c0398b4901761c943d3821703060f545788a5d15b5085e05d818902632d442cf83930261061e05d818716a206242cf8393042e04c62d78130842f162c2c383ff00e62d247468e8900021f3c1c181af03521a440c1833507aa2b7c5788a33057212d44fb824d138e110c0618ad08313045c5a4841300021f0c5448b56830f02ec5a4811708262e3c0c387eb1729061e5a48117171e02ec20981af035a061c10b8189041211a402e4189817601cc0d781ad171206241e888f700b9085e2578072830f2d2405d81870305062640380bb96a201b405d84d9135d02ee05d806d16a2045c5a4808700ce027c3b58fd305bd02ee0368b51022e2d24043806300ca062404f876b01762b4479f816b1de502ee5a48b510312045c04380ba83132d443b889ae83072d243c881168177117c05d413992fa03b446f411780e6045c09c818312fe2e340c48b27081e1034279844302e5062609c818300e61d94206840f0cea2f520c1cbd70273045c5a8897f00e6103c206812f09e6110c0c18139163d060e0398b3f02e7256c0a1414f87aa0e2a0a0c1790281045e0c1814f022e05cc03684f3086e103403987e5095e2d0a0c1c1f1022d05ce0d481ab03e2056208bc11717ad05a617c8986822f103c279840d08ae01cc2218116829f0dd41be83110af2160404e8511045601b412f824d081a110c3b8814f00e62c8c02f8b88829f060c0394117a0962f52077c48d0772124453240d3849a173a05fc62b0c3d027e008809f0a1502ee0d781a9017e000c3b5409f810e1daa03ac3d1075901ce0268b3c80ab161c1c186a5000e0f4402681af03560df42c58581070e0dd40d682c9013e1ba406980bb00aa2de457e8b7d062a1a5c49c88ab1d7601cc03a8ad5142a29542af90e280ab034c04f85b7000e0e442c381af0b1606b407784a3027a0f0c2d484070026015400781e902962f642448bdc81df034c15981af0356027c026838306ea0b240d4837d0b1616041c381ad01de264444388cd11f6135408b84b3093208f432686a7132a094429382750be6159208bc1ab035e1ba458b8061123d03be0d6858707061a9402683750592034c15980ef02f2027c0a78697035e06ac3748b95022e2c4a0a7c1af03561ba458b8b9b022f01840c1804e81df23a40778a6281a701341c183750592161c3528007035e06a40d68b6b178a02ec5e682b70d2e1c0c474899714b203bc1df8a62817701341c18375059216dc1c88f53022e034a04fc04d07060dd416485870d4a16dc1c881a906fa06b414f809f16d62e8c14d814f0dd5027e1c18387042e0df414f804d06ea0b242c386a50b6e001c0d781a901762de45b481ed0536259c44989d5013e0c544ec83bf01a502ee1c1804d06ea0b242c386a50b6e0e4405d814f827a045e02685870af21bb426340bb87060df414f804d06ea0b242c386a50b6e06a40d686eb01a60acc08b824d03b21e2c0a7830f017602720a7c2b30b0e0e0c352829b03522ec45c28baf0d2e05e44cb411784560be402782270b6e001c1c8812f029e16740b481170b5505a62d283a122a1053e17c804f070e162c36586370c9a045e12189af130d034e327868e80e301345918b1d16622224590400780e216c400383cd00120f1c2bc81a903561604069809d02ae115c28640d3861e0be41c1858700e216c40698691000e152c16d812f009a06bc0d58387029e164c2f382150dd226bc3d787250f4e01344c38116829f0e0c2c383910b621a441e3854b05b615e42c083870b3a3d3c5b9821508ae17ac28686271219034e0268383000e0b6c1ba82c90641001e03883910b6201341c1837d0b020dd4251813d0b26167c069800705520b3434386d313e22432003c39100e216c42c0837d027a164c06984a3025e3e640a7818905f20c3c2d0859f0b4605a40b9800683131be436941738b4205cc5dc827d171905ce2cf81730d362d6a0b9c5a302e62e120b4c04d16de2da434d8b7a829f01342c38579098d001e58f8007164d01c61c8807105b616fc09e8031009a0e0c1ba8169059a1a1c17d825f029e089a0b4cf9900e104f602685870af2))) (q (q (ReplayFast.packedGroup 6 0x127e02d8af3075911be2df8f5888db08f436c8229044e0734857827f06d511a637c897b21a6192c57b44218b6e10847c083e3097a02b20dec3d9037a2132232c4252205114e7d98961009d0cae19581cc88973e142e64437856a20aa21ac6150da510c61329008884300bc1e5440989720fb424f43ff9e421f0434283b887fb142485b43f5889e10321f8c0631e15002e005831f09d20ba21f5c28121f90f0601080e704350efe1918a70874b0bc410a43418a820d0433286f310b61a721c6c3110696089a15bc2d1056e358a1abc3570c610e1e0318c9a820f0ebc08383a6869316dc3fe4139869204e2194c329013d0bce179809e870b0c941c1c30d013d0df6188834b17fd0dd61fa86e684c30984789406b88fe01aa1b5c3230696027a079c25f045616e42bb834901e50da681285a5226602ec0994367908a013c28490c086c30f0423a840486b310341a8c0bb081d0d0e7988ad8867f018c45343358b5a167c48d431589da11d405642b7856e3d8217dc18d02110b9e14d8dd885bf0a6c6ef42db9b0a07bc6c642d383da30d2168c2b3056a35ba165cde5095a37a2164c45301590a9621983ae853f1254657404786a2011a01cc02700710a760ec8f2501f108161f7821a84030804102809e851711cc1f883aa827f19dc28080ac800f001c09f427d800e182a13cc0070e8d09c6003852884ab001c35e4251800e0faa122c00706b1087e0038430823f001c08f4217800e1c42104c007125907260038820835f001c21041ad800e17e20d5c0070dc106a6003914e8313001c8614183800e0d0a0b5c00704a9056e003907882af001c84c413d800e41aa09cc00720d104c6003836a825f001c1b4412b800e0d9a08bc007212503ee003836081eb001c86a40f3800e4002023c007008d03860038fea817b001c7b940bb800e3d92056c0070719027e00382a48133001c045840d1e7e0e7c29483c680df001c045806f022d022e20e840c80e7001c01583c900df14a479f406d884a16940018009204a3d8c1d5406b810a44da034c01b0e021b442d181bb1ece18442f285eb0b5e13a4177869080bf09141458700809b03843c6902c8073063454c810b05ce04aa003cb51009a2d4400381a90356017c2798159001200e439287a71e7e115c0d481ab000e017c279815b05f200e40398295130e0aa42bb8bbc809b01cc26d8039835206ac003806d02b200e42378009081e209c4464039825e001c0d481ab00da056400281af0072022c4454039809a15e400381a9035601b42c3809f098a056c17c803900e606bc0d6822100d2109c45284af00d60a543f8888f015a026457c406b80e612bc32c4069835206ac003806d02b60884034809f007201342bc83830b160e1c1ba8465111a10cc11d864d00d624cc1644069835600e40d780bd00d101ae0d4838306fa0a7402685790b0e027c2628073035a1bac3dc887f015a0e12034c12f007206a40d5800700da056400486170826027c039888d114a3cfc2218069044e08b413c8acd108e0acc07d88ca80d301b44468f3f000e06a40d5815b05f201341c18375049a0884319825f059201a407a82d30e462c12034c0390b4206a40d5800700da05640048617009a15e42c3809f098a0014039868d0ee63d9c2ef80bb15f603cc037803700d601a457284af123901be079804d0af2161c04f84c500e606bc19f81af035206ac43d806f110903ce02685790352161c04f84c500e606bc0d6813110f221c4079886c826306ac0d6806b00d222fa097c1a90356001c03681590012209a04fc6d716a1017e02f8b4b16a2128c04f41178b623caa04fc1ff000e00e40d581af035a157c251804d070606a42c5838706ea000c004803102b2055c164812f043a02ec08b85a90db2072432682210b6e01341c1837500620b2400181ad007206bc2af8387025e087405d81170b52027c1e090b8825f16842d883e5013f0f1c20483aa813b16a4769405f96a2017c36b87e480bf2d4401c81ab035e1e14039804d07060df41c383750f262c2c3f287f100da229479182c914bd01563d38b4c800f15e41be858106ea15145a8805f00aa001c5c782cb007206ac0d78785013e212202ac12f00a901c600a877480ab01c404e805500e612d415b89c6813b017c5af407180e600e40d581af16a21e1404f805f000e2ca459a84b5109101565a580078072015400d801906ea013402f8383059a15e41be8581000e0c4404e8511045608a48a284572049001e01c801b000606b40d7855f071e0e0c1c385b7000e0b441d2821f027a3d6408b80ba80ab00e41be837502620274188805507ca001a02ac37d06ea04c404e8311035a00e40d7855f009a017c1c182cd070e01547cd80390b520e3c2c5838703921b64110864d0b6e1e7c2ce40558b6e06b401c81af0abe0e0c1c3821f06fa0dd404e8311025e013402f82cd1eb2015403841318af21604098850c81eb112c03940bb817603d2098c8310af201342c3805f098e00e41c7858b070e16dc22b83c707ca4094206864d074224f42ce40bb817601ca08bc3fd15da2b6c0f68ade81eb01cc0d481ad1f1902ee05d80f301e2231a05dc073035206b446e80ed12dd02b603981a9035a04e403981a9035a1eaa04fc12f135d021e52b83a880cf3cc43df405f80ce0e1c2c5803900be16942d0864d071e) (ReplayFast.packedGroup 6 0x189c89983af0dde126a372c4eb021d1b867b3873107550bce14282f28db71e7450890fe8327440c26c845f0a56402436a81930a1d1b5e2e990a28d7b01241ae465f80ca31fa32ec0250dc1148e2c886370c72156c318446f84ae1af21edc3b90b96110c41c4319813e001c80142a7993e169418c859f0dae1ba414d83db0e3a07b466281e90b2207cc1538c1487b71ba418c829b193e167c36b85a507b633140f681b708331de43be8e891d4e3ab44a781d487b70aa418c86e9193e167c36b85a507b60a6c2c8827f036e30540f4874287b71df4753890f1d590c663748c9f0b3e1b5c14d831914321e8424a85c88633327c2cf86d70dd20c640f681f303d21bac2c882a9192a07942378023182d0c6624a8c9f0b3e1b5c37486db07b60a6c0db877d1d4e3ab43e4877f0f820e7432e865f06321ddc35a85230dca21443eb84188db70a6c0db86db0efd1bae64f859f0dae0f4c37582aa8de3128c50546eb90161ba62ca85910b26327c5fc8c928dcf01442ca80131e311b8600980511eb91b6e3e082aa84f701443ae827b13191b66256884281f312bc07c46d799ca33ac2d28cd7076a16542c985910dae33ac5fc8cbc8daf168c2cf8cbe8ab301443c74169845a05a411443998efe1e2c306439787323fe43ec434b8022086a0cccf210f821bc41cb40ff8ab203fc0cc432986960ca2316c47f0c591b5601380c48d7b0bac1b54085810a2ad230cc3330c324512354c6a903ed076e17281da81bf11fc06f45fb9e1a11441f140c38b3e402a035c4d92206117c0b38265206a089c03580c2853b17ec13f40a784022f3a052d08b0c99028e051829d01f240ec3a780a71e15028e05187cf077a02a40528e9e81471cac00080a303b1178e2d087c70b060ba22b1c6f906421c4c34541a980a206a22a2d12b081e10a405643e380a23bd42fb8f0d079b184c27381b388ba02b20a5c2b50ac5049e17c81b280a3049c0a585a900a200244d08d88863712c42a2417f88b602b2093c6bd024e23cc093817f0d79049e35e81270636052c2d080511b610c6e0a585a111ae01944948db8824f052c2d0881b029616840288db10bc61e8c3a682b301d6052c2c880090636045407b84a3079a30041f18126863700240a585a103560acc14d871d03d207ac18d8c728367164c0d9848c8d7b17440288d97001206ac6cc46a580c23c2a34ec00903551a6e3a5857d01c517fe0f68ebf1431052e0a58051079700246d181ab1b4905c679f8171206a2b0a1c6c38106f2092c1c6822884ff0a6c34d4215896e0f1a03bc5ff00ed076e13f81db042909f660083e70d3a09f41e5469d82fa292234dc1f3036d127e00a849e828301940a042e9871e0ba2234c5b508d10a8617182a08a2308e428840b3802e02ca01cc0e7007101ce22c8072820300ac08046938b2e24f2348c0eb133506b620d81ac8ceb19d44044131802a04c2079d09101e504fe282813e898b16b4262432d87260cb2230c59508c11156017845488db169c23642058306081202fc01b00bd1a3e2db8aa084a7094c36d45e18b5a17822fbc0190bed080e2d982028417004c10541fd802607f207ec5a301f904e617281388be7118c2f946878a5a1d22134c5b904d10cde19d83368d0b094c8014675803616a438c910b0c45199e7c181d484c316c413043f1889a09c20f1c3f10b72078c1f845d18b72078e004857704be42240f184f7027208aa1f8c3f10fc2200425781f10ba236521f8c7e110021efc1f887e1095e20042e8c3bb05663a243a680f7007a075a1f8c4430fd2000476f80091b323c3464a83f100c235d40af8cf48aaf33f46808cf519de174467945558aaa155c31a466588ee18f2165c2cb096212bc72b4659853636222a9c553069a054c0cd464b846e027a2dfc01f01890b6e2828f3e807700ec2df82da8c5b14ac2a680ac85870b4c63481ed18c104c61fb83ad09d6015a095c0f5083a108c098812b1e7d0af616182bd013d189e21285a50266139c1d746178f823b9448a461580ba0bb4579441187a62f0c208858e865b005c08e832d1f5243ea097c5a7020a04bc5ff460b87b23a4c2c745f984ca089c03580c08be700ac59b45818aea16022f2c01b0b521572034c21107f201a22efc2290daa14dc42045d589b21b3c0b3426187ca09822e1c5d5202916fe0f581f31b35162e24a8d648b0f1c147bb458188b6434a169cc551c5a07bc70d403b987a0b4c6194037806e1e6c4584037807600dc47644859a4607ac611428d890a0a3434944e181c214147f644c589c2138c2f0444d8aea160c262428b883a02b2045c44d011502360469141011d09be00d826e84c316841e683cb0516168413e417584c229a419381748af307a4368446180a2003a164c4610591157e258895514a515160bc86f701f21d4c41a436f82063142140c5bd03f60af40f040b38476267411385950296003c7d9823f0f2e02cc140876f01c615f47bc42cd8b4e2f4c216824921f6117c201861e85430b341b782a08a83160c7ad452980c2031c43e8e8c8a4f1ae40f589208a2308cc86f809e8a1b09fc1c08373027909f62aa827c8627168400a854b1482258c18984df0a62155414580ac8a17199c32e44bd8e42122a22ac4bd08aa0f2226dc5b5110113565ff898b0c562f4a03ac49100e912ce20a908e808f0b8c11580470451)) (q (ReplayFast.packedGroup 6 0xbfe1e987dc82870fdc0a142d3881e44ac4cf405789d6139c02b41a5834a08a2161cec703ad0ae612480c2811b0064046417f889e05fa145c019012506ce22881b285070f8c0d042758c3e186c199813484ab001402883aa84a30d641d54245847a19d210ac9630b2230020ffc02707ad06ae01583c8834b154c79f40b9a06a3cfa05bc0b70172015a0d1c025002a20920cbc02100b504f609e8227211a0dcc12541798352006400783c51e1902f63cc842700323c3420780bd07e20ea20b6c019043505a67eb862d0c09039686f8630813315f42c1849b07c23d9c1d3800308e62922039c08b00563f5c22c886922121454039854d0a123c342c8809914a203920a1c3f30159050600280511ecd03961aa80e5174a0dcc5a3412988460a2a06fc7a91699032e884852b1fad0266017845908aa107404c83c8819328145088342813312e4056406f871e280a036c23d101100de12a8457081a3cfc279841321ca00dc036869d0d26115c2db82b10436085c2068f3f02da1dec012841309e6065c2ba853b0aa20f1c037863d1fa22f4c786824d0c7e0a0c81185d90742032406580991be21e946f740cb9a9234c46a284850e81026603280988193384c7068c4f1c2238142f68a0e813302643f283a1049a129c25880df05f208a4836822d000e0b540648e131c9e14fc71940c9819605e406440cb9c1a384470281eb0bda180a064c2ff0606000474681410fd23b6c0d191130156148406480cb0b0e134c38489ca81bf050c4c38e0c8133313c6378179013212c4636868d05520c14094409993d626fc35889c0806f1a7422b85b70562082479f840d09e6141c28182b9006e037c0b4844108f60f1c251848f0fd23b7c3d481a50d4a026469841a5813233120b4c457081a3cfc28380f1099e0d242f880df006e06ac28182b9004a0824158818302d234c47258cc518c2386c030829b0fcd05a622b8209035600940ce82b102d232dc4a18d2282d3115c20684131e7e13cc0d580250b6e0ac40d281ff1a86335c41b806102d107fe3f9881f0fd2203c39c848f091a128c25583c707a2010c379849304e906966118c1518d2289440f419d83fe0b0a06fc03708ae3cfc281840d0a0e0ae40d582090562329c6858de300c2037c2208349030637b40418dd481bf115c79f8503081a141c15c8037194e0ac4685806109e616dc23d81a5078d00de2db806d08ae3cfc0d585070a06103415c84f3004a08245e980371be237bc2f6841b01be09441e384a3149d037e6f183c315ee0b4a01bc5b708ae09145e9806d1e7e06ac2838503081a0ae40128209006e037c25b83c707a22f4c79f84f3033a123435c8bd31b5a25246d4419d8fc23b7c74487b7080e365418b8da6806f16dc22b8245175a13bc5e98f3f0a06103428382b909e606ac012820900da0ac41288215078e067425184e30806123c76f8037080f31bc63583958bda3ada01bc39503d200dc2f385a30a4d0e566ca87e11d122dfc6d542d3935a18e20ffc2d30dee07cc725406f88ae16dc0ff806f204a10341ca842305710f0e6f18c4903de37b215cc4570b6e022c03780fb015a0f1c25b842501bd07fe03684570b6e07fc1e3802508163cfc206852b0a1e11041a482b8842b115c2db8507048a094410a43a18b46055204cc2b3052a0be404c43958aa2160206fc06d08ae16dc0ce847d01bd0c5e7c8883f0de50ae62b9854d080e0f1a0cec06d08ae16dc31c8fd10cc60d5a078c429083e02b206fd0d306ae18c431c837315ed0266114822b04c6067418b406d88ae06ac79f85010a0a00bc20684c7015a026434985b70912037c036905507420ae41e340df89120f0c22b8845035600bc1ca85b71e7e1404282840d098e02b427784f30562065c01280311b52365461b8cf71aee2f4c1a4806502f2037c64b8da71d1a000406381ef1d121fa443681d701e2123a244c457108a0e5420684130562122467f8cf117a631dc24a8ef88913115c42283950c0e35fc5e9855f07110f0e22b8845035600bc1ca840d056235b46778d5f084a01941c48d64872b17c422b81ab1e7e14142068025005e00c42db839505720f1c12880fb08d235946d584b109110ae622b81ab1e7e1404282802f081a131c05684f3013200c442285b70562128c1e184b70aae01bc6ca8d6519ee35dc6d5848f02f20ae45184557908a13cc1c990d30d92155c2ce44899b2a359461b8da71b5607bc24445578aae06c41d688ad0e0233da2abc5ab0aae3c343f2855f80c2019464843958be2115c0d58f3f0a0a00bc20684c7082613cc2db83930abe0e541e384a311690e560d883950b6e094486986c90b5616722afc39508ae06ac79f8501081a17c40178505098e11040568025006221141588703078613b418f83950abd1c0e22b8845035610340178f3f0a0a131c2f883950a0211042db83c7004a02b425b80310562157e0598d61223636446c289210abd131e2db858308fa11ec4bd84c7078d1c0603287e48def07ac16946f383de172a377cc4702063132250c495196d02662db8457175a02642504693800606aa1a4c4570b3e403c52386470cc61bbc1ab869306911bbe22b8a470cc6167c1c98f3f081a3d1412886710bc1198e22b85511e7d01be22b83e50b4201bc3318a4480df115c03746eb8d42084c0c041f983f207ec04f46e9884a) (ReplayFast.packedGroup 6 0x64407f824d1d122c0c02e40e187da03820b9c00b1b11021e32c8290808b01140b9800b035200642138f0d081e110c2798f031e02128c043822f1a59021e0329135010d06a60b9800b06b60eac00584771b2101160b98045035104fe1c9901506421bb4271813f081e10ac13c417998b60d2c6ee40458276002c1c984e7008a05e46918d2d1a52341c0f883d306960ffc60f880d119607bc15485cd121640520bcc13b0016019439291351086128c0bc84891c6105e60f884891bbe0d2c0658c5c808b002c273839302f2348c0228d2c82f3002c27380650e4a44d40bc41c98552232a0d4c00b06b605cc000872509ce05e646588430552128c1908a851c6105ce0b983f081f7109c25b834a8117109c00c839302f2022c07d821506f6038c396417380160ea4213840f09e63c34221812d047e03ec692806502e6068e39283fa81f707240d481a301f50ea6005835b07520f24512891f07f711dc46582a9006e375c71c8321094612fc25d87e5025219f21f8c00b07e2002c30383c887e300dc71443c9806e34921d4c03719710d6e031806518f90bde2e28e368507163c7728f21095a19520fbc39303ee38c212ac3d507fd07de23485b5202a1be4881845f0c1218d20d7c063126d05f62d8886881b7031c33340d99f4e0fec07440cb87aa1d647fc838a811b02342068f3f0a0a06ba046c45d036606bc351404581b63f6a005c0cb0016144c26784a68017032c11f81f7039e04b41418019084e3c340be840f0d46141404682a3015a046c06c83f70bee0ea412a846109be13a4275800b06960114167892505ee027c003835a8507032c0fb8283130633da141c13b03e20f243038cef0696307205ac019084e3c340be840f016a0a0a08dd00d0d06038a043c38b0fd20f4404340cb87e2032c0fb811b09ce133c64e8ca1103e3c8477284ef81de11a2273c4e708ed046e08d8c970bea327208dc39311ae139c650811b1fb5139e36c84ad056a04dc3d482951dca23f2267c5ad01ad03be2d2842522664094279844301dd131e0bb810c896344cc81284f308863c0a249c2b513f911a6881845f08d110e62da8562819707dc06583f10872260c64381ed0ffe322c3f9813b101e210c63c84a3092630341ec84ab8bfa1732249c393002a0084230901489131474465443987e20e4c2d08fdb0872322c3ff844b03d60054606443980ca0fc421c444b826e3c8477283cc88730e4c2d08fdb08ee32821f8c06311ad032e065839307e23204031808308ee350c6a3864f0b5e3d3c2258d4487e3032c1f881f700ca1c9400084891196210c2b58cd887e3032c0fb80650002289436c8843094623ac46543cd950e284456c43c987aa0ffc1cc40cb83ee032c2fa83cd075617d41e483cd80c6019464343c98106000436c8dc2819707dc1c980cb1fb60eac0318813054d0eae000872506b3210c2b588ca81970e2403280ca853b07b437e41f7806e07da07dc5830af600642138f792019032e63b847b1a0101ce7eb850501961164884802b00e603ec1e4422f835a418419041f783ee035c1f883cd03ee08bc1ac85ab075610e43b08c2505360a744a78258887335346388065058d0eae0288629095601946a688891a190d662bf83b507560d4600c842706b217da117c3f1079a0d4421c8051092612ac0418cdf1cf208bc63844ab802a086c01080830e4a26046f94439879a07dc2bf8438879b0fc42f88513079a16941538063071212c21e6c513079a018c64c43cd83ee15fc1da83cc816b02d404643f183ee0fc406b839301760ed41d58d3f1ea6019414d86b7131204fc4198dea875739ac2448d3e817700642138f0d081e168405d83aa87e30e4c0fb83f10c9e3dec7a78493876a0a6c73488c119a50fc60fb83f101ae10e61a884ab0536230423b8ce087e30e4c7a785d506a20fc4114822d08710f36392877f0f160f3430686e9002a30e20fbc493099e16b426385b502ce099422f84d9061207dc113824b051218ea267c4930b5a131c2da816704ca440c22f84d903ee089c308863a898f0d440418d4d0b6a12246da44b782860952258c0831ccd12ae73e84891a9d0f3609b8e6a86a3018c0328c82823304642c88e8b0032109c1a88f0c823316447458ef51e1a04641e644938b221b1c2d68493094f19dc20d845f09b2059c132864d09371aa431d44938b5a124c3b08cf8892716d473d8339091237cc6a6802710c112260328476890b109400e447b80c611de392813688970a6c460434b80420d2a13fc27f03e60f64225425b8df2097c18e84db08ee0292100c25b0401115e1c785c286530ca485e445585363d42053c309014d10e614d8e96886f0054028838f17e508be1178f7c878708b474b431f87f20f0a13dc4c109f609ec18f82bf0dad10a626084fb0ba60c7a205c5a5081509f600a802504f9102e21983e2880f0e3c2d2859c866720b4199422385f2088a199cba10665100e24a870c87e73a9c33f43f18c8e167c36586c5173a17a21f1c2430eda04121f0c1092166043a064c4ad01910f5e24a829b127e19e21e3c4ad12c90f1619a871b03010f0e00a819702461b821d1c77d049a3a9c1d14075803616a44b6801b0b520a3c03a8ad8874314dc21c434987b210da0fec5b903f90cce4008e89077621cc0eb418b83162abc7c84317847a1262181c5a50bc5)))) (q (q (q (ReplayFast.packedGroup 6 0x941c881491fba00ac15a80d906f601246ad8ce9053a3a02093c5471b7d03f607e81270cba362a093c02500a20e447ee8591006a049c24a856d12822064153415180c60542093c04900a20ec40d18e6f060a00ac1d58d4081fb01442c880250722088c10b8e490206379c20481271c3e03f42d38e5b1cba12542f68e6104f63f7472f866908761b0434b849d1549049e72480510b2200941c88fdd0792396c24a829b0c2e172428d87a710521f7c73081271d59088e11183c31c92125401285910ec50f0e3738d8a8447009411183c31c910f2672485930722152c5b684a30d8225d21e1c5910c2e163a111c02b004a01441c88fdd01b215dc224825f055207a43928222875728943b440a7861a097c05343a985522a621d3c7250efe21321abd00f06ae291a1d0c0631d390e6e030809086f70c14788436d874218721accdfd0bda37e209bca25026d0d562f68e6c86831aec3354339855244a2111c77f0f4e06d41118294865b0a6c6c24313802611b2181c1cb0eb6073217bc49317060a5c2bc42f3942e163a174c23d044d03f607e82d98722273205ec061017909ee214827a85af193c21c42cd85b20d02158c5a50dd108d624186bc8233000c32d41018032046203fc32d0599012e0288628809306c4025402b8b6e0e4408084630be6099401586390182089c240804900fe44da025c04b034309940b38227030b0be41168173853606120a8c49500022502025c2e9001605cc6bd804b08a636e2025c00b02e635ec0258051001a002400281f11b4a09840a88303046902060308cd480970ba400581731af60b5c02581a101460e3c0278fb308a609341168df72092020463941a1801605cc6bd82d7009605462d08151014616841c78fdb071e37ec0d0808118e906867d9822d009e093482441518d5612b40a88f211dca289456c8ec9079a2a1c2478467088a006426b851716222c3427f41518f160542025c2d7001605cc6bd82b100c2068417b831300960bca189c38f001616ec02784531ea60934672855905360964639404b856a013c7d98453049a08b467281d900961e0c53a8c728343002c0b98d7b05ae0ac403085a1071e002c1818235062616c47a98ce718ea0684017829b0bb637ea181c15107e61e2217bc4531ce10bce2298e7e85630a6c1584151856a0542174c00b19f50b5e0058da5001605cc6bd8fb3053608b4005817303721dfc3558b53169e12543e08ee5073a0e6c245848d0a7a1464268846b09fd0ac61e18fb285230e3c040427d8c9e1be44ac81a884f310cc5ff824307c6101c312861e847f16dc13e42359fb639d2117c2611b5d085637c85b50cca136a0a5c72b0f52052a0fbce8d1d1236e40f68b831b7906be1c7901505d2150418141ab800e246404f41a98df2193c32986d30a5a1a9a0d1ce6519aa012c63341738016260c67d408f87d6023a0b4c2a9057e0b1424c8235013d04ee2d283a680970e4402540fb87a2010a075c33505e6178206cc06512d5034600f806a817b031c1ec81ef011b440438a400b811a02f400540a3895e0acc05140bd92fe10ac284858d108a02d611f830f21b6013a045c97f07fa02247d9400b801635cc04680d1016a002c04680d1011603647868427081e13cc2218f03076202f4213840f09e63c34221822f2096374206cc08d01a2109c20785050d4603ec00c8677201a08fc7bc408b816a022c6bc40d180160ed46bb408d808a03ac06c808d001603443f78e0b0c9e3dec234846501d50346005808d01d6036470287ef0bba382c6e6802706da193c1c98495099a110c31783d301a2382207fc4af0566210c46587530e563c8430740eb808a002c0468cab1a2a018406c87ef0e4a00041ac8e0a81c307c448240d9808a002c04680371c0d02de0f58bee811b02dc04680d9000a00240b440d980e201ae035802701c102de02280b7001603646bb85f51af90366267808c816f002c01b8d78811b0114005808d18f6157c46b408d808a002c46b806119e102060738a0280e7018446b404592fe013c7d9861906cd002e005804500e604b405a400b808a01cc046857300160e4c05b808101d604ec6ea81f11f4e01aa040c12d01fe1164015910906aa02042a481491c620ce46ea40b7808a01cc013800b025a02dc27380d901c3117c2fc910281b302341c98fa701b207c40fb40b7808a009c005893080e702dc039813b008a002c0b98ca509ce018c0708dde82e702dc022802708ca0db2070c0010c9e1f3c3f48f7b09dd02de039813b001602dc0708ca51baa05cc622417d996e3044250856082e7018c06540e1808a009c05b800b0726007400781f11b0d02de039813b00163584022801f06da01140058073025a248447f801f00021c943e787e91086232c24684a3055213cc79f840f0886117407883b902460f44087810d000a02da039c045001603840b9807319720b5c6eb417381c2011400582b101d738a40818dd681c3011400580eb01c201cc65c8063034505a602886e906d90386022800b01c205a407f8cb9151a38a20b4c00b02d221a4884817d082605cc7188cc118ba06bc17b4173a212104c0be800b02e611dc0318cbd182204dc3e090a882e711ec65b4169997211ec71c40ff8b7621a2070c045004e04b40b9910908b23f5c279850501c206ac25184b90c5a123c0b480c10fc2) (ReplayFast.packedGroup 6 0x292c1ab414d998617b465f4149861a06a208dce330bda38ba081c15902f217b41118de081cb403c2f4845b01c903ce89a839681bf018c68c40899d1a200414e8f0a80b3109c33b840f029a4032011c0f300b2008c6934059804603cc0448d23027200b4683805902060edc694408982720164079825f04560be4011800306d234ac0168d0701be34b404481af1a5d02262dc825b0b4215fa011c05901e6022408d81490dbe04e40118c570fb637620a4c05901e6097c044811b027200b4011822b18ae0be41ea8e4103ba3762044c14900b203cc044811a83bb12d40ee8b4c811304e4011802d21120cdc2e88103188a02246ef8607150a373400083ed0cdd02261ea8853095a0f1c4038dcd0f96018476f8ca5091e13cc044410384be08ac17c81390046422484885b9020612bc06f8d9103ea0c2c10386852116094c142820307e219ec15484430bd60a541e88f050f4507d63ed8c4a82930164079811b03ea04e40168023029237846ed8c450822032c2f680611bba404c65241498272008c1db87db18b1046e07981f5023601647198e2b0272052401680231c5a375462a89ff1c0a12bc71985b904be4244844822b05f20c2c06f8e3107da081c65b868504a6080c14380c70b3638bc1a986dd1175037e06f86d8829338cc09c8009005a008c6ea8c55095e27fc1ec81491c0a207403084f307ae32da0fac05901e6046c10082d3079a0e5402c80f3040207d4081805901e6046c10082d30dbe37620fac1f505b50e5602c80f30236080471582d385a602d41ca42db80ca44d41fd82db18b90fee3f484ad102d0e5609c80a7005a181c62587db1b990b4e2dc83951c0a211422182d31c6212b44908a2885a714241c9864f1fb61adc3a28f4f05a50e562dc825f10a642441158e31061a1be412982068403080408d805901e604e4016839520260ff449087ad1ac10e561ca85ab04fd0e9e6ea80cb18890e5612f822b0b721b2c367863722560292133c64d1265046e1d3811a82b3390c2f68e3e8237056408d8267040303cc6c541af8bda019a08dc1590236016407983b10272420412f81af005a35ec1158c0905f21e9c7208b4d1bb1046e00c84270cee25fc351811a82b303cc1ff82011c8632ec62b80c700b20184751873b01e6174419b8139005a42246ec822d13fe1f8c03c8d7b09e60562100c0f307f6018466181390402000c7538369072a32fa201c45b02510ffe0798d8b07f60ff607980b505890fee39287a7040316e409c825f00060da484890890456092c17c850d0e4e0a520f3c5bd057a008c0f2820103cd0fce0328061195d09ee000827a87e342441f690891266422c12543ed8b72097c848841b04560c2c103427b8f9e09ea103c2bd040e027a05ac0b507d7163402240b5808a25fc21588450a1202d216dc3d507d506be1c782db035d0e5e1ea87cf0f860e5a1f5c7170555046e08d8755201909fe1c98f4882db1a5c13f416186a205b202cc059042e36220acc16102b10f9e427822a87c700b409c43d7866e02248444059842e016467c43a7804604e202cc21700b236ba0c2c1f11b450226044840e8273097c8448577089204e411540f384be42240c2822a80b303cc10b805904ce0ed46d142678726109c786835110ae05b4133840f0232053481e42678726109c786835110ae05b420781190a9e443a044c08902b103ce0798217193103ce07980610b66099a079c217074e337c07983d7182d0e9e10b80f31b620184844822d074e30e2079c0230b72097c22480f309ee04f21ebd089045a175c1d342c9859210820d7c6f90c9e16f41c7864308ae06bc2ce8799089a24343e38541227d0a9600c85a505490576284897f0a7205721a8c05106a101662e88058811701840328cb080b30f5c10b8e35042e34940458e0700ca097c392822b0cb201621ebc2171b5e022c67c89831af1029e2dc825f014e08aa1e6d0811af50f26257858f140a3c842488a9d02810f0e1ec8a2a875b0f4c1ea8c72875744d424b437b83220c421afc47906b90d6e31985de867f0d7c51042c586b60cfc65542bf85520afc162864b093109ae00086d8811f0064219826b0486023c5ff41ff86ba07fa057c061015d0db623d8cba8117022c022436580c632ea1b1c45106b90d86690806119690b6e2d29104815f031c0578e8c85b306cc16d42a7800a0ac214ecedf01dd07de0fb810484f71fa41e6423f8c823642083c613020d088e1a58c5e83ef2f4c2168bff06c6090c343862080cf163c77284af0c8a019a0ddc0f1081904ce00190250c4e0d84099414987b2201a09bc9fd097a20a4285407783e60f7442690a90086172c03b879506c9049e323836d018503f617c912880b31e9c7d6402581fa00941c88d7b024e004c09b83e70b520eb40dd853100b104de09382d902923692093c1271b16268c0128da5026e07dc6de8db90a96128c2608d690566100a0fbc1ed1b7a16ec1eb4137804a0e440a48fdd03ee36e464d89ab026e33ea0fbc2b503da326c37e81a3805633ea02cc46d02aa10f42c1847f00b105460b5822a81fb03f4093c437047d03f66d280fd072216ec01281491fba054464d40fd9b7a00ac4d18da5024e00941c881491fba03f406c8d8b00260ad44b941278092068c2a584a3024e0ad46de41a3804a0e440a48fdd0346339c03181f68347)) (q (ReplayFast.packedGroup 6 0x422187d3181e30fc617881900c20c5c61883a91839034e03a8c971b5235941f7818301a60c5c0308063055233dc6bb82fb143a07fc1838223024a06ca067c075072617c43f780cf023212540f886f5099a0574000844305721f4c0318c0e82330e4c6d590e70179033e0678495099a11c422185ed0fa6310a067c3df192e36b46b289170bda1c7c3308a250aca35dc25183a919ed02f664b8c371b4e02f40358cf6815707d46b6407d8416004c1138229215a0dac0e64075822e08cc11c822d01ea108c20982850036046403a83df1b8e35b403e805d015605a40a48143013d02ae148841d053a080c02680ab025101f61ef8d6d16ba2d6464f8393187e20dc67f8f1302d635fc16a80630e4a000475188cb10861cec15784a5095201ec03e80cf019a05940b184d282330a1407a8117045a104c04d811900ba01d41ef81310726061c1434151822e08cc11c80f5084601c40e880e902860542098c0f5083a0a1400d8dcb1ae20a44010829d040601340984119872603d42098117045a01d404d811903920e4c035901503df310441b8d008393405465041199886328c41b806b1a05017610883e907f2046417782ed0bd6179c146805c820707240818daf00a216547d285a30b4e16a46d28c9b1b7636e417f8cfa8207072400981031b5e12746d28495051e0b0c64d8da50be21054198843b10d626a448341039b5e07241898dbb00ea36f41c78013202a36fc483871f020635ec1488d68828704840a141c99b5e07242d185a70b52369464d8c3b1b7636e413e834903de241c1038dbc839336bc0e48da5193630ec24a83d50fb61f4c1558d6908861f0c000881900c235ec2188cfa83930e3c00d8c9b00ea26a40e482c388da36ea0e4cdbf00360e3c48385e50e3e245c6b48757144a3a6c67d41979e4207220a1c01b041a050c0cb4187822e08cc11c81ab01ea108c00d85a900420484106911d032e0e7c0c3415f85e2071a068c0d102bd09de4bf88450a120c3c1ad804e830f061c035426f99ba009460c40d3847a09bc14b81c703d2034c113426f847a42ec06a417582ea2ae20becc490b160e720bac38116c20c0a08dc4ad088d046608c811b010900e60ba857b007102662d885a90132006c1f2826f14ee1b8429882770bc210f202fc01702fa017a15fcd3f1a9a0bcc612418783a204a61d78f6707ee04a2098c13102510216108818707d20fe42c28a41010a185215cd0151b010a7626c82030d5d0a1e80a8d6e80a713c42f0805303010a1621280f483ff07fc206427d8f7612ca0ffc41f03fd09e6206869f08fa18ea0e0c2970382147a12dc3551cdd03fe00380fe84a70acc161416b82d6027c0c8821e849303646bd422382d603fa10fc6d506be3fa207fc0ff044d087624a83aa81bf0fcc06f8c80840f193c103415d861e05720a8c38502a108560c680270211081e1e985b50df2081c15483210d16128c34a90411415081e0eb8edd0f06128c3d984aa8403136c10a88ce83b7087c049411d9d1a3a2417b405f8b5210cc124811d215e187c02f821c83a315cc16c419984ca089c1c7864f202a3dec26d82150b4a233a0bec4330571036e0f783d901b505a632785710a0a1bec54f4159a01e156c2f4414d9d0a17b474141479ce617b473b402f805e16dc34782c922224152091c1db0789046e10883f9003e127a081cf2702063ada08cc5a904220c7a086c06b0ff23a52081cedf10021b6a07fc22b04660c2c04f40e18b4a09e205dc7b1017502b62fd835081470cec011409184c6090418c403f807e33ca037c64f0df2405421a827c80b311dc720403f9b1600dc01f8d88808305e40ac403f8046361401f800b1b1500fe0208d8b004600fc0fb80591c36389c71181f1092a245c2f6819900ce0f540378dd280b3010401f8d8b03ee03fc02c8035012207c424a810308e102467198e2f1baa1c7c070834a80b3362c020803f03ee03fc02c806501c2361c24a84cd088618bc1ea8c5b18be040c19f8916807f01046c58023007e386c1b08388807f362c02080ff007e02443f780a300ca018416280e1196e33042508ca5143a0c1c22384cd00420afc251845b089e043c09180ac814700045428d86807f05f403080a30e4a00041d388cb150a210c65b803f18a902460e880599d3a0004542811a8083362c01180411e1a07dc05d842706a2110c20784f3209601647138e231c42374c2f6860b00df0d2c62940599e1a110c213840f09e63c04251904b1e060d4402c806f1ac10166213840f1e1a116c0b08677083600641d88023023200cc0718f6f0a5e1cb42878059028e364411581690c6640840864041804608040208e231c4e0d8404840419b1603fc6c582010082364c0a68e9d00c20b141488ca4829b17b46c7404183a23a7430082071d3a1c9400088cb1086053401fc4a305521c5439a8ea31e82031c01f83b30082010a103cc5b18be0e6c60842038b6a1bfc2c042019b1602240e8c061192502ae01080570e61010602081d1022a131c055403f8552018438a8735018e02bc29481d102ee1b8c01f41f58042086a0d7c5a5003210cc0828243075e0a2c3118535064e171a0d4c7250f1606a42218a47201e19c41268b03030106a674686470b6a0e2c1e887670bc2093433885e882f3116c323859f03020cd4276831501e20cbc2a241599e7e) (ReplayFast.packedGroup 6 0x2e2053c0a70342362a05cc1810d42046a053c04500d603440b3826508be42340a88311032202e203ec9071b75011602280a3008a03f402381fb027200dc05386730b72422412f9081005a08ac0f082f902ae0aa4171813f0da21b342078413052a1e9c3d487c102fa30dc402836e808f0d1c0c44045831a03f4005804500fa0e4c879808300de059c0058277045208e4115800704c608cc01b816f186a004c10680d72156167402382ed02621e1c01081950596132407680f5083a04bc042815b21a503b624e86b911e2296c4dc895701da373a06bd0f302de002c2c985a903a20b7424e86b9059e0b2c264895714b61a446e7407d81fa002c0228277031a035c03e85910b52168c0a186ef18c1050e01b814300260c2437c813f0442001c10681c505c60b5a03ec27701ae00dc00583930d56405416782cb0992020c2ce8c350d961b3c03e820b0442073c09f90ab0b82017417782ed093a1ae455488f11556296c55384dd0599035e06b80370016020c0e881550afe30d4009818700fa082c0108143039e0844090911c83a301442d480ab18c231343038c20827f070c09f41318d961b243618130831b03f400f80fd0016011413b8d75007e260c67a400b8072002a022c0fd031a144c022801f039300fc0d9c10311ad063607e8205002630d207ec1b3031a0d1c07e8189839e062207ec18d039207ec2dc908904be42040f0823b04560aa412480fc839f0c241c141c9867606ce0c681ad807236620c6c18d0325068e1b68e40833f41f418c8373035501be0378228832f235c01f4193814636620c6c0491b1505d601b8d9682d3012401c8083007e059c1868265211a1ed432786f909b6080431e86490886092c0d581ad0d42128c345819707790406024810082b3240440f40c3a17a410c061411b82b218c42f44101805600fa059c2fd05320a4a04bc2c10b31020e0ba809702d21fbc2d685b5012e046c0ba8101031a370c650801f0166020a0c6c097007205740bac5b90b5a16d408d809702d236f401c859102ea00ec00a844a82eb0ad42568b831d821e2c3c48ee509ea2a1c32b866c82d316dc6d785b70236025c2d68db100723624080801f0bae020a04bc5b70b72365c0b4801f0b6a16e46cf8175023605a408085b90b2e06341358103050617b404b418d8b7233d204bc061012e33420bac11b02d204042dc81750b6a398c666826b0317018400f8d38830b059c1bb87b482eb16e42db8d97023616d42dc8169084a440c2588101199e34ec044c061011105ae22d85071e7d0276110809d08de20220b4c5b91b31059641b8c3482c70054158415d803e00fa0a8c45f0b7d007e132816701ae01ac22f84d90326007c3fb411b8b6e16d42d685b90286046a0a4c0391b29046e0a881490b6e16d42d684950236362411f8d8c823705742d685b71b6236e42da811b1b85057624a85b70b6a0f3c2b48db482a305242d685b51b0e369c1e78daa829316e46ca85b90b5a16d42db8d971b36067c6cf41438072365c01c86b91b2a00e46cd86411b3d04fe113863b051209e206bc06b2206117c26c82650f6a035c00f86cd0c760304308828c826308ac85f8f3e825f08ac79f842506b504a66f280371bcd0436086801500d5049e0d8832c823b33140308d308233331c0308d328207040c68b80611959040e031865e81df32c45128d1a81b7191c2d684c50aaa130a069c26d069a3fa2067cf211dca03ba03ac0751b4502f612b832881670184680409983de328203acc971b4e33dc06d8c3680db063410f4039807200dc03a803900da02640128dbb0b4e08f41f78183062e0aa415982b51ad236f42dd84fb0982406c80f8475024e43c2036c0990072073c0368dba813300e404c8c9b1b4a12544ae81a2813300e400d85a90722326c04c8907005626a467d80610239026601c8c9b0b1e157474e8a25070e33ec3ab854880db08f42d38025003602640368175013900e601c823b016636bc113811702aa09346d180510b4636c424a85dd0316359c1a58c38816704bc0d8807502aa168c05e823b00ea089c126822905f2055439182a9002e0c0411880510bda02cc1a58d71027e0b42059c0750476045c113824d04520be40aa872305520ad400b83010bda033c2d180b30f8a3712067cdab027e36b203ac12f1b7608ec0aa85a921e6089c17c824d00ea012c11d82311ad101d611d80170602241c0598da48073040c01c80510b52169c03a8c991b4636cc24a85dd12ba359c67c80ab00d501d601c85a30b4e040c0d88075017b22f43e28dc080eb168c2d4805107be01d40098775015633bc6b2858b12ba323a03ac0bd092a1f142b08c3c8073040c03a80391b660a1411e8da300fa2a14000806b0bad00e603a81030072033c6d181850bba02ac6b340cf820600e403e8239045a17c403a8393039e03d402e84130d66026c6d88db706ce35e40a88187202a33e46b382b7063636d201cc0751932040c1c980cf1b46125420a85dd12ba219440190571ace33e46bc84a309e600e2067cc3901ea045c209822d106e01ac67c40ab802607d203ac10300ea033c009820501a636a42ee81f10155034e067801307be034c24a81f10eea086c0108c8f12ba33ba069c075019e004c1ef87ef072636ac6b283c11aee1c7c80a8dac819f033c1ef80d3092a111c37a84cd0946))) (q (q (ReplayFast.packedGroup 6 0xfd4025800108e611f449940018102005402580a3008e0dc4014819500220154104840d1e7e104c2808441022e08b4000808d1921000600a83930096020405185a9220a011c0fd86d10542045c116812b0052004401a800118ee026464787bd1931000602580a3010200542d48393220a045c1168029002200d40318837000207bc36c8cf880ab012c09c804b014601542d48591088600a40408015008e07ec008803104be422406b822b03c208b436682f90552103c209806500de023641b8cf080df00446578cb1053e1f4a032c04b014616a4014806f011a0194894408d8022320c5e38c8080df012c05185a9005200540088063106e00045428cf680ab012c0518081008e0154001825f0b72034202ac139009500a602580a30102005402381fb06e2004401a82ad04ba00a40aa804f03be0aec0b883630d11012e0088015006a01ac040804b002a09dc0ba804b011a01546988e0d00ca0234040804b002a0e4c000872510a6210c3d38e4d09460c84154829505f201ba02ac0830102005402a8091007e006c08b85a901ea08cc11c84230356024c10781cb05de1cbc08884e102fe3cfa049c117047216a4058813101ea1acc20e90d3027e056c04e90be8123012c0d94055802a004401a8054811b0054040804b04ee004401a806b006e35d46cb80f319e902060258015019e010603e816b008101f612f909107ce035a025c011009607ac14d8259074606da02ac06b0cee106c213801901c605ea025c039002a01160088035004b01ac01f401580fa009400a8095008a42042dc825f068a0924115908d05f20c340fc804a802b01f401280150022015472e8d3504ca1ed4015804f047639446bd8cc900c61c5475084b31c9216a400d819904f6397a02ac07d004a420419d825f068a0924115813901ae0be401686f90e4a343c02a8d5880970ce40f04045802a3662012c193002b01f401c8049007e00ac71a816705f2004404181691c820ad4256814b012e3ae43e78e3d0f460f1c4818332802701941ea814f011a02842e74011808a004c03e8011002a004c6cc402184520244115401181fa004c01c804b1af60c1c053803f01ca01140128061012602e415482b300222ffc115808106160c62008c0b9056a0acc15480450026039401c80a7007e012c6bd8307004a0184049824d000e020408282430022036473f8df713760084090870b021e063c0a284bb03b5036608282f91d9a3ff43c4408180c233941378ca9103e0084073829102423c8408786f1010102e6022801301ca00e4053803f009635ec183802500c2024c27c85ff19c9024e2cf80b9000e1bac061822d04861f346734025802600e40258d7b060e029c0728045004a355404980b9817208aa049c0130072029c0128d55008a356c0258d7b060e039412680070dd6084c6ac8181056a052c7628695106a0d02012c039014e004c07280251a96012c6bd8307007e07b42ff881f0fe6132c15482b51e42203c6878d590042039c14885b51a820f4c50583db0946001c090810e8097004c01c80a701ca009401f8045025a03f406c8065020a090c5ff837d0022352c1188379064e343c049804b082610cc05e8d4102b23552072c01318750056051867304be16e405181392112000c016801501ae034428840d78146422412f822b02ae16e40e1831c81a307ec14081e10542072a00ac045002604e401683590146422412f822b02ae0be410b8147212216e45ed83470b5206fc12d81e1075a0af40ee814c8027004c00a80bb868a028a00ac0bb008a005406740bb83ee004e05d8015186a035c1c480d1002602ec00a80a701ca018467a40e58176005464a40d781a202ec00a81631b29034600a80bb008a033e6ce85ed1b4102ee02280a300af0d1c339908904be0104115857508b6055c133404d8ce6028a009c0130409010605185b92112097c1158157027e437c28882810c61005601c80d701a2039401c80a701da17b402080cf008a005405d85a104a229041fc841d08461244026812f028600841488a6100ae0e340f4813d02fe093479f81d509e63e3c3c5414381da17b40208d6c825f238467f8a25193d039601c80a7006e03b42f68041019e00fc072812f1ada00840688161193d04be1ef897081cb00e402080a701da17b46e08039007e207c5128cfe81a303b42f68da9008300e4053803f0082207c06880cf02c600dc5128cf90bea33da020c039008a033c02080d1014e03b40b18039007e0394114822d053605cc0dc86b50efe1df451287c9164a350a072c039007e0be475687a7144a33f2020c0410dd604bc115908d01710106072812f04260102097c2630b3e0c6412080bd0451034601c80a7019e07dc0b18c970072034208dc17f081903f601c80a7032d033e01c80a7007e03f408d81f7019e30a40398c1a819f00e4053811b03ee00dc01f881f019e305c5128c24819f00e4053803f023607dc40f85f5019e1c9461180611829046e07685ed187d03f607685ed187e03f401b839316da191c2cf898b023630e40978c150fde01840d48c6c825f00dc61c86470b3e262c07e8089181d046e01c80d681fb00e40538c1c81db00dc0228db70072029c01f83df076a00e40538045188635c40108dad02c2328c0538045007e01cc68140d7814e03461da803e817317a41a783190426) (ReplayFast.packedGroup 6 0x2c024803b8072362a00cc011006a000400c8433085e001c1ae803b005200e400080190866002c003803f049200b2014c02f014600042d2801b002a091c0e6832304be089200cc00b005220440518043003204046cc4019800216941c78043202a00a440880a30016004400c80490096396c72f816d1ca1012e00085a5071e010c80a8029075e00140018811002200d434c80db00a6048c0874019808600042d28029075e00641c790151022028c00580071af6387c00581a28087002c0038029102200042d283af003204ec11a803b014600fc0218d988077059c3da83250075010e00880010b4a00a41d78019027608d400580071af6000c1e883991e4200b4031804304ca00ac0608fb919b900a60258029014600be0058d98805300a4122800080530e3c00085a5202a012c0058007002200d46bd8059003600a402f8e5f1992018c13d8e51005e14cc862405980160e3c00085a5202a012c24880a31c3e397c14d800700160004070818504921c9409b404b810600042d2838f0b3a00e400580071af6012c024840b06ca00e4024864f00b1012e00580071af612440258039225e00b427e404b800206bc00583868087002c0038001002200d404782488077034c18840298b4e00544178247065500868248010803b0134000400b803a0aa4008803500d600a401f800b127601ba00ec011006a01ac0008021003a000c1b481f7005200fc01b800700160e6401680df04aa03bc045885d1905002e014800700160004008803500d607dc03e81c88043004401a806b000207dc014803f000e0a9c01088d6805b0b1c008402183e2037a00ec0290002004401a806b03ee00dc003821b005a08ac01083e1024a0bc417a8181003a16942129025089e041c0bf402d800200b411b821b002200d403581f7005200dc005800700fa00ec2278043081e154c0848113074a13941388179080a04ec00e40438002004401a8484807708842068f3f0c22126a016c21b00520004008803503ee089c046801c8053004401a806b0016001c00083ef0b4e060c11e82270452098c014802d16ca0692016c109022600b45c84029800208f42d38011006a0efc0e382e5017a4452005c0070002004401a806b033e0dc401d819b00160fbc2d38183047a00b402590c70211002e0088029006a01ac00580070002144c0e4403b8a0a09ca016c2ed02bd00a60038001014600b402383ef047a0aec21f822704ba0f8200ac02d13ce09a404f82bb0b7209a40fc81e4800f00a400380150169001e032803b000e08b40368419036900ee003822d002201b403281b50efe1cf43bc87370002090c0148015014617c401b803b00ea33442f78e5900c2031c4e780790faa0954021846b0a4a105a01dc029002a001c1168011014601b401d8001048601940da877f006e1cf4048825500ee104c21280811a623314030807a80ef0044003822d00da01940da877f005200d400a80a3007600041218779006e024412a8a1d02d601dc183808904560c2c18c81251002039c206840f0886054c0de83bd0772128c1e8810b01d604cc72540919a6628946634089802a028c01d8029000e08b40368001048601940da877f006e022404085a5204a1094899862b04e90226131800704420004183822d002201b403281b50ef21cdc121803b006a08dc06e80150146022410c80fb01d5022644b86bf0d6a227c09a88a08103004404082551a66031c66340819a62031c662407781e2046a032c0070002090c01d801100da00a400a80a303e607ac0f48001002200d401b816b00ee34dc7298ccb00ca02240ce406580c2019203bc0010b3e191c19a8fb102f213b40dd4075800e08b4008806d036a1de4744877f005200dc01d8015014600046a98d3d04aa075c6a482a901ce4094212913306d2113c281800302fe407c09d82710dc901be05b80108053001c0008243193600040038237060e0204008806d03d608b452187791d120754126822b0616027c16a8243006a00a406e877d1d4e0e6439c8bef002a028c037804307a203ac10c801103d60a8c14d889280df0cf40248011034e0334063824f06fe356c59780b3090d01b600a803f0077001c0008243002200d4132806c800f001c00a806f00ea089c04682650702004401a800103ee037401b80a300ee100401a821919ea32546ca803b1b36031c1ee889880ef3ecc000830700ed01d61138fb300de023401b8265000207dc00a803f049a0c1c008825907320a6403a80778b3e030a03ac01103d607543c187b31d6600d403b8074811b00042d28425017e409203bc7c10e7200042f8801104aa01dc6d8406f802a089c132824d01020044037803e810300540c9406f85360962003c22700020c1c00340658196004200ac01500ab000418380fe802b00540fd81ad0002005417582e103f60b94178803700020a1402a803901ce00440c1823d0212089c11481a5049a154c221840f0826019466280af1a6101960088bc71b2d0156073821480970b8c3564029a01243b44fd40158002169c0738183047a0ba47d98229038e0be414b82e305da411417d8109002a19cc00085a7007234d406a806113490056000823d0c560692000c015010209dc025802907c60002014c0290096028c040804706f20d1c0088035002e08ec879876f0d361e5a000c0150002)) (q (ReplayFast.packedGroup 5 0x174401a80110072003401f801f1b150036024803503e200340208da5008e01240f880210032336a023c1f100a213546d687d11b51010602480e70082011c0568dbf0fa236ea020c0490042328c00cc305003100d60208039001a00d4021c02502b901062e888b6806b039c6bd402f814601440fe400d801a002401781391bcd00be01c800d1bb20034173801c801b00dc2e8800d005e04a401c82b5006a375a017c5d1008600360068de90072377c16f801c801b0154153802f00a2003480a80411ac500be02a8039001a00bc086803e805f015405682a7005e1e04074812d104622cc647405583e23592023c2a50866041412187290515005e02e8d9e8023366400f805519e90006031807d00c60004014802f008e07ec3d482ad002e070400840178f5216a439283f30382005c3404063800216a40a4400b8fda018c00583eb1b31018e7d9823d0145002e601800a809712bc0254053892a014a000c0011425018600083c280bf00041e4405d8002032202cc0011441015600087f480a700047d7404b80022812022c00100cd010e0008282806b000422a403180023aba017c001200d00b62d4806900b9008e0008a2a803300047584011842e006401185a30b5200b40088cf6805b0d1c0f38239140d0046000858f0f82004200cc0230dce164400c8031005a12540008762805b008c2d48cf68033000401185a30b52163c3e080111a7e351c00c8c2280231254155856f0021006600085a90b460062015c0011e4d006600c8342805300042c7402585360072010c00107410076000854280330f541ec8d42802700042b3401180020afa005c039009200fa003ce9d0003004c000801d00163662000c01d0016001c0008011006a008400c80450b4e01fc11e822905f200dc0358119023a040c12a80550f4e0a4c14b81c7041e358c1db8d9a804300040088035050a009200cc0190016365200cc0110196002c0ba4013802206c4051800b000200d46cc806b03ee33d40398c948017001c008801303d6002c2658d68801700440098007000200d41cc802104aa0064014806b03ee002c0164029800e004400983990042012400c8f2100024094212844307720f441ec813b0ca235aa00cc01905f2004400981eb04a50086008803500d6004c0168037000207dc2eb4019802608ac114824d045a0082009c039008a00ea005cd0b00c2329a003c007008600aa003c019001636940158011007200bc01f81eb0052001c0058d7b1b5e004c67d402f800e000400880350f6a059c132824304820dec10f402b8002013401740298056001c0058d7b003236946df821d19f5006601480190087) (q (ReplayFast.packedGroup 4 0x5405140058ba2004c6cc80370ba2004c6cb8005001200640144005803200140f8802f002e369c00684af00c1005e0f88c3680133664022800c800b00240188021004600ac0288005002d002600480510e6500260048005005609840118021007a00d40208e1d005a318a020c0210046010401e802b001a014400284af1b320a9c023858507f2290401684230dc2388c19682a30b12137c36e8a3c808f008c0108c35006b003401881e30069010601080231b4100f6018829b146e00d600684af0056008c0108051000a43fc24784911b3213cc1d7837508063cfa018c0210012001401582610046365a015c021004607c46ca4023804600a40f883ca80530034159802b03b2075c01481e9049a003425782b303e200240028f210ea20eec3df80f901ee0f4422181770152045401e80c500b6308a015ce890055008e0208009000a098401c802300623622011c00d095e008a018c031092229040068009000a098415981d3187100c6004800504c200c40068035056600e40434041801a00240028261056600e41e88141092200d404383d10282124401a8009000a098402880410bee1e9c7728725091a13cc26c85d680830504248803500120014117403580960032010c009000a047c051401980be0032009c0130019004601b8d98801b) (ReplayFast.packedGroup 3 0x80390086009401d8001800e001400085b9027202ec19d90912112035c051825f009a0024001824901fe013c11580d106e20a040ab852321ae15d405240059b32000600280a30002002c02b40018146000412f822b01ae01f4365827e800b003400280111b2d0036006841301ea365420784f300b10016002800d00a63654007807101560214009400f800a00340298d950726006c0078015004e33d408b822d0b5205540b28c94802b00141c9800d00a6365400d800f0762007c0194013850a045c11680f5082616a40aa80830126368404d800703163332006c01f007e00740d880a3024d002e00582768013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31383 : (runProg 6 (evenMask 217) (s31383,get4 s31383 0) p31383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h25 h37 h41 h50 h51 h57 h58 h69 h74 h85 h89 h105 h117 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s31383 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3769,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1021,Z5404,Z1021,Z1021⟩,⟨Z1867,Z6668,Z1867,Z1867⟩,⟨Z2754,Z7386,Z2754,Z2754⟩⟩,⟨⟨Z286,Z4763,Z286,Z286⟩,⟨(R u96 Z1235 96),Z5733,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),Z6891,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3037,(R Z7807 u37 37),Z3037,Z3037⟩⟩,⟨⟨Z551,Z5064,Z551,Z551⟩,⟨(R u25 Z1479 25),Z6046,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨Z2329,(R (R Z7051 u10 10) u74 74),Z2329,Z2329⟩,Z3260⟩,⟨⟨Z739,Z5235,Z739,Z739⟩,⟨(R u96 Z1652 96),Z6290,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2480 112),(R (R Z7200 u10 10) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1070 85),Z5537,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1954,Z6735,Z1954,Z1954⟩,⟨(R Z2784 u117 117),Z7495,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z310,Z4797,Z310,Z310⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5785,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R (R Z2188 u74 74) u122 122),(R (R Z6915 u10 10) u74 74),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,Z3087⟩,⟨⟨Z599,Z5100,Z599,Z599⟩,⟨(R u32 Z1535 32),Z6114,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2361 48),Z7082,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3323⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5261,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1750,Z6348,Z1750,Z1750⟩,⟨(R u113 Z2551 113),(R (R Z7226 u10 10) u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3553⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3867,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u85 Z1130 85),Z5652,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1976,(R (R Z6762 u10 10) u74 74),Z1976,Z1976⟩,⟨(R Z2864 u55 55),(R Z7544 u37 37),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R Z349 u69 69),Z4910,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1403,Z5871,Z1403,Z1403⟩,⟨Z2235,Z6957,Z2235,Z2235⟩,(R Z3130 u57 57)⟩,⟨⟨(R Z640 u9 9),Z5141,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1579 32),(R (R Z6178 u10 10) u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2404 48),(R Z7129 u37 37),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3385⟩,⟨⟨Z927,Z5302,Z927,Z927⟩,⟨Z1798,(R Z6418 u37 37),Z1798,Z1798⟩,⟨Z2628,(R (R Z7278 u10 10) u74 74),Z2628,Z2628⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1188 85),Z5694,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u119 Z2020 119),Z6808,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2999,(R Z7611 u37 37),Z2999,Z2999⟩⟩,⟨⟨Z403,Z4979,Z403,Z403⟩,⟨(R u32 Z1432 32),Z5980,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2273 112),Z7007,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u58 Z3165 58)⟩,⟨⟨Z671,Z5185,Z671,Z671⟩,⟨(R u32 Z1629 32),(R (R Z6228 u10 10) u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2456 48),(R (R Z7174 u10 10) u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3446⟩,⟨⟨(R Z984 u81 81),Z5353,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1845,Z6566,Z1845,Z1845⟩,⟨Z2675,Z7319,Z2675,Z2675⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,Z5411,Z1025,Z1025⟩,⟨Z1899,Z6688,Z1899,Z1899⟩,⟨Z2772,Z7405,Z2772,Z2772⟩⟩,⟨⟨Z293,Z4773,Z293,Z293⟩,⟨(R u96 Z1242 96),Z5742,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),Z6896,(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,Z3046⟩,⟨⟨Z559,Z5068,Z559,Z559⟩,⟨(R u85 Z1501 85),Z6062,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2341,Z7055,Z2341,Z2341⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z748,Z5242,Z748,Z748⟩,⟨(R u96 Z1656 96),Z6298,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2484 112),(R (R Z7206 u10 10) u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5548,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1958,Z6742,Z1958,Z1958⟩,⟨(R u119 Z2822 119),Z7522,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z320,Z4843,Z320,Z320⟩,⟨Z1360,Z5840,Z1360,Z1360⟩,⟨(R u41 Z2200 41),(R Z6924 u37 37),(R u41 Z2200 41),(R u41 Z2200 41)⟩,(R Z3104 u122 122)⟩,⟨⟨(R Z614 u74 74),Z5116,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1549 96),Z6134,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2375 112),Z7089,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3327⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5265,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1760,Z6364,Z1760,Z1760⟩,⟨(R u113 Z2558 113),(R (R Z7252 u10 10) u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3561⟩⟩,⟨⟨⟨Z180,Z3873,Z180,Z180⟩,⟨Z1140,Z5660,Z1140,Z1140⟩,⟨(R Z1999 u37 37),Z6769,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u119 Z2873 119),(R Z7589 u37 37),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z359,Z4923,Z359,Z359⟩,⟨(R Z1407 u89 89),Z5883,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2239 u105 105),(R Z6963 u37 37),(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3143⟩,⟨⟨Z650,Z5145,Z650,Z650⟩,⟨(R u96 Z1599 96),(R (R Z6194 u10 10) u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2410 48),Z7136,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3397⟩,⟨⟨(R Z932 u81 81),Z5306,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1813,Z6430,Z1813,Z1813⟩,⟨Z2648,(R (R Z7286 u10 10) u74 74),Z2648,Z2648⟩,Z3645⟩⟩,⟨⟨⟨Z249,Z4536,Z249,Z249⟩,⟨(R u119 Z1192 119),Z5702,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2039 48),Z6842,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3018,Z7736,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4999,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u96 Z1446 96),(R Z5997 u37 37),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2280 112),(R Z7015 u37 37),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3206 u122 122)⟩,⟨⟨(R Z693 u10 10),Z5196,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1636 32),Z6238,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2462 48),(R (R (R Z7180 u10 10) u37 37) u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3454⟩,⟨⟨Z989,Z5360,Z989,Z989⟩,⟨Z1850,Z6582,Z1850,Z1850⟩,⟨Z2679,Z7330,Z2679,Z2679⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3801,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1031,Z5416,Z1031,Z1031⟩,⟨(R (R Z1923 u69 69) u117 117),Z6717,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2776,Z7448,Z2776,Z2776⟩⟩,⟨⟨(R Z297 u69 69),Z4779,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5746,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2136,(R (R Z6902 u10 10) u74 74),Z2136,Z2136⟩,Z3050⟩,⟨⟨Z563,Z5072,Z563,Z563⟩,⟨(R Z1515 u89 89),(R Z6071 u37 37),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2345,Z7063,Z2345,Z2345⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z767,Z5252,Z767,Z767⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6316,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z7213 u10 10) u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3855,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1119 u21 21),Z5581,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1966,(R (R Z6749 u10 10) u74 74),Z1966,Z1966⟩,⟨(R u119 Z2832 119),Z7529,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R Z326 u3 3),Z4861,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u25 Z1372 25),Z5856,(R u25 Z1372 25),(R u25 Z1372 25)⟩,⟨(R u41 Z2205 41),Z6937,(R u41 Z2205 41),(R u41 Z2205 41)⟩,Z3109⟩,⟨⟨Z621,Z5127,Z621,Z621⟩,⟨(R u96 Z1559 96),Z6146,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2385 112),Z7097,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3337⟩,⟨⟨Z883,Z5271,Z883,Z883⟩,⟨Z1765,Z6394,Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R (R Z7259 u10 10) u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3616⟩⟩,⟨⟨⟨Z186,Z3877,Z186,Z186⟩,⟨(R Z1173 u55 55),Z5669,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2007,Z6784,Z2007,Z2007⟩,⟨(R (R (R Z2942 u89 89) u105 105) u122 122),(R Z7597 u37 37),(R (R (R Z2942 u89 89) u105 105) u122 122),(R (R (R Z2942 u89 89) u105 105) u122 122)⟩⟩,⟨⟨Z377,Z4927,Z377,Z377⟩,⟨Z1411,Z5958,Z1411,Z1411⟩,⟨(R u48 Z2247 48),Z6970,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3152 u117 117)⟩,⟨⟨Z657,Z5152,Z657,Z657⟩,⟨(R u96 Z1603 96),(R (R (R Z6202 u10 10) u37 37) u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2430 112),Z7143,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3428⟩,⟨⟨Z941,Z5338,Z941,Z941⟩,⟨Z1818,Z6446,Z1818,Z1818⟩,⟨Z2666,Z7305,Z2666,Z2666⟩,Z3654⟩⟩,⟨⟨⟨Z256,Z4739,Z256,Z256⟩,⟨(R u32 Z1210 32),Z5712,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),Z6850,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3026,(R Z7770 u37 37),Z3026,Z3026⟩⟩,⟨⟨Z522,Z5036,Z522,Z522⟩,⟨(R u96 Z1456 96),Z6022,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2287 112),(R (R Z7038 u10 10) u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3232 u55 55)⟩,⟨⟨(R Z720 u74 74),Z5203,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1644 96),Z6258,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2472 112),(R (R Z7187 u10 10) u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3462⟩,⟨⟨Z1001,Z5369,Z1001,Z1001⟩,⟨Z1856,Z6598,Z1856,Z1856⟩,⟨Z2734,Z7361,Z2734,Z2734⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,Z5496,Z1038,Z1038⟩,⟨(R Z1948 u37 37),(R Z6723 u37 37),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2780,Z7478,Z2780,Z2780⟩⟩,⟨⟨Z303,Z4789,Z303,Z303⟩,⟨(R u25 Z1312 25),Z5775,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R Z6908 u10 10) u74 74),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,(R u58 Z3055 58)⟩,⟨⟨(R Z586 u10 10),Z5083,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1523 32),Z6098,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2350 48),Z7072,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3319⟩,⟨⟨Z773,Z5256,Z773,Z773⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6330,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2513 113),(R (R (R Z7219 u10 10) u37 37) u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3533⟩⟩,⟨⟨⟨Z159,Z3861,Z159,Z159⟩,⟨(R u85 Z1126 85),Z5618,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1972,(R (R Z6755 u10 10) u74 74),Z1972,Z1972⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7537,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z344,Z4867,Z344,Z344⟩,⟨Z1380,Z5867,Z1380,Z1380⟩,⟨Z2224,Z6950,Z2224,Z2224⟩,Z3119⟩,⟨⟨Z632,Z5135,Z632,Z632⟩,⟨(R u32 Z1575 32),Z6166,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2389 112),Z7102,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3357⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5292,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6410,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R (R Z7266 u10 10) u37 37) u74 74),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3620⟩⟩,⟨⟨⟨Z190,Z3881,Z190,Z190⟩,⟨(R u119 Z1181 119),Z5684,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2016,Z6800,Z2016,Z2016⟩,⟨(R u58 Z2965 58),Z7604,(R u58 Z2965 58),(R u58 Z2965 58)⟩⟩,⟨⟨Z391,Z4940,Z391,Z391⟩,⟨(R u32 Z1420 32),Z5972,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2255 48),Z6999,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3157 u117 117)⟩,⟨⟨(R Z666 u69 69),Z5173,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1608 96),(R (R Z6213 u10 10) u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2434 112),(R Z7150 u37 37),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3436⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5344,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z6546,Z1828,Z1828⟩,⟨Z2671,(R Z7312 u37 37),Z2671,Z2671⟩,Z3677⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4745,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1219 32),Z5720,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),Z6885,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3031,Z7782,Z3031,Z3031⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5060,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1466,Z6030,Z1466,Z1466⟩,⟨Z2305,(R (R Z7044 u10 10) u74 74),Z2305,Z2305⟩,(R u119 Z3248 119)⟩,⟨⟨Z735,Z5224,Z735,Z735⟩,⟨(R u96 Z1648 96),Z6272,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2476 112),(R (R Z7193 u10 10) u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3489⟩,⟨⟨Z1016,Z5377,Z1016,Z1016⟩,⟨Z1860,(R Z6624 u37 37),Z1860,Z1860⟩,⟨Z2744,(R Z7372 u37 37),Z2744,Z2744⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3771,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1022,Z5405,Z1022,Z1022⟩,⟨Z1868,Z6672,Z1868,Z1868⟩,⟨(R Z2757 u50 50),Z7387,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z288,Z4768,Z288,Z288⟩,⟨(R u96 Z1236 96),Z5737,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),Z6892,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3038,(R Z7810 u37 37),Z3038,Z3038⟩⟩,⟨⟨Z554,Z5065,Z554,Z554⟩,⟨Z1482,Z6048,Z1482,Z1482⟩,⟨Z2330,(R (R Z7052 u10 10) u74 74),Z2330,Z2330⟩,Z3264⟩,⟨⟨Z740,Z5236,Z740,Z740⟩,⟨(R u96 Z1653 96),Z6292,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2481 112),(R (R Z7201 u10 10) u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3832,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5540,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1955,Z6738,Z1955,Z1955⟩,⟨(R Z2785 u117 117),Z7496,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z314,Z4814,Z314,Z314⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5787,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨Z2189,(R (R Z6916 u10 10) u74 74),Z2189,Z2189⟩,(R Z3099 u122 122)⟩,⟨⟨Z600,Z5104,Z600,Z600⟩,⟨(R u96 Z1546 96),Z6118,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2362 48),Z7085,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3324⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5262,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1751,Z6350,Z1751,Z1751⟩,⟨(R u113 Z2552 113),(R (R Z7248 u10 10) u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3555⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3868,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1131 85),Z5653,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1977,(R (R Z6763 u10 10) u74 74),Z1977,Z1977⟩,⟨(R Z2865 u55 55),(R Z7545 u37 37),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z350 u69 69),Z4915,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1404,Z5872,Z1404,Z1404⟩,⟨(R Z2236 u105 105),Z6958,(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3132⟩,⟨⟨(R Z644 u9 9),Z5142,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1580 32),(R (R Z6180 u10 10) u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2405 48),Z7131,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3392⟩,⟨⟨Z928,Z5303,Z928,Z928⟩,⟨Z1800,(R Z6420 u37 37),Z1800,Z1800⟩,⟨Z2645,(R (R Z7281 u10 10) u74 74),Z2645,Z2645⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4124,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5695,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u119 Z2022 119),Z6809,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3005,Z7625,Z3005,Z3005⟩⟩,⟨⟨Z404,Z4985,Z404,Z404⟩,⟨(R u96 Z1440 96),Z5990,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2274 112),Z7008,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u58 Z3176 58)⟩,⟨⟨Z679,Z5186,Z679,Z679⟩,⟨(R u32 Z1631 32),(R (R Z6230 u10 10) u74 74),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2457 48),(R (R Z7175 u10 10) u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3447⟩,⟨⟨(R Z985 u81 81),Z5355,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1846,(R Z6570 u37 37),Z1846,Z1846⟩,⟨Z2676,Z7322,Z2676,Z2676⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1027,Z5413,Z1027,Z1027⟩,⟨(R Z1919 u69 69),Z6712,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2773,Z7409,Z2773,Z2773⟩⟩,⟨⟨(R Z294 u69 69),Z4774,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1245 96),Z5743,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z6899,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,Z3047⟩,⟨⟨Z560,Z5069,Z560,Z560⟩,⟨(R u85 Z1506 85),Z6066,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R Z2342 u105 105),Z7058,(R Z2342 u105 105),(R Z2342 u105 105)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z749,Z5245,Z749,Z749⟩,⟨(R u96 Z1657 96),Z6300,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2485 112),(R (R (R Z7207 u10 10) u37 37) u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5573,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1959,Z6743,Z1959,Z1959⟩,⟨(R u119 Z2823 119),(R Z7523 u37 37),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z321 u3 3),Z4846,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u25 Z1362 25),Z5842,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u41 Z2202 41),Z6932,(R u41 Z2202 41),(R u41 Z2202 41)⟩,Z3105⟩,⟨⟨(R Z617 u74 74),Z5120,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1556 96),Z6136,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2376 112),Z7090,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3328⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5266,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1761,Z6366,Z1761,Z1761⟩,⟨(R Z2574 u122 122),(R (R Z7255 u10 10) u74 74),(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3613⟩⟩,⟨⟨⟨Z181,Z3874,Z181,Z181⟩,⟨Z1147,Z5661,Z1147,Z1147⟩,⟨(R Z2002 u55 55),Z6779,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2876 119),Z7591,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z360,Z4924,Z360,Z360⟩,⟨(R Z1408 u89 89),(R (R Z5887 u10 10) u74 74),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2240,Z6965,Z2240,Z2240⟩,Z3144⟩,⟨⟨Z651,Z5146,Z651,Z651⟩,⟨(R u96 Z1600 96),(R (R Z6198 u10 10) u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2411 48),(R Z7137 u37 37),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3399⟩,⟨⟨(R Z933 u81 81),Z5311,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1814,Z6432,Z1814,Z1814⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7292 u10 10) u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3647⟩⟩,⟨⟨⟨Z250,Z4596,Z250,Z250⟩,⟨(R u119 Z1193 119),Z5705,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2041 48),Z6843,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7739,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z512,Z5007,Z512,Z512⟩,⟨(R u96 Z1450 96),(R Z5999 u37 37),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2281 112),Z7022,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3207 u122 122)⟩,⟨⟨(R Z694 u10 10),Z5197,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1640 32),Z6242,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2466 48),(R (R Z7182 u10 10) u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3455⟩,⟨⟨Z992,Z5363,Z992,Z992⟩,⟨Z1852,Z6584,Z1852,Z1852⟩,⟨Z2680,Z7353,Z2680,Z2680⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1035,Z5448,Z1035,Z1035⟩,⟨Z1924,Z6718,Z1924,Z1924⟩,⟨Z2777,Z7452,Z2777,Z2777⟩⟩,⟨⟨(R Z298 u69 69),Z4786,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5747,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u58 (R u41 Z2142 41) 58),(R (R Z6903 u10 10) u74 74),(R u58 (R u41 Z2142 41) 58),(R u58 (R u41 Z2142 41) 58)⟩,Z3051⟩,⟨⟨Z564,Z5075,Z564,Z564⟩,⟨(R u32 Z1520 32),Z6078,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2346 u105 105),Z7067,(R Z2346 u105 105),(R Z2346 u105 105)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z768,Z5253,Z768,Z768⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6318 u37 37),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z7214 u10 10) u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3514⟩⟩,⟨⟨⟨Z139,Z3856,Z139,Z139⟩,⟨(R u85 Z1122 85),Z5585,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1969,(R (R Z6750 u10 10) u74 74),Z1969,Z1969⟩,⟨(R u119 Z2833 119),Z7530,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z332,Z4862,Z332,Z332⟩,⟨(R u25 Z1374 25),Z5857,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2208,Z6940,Z2208,Z2208⟩,Z3113⟩,⟨⟨Z622,Z5128,Z622,Z622⟩,⟨(R u96 Z1560 96),Z6150,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2386 112),Z7098,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3339⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5272,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1770,Z6396,Z1770,Z1770⟩,⟨(R u113 Z2605 113),(R (R Z7260 u10 10) u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3617⟩⟩,⟨⟨⟨Z187,Z3878,Z187,Z187⟩,⟨(R u85 Z1175 85),Z5674,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u119 Z2009 119),Z6793,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u58 Z2958 58),Z7599,(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨Z378,Z4931,Z378,Z378⟩,⟨(R Z1412 u89 89),(R (R Z5962 u10 10) u74 74),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2248 48),Z6992,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3153 u117 117)⟩,⟨⟨Z660,Z5160,Z660,Z660⟩,⟨(R u96 Z1605 96),(R (R (R Z6203 u10 10) u37 37) u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2431 112),Z7144,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3430⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5339,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1821,Z6448,Z1821,Z1821⟩,⟨Z2668,Z7307,Z2668,Z2668⟩,Z3658⟩⟩,⟨⟨⟨Z261,Z4741,Z261,Z261⟩,⟨(R u32 Z1212 32),Z5713,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2058 112),(R Z6857 u37 37),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3028,(R Z7771 u37 37),Z3028,Z3028⟩⟩,⟨⟨Z531,Z5057,Z531,Z531⟩,⟨(R u96 Z1457 96),Z6024,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2295,(R (R Z7039 u10 10) u74 74),Z2295,Z2295⟩,Z3234⟩,⟨⟨Z721,Z5211,Z721,Z721⟩,⟨(R u96 Z1645 96),Z6260,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2473 112),(R (R Z7188 u10 10) u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3463⟩,⟨⟨Z1005,Z5370,Z1005,Z1005⟩,⟨Z1857,Z6600,Z1857,Z1857⟩,⟨Z2736,Z7364,Z2736,Z2736⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3827,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1039,Z5524,Z1039,Z1039⟩,⟨Z1950,Z6725,Z1950,Z1950⟩,⟨(R Z2781 u117 117),Z7491,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z304,Z4790,Z304,Z304⟩,⟨(R u58 (R u25 Z1316 25) 58),Z5776,(R u58 (R u25 Z1316 25) 58),(R u58 (R u25 Z1316 25) 58)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z6909 u10 10) u37 37) u74 74),(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,(R u58 Z3056 58)⟩,⟨⟨(R Z588 u10 10),Z5091,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1531 32),(R (R Z6102 u10 10) u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2351 48),Z7073,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3320⟩,⟨⟨Z774,Z5258,Z774,Z774⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6342,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2518 113),(R (R Z7221 u10 10) u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3534⟩⟩,⟨⟨⟨Z160,Z3862,Z160,Z160⟩,⟨(R u85 Z1127 85),Z5633,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1973,(R (R (R Z6756 u10 10) u37 37) u74 74),Z1973,Z1973⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7538,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z346,Z4892,Z346,Z346⟩,⟨Z1394,Z5868,Z1394,Z1394⟩,⟨Z2225,(R Z6951 u37 37),Z2225,Z2225⟩,Z3120⟩,⟨⟨Z633,Z5138,Z633,Z633⟩,⟨(R u32 Z1576 32),Z6168,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2401,Z7105,Z2401,Z2401⟩,Z3375⟩,⟨⟨Z920,Z5293,Z920,Z920⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6412,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2615 113),(R (R (R Z7267 u10 10) u37 37) u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3632⟩⟩,⟨⟨⟨Z191,Z3883,Z191,Z191⟩,⟨(R u85 Z1185 85),Z5687,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u119 Z2017 119),Z6801,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u58 (R (R Z2967 u50 50) u57 57) 58),(R Z7606 u37 37),(R u58 (R (R Z2967 u50 50) u57 57) 58),(R u58 (R (R Z2967 u50 50) u57 57) 58)⟩⟩,⟨⟨Z392,Z4942,Z392,Z392⟩,⟨(R u32 Z1425 32),Z5974,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2260 48),Z7000,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3158⟩,⟨⟨(R Z668 u69 69),Z5178,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1624,(R (R Z6214 u10 10) u74 74),Z1624,Z1624⟩,⟨(R u112 Z2435 112),(R Z7151 u37 37),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3437⟩,⟨⟨Z967,Z5348,Z967,Z967⟩,⟨Z1830,Z6548,Z1830,Z1830⟩,⟨Z2672,Z7314,Z2672,Z2672⟩,Z3680⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4751,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1221 32),Z5727,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),Z6886,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3032,Z7785,Z3032,Z3032⟩⟩,⟨⟨Z539,Z5061,Z539,Z539⟩,⟨(R u25 Z1472 25),(R (R Z6034 u10 10) u74 74),(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨Z2311,(R (R (R Z7045 u10 10) u37 37) u74 74),Z2311,Z2311⟩,Z3249⟩,⟨⟨Z736,Z5225,Z736,Z736⟩,⟨(R u96 Z1649 96),Z6274,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z7194 u10 10) u37 37) u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3491⟩,⟨⟨Z1017,Z5380,Z1017,Z1017⟩,⟨Z1864,(R Z6626 u37 37),Z1864,Z1864⟩,⟨Z2748,(R Z7375 u37 37),Z2748,Z2748⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z5408,Z1023,Z1023⟩,⟨Z1869,Z6684,Z1869,Z1869⟩,⟨(R Z2759 u50 50),Z7401,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z289,Z4769,Z289,Z289⟩,⟨(R u96 Z1238 96),Z5738,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),(R Z6893 u37 37),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3041,(R Z7817 u37 37),Z3041,Z3041⟩⟩,⟨⟨Z557,Z5066,Z557,Z557⟩,⟨(R u25 Z1485 25),Z6050,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨Z2335,Z7053,Z2335,Z2335⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z741,Z5240,Z741,Z741⟩,⟨(R u96 Z1654 96),Z6294,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2482 112),(R (R Z7202 u10 10) u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5541,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1956,Z6739,Z1956,Z1956⟩,⟨(R u119 Z2820 119),Z7499,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z315,Z4816,Z315,Z315⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5799,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R u41 Z2191 41),Z6918,(R u41 Z2191 41),(R u41 Z2191 41)⟩,(R Z3101 u122 122)⟩,⟨⟨Z601,Z5105,Z601,Z601⟩,⟨(R u96 Z1547 96),Z6120,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2363 48),Z7086,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3325⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5263,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1754,Z6352,Z1754,Z1754⟩,⟨(R u113 Z2554 113),(R (R (R Z7249 u10 10) u37 37) u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3559⟩⟩,⟨⟨⟨Z173,Z3869,Z173,Z173⟩,⟨Z1134,Z5657,Z1134,Z1134⟩,⟨Z1995,Z6765,Z1995,Z1995⟩,⟨Z2866,Z7555,Z2866,Z2866⟩⟩,⟨⟨(R Z352 u69 69),Z4916,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1405,Z5875,Z1405,Z1405⟩,⟨(R Z2237 u105 105),Z6961,(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3138⟩,⟨⟨Z647,Z5143,Z647,Z647⟩,⟨(R u32 Z1581 32),(R (R Z6182 u10 10) u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2407 48),Z7132,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3394⟩,⟨⟨(R Z930 u81 81),Z5304,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1809,Z6426,Z1809,Z1809⟩,⟨Z2646,(R (R Z7282 u10 10) u74 74),Z2646,Z2646⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4172,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5696,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z2025,(R Z6810 u37 37),Z2025,Z2025⟩,⟨Z3006,(R Z7733 u37 37),Z3006,Z3006⟩⟩,⟨⟨Z405,Z4992,Z405,Z405⟩,⟨(R u96 Z1444 96),Z5994,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2275 112),(R Z7010 u37 37),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3182⟩,⟨⟨Z680,Z5194,Z680,Z680⟩,⟨(R u32 Z1632 32),(R (R Z6232 u10 10) u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2458 48),(R (R Z7178 u10 10) u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3451⟩,⟨⟨(R Z986 u81 81),Z5357,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1847,Z6578,Z1847,Z1847⟩,⟨Z2677,Z7323,Z2677,Z2677⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1029,Z5414,Z1029,Z1029⟩,⟨(R (R Z1920 u69 69) u117 117),Z6713,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2774,Z7413,Z2774,Z2774⟩⟩,⟨⟨(R Z295 u69 69),Z4776,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1247 96),Z5744,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),Z6900,(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,Z3048⟩,⟨⟨Z561,Z5070,Z561,Z561⟩,⟨(R u85 Z1507 85),(R Z6069 u37 37),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R Z2343 u105 105),Z7059,(R Z2343 u105 105),(R Z2343 u105 105)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z761,Z5247,Z761,Z761⟩,⟨(R u96 Z1658 96),Z6310,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2487 112),(R (R Z7209 u10 10) u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3852,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,Z5574,Z1095,Z1095⟩,⟨Z1960,Z6747,Z1960,Z1960⟩,⟨(R u119 Z2830 119),Z7525,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R Z322 u3 3),Z4854,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u25 Z1363 25),Z5852,(R u25 Z1363 25),(R u25 Z1363 25)⟩,⟨(R u41 Z2203 41),Z6933,(R u41 Z2203 41),(R u41 Z2203 41)⟩,Z3107⟩,⟨⟨Z618,Z5122,Z618,Z618⟩,⟨(R u96 Z1557 96),(R Z6138 u37 37),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2377 112),Z7093,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3333⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5267,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1762,Z6368,Z1762,Z1762⟩,⟨(R u119 (R u113 Z2602 113) 119),(R (R Z7256 u10 10) u74 74),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3614⟩⟩,⟨⟨⟨Z182,Z3875,Z182,Z182⟩,⟨Z1148,Z5666,Z1148,Z1148⟩,⟨Z2004,Z6780,Z2004,Z2004⟩,⟨Z2892,Z7595,Z2892,Z2892⟩⟩,⟨⟨Z365,Z4925,Z365,Z365⟩,⟨(R Z1409 u89 89),Z5946,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2241 u105 105),Z6966,(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3147⟩,⟨⟨Z654,Z5147,Z654,Z654⟩,⟨(R u96 Z1601 96),(R (R Z6200 u10 10) u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2428 112),Z7139,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3424⟩,⟨⟨(R Z934 u81 81),Z5335,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1815,Z6442,Z1815,Z1815⟩,⟨(R (R Z2652 u50 50) u51 51),Z7293,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3649⟩⟩,⟨⟨⟨Z251,Z4734,Z251,Z251⟩,⟨(R u119 Z1194 119),Z5706,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2045 48),Z6846,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7743 u37 37),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z518,Z5014,Z518,Z518⟩,⟨(R u96 Z1451 96),Z6006,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2285 112),Z7025,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3208⟩,⟨⟨(R Z697 u10 10),Z5198,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1642 32),Z6244,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2468 48),(R (R Z7183 u10 10) u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3456⟩,⟨⟨Z993,Z5365,Z993,Z993⟩,⟨Z1853,Z6594,Z1853,Z1853⟩,⟨(R u49 Z2686 49),Z7356,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1036,Z5451,Z1036,Z1036⟩,⟨Z1943,Z6721,Z1943,Z1943⟩,⟨Z2778,(R Z7462 u37 37),Z2778,Z2778⟩⟩,⟨⟨Z300,Z4787,Z300,Z300⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5752,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u58 (R u41 Z2144 41) 58),(R (R Z6904 u10 10) u74 74),(R u58 (R u41 Z2144 41) 58),(R u58 (R u41 Z2144 41) 58)⟩,Z3052⟩,⟨⟨Z565,Z5077,Z565,Z565⟩,⟨(R u32 Z1521 32),Z6082,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2347 u105 105),Z7068,(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3317⟩,⟨⟨Z771,Z5254,Z771,Z771⟩,⟨Z1712,Z6326,Z1712,Z1712⟩,⟨(R u113 Z2509 113),(R (R Z7217 u10 10) u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3528⟩⟩,⟨⟨⟨Z141,Z3857,Z141,Z141⟩,⟨(R u85 Z1124 85),Z5592,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1970,(R (R Z6751 u10 10) u74 74),Z1970,Z1970⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z7531 u37 37),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z333,Z4863,Z333,Z333⟩,⟨(R u25 Z1375 25),Z5860,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2209,Z6946,Z2209,Z2209⟩,Z3114⟩,⟨⟨Z627,Z5132,Z627,Z627⟩,⟨(R u32 Z1573 32),Z6162,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2387 112),(R Z7099 u37 37),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3351⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5280,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6398,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z7263 u10 10) u74 74),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3618⟩⟩,⟨⟨⟨Z188,Z3879,Z188,Z188⟩,⟨(R u85 Z1177 85),Z5677,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2014,Z6796,Z2014,Z2014⟩,⟨(R u58 Z2959 58),Z7600,(R u58 Z2959 58),(R u58 Z2959 58)⟩⟩,⟨⟨Z379,Z4932,Z379,Z379⟩,⟨Z1413,Z5966,Z1413,Z1413⟩,⟨(R u48 Z2249 48),(R Z6993 u37 37),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3155 u117 117)⟩,⟨⟨Z663,Z5167,Z663,Z663⟩,⟨(R u96 Z1606 96),(R (R (R Z6204 u10 10) u37 37) u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2432 112),(R Z7146 u37 37),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3433⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5340,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1822,Z6534,Z1822,Z1822⟩,⟨Z2669,Z7310,Z2669,Z2669⟩,Z3671⟩⟩,⟨⟨⟨Z262,Z4742,Z262,Z262⟩,⟨(R u32 Z1215 32),Z5714,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),(R Z6861 u37 37),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3029,(R Z7774 u37 37),Z3029,Z3029⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5058,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z6026,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u41 Z2301 41),(R (R Z7040 u10 10) u74 74),(R u41 Z2301 41),(R u41 Z2301 41)⟩,(R Z3235 u55 55)⟩,⟨⟨(R Z723 u74 74),Z5217,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1646 96),(R Z6262 u37 37),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2474 112),(R (R Z7189 u10 10) u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3465⟩,⟨⟨Z1014,Z5375,Z1014,Z1014⟩,⟨Z1858,(R Z6606 u37 37),Z1858,Z1858⟩,⟨Z2742,Z7365,Z2742,Z2742⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3829,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1040,Z5526,Z1040,Z1040⟩,⟨Z1951,(R (R Z6731 u10 10) u74 74),Z1951,Z1951⟩,⟨(R Z2782 u117 117),Z7492,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z308,Z4793,Z308,Z308⟩,⟨(R (R Z1354 u74 74) u89 89),Z5779,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R Z6911 u10 10) u74 74),(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122)⟩,Z3077⟩,⟨⟨Z590,Z5096,Z590,Z590⟩,⟨(R u32 Z1533 32),Z6106,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),Z7076,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3321⟩,⟨⟨Z775,Z5259,Z775,Z775⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6344,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z7222 u10 10) u74 74),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3536⟩⟩,⟨⟨⟨Z161,Z3863,Z161,Z161⟩,⟨(R u85 Z1128 85),Z5641,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1974,(R (R Z6758 u10 10) u74 74),Z1974,Z1974⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z7540 u37 37),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R Z347 u69 69),Z4904,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1395,Z5869,Z1395,Z1395⟩,⟨Z2233,Z6953,Z2233,Z2233⟩,Z3121⟩,⟨⟨Z634,Z5139,Z634,Z634⟩,⟨(R u32 Z1577 32),(R (R Z6170 u10 10) u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2402 48),Z7106,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3378⟩,⟨⟨Z921,Z5298,Z921,Z921⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6414,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2616 113),(R (R (R Z7270 u10 10) u37 37) u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3633⟩⟩,⟨⟨⟨Z192,Z3884,Z192,Z192⟩,⟨(R u85 Z1186 85),Z5692,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2018,Z6804,Z2018,Z2018⟩,⟨(R u58 (R (R Z2970 u50 50) u57 57) 58),(R Z7607 u37 37),(R u58 (R (R Z2970 u50 50) u57 57) 58),(R u58 (R (R Z2970 u50 50) u57 57) 58)⟩⟩,⟨⟨Z400,Z4946,Z400,Z400⟩,⟨(R u32 Z1430 32),Z5976,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2261 48),(R Z7001 u37 37),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u58 Z3163 58)⟩,⟨⟨(R Z669 u69 69),Z5183,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1627 32),(R (R Z6215 u10 10) u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2436 112),Z7161,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3439⟩,⟨⟨Z971,Z5349,Z971,Z971⟩,⟨Z1834,Z6562,Z1834,Z1834⟩,⟨Z2673,Z7315,Z2673,Z2673⟩,Z3684⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4757,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1229 96),Z5729,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),Z6887,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3034,Z7789,Z3034,Z3034⟩⟩,⟨⟨Z542,Z5062,Z542,Z542⟩,⟨(R u25 Z1473 25),Z6038,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u41 Z2314 41),(R (R Z7047 u10 10) u74 74),(R u41 Z2314 41),(R u41 Z2314 41)⟩,(R u119 Z3252 119)⟩,⟨⟨Z737,Z5229,Z737,Z737⟩,⟨(R u96 Z1650 96),Z6286,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2478 112),(R (R Z7196 u10 10) u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3493⟩,⟨⟨Z1018,Z5381,Z1018,Z1018⟩,⟨Z1865,Z6654,Z1865,Z1865⟩,⟨Z2749,(R Z7376 u37 37),Z2749,Z2749⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1024,Z5409,Z1024,Z1024⟩,⟨Z1870,Z6686,Z1870,Z1870⟩,⟨Z2771,Z7402,Z2771,Z2771⟩⟩,⟨⟨Z292,Z4772,Z292,Z292⟩,⟨(R u96 Z1241 96),Z5741,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u41 Z2084 41),Z6895,(R u41 Z2084 41),(R u41 Z2084 41)⟩,Z3044⟩,⟨⟨Z558,Z5067,Z558,Z558⟩,⟨(R u85 Z1500 85),Z6052,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2336,Z7054,Z2336,Z2336⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z747,Z5241,Z747,Z747⟩,⟨(R u96 Z1655 96),Z6296,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2483 112),(R (R Z7205 u10 10) u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5547,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1957,(R Z6740 u37 37),Z1957,Z1957⟩,⟨(R u119 Z2821 119),Z7500,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z316,Z4839,Z316,Z316⟩,⟨(R (R Z1359 u74 74) u122 122),Z5838,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u41 Z2193 41),Z6922,(R u41 Z2193 41),(R u41 Z2193 41)⟩,Z3103⟩,⟨⟨(R Z613 u74 74),Z5110,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1548 96),Z6130,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2364 48),(R Z7087 u37 37),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3326⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5264,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1759,Z6362,Z1759,Z1759⟩,⟨(R u113 Z2555 113),(R (R Z7251 u10 10) u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3560⟩⟩,⟨⟨⟨Z178,Z3872,Z178,Z178⟩,⟨Z1139,Z5658,Z1139,Z1139⟩,⟨(R (R Z1998 u37 37) u55 55),Z6766,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R u119 Z2867 119),Z7556,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z354,Z4921,Z354,Z354⟩,⟨Z1406,Z5879,Z1406,Z1406⟩,⟨(R Z2238 u105 105),Z6962,(R Z2238 u105 105),(R Z2238 u105 105)⟩,Z3141⟩,⟨⟨Z648,Z5144,Z648,Z648⟩,⟨(R u32 Z1582 32),(R (R Z6184 u10 10) u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2409 48),Z7135,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3395⟩,⟨⟨(R Z931 u81 81),Z5305,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1812,Z6428,Z1812,Z1812⟩,⟨Z2647,(R (R Z7285 u10 10) u74 74),Z2647,Z2647⟩,Z3644⟩⟩,⟨⟨⟨Z247,Z4212,Z247,Z247⟩,⟨Z1191,Z5700,Z1191,Z1191⟩,⟨(R u48 Z2035 48),(R Z6840 u37 37),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3009,Z7735,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z443 65),Z4996,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1445 96),Z5996,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2279 112),(R Z7014 u37 37),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3205 u122 122)⟩,⟨⟨(R Z692 u10 10),Z5195,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1633 32),Z6234,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2461 48),(R (R Z7179 u10 10) u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3452⟩,⟨⟨(R Z988 u81 81),Z5359,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1848,Z6580,Z1848,Z1848⟩,⟨Z2678,(R Z7324 u37 37),Z2678,Z2678⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3800,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1030,Z5415,Z1030,Z1030⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z6714 u10 10) u74 74),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2775,Z7421,Z2775,Z2775⟩⟩,⟨⟨(R Z296 u69 69),Z4778,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u25 Z1255 25),Z5745,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R Z6901 u10 10) u74 74),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,Z3049⟩,⟨⟨Z562,Z5071,Z562,Z562⟩,⟨(R u85 Z1512 85),(R Z6070 u37 37),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R Z2344 u105 105),(R Z7060 u37 37),(R Z2344 u105 105),(R Z2344 u105 105)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z763,Z5248,Z763,Z763⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6314,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7210 u10 10) u74 74),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,Z5576,Z1114,Z1114⟩,⟨Z1962,(R (R Z6748 u10 10) u74 74),Z1962,Z1962⟩,⟨(R u119 Z2831 119),Z7526,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R Z323 u3 3),Z4859,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u25 Z1371 25),Z5855,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u41 Z2204 41),Z6936,(R u41 Z2204 41),(R u41 Z2204 41)⟩,Z3108⟩,⟨⟨Z620,Z5125,Z620,Z620⟩,⟨(R u96 Z1558 96),(R Z6139 u37 37),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2378 112),Z7094,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3335⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5269,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1763,Z6378,Z1763,Z1763⟩,⟨(R u113 Z2603 113),(R (R (R Z7257 u10 10) u37 37) u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3615⟩⟩,⟨⟨⟨Z183,Z3876,Z183,Z183⟩,⟨(R (R Z1172 u21 21) u55 55),Z5668,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u119 Z2006 119),Z6783,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u113 Z2930 113),Z7596,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z366,Z4926,Z366,Z366⟩,⟨(R Z1410 u89 89),Z5951,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2242,Z6969,Z2242,Z2242⟩,Z3150⟩,⟨⟨Z656,Z5148,Z656,Z656⟩,⟨(R u96 Z1602 96),(R (R (R Z6201 u10 10) u37 37) u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2429 112),Z7140,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3427⟩,⟨⟨Z936,Z5336,Z936,Z936⟩,⟨Z1817,Z6444,Z1817,Z1817⟩,⟨Z2664,Z7294,Z2664,Z2664⟩,Z3651⟩⟩,⟨⟨⟨Z255,Z4735,Z255,Z255⟩,⟨(R u32 Z1209 32),Z5707,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),Z6847,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7747 u37 37),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z519,Z5015,Z519,Z519⟩,⟨(R u96 Z1452 96),Z6010,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2286 112),(R (R Z7037 u10 10) u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R Z3210 u122 122)⟩,⟨⟨(R Z718 u74 74),Z5202,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1643 96),Z6254,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2471 48),(R (R Z7186 u10 10) u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3460⟩,⟨⟨Z999,Z5368,Z999,Z999⟩,⟨Z1854,Z6596,Z1854,Z1854⟩,⟨(R (R (R Z2705 u21 21) u37 37) u55 55),Z7357,(R (R (R Z2705 u21 21) u37 37) u55 55),(R (R (R Z2705 u21 21) u37 37) u55 55)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1037,Z5459,Z1037,Z1037⟩,⟨(R Z1945 u37 37),Z6722,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2779,Z7474,Z2779,Z2779⟩⟩,⟨⟨Z302,Z4788,Z302,Z302⟩,⟨Z1307,Z5766,Z1307,Z1307⟩,⟨(R (R Z2183 u105 105) u122 122),(R (R Z6907 u10 10) u74 74),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,(R u58 Z3054 58)⟩,⟨⟨Z573,Z5078,Z573,Z573⟩,⟨(R u32 Z1522 32),Z6094,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2349 48),Z7069,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3318⟩,⟨⟨Z772,Z5255,Z772,Z772⟩,⟨(R (R Z1734 u2 2) u33 33),Z6328,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2512 113),(R (R Z7218 u10 10) u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3531⟩⟩,⟨⟨⟨Z158,Z3860,Z158,Z158⟩,⟨(R u85 Z1125 85),Z5603,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1971,(R (R Z6754 u10 10) u74 74),Z1971,Z1971⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7533,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z335,Z4866,Z335,Z335⟩,⟨(R u25 Z1376 25),Z5863,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2223,Z6949,Z2223,Z2223⟩,Z3115⟩,⟨⟨Z628,Z5133,Z628,Z628⟩,⟨(R u32 Z1574 32),Z6164,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2388 112),Z7101,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3352⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5287,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6400,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R Z7264 u10 10) u74 74),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3619⟩⟩,⟨⟨⟨Z189,Z3880,Z189,Z189⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5681,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u119 Z2015 119),(R Z6798 u37 37),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u58 Z2962 58),Z7603,(R u58 Z2962 58),(R u58 Z2962 58)⟩⟩,⟨⟨Z380,Z4935,Z380,Z380⟩,⟨(R u32 Z1419 32),Z5970,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2253 48),Z6995,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3156 u117 117)⟩,⟨⟨(R Z665 u69 69),Z5172,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1607 96),(R (R Z6210 u10 10) u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2433 112),(R Z7147 u37 37),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3434⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5343,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1824,(R Z6538 u37 37),Z1824,Z1824⟩,⟨Z2670,Z7311,Z2670,Z2670⟩,Z3675⟩⟩,⟨⟨⟨Z263,Z4744,Z263,Z263⟩,⟨(R u32 Z1218 32),Z5716,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R (R Z6884 u10 10) u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3030,(R Z7775 u37 37),Z3030,Z3030⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5059,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1463,Z6028,Z1463,Z1463⟩,⟨(R u41 Z2302 41),(R (R Z7043 u10 10) u74 74),(R u41 Z2302 41),(R u41 Z2302 41)⟩,(R Z3236 u55 55)⟩,⟨⟨Z724,Z5223,Z724,Z724⟩,⟨(R u96 Z1647 96),Z6270,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2475 112),(R (R Z7192 u10 10) u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3488⟩,⟨⟨Z1015,Z5376,Z1015,Z1015⟩,⟨Z1859,(R Z6622 u37 37),Z1859,Z1859⟩,⟨Z2743,(R Z7371 u37 37),Z2743,Z2743⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1041,Z5529,Z1041,Z1041⟩,⟨Z1953,Z6734,Z1953,Z1953⟩,⟨(R Z2783 u117 117),(R Z7493 u37 37),(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z309,Z4794,Z309,Z309⟩,⟨(R (R Z1355 u89 89) u122 122),Z5784,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R Z6912 u10 10) u74 74),(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,Z3086⟩,⟨⟨(R Z591 u10 10),Z5097,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1534 32),Z6110,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2360 48),Z7077,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3322⟩,⟨⟨Z777,Z5260,Z777,Z777⟩,⟨Z1749,Z6346,Z1749,Z1749⟩,⟨(R u113 Z2549 113),(R (R Z7225 u10 10) u74 74),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3542⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3866,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1129 85),Z5649,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1975,(R (R Z6759 u10 10) u74 74),Z1975,Z1975⟩,⟨Z2840,(R Z7541 u37 37),Z2840,Z2840⟩⟩,⟨⟨(R Z348 u69 69),Z4906,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1396,Z5870,Z1396,Z1396⟩,⟨Z2234,Z6954,Z2234,Z2234⟩,Z3125⟩,⟨⟨Z638,Z5140,Z638,Z638⟩,⟨(R u32 Z1578 32),(R (R Z6174 u10 10) u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2403 48),Z7128,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3384⟩,⟨⟨Z922,Z5301,Z922,Z922⟩,⟨Z1796,Z6416,Z1796,Z1796⟩,⟨(R u113 Z2617 113),(R (R (R Z7271 u10 10) u37 37) u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3637⟩⟩,⟨⟨⟨Z193,Z3885,Z193,Z193⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5693,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u119 Z2019 119),Z6805,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u58 (R (R Z2971 u50 50) u57 57) 58),(R Z7610 u37 37),(R u58 (R (R Z2971 u50 50) u57 57) 58),(R u58 (R (R Z2971 u50 50) u57 57) 58)⟩⟩,⟨⟨Z401,Z4973,Z401,Z401⟩,⟨(R u32 Z1431 32),Z5978,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2269 112),Z7003,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u58 Z3164 58)⟩,⟨⟨(R Z670 u69 69),Z5184,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1628 32),(R (R Z6226 u10 10) u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2437 112),(R (R Z7173 u10 10) u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3445⟩,⟨⟨(R Z983 u81 81),Z5350,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1844,Z6564,Z1844,Z1844⟩,⟨Z2674,Z7318,Z2674,Z2674⟩,Z3697⟩⟩,⟨⟨⟨Z285,Z4758,Z285,Z285⟩,⟨(R u96 Z1232 96),Z5732,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),Z6888,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3035,(R Z7806 u37 37),Z3035,Z3035⟩⟩,⟨⟨Z545,Z5063,Z545,Z545⟩,⟨Z1476,Z6042,Z1476,Z1476⟩,⟨(R Z2319 u37 37),(R (R Z7048 u10 10) u74 74),(R Z2319 u37 37),(R Z2319 u37 37)⟩,(R u119 Z3254 119)⟩,⟨⟨Z738,Z5230,Z738,Z738⟩,⟨(R u96 Z1651 96),Z6288,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2479 112),(R (R Z7197 u10 10) u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3495⟩,⟨⟨Z1019,Z5395,Z1019,Z1019⟩,⟨Z1866,Z6656,Z1866,Z1866⟩,⟨Z2750,Z7383,Z2750,Z2750⟩,Z3767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31383 ok31383)
