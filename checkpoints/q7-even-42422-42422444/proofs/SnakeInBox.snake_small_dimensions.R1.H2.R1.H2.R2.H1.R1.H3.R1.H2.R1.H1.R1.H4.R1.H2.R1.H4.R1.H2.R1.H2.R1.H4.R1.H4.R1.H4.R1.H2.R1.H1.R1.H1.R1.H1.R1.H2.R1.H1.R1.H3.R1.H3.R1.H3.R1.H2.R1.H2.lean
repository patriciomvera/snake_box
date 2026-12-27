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
private def s41647 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 3195187) (lf 2113546) (lf 2113546)) (node (lf 100617059377319) (lf 9298140883638609985564) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466154191170060422) (lf 1157533965281181708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 1107996568403755020) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797112474236461066) (lf 3342691) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1360121175547961358) (lf 1116991674909655080) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 8707800064226900869260) (lf 1157516374705487908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114456239) (lf 7231817313704694988822) (lf 17114456239) (lf 17114456239))) (node (node (lf 18522275864) (lf 5829873768000938803216) (lf 18522275864) (lf 18522275864)) (node (lf 1107989974287310998) (lf 117661972725846) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311441649815) (lf 1157560360003092588) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827243630683) (lf 9076689881661633511450) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 981871590655615122) (lf 7379517368183718068248) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819292335) (lf 9298239987019668127816) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 1044946173352017928) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 1044946177378549828) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824421) (lf 837768497341087774) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 1157532865903755278) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789159081) (lf 9076473702282449567758) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 3288719377) (lf 7896107275837910876200) (lf 3288719377) (lf 3288719377)) (node (lf 14966972619) (lf 891803994342080550) (lf 14966972619) (lf 14966972619)) (node (lf 16779231475) (lf 7305658333195195957270) (lf 16779231475) (lf 16779231475))) (node (node (lf 100615985488019) (lf 954855489643282448) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622837) (lf 9150422830154240180278) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 7231763262812585050120) (lf 5973286937) (lf 5973286937)) (node (lf 1135045111048782010) (lf 9076545771971115532324) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 34636696870927) (lf 6862900449926877265948) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564849) (lf 9298140915524447191126) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 9224011624975863758860) (lf 14966972575) (lf 14966972575)) (node (lf 3457297) (lf 9076861042636729712710) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1188989885655154697) (lf 3391821) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 8560081976655523119240) (lf 7896044219945569435678) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560226109437932765320) (lf 1157516373765963798) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 59930564993069) (lf 8707601871202370748430) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 113809185431687) (lf 3506553) (lf 113809185431687) (lf 113809185431687)) (node (lf 16174686353) (lf 116560313548844) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 1157552660737228868) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672231) (lf 1044946174291542038) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 119307280507017) (lf 981901276663726096) (lf 119307280507017) (lf 119307280507017)) (node (lf 16845856923) (lf 9150666024534118629430) (lf 16845856923) (lf 16845856923)) (node (lf 67626206978075) (lf 7231817306008113594376) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711704186634616894) (lf 1126010968523882532) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270367) (lf 8043555121041219354652) (lf 270367) (lf 270367)) (node (lf 1663171) (lf 137449759055994) (lf 1663171) (lf 1663171)) (node (lf 2105565) (lf 8559982881516640485388) (lf 2105565) (lf 2105565)) (lf 3522841))) (node (node (node (lf 7379454317793297612932) (lf 3473755) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879686309) (lf 9371909846634584522782) (lf 11879686309) (lf 11879686309)) (node (lf 100344827939109294114897932) (lf 1157516374034399258) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307497500845) (lf 909835985910022158) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 82208726765350394861289480) (lf 3473791) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7986470967) (lf 9371783754641110941742) (lf 7986470967) (lf 7986470967)) (node (lf 120960776315076) (lf 1157562556476244038) (lf 120960776315076) (lf 120960776315076)) (node (lf 8121147481) (lf 7231871359099246788634) (lf 8121147481) (lf 8121147481))) (node (node (lf 50031738740763) (lf 7379409281792660979736) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091053) (lf 8855419042361449857082) (lf 16980091053) (lf 16980091053)) (node (lf 1126021967331803290) (lf 7305658325498614562824) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105593) (lf 9224263840848648126502) (lf 2105593) (lf 2105593))) (node (node (lf 99517145063557) (lf 7896044218846057807900) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172895966150788) (lf 1044923633363648520) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 8707610877302113878028) (lf 15906709733) (lf 15906709733)) (lf 3162407)))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 1204359) (lf 1204359)) (node (lf 1035923583082487942) (lf 6715371534432717832222) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 48933166964805) (lf 141300801306636) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129453998121) (lf 9224416948942327840780) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112709673787525) (lf 3342697) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450159) (lf 7600878305864728363048) (lf 1450159) (lf 1450159)) (node (lf 1695823) (lf 1157533966891794468) (lf 1695823) (lf 1695823)) (node (lf 139654084542638) (lf 8707556839604143472662) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 30238650343447) (lf 8043483056850111528976) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 139652205281406) (lf 1515577) (lf 1515577)) (node (lf 135804653068439) (lf 6051162634893771505672) (lf 135804653068439) (lf 135804653068439)) (node (lf 13946297033705294348346) (lf 1107996569343279130) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1286173) (lf 954873082366459928) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 1117009269511618636) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 8707908112678497615880) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 8707908145663846449220) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824393) (lf 981883685417205790) (lf 97318121824393) (lf 97318121824393)) (node (lf 110514274869385) (lf 111061480095758) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855486620552901755048) (lf 7231817309306648477710) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 25840603766799) (lf 3277173) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703085) (lf 9298086847040151207976) (lf 7583703085) (lf 7583703085)) (node (lf 13893165199) (lf 1044926383820439590) (lf 13893165199) (lf 13893165199)) (node (lf 2023543) (lf 9076545764274534137878) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145159) (lf 954857688666570768) (lf 118209782145159) (lf 118209782145159)) (node (lf 9150418326558640242840) (lf 9150485880549023481910) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711885015) (lf 8707502788712033533960) (lf 16711885015) (lf 16711885015)) (node (lf 8389615709) (lf 8560172045895129923620) (lf 8389615709) (lf 8389615709))) (node (node (lf 86441664369572614550798350) (lf 954849992890368028) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548465) (lf 9150666044325327929434) (lf 1548465) (lf 1548465)) (node (lf 778321) (lf 7231799293808627335180) (lf 778321) (lf 778321)) (node (lf 3277077) (lf 1108013065238921320) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110510650499207) (lf 3457359) (lf 110510650499207) (lf 110510650499207)) (node (lf 12550791341) (lf 9297996769550045495326) (lf 12550791341) (lf 12550791341)) (node (lf 120410416455883) (lf 111061480161302) (lf 120410416455883) (lf 120410416455883)) (node (lf 68726792233005) (lf 7305658328797149446158) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113811198697607) (lf 3342715) (lf 113811198697607) (lf 113811198697607)) (node (lf 103366442524836) (lf 954875282731925548) (lf 103366442524836) (lf 103366442524836)) (node (lf 16174948553) (lf 1126007669787672644) (lf 16174948553) (lf 16174948553)) (node (lf 140204310421719) (lf 8707908120375079010326) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 972865490711134344) (lf 9372080975723843518480) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389107771) (lf 9150485882748046737466) (lf 8389107771) (lf 8389107771)) (node (lf 8255135771) (lf 8707556831907562078216) (lf 8255135771) (lf 8255135771)) (node (lf 17114816735) (lf 9076861023945032040484) (lf 17114816735) (lf 17114816735))) (node (node (lf 1319071) (lf 837768497206870044) (lf 1319071) (lf 1319071)) (node (lf 21743861829) (lf 725164211529007112) (lf 21743861829) (lf 21743861829)) (node (lf 1777825) (lf 6125057699778824273932) (lf 1777825) (lf 1777825)) (lf 3326235))) (node (node (node (lf 1812045835) (lf 3375457) (lf 1812045835) (lf 1812045835)) (node (lf 11611185293) (lf 9371927861033094037534) (lf 11611185293) (lf 11611185293)) (node (lf 121509793849541) (lf 111061009440794) (lf 121509793849541) (lf 121509793849541)) (node (lf 1080994217999302828) (lf 9224263827654508593166) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 82209907429036952849055752) (lf 981891931620196380) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 34638307581975) (lf 9150548926545760272430) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401623) (lf 141303083516012) (lf 5973401623) (lf 5973401623)) (node (lf 136905775456441) (lf 8707610884998695272474) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10404369013426366930954) (lf 9297870665461944008728) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228341791) (lf 9150666026733141884986) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 9076545756577952743432) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 1126010968658100262) (lf 3195139) (lf 3195139))) (node (node (lf 810742502202318980) (lf 9297996768450533867548) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1468220762757857351) (lf 1125988426656464904) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15906676901) (lf 909834886264160268) (lf 15906676901) (lf 15906676901)) (lf 3309863)))) (node (node (node (node (lf 9463472261) (lf 3522875) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 8043537107742221467678) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453641) (lf 1125988426924900364) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621361843598065704) (lf 5682272792713718054926) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 112710479093893) (lf 3539307) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433767) (lf 7379535391378320605224) (lf 1433767) (lf 1433767)) (node (lf 12322848423588720590862) (lf 1107975679092113444) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13577380161131920359472) (lf 7231862349700968775702) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1252030385236410391) (lf 7600770206279531741200) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639529) (lf 1117024661063794800) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568621101206) (lf 909804099669688328) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 139105067032763) (lf 9224416956638909235226) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 846764701413228684) (lf 963886878691082264) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 516145) (lf 1117010369560117334) (lf 516145) (lf 516145)) (node (lf 14967070935) (lf 6051171644292049518604) (lf 14967070935) (lf 14967070935)) (node (lf 3244301) (lf 9224480030123436720196) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 8043600158137004769310) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 1062938032275816462) (lf 128107132035269) (lf 128107132035269)) (node (lf 8255283307) (lf 8707556835206096961550) (lf 8255283307) (lf 8255283307))) (node (node (lf 43432789794827) (lf 3252619) (lf 43432789794827) (lf 43432789794827)) (node (lf 11879702701) (lf 8855419032465845207080) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 1107976778603741222) (lf 5436448841) (lf 5436448841)) (node (lf 69826975031351) (lf 8560172038198548529174) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7896026202252887867526) (lf 7527091316375616405520) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 67624059232283) (lf 9150512902146787754038) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368537) (lf 6051207670890045292552) (lf 14564368537) (lf 14564368537)) (node (lf 139105067180253) (lf 909835987386417188) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 105014031999119) (lf 9150296715071022415900) (lf 105014031999119) (lf 105014031999119)) (node (lf 1515681) (lf 9372081016405773746266) (lf 1515681) (lf 1515681)) (node (lf 106390194915959185433296928) (lf 8707538819708075819020) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277079) (lf 1126035160329830518) (lf 3277079) (lf 3277079)))) (node (node (node (lf 92919001325701) (lf 3277139) (lf 92919001325701) (lf 92919001325701)) (node (lf 1523884) (lf 8043699237328807100446) (lf 1523884) (lf 1523884)) (node (lf 119860593516738) (lf 1062938032812687382) (lf 119860593516738) (lf 119860593516738)) (node (lf 139104396091621) (lf 9076545759876487626766) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 927837190414786694) (lf 3441021) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12617949348) (lf 900818893198131246) (lf 12617949348) (lf 12617949348)) (node (lf 2768982) (lf 141300801781830) (lf 2768982) (lf 2768982)) (node (lf 9372063017957968363734) (lf 6125057707475405668378) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 17044376608779) (lf 6862891440528599253016) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685107381) (lf 9298077849736501100602) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356811) (lf 7231862342004387381256) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881521099733975230) (lf 8560172046994641551398) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1351717) (lf 981883685282988060) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 1157516372826439688) (lf 112713432342661) (lf 112713432342661)) (node (lf 2900074) (lf 8560027917512914272268) (lf 2900074) (lf 2900074)) (lf 3359007))) (node (node (node (lf 42332338626571) (lf 3490145) (lf 42332338626571) (lf 42332338626571)) (node (lf 15906218125) (lf 9371729708147047514152) (lf 15906218125) (lf 15906218125)) (node (lf 121509793849485) (lf 1044923634571608090) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175128783) (lf 1126010967047487502) (lf 16175128783) (lf 16175128783))) (node (node (lf 6493974569610265067656) (lf 116561924350028) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 135802102669479) (lf 116560447832118) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376054807) (lf 141303754604662) (lf 6376054807) (lf 6376054807)) (node (lf 1153058409375531192) (lf 909834887203684378) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 102814874558611) (lf 954855490180153368) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341879) (lf 9372080998813587701818) (lf 8523341879) (lf 8523341879)) (node (lf 14832853197) (lf 8560172030501967134728) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 9076861025044543668262) (lf 3260675) (lf 3260675))) (node (node (lf 1026919682631049348) (lf 954875281658183708) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118211393167559) (lf 725164211797442572) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577798375) (lf 9224254819355742208012) (lf 16577798375) (lf 16577798375)) (lf 3522857)))) (node (node (node (node (lf 13221601413) (lf 3440961) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 6862972508620426952734) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 738678859104550926) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 7305586271203111387150) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 918820095555379332) (lf 3285391) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 105015105872015) (lf 9150422822457658785832) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448519) (lf 882796797234806822) (lf 14027448519) (lf 14027448519)) (node (lf 16175145137) (lf 8707601875600417259542) (lf 16175145137) (lf 16175145137))) (node (node (lf 87421443301523) (lf 6715371526736136437776) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639129) (lf 1144052855897833596) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 9224002615577585745928) (lf 1777753) (lf 1777753)) (node (lf 138005018534075) (lf 7305658340891777351716) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1302559) (lf 6346391615862070296604) (lf 1302559) (lf 1302559)) (node (lf 1056817) (lf 1117012568583372890) (lf 1056817) (lf 1056817)) (node (lf 14967038159) (lf 909805199449767948) (lf 14967038159) (lf 14967038159)) (node (lf 3244303) (lf 1126010970805583942) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40133852274697) (lf 3424585) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447385737) (lf 7379535385880762466334) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 1157562552718147598) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722712141) (lf 7231862345302922264590) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9961593097067841052682) (lf 3408249) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 11879686313) (lf 9298239969427482083368) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 891820489163980868) (lf 7583965201) (lf 7583965201)) (node (lf 1684415537855774774) (lf 909835986446893078) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1677910025) (lf 8043618164838932889616) (lf 1677910025) (lf 1677910025)) (node (lf 12685107355) (lf 8855401025763917086774) (lf 12685107355) (lf 12685107355)) (node (lf 9150562459341049888920) (lf 9076473698983914684424) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445872513899808129212) (lf 9224263839749136498724) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191210140627843104918) (lf 7379454319987958022172) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105505) (lf 88520082333708) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 6125012663782550487052) (lf 2105567) (lf 2105567)) (lf 3408153))) (node (node (node (lf 110512261243017) (lf 3408215) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926403915789) (lf 981901277603250206) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132458639373) (lf 1157562553255018518) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091565) (lf 8560172033800502018062) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9346855575561) (lf 3359103) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655831) (lf 7896026214343152943150) (lf 3825655831) (lf 3825655831)) (node (lf 120960776315076) (lf 1157554859894734918) (lf 120960776315076) (lf 120960776315076)) (node (lf 9372063017957162926262) (lf 8560027925209495666714) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 50029725442059) (lf 6420178589958019465240) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685058221) (lf 1144030866067931194) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253801626) (lf 8707601867903835865096) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1056889) (lf 909835987520634918) (lf 1056889) (lf 1056889))) (node (node (lf 19596148773) (lf 8043600157037493141532) (lf 19596148773) (lf 19596148773)) (node (lf 8412670172896167502018) (lf 111059801481224) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 7231871351402665394188) (lf 1990887) (lf 1990887)) (lf 3227941))) (node (node (node (lf 42333143965709) (lf 3195235) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884133) (lf 927840490559750184) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 1157560354500165658) (lf 130305886822541) (lf 130305886822541)) (node (lf 16174932143) (lf 9076861011850404134926) (lf 16174932143) (lf 16174932143))) (node (node (lf 7674638256168252833928) (lf 7379382255796850196496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505322647) (lf 116561655791688) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907479) (lf 141304023040122) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827377979451) (lf 9224254827052323602458) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120407194820755) (lf 900818891721736216) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325111) (lf 9150548940839411433544) (lf 12819325111) (lf 12819325111)) (node (lf 16980353237) (lf 909835985507368968) (lf 16980353237) (lf 16980353237)) (node (lf 3326211) (lf 8560181070686570725444) (lf 3326211) (lf 3326211))) (node (node (lf 1324087980348211239) (lf 981901277469032476) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127007486173319) (lf 1157516373094875148) (lf 127007486173319) (lf 127007486173319)) (node (lf 1892551) (lf 9076689873965052117004) (lf 1892551) (lf 1892551)) (lf 3506477))))) (node (node (node (node (node (lf 1106053) (lf 3277107) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 9371927859933582409756) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489704943750) (lf 111060069916684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 1126010966913269772) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270329483274) (lf 3178857) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11142112670088899641358) (lf 1135006073419169832) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8707854109071898132620) (lf 882795697723179044) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654084739278) (lf 7305604289999667413014) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 2261016) (lf 6862891436130552741904) (lf 2261016) (lf 2261016)) (node (lf 1107986675685179542) (lf 119860995981402) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804250415255) (lf 1126029660020228204) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827243630651) (lf 9224263834251578359834) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 981886983952629915) (lf 7896026202248525037592) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292319) (lf 9372026963314640552008) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 1062960571861532680) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 1062960575888064580) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335525) (lf 900818892124389406) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614661) (lf 891801246435426318) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835670185) (lf 9224047654872394416142) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 17043571204107) (lf 3506545) (lf 17043571204107) (lf 17043571204107)) (node (lf 7583703087) (lf 8043681228427855724584) (lf 7583703087) (lf 7583703087)) (node (lf 122609439694991) (lf 1157533967026012198) (lf 122609439694991) (lf 122609439694991)) (node (lf 24965513336) (lf 909818394260586518) (lf 24965513336) (lf 24965513336))) (node (node (lf 118208171532435) (lf 7895963147455695224848) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416524441) (lf 9297996782744185028662) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 7305550239107557474312) (lf 8120901657) (lf 8120901657)) (node (lf 1144052310303523002) (lf 9224119724561060380708) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 52228882915343) (lf 7379409283991684235292) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564833) (lf 9371927891819419615318) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 5682272791614206427148) (lf 17114587295) (lf 17114587295)) (node (lf 3490065) (lf 9224434995226674561094) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1188989886728896521) (lf 3457357) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8560118005452542083208) (lf 8043618172535514284062) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262138234951729288) (lf 882794047717539862) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930637) (lf 9076536752677232869390) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113810124972175) (lf 3187075) (lf 113810124972175) (lf 113810124972175)) (node (lf 2506806) (lf 7896026213243641315372) (lf 2506806) (lf 2506806)) (node (lf 14027432137) (lf 1062957275004371012) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672215) (lf 1062960572801056790) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 119309428007063) (lf 8043744265628499492880) (lf 119309428007063) (lf 119309428007063)) (node (lf 1126004373065261210) (lf 9298276005921082507318) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8255168603) (lf 7305604282303086018568) (lf 8255168603) (lf 8255168603)) (node (lf 14093889002893577273406) (lf 8707908128071660404772) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 270365) (lf 9297933718055750565916) (lf 270365) (lf 270365)) (node (lf 1613893) (lf 725156514947497992) (lf 1613893) (lf 1613893)) (node (lf 1810593) (lf 8707556834106585333772) (lf 1810593) (lf 1810593)) (lf 3244315))) (node (node (node (lf 7379454317793767399558) (lf 3490139) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879686285) (lf 8855419026968287068190) (lf 11879686285) (lf 11879686285)) (node (lf 114912724082885) (lf 882794047985975322) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 8560181040999756775438) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 82209907356971112272592904) (lf 3506559) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3691307031) (lf 8855337970971087274030) (lf 3691307031) (lf 3691307031)) (node (lf 1761367) (lf 127556906131560) (lf 1761367) (lf 1761367)) (node (lf 8121147449) (lf 7305658335394219212826) (lf 8121147449) (lf 8121147449))) (node (node (lf 50031738707979) (lf 954849992621932568) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091037) (lf 9150566947541339553850) (lf 16980091037) (lf 16980091037)) (node (lf 6241869901) (lf 909818393321062408) (lf 6241869901) (lf 6241869901)) (node (lf 2105585) (lf 1044946175365283878) (lf 2105585) (lf 2105585))) (node (node (lf 125906229469349) (lf 8043618171436002656284) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 1062938031873163272) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 9076545758776975998988) (lf 15638241477) (lf 15638241477)) (lf 3211559)))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 1035927981128999046) (lf 6862945487022662680606) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259987013) (lf 1044923633632083980) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 9076861010750892507148) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112710479126669) (lf 3359083) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702695) (lf 7896026211044618059816) (lf 11879702695) (lf 11879702695)) (node (lf 1504253957957607494) (lf 111061681578020) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 139653413453998) (lf 9076491721079005593622) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 47830836387863) (lf 6198817656675055681552) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 1135024765922148438) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 6124949611188743929864) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204713140467) (lf 1126010967852793882) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1946378253) (lf 7896107267041817853976) (lf 1946378253) (lf 1946378253)) (node (lf 17114325151) (lf 9298140910026889052236) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 9224416946743304585224) (lf 8523604047) (lf 8523604047)) (node (lf 3326217) (lf 9076843027138708570180) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289447) (lf 6863008537417445982238) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668906183) (lf 111060204920846) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150634525732254580904) (lf 7305604285601620901902) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 43432789811215) (lf 3309941) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288670225) (lf 963886879764824104) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 1157552658723962918) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69827109511255) (lf 9224119716864478986262) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 6715326495144419672198) (lf 900818891184865296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1531963) (lf 7896125297933001785398) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 9076437670186895654920) (lf 14564384921) (lf 14564384921)) (node (lf 8389615677) (lf 8707745998485074772004) (lf 8389615677) (lf 8389615677))) (node (node (lf 86441664369572614550765582) (lf 7895918118056491204636) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548449) (lf 9298239996915272777818) (lf 1548449) (lf 1548449)) (node (lf 761937) (lf 7305586270103599759372) (lf 761937) (lf 761937)) (node (lf 3293461) (lf 1126027463748436072) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110511187370119) (lf 3162451) (lf 110511187370119) (lf 110511187370119)) (node (lf 12483674284) (lf 9371783745845017919518) (lf 12483674284) (lf 12483674284)) (node (lf 981897982156300482) (lf 141300801388566) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13429788193594314408012) (lf 909818393723715598) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 113811198828687) (lf 3375485) (lf 113811198828687) (lf 113811198828687)) (node (lf 103366442524836) (lf 1080980470345105452) (lf 103366442524836) (lf 103366442524836)) (node (lf 14027399313) (lf 111063962533921) (lf 14027399313) (lf 14027399313)) (node (lf 140204310421687) (lf 9076843001849941131286) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 972878685320454294) (lf 5829873772398985314328) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094009373) (lf 9298059835337991585850) (lf 4094009373) (lf 4094009373)) (node (lf 12765696389844770185242) (lf 9076491713382424199176) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 17114816703) (lf 9224480012531250675748) (lf 17114816703) (lf 17114816703))) (node (node (lf 1319069) (lf 900818891990171676) (lf 1319069) (lf 1319069)) (node (lf 21743894597) (lf 1157509775756574728) (lf 21743894597) (lf 21743894597)) (node (lf 2105553) (lf 7231862344203410636812) (lf 2105553) (lf 2105553)) (lf 3391773))) (node (node (node (lf 1812062219) (lf 3408225) (lf 1812062219) (lf 1812062219)) (node (lf 15906218149) (lf 8043564134837543878696) (lf 15906218149) (lf 15906218149)) (node (lf 130305886871749) (lf 111061480194074) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135039063399170220) (lf 1044946173754671118) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 79724190736521) (lf 878304192522305566) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 9371909855430677545006) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 135253487173665) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153058410315186392) (lf 9076545766473557393434) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10404369013426501148682) (lf 810740302104297496) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341883) (lf 9298239979323086733370) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 9224119709167897591816) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 8707908129171172032550) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682631073957) (lf 9371783744745506291740) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 179225630408775) (lf 1157562552315494408) (lf 179225630408775) (lf 179225630408775)) (node (lf 15369543845) (lf 8560172032700990390284) (lf 15369543845) (lf 15369543845)) (lf 3326247)))) (node (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 6862963501421172195358) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 1157562552583929868) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608430249) (lf 6051207674188580175886) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112711552835717) (lf 3178861) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226767) (lf 7600896320263237877800) (lf 12819226767) (lf 12819226767)) (node (lf 114912858300615) (lf 1157560355171254308) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225898279994892218925104) (lf 7305649325995941199894) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1252047977422454807) (lf 7895918111459421437968) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8120639513) (lf 1135039059573309552) (lf 8120639513) (lf 8120639513)) (node (lf 1108004270018969750) (lf 8559919828922833928200) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 140204578857179) (lf 9076861018447473901594) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 990895282853224602) (lf 8043744270026546003992) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1056831) (lf 1135024768069632086) (lf 1056831) (lf 1056831)) (node (lf 14967070927) (lf 6124958620587021942796) (lf 14967070927) (lf 14967070927)) (node (lf 3293453) (lf 1044946177512767558) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7305658333200028598407) (lf 3260743) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121808009) (lf 8855256897381701435422) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 1107974028549603342) (lf 114912455598217) (lf 114912455598217)) (node (lf 199019792793707) (lf 9076491716680959082510) (lf 199019792793707) (lf 199019792793707))) (node (node (lf 43433863536651) (lf 3277175) (lf 43433863536651) (lf 43433863536651)) (node (lf 11879702697) (lf 9150566937645734903848) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 1157560355305472038) (lf 5436448785) (lf 5436448785)) (node (lf 1684415537923154006) (lf 8707745990788493377558) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 7896026205551489900678) (lf 954863186224791568) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 67624193450011) (lf 963886880704348214) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885001) (lf 6124994647185017716744) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606910172) (lf 8560181053094384680996) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 122606218043535) (lf 9297870667660967264284) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105529) (lf 9298276037806919712880) (lf 2105529) (lf 2105529)) (node (lf 1827037) (lf 9076473701182937939980) (lf 1827037) (lf 1827037)) (node (lf 3293463) (lf 9076861061328427384936) (lf 3293463) (lf 3293463)))) (node (node (node (lf 110511187370117) (lf 3293523) (lf 110511187370117) (lf 110511187370117)) (node (lf 1523886) (lf 7896134291938117009438) (lf 1523886) (lf 1523886)) (node (lf 1679437) (lf 1107974029086474262) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 9224119712466432475150) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 927837191354318991) (lf 3473789) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 103366442524836) (lf 981883686490947630) (lf 103366442524836) (lf 103366442524836)) (node (lf 2768986) (lf 1044943976006484038) (lf 2768986) (lf 2768986)) (node (lf 9372063017957968363702) (lf 7231862351899992031258) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 32437673631771) (lf 7895909108658213191704) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 8043708259921224646714) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 7305649318299359805448) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105473) (lf 8707745999584586399782) (lf 2105473) (lf 2105473))) (node (node (lf 160531650773029) (lf 1135006072613863452) (lf 160531650773029) (lf 160531650773029)) (node (lf 125908377215173) (lf 882794046778015752) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 8707601870102859120652) (lf 1892581) (lf 1892581)) (lf 3490079))) (node (node (node (lf 42333143932939) (lf 3514795) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318390243469) (lf 819754099502661672) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 1157552657918656538) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175128751) (lf 8707908115977032499214) (lf 16175128751) (lf 16175128751))) (node (node (lf 7674566190327676371080) (lf 5829855753602429288464) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802102669463) (lf 963870387895713846) (lf 135802102669463) (lf 135802102669463)) (node (lf 7986667591) (lf 137452510461985) (lf 7986667591) (lf 7986667591)) (node (lf 2056315) (lf 8560172040397571784730) (lf 2056315) (lf 2056315))) (node (node (lf 120407060603027) (lf 7895963151853741735960) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228243487) (lf 9298086864632337252424) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 8707745983091911983112) (lf 16980353243) (lf 16980353243)) (node (lf 3285391) (lf 9224434977634488516646) (lf 3285391) (lf 3285391))) (node (node (lf 1368103) (lf 8043699236229295472668) (lf 1368103) (lf 1368103)) (node (lf 113812943986823) (lf 738678858970333196) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257863) (lf 909835985775804428) (lf 15638257863) (lf 15638257863)) (lf 3391789)))) (node (node (node (node (lf 13221798021) (lf 3473729) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 7895990176750040891422) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 747686058359308302) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 909809597630562318) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 918828891648401540) (lf 3408241) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819226791) (lf 9297996775047603634216) (lf 12819226791) (lf 12819226791)) (node (lf 122609439695047) (lf 1157532867514368038) (lf 122609439695047) (lf 122609439695047)) (node (lf 16174948529) (lf 9076536757075279380502) (lf 16174948529) (lf 16174948529))) (node (node (lf 100615582834835) (lf 6862945479326081286160) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622839) (lf 7379535399074901999670) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 5534662808028219293704) (lf 5973401673) (lf 5973401673)) (node (lf 1144052860663513306) (lf 909818395200110628) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 17044242358287) (lf 6420178592157042720796) (lf 17044242358287) (lf 17044242358287)) (node (lf 96718788214909369626001440) (lf 1135039061720793200) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587351) (lf 8559928838321111941132) (lf 17114587351) (lf 17114587351)) (node (lf 3326223) (lf 8707908146763358076998) (lf 3326223) (lf 3326223)))) (node (node (node (lf 40134926016521) (lf 3457353) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160329) (lf 7527109338470707314718) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906121) (lf 725164212468531222) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722712109) (lf 7305649321597894688782) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9961593105863934074890) (lf 3424633) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 11879686289) (lf 9372026945722454507560) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 111063829061700) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672243) (lf 8560181045397803286550) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 3825410071) (lf 7527172381168909221904) (lf 3825410071) (lf 3825410071)) (node (lf 16845873339) (lf 9150548930943806783542) (lf 16845873339) (lf 16845873339)) (node (lf 1794139) (lf 9224047651573859532808) (lf 1794139) (lf 1794139)) (node (lf 1153060608667254972) (lf 1044946175231066148) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 8191210140627843104910) (lf 8043537106642709839900) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445588753034933305504) (lf 88520216551438) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 7231817308207136849932) (lf 1826977) (lf 1826977)) (lf 3424537))) (node (node (node (lf 6198790635083801870468) (lf 3359067) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59927477723149) (lf 1080980469405581342) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928551661581) (lf 738678859909857306) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 8707745986390446866446) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 26939175854089) (lf 3383707) (lf 26939175854089) (lf 26939175854089)) (node (lf 7986421815) (lf 9150404811357684154414) (lf 7986421815) (lf 7986421815)) (node (lf 14765719765) (lf 1107994370789785670) (lf 14765719765) (lf 14765719765)) (node (lf 9372058511608756486326) (lf 8707601877799440515098) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 50031738724379) (lf 810734804546076696) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058205) (lf 8043744288718243676218) (lf 12685058205) (lf 12685058205)) (node (lf 1126021967399051418) (lf 9076536749378697986056) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 1056881) (lf 8560181054193896308774) (lf 1056881) (lf 1056881))) (node (node (lf 99517413531813) (lf 9150404801462079504412) (lf 99517413531813) (lf 99517413531813)) (node (lf 7822338331541218279556) (lf 111061480046600) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 7305658327697637818380) (lf 1892547) (lf 1892547)) (lf 3260709))) (node (node (node (lf 42334217707533) (lf 3228003) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739076749) (lf 116560313516072) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 1125988427864424474) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114652879) (lf 9224434964440348983310) (lf 17114652879) (lf 17114652879))) (node (node (lf 10403111059) (lf 7526956208386795044880) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 1117002670831239240) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 1062977066213671016) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727732002907) (lf 909835986715328538) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 120409073901723) (lf 116560313384984) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 8855419050058031251528) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 8560181037701221892104) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 8707755023276515573828) (lf 3350935) (lf 3350935))) (node (node (lf 161631296618535) (lf 8043744272225569259548) (lf 161631296618535) (lf 161631296618535)) (node (lf 8486466157489772093634) (lf 882794047046451212) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892519) (lf 9224263826554996965388) (lf 1892519) (lf 1892519)) (lf 3522861))))) (node (node (node (node (node (lf 1204357) (lf 3309875) (lf 1204357) (lf 1204357)) (node (lf 819750800968704134) (lf 6420223629252828135454) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1646665) (lf 111061480079372) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 8707908114877520871436) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797121271134789642) (lf 3211625) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11879702695) (lf 1144013272673927208) (lf 11879702695) (lf 11879702695)) (node (lf 8707854107422429315212) (lf 1157532867380150308) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654084739246) (lf 909811797190721558) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 2261020) (lf 7379400270195359711248) (lf 2261020) (lf 2261020)) (node (lf 9076653869361651826838) (lf 131955623886960) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 1157562559026380908) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243499579) (lf 1044946174559977498) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 981886983818403986) (lf 9150404799263056248856) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325175) (lf 9298276015816687157320) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 1107996568135319560) (lf 8523604059) (lf 8523604059)) (node (lf 3178761) (lf 1107996572161851460) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 116560313434142) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125765) (lf 1157533965415399438) (lf 119310502125765) (lf 119310502125765)) (node (lf 9150666052579048063176) (lf 6051225688587089690638) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 25839664226315) (lf 3539313) (lf 25839664226315) (lf 25839664226315)) (node (lf 3288703017) (lf 9298059825442386935848) (lf 3288703017) (lf 3288703017)) (node (lf 13893197967) (lf 111061815795750) (lf 13893197967) (lf 13893197967)) (node (lf 3047544) (lf 8560036930209727168534) (lf 3047544) (lf 3047544))) (node (node (lf 118209782145171) (lf 8043537100045640073232) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622825) (lf 7896107283534492270646) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 909805199181332488) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 7305793448880598712356) (lf 2072701) (lf 2072701))) (node (node (lf 52231030431771) (lf 7526983236581629083676) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105535) (lf 9150666042126304673878) (lf 2105535) (lf 2105535)) (node (lf 778333) (lf 6051207673089068548108) (lf 778333) (lf 778333)) (node (lf 3522833) (lf 9224480031222948347974) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1188989886728962057) (lf 3490125) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8560118009301034123400) (lf 8855274911780210950174) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769480) (lf 891801246972297238) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930605) (lf 9224110705267177717774) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198713999) (lf 3219847) (lf 113811198713999) (lf 113811198713999)) (node (lf 2506810) (lf 9150404810258172526636) (lf 2506810) (lf 2506810)) (node (lf 16174948557) (lf 1107993271278157892) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672183) (lf 1107996569074843670) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 119309428007049) (lf 9150548910053085855760) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094124077) (lf 8043681238323460374586) (lf 4094124077) (lf 4094124077)) (node (lf 6376087579) (lf 909811796251197448) (lf 6376087579) (lf 6376087579)) (node (lf 14093889002893308837950) (lf 9076843009546522525732) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 270361) (lf 6862972507520915324956) (lf 270361) (lf 270361)) (node (lf 178125984563269) (lf 725157614459142152) (lf 178125984563269) (lf 178125984563269)) (node (lf 1777873) (lf 9076491715581447454732) (lf 1777873) (lf 1777873)) (lf 3277083))) (node (node (node (lf 7379454317793767399556) (lf 3539291) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15906250925) (lf 9150566932148176764958) (lf 15906250925) (lf 15906250925)) (node (lf 130306155323595) (lf 891801247240732698) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135039063399366860) (lf 8707754993589701623822) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 82209907429036952849072140) (lf 3539327) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7986405415) (lf 9150485876150976970798) (lf 7986405415) (lf 7986405415)) (node (lf 5973401671) (lf 141302815080552) (lf 5973401671) (lf 5973401671)) (node (lf 113643749955258445145505848) (lf 909818394529021978) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10404224882845128286218) (lf 7895918115857467949080) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228341815) (lf 9298140900131284402234) (lf 4228341815) (lf 4228341815)) (node (lf 8389369947) (lf 8560036922513145774088) (lf 8389369947) (lf 8389369947)) (node (lf 3162371) (lf 1062960573874798630) (lf 3162371) (lf 3162371))) (node (node (lf 125906229502117) (lf 8855274910680699322396) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 1107974028146950152) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241445) (lf 9224119711366920847372) (lf 15638241445) (lf 15638241445)) (lf 3227943)))) (node (node (node (node (lf 1597587) (lf 3440955) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 7379454321087469649950) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 40136939708425) (lf 1062938032141598732) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621361844068098088) (lf 9224434963340837355532) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 112711552868493) (lf 3391851) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 8855256902879259574312) (lf 12819226791) (lf 12819226791)) (node (lf 12322848423588720590862) (lf 141300801503268) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1974385) (lf 9224065673668950442006) (lf 1974385) (lf 1974385))) (node (node (lf 47832447000599) (lf 6715326490739862650896) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639543) (lf 1080983769416859738) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568621101254) (lf 7231754255613330292744) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204713140411) (lf 8707908122574102265882) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 6241361947) (lf 954876380901392408) (lf 6241361947) (lf 6241361947)) (node (lf 516157) (lf 981902380738756694) (lf 516157) (lf 516157)) (node (lf 6375989279) (lf 9224434961141814099976) (lf 6375989279) (lf 6375989279)) (node (lf 3178765) (lf 9224416979728653418564) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 7379517371482252951582) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502125705) (lf 141300801323022) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150666052579047833768) (lf 909811796653850638) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 43433863553039) (lf 3342709) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703081) (lf 8855401018067335692328) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 1062940782329954342) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511223) (lf 7305793441184017317910) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7895918115861830975622) (lf 116560313319440) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094124059) (lf 9150503894947532996662) (lf 4094124059) (lf 4094124059)) (node (lf 14564368585) (lf 9224011622776840503304) (lf 14564368585) (lf 14564368585)) (node (lf 8389500989) (lf 9076680879959936892964) (lf 8389500989) (lf 8389500989))) (node (node (lf 87421577519247) (lf 8043492070646436053020) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105533) (lf 9298276025712291807322) (lf 2105533) (lf 2105533)) (node (lf 1056857) (lf 909809597496344588) (lf 1056857) (lf 1056857)) (node (lf 3326229) (lf 1108015264262176876) (lf 3326229) (lf 3326229)))) (node (node (node (lf 84122371432581) (lf 3195219) (lf 84122371432581) (lf 84122371432581)) (node (lf 12483674284) (lf 7896107270340352737310) (lf 12483674284) (lf 12483674284)) (node (lf 113263389532354) (lf 1044923634303172630) (lf 113263389532354) (lf 113263389532354)) (node (lf 13429734148749316948012) (lf 8560036925811680657422) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 783713206245908614) (lf 3391869) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12617973941) (lf 9150548925446248644652) (lf 12617973941) (lf 12617973941)) (node (lf 16174948497) (lf 111063963279430) (lf 16174948497) (lf 16174948497)) (node (lf 135805995245751) (lf 9224416954439885979670) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 972878685320454280) (lf 6198808653873847435288) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107757) (lf 9371846811632964010042) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139083) (lf 9224065665972369047560) (lf 138003542139083) (lf 138003542139083)) (node (lf 17114783967) (lf 7305793449980110340134) (lf 17114783967) (lf 17114783967))) (node (node (lf 1319065) (lf 918833290499686428) (lf 1319065) (lf 1319065)) (node (lf 117111747322053) (lf 738678858701897736) (lf 117111747322053) (lf 117111747322053)) (node (lf 1712289) (lf 7305649320498383061004) (lf 1712289) (lf 1712289)) (lf 3490077))) (node (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 12684992653) (lf 8855220874082240544808) (lf 12684992653) (lf 12684992653)) (node (lf 112713566560397) (lf 111061010227226) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413527748780) (lf 1062960572264185870) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 97316510998665) (lf 14228676788) (lf 97316510998665) (lf 97316510998665)) (node (lf 93696104730989123407757334) (lf 9150666020136072118318) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6376054855) (lf 135253487526006) (lf 6376054855) (lf 6376054855)) (node (lf 1153058410315055288) (lf 9224119719063502241818) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 102815008792731) (lf 6715371531134182948888) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309039) (lf 9298276008120105762874) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 7305793433487435923464) (lf 8389369885) (lf 8389369885)) (node (lf 3227907) (lf 9076843010646034153510) (lf 3227907) (lf 3227907))) (node (node (lf 1026915284316102788) (lf 7527172387765978988572) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 179226167279687) (lf 725157614727577612) (lf 179226167279687) (lf 179226167279687)) (node (lf 1062977070777794724) (lf 8707745985290935238668) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3424553)))) (node (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 7895981169550786134046) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 725162012908371982) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 6124994650483552600078) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552966797) (lf 3244397) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564847) (lf 8043618178033072422952) (lf 1564847) (lf 1564847)) (node (lf 14027448523) (lf 1125990077601628196) (lf 14027448523) (lf 14027448523)) (node (lf 16175177961) (lf 909817294748942358) (lf 16175177961) (lf 16175177961))) (node (node (lf 1252047979033067543) (lf 8043492064049366286352) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639157) (lf 1144046258828066928) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061472918) (lf 8707493781512778776584) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204578857147) (lf 9224480007033692536858) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 8117414157133615939724) (lf 9150548914451132366872) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 499761) (lf 1144031967324389462) (lf 499761) (lf 499761)) (node (lf 17114587355) (lf 7231763265011608305676) (lf 17114587355) (lf 17114587355)) (node (lf 3326221) (lf 1062960576022282310) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3293511) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 9150404802561591132190) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 1157560353694859278) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 9224065669270903930894) (lf 1941613) (lf 1941613))) (node (node (lf 43433863667727) (lf 3309943) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702673) (lf 9298140890235679752232) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 1125991177113255974) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537923153974) (lf 9076680872263355498518) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 7896026205551422750854) (lf 7896026197850478526480) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8254873627) (lf 1144030865799495734) (lf 8254873627) (lf 8254873627)) (node (lf 14564270233) (lf 7231799291609604079624) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606910140) (lf 8707755005684329529380) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 7010483411371519295630) (lf 9371657643955939688476) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1450145) (lf 9372081028500401651824) (lf 1450145) (lf 1450145)) (node (lf 1827033) (lf 9224047653772882788364) (lf 1827033) (lf 1827033)) (lf 3326231))) (node (node (node (lf 110512261111941) (lf 3342675) (lf 110512261111941) (lf 110512261111941)) (node (lf 1417261) (lf 8043708244528061857822) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 1157560354231730198) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823917) (lf 7305793436785970806798) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927837191354310790) (lf 3506557) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1499191) (lf 1135006073821823022) (lf 1499191) (lf 1499191)) (node (lf 22683533398) (lf 1157552660871446598) (lf 22683533398) (lf 22683533398)) (node (lf 9372063017957968232630) (lf 7305649328194964455450) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 50029859676187) (lf 8043483061248158040088) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107357) (lf 9150512904345811009594) (lf 12685107357) (lf 12685107357)) (node (lf 138003407790235) (lf 909817293809418248) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056895) (lf 9076680881059448520742) (lf 1056895) (lf 1056895))) (node (node (lf 160531650773029) (lf 6863008536317934354460) (lf 160531650773029) (lf 160531650773029)) (node (lf 125907571875973) (lf 891801246032773128) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990885) (lf 9076536751577721241612) (lf 1990885) (lf 1990885)) (lf 3178789))) (node (node (node (lf 42334217674763) (lf 3539297) (lf 42334217674763) (lf 42334217674763)) (node (lf 130304007577765) (lf 900818892795478056) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 1062938033081122842) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114734799) (lf 9076842997451894620174) (lf 17114734799) (lf 17114734799))) (node (node (lf 7674638256168252850316) (lf 6198790635077291409424) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015642742935) (lf 116560716267578) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839052823) (lf 137452510781562) (lf 5839052823) (lf 5839052823)) (node (lf 69827377979499) (lf 8707745992987516633114) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 120409073885339) (lf 7895990173451506008088) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341871) (lf 1144030867007455304) (lf 8523341871) (lf 8523341871)) (node (lf 14832853149) (lf 9076680864566774104072) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 9224480013630762303526) (lf 3293443) (lf 3293443))) (node (node (lf 30239724216359) (lf 8043708243428550230044) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 1157515273583230988) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 8560181039900245147660) (lf 15638257831) (lf 15638257831)) (lf 3440941)))) (node (node (node (node (lf 882795696314450053) (lf 3506497) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 89464347826477860678582280) (lf 8043564129339985739806) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57730333745161) (lf 1157516373229092878) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803273) (lf 8559964868217642598414) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918828892453732493) (lf 3441009) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11745419407) (lf 9371783751342576058408) (lf 11745419407) (lf 11745419407)) (node (lf 13893198023) (lf 891803990382395425) (lf 13893198023) (lf 13893198023)) (node (lf 9445818463007429755056) (lf 9224110709665224228886) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 118207768879251) (lf 7379454313390888255504) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622761) (lf 7896044233139708969014) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 6051171642093026263048) (lf 8120901719) (lf 8120901719)) (node (lf 1144052860663513274) (lf 8560036937906308562980) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 34636696870935) (lf 810734804814512156) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564861) (lf 1135043459767304312) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 8707502790911056789516) (lf 14967038111) (lf 14967038111)) (node (lf 3375377) (lf 9076843028238220197958) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40134926082057) (lf 3490121) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 7600896314765679738910) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769540) (lf 738678859641421846) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792478797) (lf 909817294212071438) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9961593105864873598986) (lf 3449251) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16174686381) (lf 9298275998224501112872) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 141300801765444) (lf 14027448521) (lf 14027448521)) (node (lf 136905775538391) (lf 8707754997987748134934) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 84628054252200188107210760) (lf 954873081829589008) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325083) (lf 9298122883533751631926) (lf 12819325083) (lf 12819325083)) (node (lf 8255152219) (lf 6051225685288554807304) (lf 8255152219) (lf 8255152219)) (node (lf 2089087) (lf 1062960573740580900) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843072142) (lf 6862963500321660567580) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1614019) (lf 141300532297761) (lf 1614019) (lf 1614019)) (node (lf 1810649) (lf 7305604284502109274124) (lf 1810649) (lf 1810649)) (lf 3473689))) (node (node (node (lf 7379382255801213173892) (lf 3391835) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532865974057410572) (lf 8043744273325080887326) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 12249124504285802504260) (lf 1157515274522755098) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 139104127590605) (lf 9076680867865308987406) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 26939175837705) (lf 3408255) (lf 26939175837705) (lf 26939175837705)) (node (lf 4228309031) (lf 8043618181331607306286) (lf 4228309031) (lf 4228309031)) (node (lf 14497259716) (lf 1157560357452955718) (lf 14497259716) (lf 14497259716)) (node (lf 2039929) (lf 9076536759274302636058) (lf 2039929) (lf 2039929))) (node (node (lf 32437673615371) (lf 6715326495137909162008) (lf 32437673615371) (lf 32437673615371)) (node (lf 16980091061) (lf 9298122885732774887482) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029609626) (lf 9224110701968642834440) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105599) (lf 8707755006783841157158) (lf 2105599) (lf 2105599))) (node (node (lf 95119098552453) (lf 7379535384781250838556) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412634141899923931268) (lf 111059802267656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 909818393589497868) (lf 1990851) (lf 1990851)) (lf 3309861))) (node (node (node (lf 42334217805837) (lf 3260771) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 981883686088294440) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 1157562553523453978) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114652847) (lf 6051225692985136201750) (lf 17114652847) (lf 17114652847))) (node (node (lf 10335994003) (lf 954846693550129168) (lf 10335994003) (lf 10335994003)) (node (lf 855785096552431766) (lf 116561924227148) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 103367511432038939215052822) (lf 1157560359734657128) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732002875) (lf 8560181047596826542106) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 120409073868947) (lf 963869286505037848) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325087) (lf 9298140907827865796680) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 8707754990291166740488) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 9076689904751377694788) (lf 3449251) (lf 3449251))) (node (node (lf 161631833489447) (lf 8855419025868775440412) (lf 161631833489447) (lf 161631833489447)) (node (lf 7896134315035445444742) (lf 1157532865769537548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781959) (lf 1044946173620453388) (lf 16577781959) (lf 16577781959)) (lf 3506479))))) (node (node (node (node (node (lf 1597573) (lf 3326259) (lf 1597573) (lf 1597573)) (node (lf 1035927981531660455) (lf 810740302506950686) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 44535120453701) (lf 111060070703116) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642281) (lf 9076842996352382992396) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95117487743109) (lf 3309929) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702671) (lf 7379517376979811090472) (lf 11879702671) (lf 11879702671)) (node (lf 8707854109071898083468) (lf 891802896977936420) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131956832059566) (lf 8559982887014198624278) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 1237015) (lf 954848892573417488) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 138552693653628) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122609976533143) (lf 1157562559697469558) (lf 122609976533143) (lf 122609976533143)) (node (lf 67627146502203) (lf 1062960573069492250) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 981886983952621714) (lf 8043618169236979400728) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819226783) (lf 9372062992111659581512) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 1126010966644834312) (lf 6376087583) (lf 6376087583)) (node (lf 3211529) (lf 1126010970671366212) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402149) (lf 963869286907691038) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 111060204134414) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063144) (lf 6125012664882062114830) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 43431850270731) (lf 3178869) (lf 43431850270731) (lf 43431850270731)) (node (lf 3288702993) (lf 9371846801737359360040) (lf 3288702993) (lf 3288702993)) (node (lf 14966972615) (lf 141300801519654) (lf 14966972615) (lf 14966972615)) (node (lf 3047548) (lf 8707610882799672016918) (lf 3047548) (lf 3047548))) (node (node (lf 118209782210711) (lf 9297915697060171284496) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622809) (lf 8855337975369133785142) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 8559928836122088685576) (lf 14564384969) (lf 14564384969)) (node (lf 8389615725) (lf 909834887874773028) (lf 8389615725) (lf 8389615725))) (node (node (lf 86441664369572614550798358) (lf 7600770212876601507868) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548473) (lf 9298276023513268551766) (lf 1548473) (lf 1548473)) (node (lf 778329) (lf 6124994649384040972300) (lf 778329) (lf 778329)) (node (lf 3178773) (lf 1062977068965134440) (lf 3178773) (lf 3178773)))) (node (node (node (lf 92918464454791) (lf 3359055) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560118009301034107016) (lf 9150422816960100646942) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 1157533965952270358) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722466349) (lf 7231871352502177021966) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124955783) (lf 3244411) (lf 113810124955783) (lf 113810124955783)) (node (lf 20535787574) (lf 8043618180232095678508) (lf 20535787574) (lf 20535787574)) (node (lf 14027432081) (lf 1157560357318737988) (lf 14027432081) (lf 14027432081)) (node (lf 136905775308983) (lf 1126010967584358422) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 828750302635278472) (lf 9298122862643030704144) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124061) (lf 8855337977568157040698) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195803) (lf 8559982879317617229832) (lf 67626341195803) (lf 67626341195803)) (node (lf 17114816759) (lf 9224416962136467374116) (lf 17114816759) (lf 17114816759))) (node (node (lf 270353) (lf 8043564128240474112028) (lf 270353) (lf 270353)) (node (lf 178125984563269) (lf 725162012505718792) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105561) (lf 9224065668171392303116) (lf 2105561) (lf 2105561)) (lf 3293467))) (node (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 12684992677) (lf 9298140884738121613342) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082829) (lf 1157533966220705818) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399366828) (lf 9076689875064563744782) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 82209907429036952849072136) (lf 878288799225069596) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7986405399) (lf 8855401021365870575662) (lf 7986405399) (lf 7986405399)) (node (lf 7986683991) (lf 129755929124972) (lf 7986683991) (lf 7986683991)) (node (lf 136905775456473) (lf 8560036932408750424090) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10404368998033204142090) (lf 8043492068447412797464) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228341807) (lf 9371927876426256826426) (lf 4228341807) (lf 4228341807)) (node (lf 6241869853) (lf 8707610875103090622472) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 1107996570148585510) (lf 3187075) (lf 3187075))) (node (node (lf 125905692565637) (lf 9150422815860589019164) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468220762757857351) (lf 1157560353292206088) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15906676933) (lf 7305793435686459179020) (lf 15906676933) (lf 15906676933)) (lf 3260711)))) (node (node (node (node (lf 106662426886276) (lf 3506491) (lf 106662426886276) (lf 106662426886276)) (node (lf 1384489) (lf 7895963155152276619294) (lf 1384489) (lf 1384489)) (node (lf 57729796874311) (lf 1107974028415385612) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621357445551554600) (lf 9224479999337111142412) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 95118293049477) (lf 3457387) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745419407) (lf 9150404808059149271080) (lf 11745419407) (lf 11745419407)) (node (lf 1504253957957607438) (lf 1044925284308811812) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 13577380161132188794928) (lf 6125057705276382412822) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 47832447049751) (lf 6862900443329807499280) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825541145) (lf 1117012566435889242) (lf 3825541145) (lf 3825541145)) (node (lf 999917878962077846) (lf 7305541231908302716936) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 139105067229371) (lf 9076843004048964386842) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 85837127663781805736280076) (lf 7896134288639582126104) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516153) (lf 1080981572541087830) (lf 516153) (lf 516153)) (node (lf 8523603999) (lf 5534662810227242549260) (lf 8523603999) (lf 8523603999)) (node (lf 3195149) (lf 9076861041537218084932) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160359) (lf 7896026205547059920926) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147913) (lf 1044923633766301710) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052578913616040) (lf 8559982882616152113166) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 25840603750411) (lf 3211639) (lf 25840603750411) (lf 25840603750411)) (node (lf 7583703057) (lf 9150548923247225389096) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 1157554857747251238) (lf 5436465169) (lf 5436465169)) (node (lf 66528440148023) (lf 909834886935248918) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7896026205551489900690) (lf 7379517363785671557136) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8254890043) (lf 7896134305132256542774) (lf 8254890043) (lf 8254890043)) (node (lf 16711885013) (lf 5682272789415183171592) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672121417788) (lf 9224254832549881741348) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122606218076311) (lf 8855148809891132719132) (lf 122606218076311) (lf 122606218076311)) (node (lf 1515697) (lf 9372063002007264231514) (lf 1515697) (lf 1515697)) (node (lf 1056849) (lf 8559964867118130970636) (lf 1056849) (lf 1056849)) (node (lf 3211543) (lf 1126029662771691628) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110510650499205) (lf 3227987) (lf 110510650499205) (lf 110510650499205)) (node (lf 1425580) (lf 8043681222930297585694) (lf 1425580) (lf 1425580)) (node (lf 119860459299010) (lf 1157552657650221078) (lf 119860459299010) (lf 119860459299010)) (node (lf 13429788191944845393964) (lf 8707610878401625505806) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 927828394321764486) (lf 3416479) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12349513892) (lf 9298140892434703007788) (lf 12349513892) (lf 12349513892)) (node (lf 22683533398) (lf 111063963017286) (lf 22683533398) (lf 22683533398)) (node (lf 140204310192311) (lf 9076861016248450646038) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269787) (lf 6715317487938654404632) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 8043699252721969889338) (lf 8389107741) (lf 8389107741)) (node (lf 121510733373595) (lf 6125057697579801018376) (lf 121510733373595) (lf 121510733373595)) (node (lf 17114783935) (lf 909834888008990758) (lf 17114783935) (lf 17114783935))) (node (node (lf 1319057) (lf 116560313417756) (lf 1319057) (lf 1319057)) (node (lf 125907840344261) (lf 747686057956655112) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445732885817342951584) (lf 909817294077853708) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522845))) (node (node (node (lf 15944059559947) (lf 3473761) (lf 15944059559947) (lf 15944059559947)) (node (lf 15906349229) (lf 9297942731852075089960) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629963) (lf 141300801421338) (lf 130306960629963) (lf 130306960629963)) (node (lf 17114734823) (lf 1107996568537972750) (lf 17114734823) (lf 17114734823))) (node (node (lf 114908697043081) (lf 116561655914568) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107859607) (lf 9372062977818008420398) (lf 101717107859607) (lf 101717107859607)) (node (lf 7986733143) (lf 135253487263862) (lf 7986733143) (lf 7986733143)) (node (lf 9445854497302006923448) (lf 7305793443383040573466) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120407194837147) (lf 7379454317788934766616) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309023) (lf 9372062984415078187066) (lf 4228309023) (lf 4228309023)) (node (lf 14832853205) (lf 909834885995724808) (lf 14832853205) (lf 14832853205)) (node (lf 3252619) (lf 9224416963235979001894) (lf 3252619) (lf 3252619))) (node (node (lf 1026919682362613892) (lf 8043681221830785957916) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 179226167328839) (lf 725162012774154252) (lf 179226167328839) (lf 179226167328839)) (node (lf 1908967) (lf 9076680866765797359628) (lf 1908967) (lf 1908967)) (lf 3506473)))) (node (node (node (node (lf 11074117765) (lf 3408193) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 8043555122140730982430) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 725164211931660302) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835899593) (lf 7231799294908138962958) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 774704907479523460) (lf 3342701) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1433743) (lf 8855274917277769089064) (lf 1433743) (lf 1433743)) (node (lf 114912858300559) (lf 1157562554194542628) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175145169) (lf 8560027923010472411158) (lf 16175145169) (lf 16175145169))) (node (node (lf 1252047979033116695) (lf 810740301567426576) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639145) (lf 1135043457619820664) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553853078) (lf 9076428662987640897544) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204578660539) (lf 7231871364596804927524) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 990895282853224588) (lf 6198817663272125448220) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 466993) (lf 1080983771564343386) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 7305550241306580729868) (lf 14967070879) (lf 14967070879)) (node (lf 3211535) (lf 1107996572296069190) (lf 3211535) (lf 3211535)))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521160357) (lf 9297978755151535980574) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 1125988427059118094) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930667) (lf 6125057700878335901710) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9961448981879765196810) (lf 3342711) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16174686383) (lf 9371927866530652176424) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 1157562554328760358) (lf 5436416017) (lf 5436416017)) (node (lf 1684412239320891446) (lf 9224254824853300346902) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1253401) (lf 9150404794865009737744) (lf 1253401) (lf 1253401)) (node (lf 11585104751533025091610) (lf 8043744286519220420662) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711884953) (lf 8559964864919107715080) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606779068) (lf 9076689887159191650340) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8191075032088930599054) (lf 6862945485923151052828) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105521) (lf 88519813898248) (lf 2105521) (lf 2105521)) (node (lf 1827025) (lf 6051225687487578062860) (lf 1827025) (lf 1827025)) (lf 3375385))) (node (node (node (lf 110512261177481) (lf 3359063) (lf 110512261177481) (lf 110512261177481)) (node (lf 59927477723173) (lf 963886879093735454) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535388872717) (lf 1125988427595989014) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091597) (lf 909834886398377998) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1187857) (lf 3539325) (lf 1187857) (lf 1187857)) (node (lf 3825655847) (lf 1144013273076580398) (lf 3825655847) (lf 3825655847)) (node (lf 120960776315076) (lf 1062958374515998790) (lf 120960776315076) (lf 120960776315076)) (node (lf 9150697582724241866934) (lf 909817295017377818) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 32437539397643) (lf 6198817661073102192664) (lf 32437539397643) (lf 32437539397643)) (node (lf 16980091067) (lf 963886880972783674) (lf 16980091067) (lf 16980091067)) (node (lf 1126021967399051466) (lf 8560027915313891016712) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1056893) (lf 9224254833649393369126) (lf 1056893) (lf 1056893))) (node (node (lf 19596116005) (lf 7896026204447548293148) (lf 19596116005) (lf 19596116005)) (node (lf 125908377247941) (lf 1157533965012746248) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 9224110704167666089996) (lf 1876163) (lf 1876163)) (lf 3195173))) (node (node (node (lf 24740957921293) (lf 3162467) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460010125) (lf 918833291304992808) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 1107974029354909722) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114734767) (lf 9224416950041839468558) (lf 17114734767) (lf 17114734767))) (node (node (lf 7674638256168252850312) (lf 6715299469142098378768) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802505322663) (lf 981886985428484154) (lf 135802505322663) (lf 135802505322663)) (node (lf 7986667543) (lf 137452510519418) (lf 7986667543) (lf 7986667543)) (node (lf 69827377979483) (lf 9076680874462378754074) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 102815008776339) (lf 819754098428919832) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341855) (lf 8855401035659521736776) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 9224254817156718952456) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 909835989533900868) (lf 3318163) (lf 3318163))) (node (node (lf 1324087980348211239) (lf 963886878959517724) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 118211393151111) (lf 747686058225090572) (lf 118211393151111) (lf 118211393151111)) (node (lf 2023655) (lf 8707754992490189996044) (lf 2023655) (lf 2023655)) (lf 3457325)))) (node (node (node (node (lf 9597689991) (lf 3522881) (lf 9597689991) (lf 9597689991)) (node (lf 89464347826477860678565896) (lf 819754098831573022) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527527676485877768) (lf 882794047180668942) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803241) (lf 8707538820807587446798) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 918828892453707908) (lf 3457393) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819226767) (lf 954873083440201768) (lf 12819226767) (lf 12819226767)) (node (lf 113813078204559) (lf 891803996489564198) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846348531) (lf 7231871356900223533078) (lf 16846348531) (lf 16846348531))) (node (node (lf 118208171548823) (lf 7527028265980833103888) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622745) (lf 8043618185729653817398) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 6124958618387998687240) (lf 5973401625) (lf 5973401625)) (node (lf 1144052860663316666) (lf 8707610890496253411364) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 52228882915351) (lf 6715326497336932417564) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564857) (lf 1144050659022061688) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 9076437672385918910476) (lf 17114587343) (lf 17114587343)) (node (lf 3440913) (lf 9224416980828165046342) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1188972293469110281) (lf 3375437) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 8560118009301034123428) (lf 954865386187603998) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7969930299079227113608) (lf 747686058896179222) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792478765) (lf 8560027918612425900046) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96216999387271) (lf 3473785) (lf 96216999387271) (lf 96216999387271)) (node (lf 16174686377) (lf 9372062974519473537064) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 1044942876494856260) (lf 16174948559) (lf 16174948559)) (node (lf 136905775538359) (lf 9224263832052555104278) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 101715094462601) (lf 954875280852877328) (lf 101715094462601) (lf 101715094462601)) (node (lf 16845889723) (lf 9298140897932261146678) (lf 16845889723) (lf 16845889723)) (node (lf 6241869851) (lf 6125012661583527231496) (lf 6241869851) (lf 6241869851)) (node (lf 14093889002893577470046) (lf 1107996570014367780) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 1318945) (lf 954857689471877148) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 141303753916449) (lf 1630403) (lf 1630403)) (node (lf 1810641) (lf 909811796519632908) (lf 1810641) (lf 1810641)) (lf 3490073))) (node (node (node (lf 7379454313395251101828) (lf 3440987) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 90673421238059478307602444) (lf 9298122870339612098590) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124504285802504204) (lf 747686059164614682) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104127590573) (lf 9224254820455253835790) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44531361882121) (lf 3441023) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228309015) (lf 9297996778346138517550) (lf 4228309015) (lf 4228309015)) (node (lf 14765695172) (lf 1126008769299300422) (lf 14765695172) (lf 14765695172)) (node (lf 8121147497) (lf 9224110711864247484442) (lf 8121147497) (lf 8121147497))) (node (node (lf 50029859659787) (lf 6862900447727854010392) (lf 50029859659787) (lf 50029859659787)) (node (lf 12684992669) (lf 9371909862027747311674) (lf 12684992669) (lf 12684992669)) (node (lf 1126020867820175514) (lf 7231871349203642138632) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2105597) (lf 9076689888258703278118) (lf 2105597) (lf 2105597))) (node (node (lf 125905692598437) (lf 7600896313666168111132) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 141300801273864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 133056343867586) (lf 8560036924712169029644) (lf 133056343867586) (lf 133056343867586)) (lf 3326245))) (node (node (node (lf 9887652997286160605194) (lf 3309923) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1433647) (lf 1080962877890625576) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 747687708901818404) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15503843503) (lf 6125012669280108625942) (lf 15503843503) (lf 15503843503))) (node (node (lf 18522275864) (lf 7895891089861657165840) (lf 18522275864) (lf 18522275864)) (node (lf 1107989974287311014) (lf 1144026467618766924) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415303) (lf 1157562558757945448) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727731871803) (lf 8707755000186771390490) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 837756402579759250) (lf 981883685014552600) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325179) (lf 9371927884122838220872) (lf 17114325179) (lf 17114325179)) (node (lf 14832738461) (lf 9224263824355973709832) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 9224263857341322543172) (lf 3482023) (lf 3482023))) (node (node (lf 161631833538599) (lf 9150566931048665137180) (lf 161631833538599) (lf 161631833538599)) (node (lf 8486430125394151096454) (lf 891801246301208588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 1062960572129968140) (lf 16577781927) (lf 16577781927)) (lf 3162419))))))
set_option maxRecDepth 524288 in
private def p41647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c3f84b35966a171c2e084daa1f708e40f650f9805e003a87bc0fb001d43d612290f380621804878c291041943be7e8882ca1db0abc25c8692919b233c46650eb80a6003a874c7dd1053219c4144b358eba2cd23e0c7830f8141e602a800e917341e445c50e7878e208e2e8882321cb230c43b50e38b820ee41d68196a1c30eb41d28ffb0685214626a87718002214444c8770a1bf17dc34150dd8ec61d7c3ae86830bb21c7286dc5f908051e164618784a1b340140ff50598fd641641f650d785c6402a86ac02f0805434e3b1875f0cc9434630f86f093870ae40ed823c937b26f41a48345138526f64de834d13d1433e3ac851d0b0216c2201c3bf0805430626190c0a19b12f400790ab077a10fa865c3a50b7206ea864c171001d431e0e58192a18b16c43a0909f10d10d6e1ad81cb02e6064a85fc1cb0aea42fa861c1cb06aa0de41dd50c1879a10fa85fc5930b9d42f629684daa15b0ef425e8593216e42b42e784490a5a0f8234ec76309921a725fecbfb17fa0eea85dc5b90b760eea85cc7630d3942de2b7857107c142d622484aa902f205c1cd50ad897a42b42e750b3847a091c858c5f5041942be1de83dea14342841cd50ad884a12aa855c3bf07e6003a36ac6d50bb21b62854c69f0da1429e3c188749177080417e477d8efa22ea3e5c5b10f96233c43547f3919e1fca438c1cb0afe02540ca47818f0221c42d850a58b6a12aa422c8731089428e3fb88a111a5428640a909f91b623623d7c8c50f5d42760b5884f909e1f0e45887c2992f178c1ef4bf58c461bc25f9cbf517e60eea64acc95192e0eea84dc69f0bbd42660ed909786b20b2a84ac5f50bbd424e2f085de828f07340a341b5839206d2848c57d0e75423e0e481cd12ad42363a58684a05340a43d7508b8bf6177a844c1c906fa06d2843d0290fc520c605e9081106142162fc85dea10717dc2ef47e5817a1f94840c8b10f3141fe1e08450a0fb1d1c2fb86da9017236c40543fb877e0fea83dc7550e8941e646787caa0ef1d6c348839b113e228440d5075877a109c1fd507384d2025a42bc8db10ad211e46d88468eef214c35387771155224e4618892a0e340140fd506f90f21742836c7e70f6322643d8506b8b961704010800f002a00442434bb18a9240c25b8c3b7075a006c00c827c9533172c1dc83b7011a03d254bc75f0eba2dc437e87030e0e2ec2548c7630ec22a645488605152d2dc63af875d20d62d9c37d8b70a0d71c0437a8b64a08b41141f5506990ce20d2833c4e305aa04d23bdc7eb09aa1dec42a5065803e033a831cfdf0fc141863b687c2a0671d8c3b09032a0bf1dec3f5505d8fd6416e1f790598ef620da7fdc7610ebe1d747fd869f0bee415e38d871d0da21b4c29d832b20ab138c16a8ffe8ed71dac828c82f07dd3fee3b1875f0eba3fec2e985d50d0a1c7413f832b1fde4142829c8c50f2d41463ae87631ff6174c342829718f230d4035875f0eba175438d903d8a76400681e90009ff71d8c3af875d1ff61a0c34485d90bde09fc38e832b0492402c1728cfd208607ec827c7e30ed6411e40082c4a087083c10c821717ce324c00981eca0173fcc0ff4ffb8ec61d7c3ae848920861c7c38d832b0bb21774342827f052e3fec7f78cdd093a33c27f7c2e51fde3f927fdd04d20163f947fd9046a017171c2e08c79186a01ac67e8fc107d610142058413198e402c5f3504d8ec61d843128627080a083c1f5904b83f6411641a88670fd1410e24487630ec240e41e084a5093a1124821904518f230d40358fbd0ed620bc1f58405209233f42f78624a09310142058413198e2f9c00a83dca08b1d8c3af875d05ca411c3b58801058e0cac38e85d90d0a09fc0ff87e90eee20d48225047905e411627983eea08733746338c25200f0b9403590410656094c13f8773a00e07fc3b987e6a0833f9481fc803207b1dcc81dc771000140e62e090378b72156281ac015001d2d063b187610c12182c5a050338c12182c5d2503189e640be1f7902d89aa40ae4179029918a2132813c069204b0f2c3b3c8230ece1d963b280008fbf1dec3ef50238ec61d7c80150218782006423683e0a03f3f444254fc780d23f1a806c7630ebe40327e4c0011f9207623d3c8c30f4d05a6034818b02d1407616681eea03713cc7ff50198042003a80bc2c5202b3ff4269501390ce214a43ec87d0ba140462e884d310fb21f4807c89910a140361358666a0170054804c4db07bd401e40182c2a00b17443f188c510f1400e2358664a00321442694fff89aa0b1c7fec85310ce20127fdc8c510013fe610b81fc9fef0b947edc5d11fb60b1a7fac019001d3fce3f1876b10020b1a7f8c18b02093fbe0ff8fed9f7220027f5c2c310023fa63b587e303f93f9e1718c549fcb0b941634fe390fa17427f0c7ff1fbf230c3ea478d91861e327eec5d1058a3f6e43e8fd99132200a3b6c8b10ed92bbe3588aee9faf323410b8ce49983321410b8cc09fab00ac0074fd38eda00027e8c8c310453f3e0ff8fbf9f7e1f8a7e6c5d110fe1dd63bb877500013f2e0008fc98faa230c3b24fc7831602127e2c01f001d3f0e1f78fc1905e3efe3b58fbd8ed200027ddc87910f72314417476f8ede21ec2e84fb9918a1f8a7dbc7630eba0a443424b118ec61d843058609162112d625a82ad0c121a427dac3f10879) (q (ReplayFast.packedGroup 6 0x40ce2ec875f0eba1c6c1a0853b21c2328c8188cb2968f0cac1d683a5068603ec5738ae903bb176c1db83b3047e09140ee901895d30e941d982ff0b8e16e4286875f15da2a8467f9135168e1bdc59e4ae78bb6174c2e585c7087a1114559d02316e24062557c281009a02842dc83b9074a06f45b4827f04a60cac12783b305fe171c28685db0ec61d842e583b720662ce459d8a9901ea113c134853b047e2abc5a34ab18ec61d845738ae907de181c8254aa395622acc3028aa2955b13cc6514aa18ec22ab45505033926a02a45174aaf8c0e2a2a556c761155a40cc557404d8bf60132550caad16f2181c55050e583b21f562e890e50fa901362fc804ca2ef0cac1624ab78ec21d7458a8baf0c0e2ada59fc5c10b72155a591cb2322e61d7c59a8b230df22cfa5d5d17316460b946784b738ec61d7c58a8bab0df22d82026c5d90ebe1d74026871d06823fec60e875d0bb21d7c38e83411ff61d8c3ae82970d1212946534aa9955218245b94a6b8ec229aa881c01b03d941765b883dca0b70924333504596521742535ca6b14de29b25afd05d03fd2d7682281fe918f1d7c3ae88c722e62d7c37b8b5c97433ee441248c78ebe1d745d08b5a8edf1dbc463404d8bee0132828cce1223e319a80dcce118ce2ea62a48b2696f7122483f4ab18ec61d845bd8ba90c162ac2536c7630ec229b27f3d05b100d315619a8c72986b181c5a44b77804e461255fcd07196606a463c42a385ca06a619a900a809b0e941d982ff186a1d8c3ae85c70b720eb42f782970d12094c244832b0686053c02680fb02fa05dc28a8b69166a06a4140c28116ee3372140c4f3157d06a656c8b39145e2cdc1ba82a30382161c0d482810fa621cc3fe404d874a0ecc17f85db220645dc0268b69151a32ac67e8c4f1fca20044628cd509f6414261ac5f71872309460e875f0b8e16e41d983a505fe30d41728b350a1a13cc59e86f90dea3f6a5d1c27f20152dde27b8c46955b1d8c5564b69a30231041738fe6968f335467e913520352bb65538ba295cb2a9c3b1876115721be45488b690c162d1a55cc7630ec21d7c55c4abf89ea3152556caad20662dda553c7610eba2c545538abf0c122e1a571c8c514e3213426a4a6f8c0e18245724a6b8ebe1d745388a6f0dee29aa536caed14da182c571404d835a009c026915aa30b03ec0d68134a30703ec0d68186968320bc5c04b298dfa1c0c58c4b2790fa1352546c7630ec22a345a08b270c0e2ca28c0c2e51fcd2a3e655913520152a363b18761151a2a3c3028a86a00b40140fe404d8bb6003c1dc85c7076604ac026814c95d71be459e4abf8ec21d745538abe95b71d843ae8adb15d61ab43558ad895d71d743b08adb166a1abc575517f804e06b406a4ba387660e9417f913516692abe3028aae97432e8437c8ba2a2fb0b9486c517b910217428bcc013001d2e0627183ee95732ecc55c860b170145de2ed85cb0b8e10f42229175803e40d2680ccaf05ca3402591c75f166a2c7c37b8b22a2e71c1437f8b189f77176c2e9801907b92d463af8aff16a21bdc5a74acf958e1be456747998c6241c23b6c0ab015a287205ecfbb07d501960cd80bd00021db43cc406380ca000c0315171857603d2577c59b0a192b6e56d8aef15d1110e26682c101ed110622085c5088542d625d90b4a2df130c2b885ce8d231d6c348516d899603d28b5c5790e6d45a63af83210dd9065e0e58196a2cf0d3c39751658d3e450a88bc0150bc6445a8b1c5e707b945862f383e0a2bf16cc2db8482a2bb149c2cc84bd0b9d456e01380cc8f4316c43d081aaa0c300048308164a2b3009c87b51578d3e1c7282cd05903f945561478252a07340e489d51298ec61d842f98427225140362f4900c86230c4410f4b198ebe1d741d983ad059a2c628a9c46d01314546188821ca29f2f5c06c8c00a29b17bc341514b91461e8e43987a2a2930abc25c80e4a28f0044007514584aa027a8a1c5f10bbd184e30985de96cf0efc00a842907b91f3643987cc94070eb41d2834293d72d9c50189eb02c226d289cc49d20fd2d9e89c8a4b02aa2d9a682c6431a0945061df849d089944fe1df849f08a144f61e68486a2771d7c3ae871e953b2c543b0875d16de181c54e513982b6054c53451378bf21a0a89accab05ca33f2899cc6f01f6312a1efc5eb07bd44c663986df18f144be1cd813d10321eee45e87baa25b172c1dc83b7018a03da895c81907352c561d983ad059a1d8c3ae8b14a253178c3125127859a07c2892c7630eba17e434248098eba1a0a3c1c7bb117a1e7a176c2ed0f0620223e5c7cb031d448e46087bf90e61efa5c1c40b09e6331a55dc7630eba17ec14e8684954f1d8c3ae8aa70c0a2aea553c7630eba2a9c5c147a18fa221a23bfc77f0f411f4646d87d0a2431ae440088af918a22ba88fc3351fb544767fe82c2a2371d843ae850b0da1446666c84f31a012aee3058aba954f181c5534fe79fce32ca88bc43907b944561e59113a1d2075a3d2c7830f490f9e1f391119f76174257fc75d07660eb41668afea21f1d7c3ae82e51a0e1c74886c3411ff5442e2f78626a213208c1e5487790ee174244fc77f113d441e1d983ad05a518be31785d30c5920ee450883aa20b011c0075103876e0ecc11f82452203004c7e250fda1fa108287fc1d105a543f61e184e08fe3) (ReplayFast.packedGroup 6 0x318441accb70fcb0cd42a49016835302f43b0875d0b8216e47fd90e10ab606a46708a97203629bc82841a99ff601343ae87630d0a0a5c05e85cb0d0616e4255827f09121d840ca85d50fca138c36a82d503fe2d743f188c50fae20d467f81a918e520d620290e104a209541e085b90b823fec2ad844f081620d45028c851982074a41ac3c10b82171c8118b7120111f963ae804d0ec61a0c244868504fe02f40ca85cb0b720a5c25583c10b823fec2ad844f21c2094454c87610b8e2d7c1f782d5105e20d436c88c510ce143c42687e903f61f9467f8ab118e51f9610785d5078216e42e08ffb0ab6113c8708251076e0ecc1d683a5042e08643f28a6d140a32545588c5c94db00841e0902316e241ac08e805a8fcb2f2c5588bea832b01343b0875d0da61b4416a84e316bd02f62e5875d009a1d8c34185b90d0a0a5c25584891f6e1d843af85c707660e9417f8195194632cc65580bd0baa1f94286853d20621b7c29d8ba516762e9c38f82490cce2b343228d008fcb31845d88cb6817b328c1e0804d0ebe1d742ef80bd0e3614ec81840bd98c232ac65187610eba172c2e383ad074a0d0c65b80bd066a10f464d840b16362d343568b48832b01343ae87630d0a09fc7fd81950547337467082a318cd06560268fb70eba1d8c34184890d0a09fc14b87e50b9616e425590e104a23fec1e08a8f15d617540ca8d07157e2cac1f584052092104c20590b515322f9c6638a9700420054536805e832b01347db875d0ec61a1413f8ffb151e172c34185b9052e12ac8708251074a0ecc17f83b92196171c2e083b7075a20c42718b1d032a09a4557823f15d92c768708ffb0ec21d7c1728b350d562c8451a8b4313b61be40a98c7c955f0f042e085b9155d2bae0268fb70eba1d8c342827f1ff62a3c3418489052e172c2dc84ab21c209441e085df163a341c55f8b2b07d6102c66385eb15d52cae026875d0ec61a1413f8fb7105e20d4462886710f21fa42e881fb0c62085c680900d19252c7602685cb0eba1d8c34185b90d0a0a5c25583c10bbe3edc13f8ffb151e438412883a507660bfc2e3883109c62c742f581df15d92c762e585c7076e0ecc11f8aeb15db10f41974a8f951e33fa575c3c10b8216e41db83ad0bce09f4557c46d0ab6113a418c04d0eba1d8c342827f0d0612241728b5e8fcb43847fd8b690fca20c466e8ce118ce0cd45574831874a0ecc17f8b69166a43847fd87610ebe2afc55786ab09f62d0c37c8c588fcb1f9460e8ca3188231841f7806b033620c23cdc8130f351f965af8c2518ce311c035819b0fca07fa574c04d0ec61d842e585c7076e0ecc11e843f0c592b661db83b315b241ac11e40bd99561d8c3b0875f076e0ecc2f585e7047e32bc36f87270c622ecc55e85d10c1202f2573c4fb07dd2b6602687630ec2172c2e3862d0c4e17842f1906b087d0cbe1978aa69563152426a4aaf874a0ecc17f87610b8e16e45b48515166a2c743558b20955b00948bc406580d60192554c3b90b960edc07b801101e92a960119034951f31545474aa1946a02ac49b4a938dbe1ada197c32f154129be27182d50da928162e585c1201a09a424348b390023f92358c6b7106619fe44c88b2865f1ac454641dd877216e41d281bb01f606f20d3c5551ff501362fc85fb0bee17bc1d283b305fe17643af875d0ea60774557804d154614f40d382530e3a19fc5358a0501f62b645738aed151a2b94358858906e22efc66e874505ae236446d881514de0f94549832f0df20e6c1568aa495271d8461a8a9094df2b943b0875f15521be4549860716a928163ae85d90ebe1c74535853d15460e941d982ff0b8216e42ad907f16462a5c5028a6d841e41c2535cce109e6341a502cbab156e1ac467841a7809a14f488681a68a7b2ab465941a78bde01345518aaf020e07741d283b305fe174c3b1875f0ea60eb41a1814f01f62b645738aed151a1ac42c48371177e32cc683874511c621cc3e981a70a7a092433390430f32446229ec76114da29ac537817b1409013655781dd0bde0e941d982ff0b8e16e428685c1156219fc59590dd009a32ac65b88c70ab603ec56c8ae7154101362e385b90a1a0e941d982ff03ba2ac433f85ef155e2cac86e875f009a03ec56c8ae715da2a845748cff226a2baa026c3a507660bfc02680a10bb20ee42e085b90ab6432c463910f0a792cae2ec875f0eba2cac38d853b09aa214e4298867165f20148bb4b2b86560eb41d2834301f62b645748ae78bb60edc1d9823f048a2b6e009901895b3176c2e585c7087a1114561c01520312ac62f787630eba2b6c3448cdd196633f42448ab0955f07741d283b305fe171c2dc850d009a02841dc8b69037a0a0429ecb35009a02843b1875f0772172c1db8ad916722cf4517867f165e02ac49a80f50a7a094486e8b1d153209c437c8d05165514f656c875f167a1d8c59c85d3065609243338ac30c8a402c65741dd8bde0e941d982ff009a02843b1875d0b9616e41d6827f0d12093c129848909562abc083903306862d1c07d8ae703ba2bb45518a8d0a7a1ac46594aa399aa13cc67e453d8b120dd40a7804d0142176c2e987530b722a340fa86b1177e33743a28d0711b2238c46d887310d21f4c0d3853d154642d40bd904914192a8e3b08aa28a7b1d843af86f70a7a2a9455e840f219d))) (q (ReplayFast.packedGroup 6 0x23143cb81f7047a2f441348bf900ce036405d41f7804241e20d4c255041e1da43eb81d3190209a40fb8bf8832701343b08fb70eba1d8c34282970b961a0c2dc84ab017a014409383c10252231c2ea8625080a328c0c98cb709121d7c19582490cce32bc3939047118a20bc1f484e30daa0b5416381a7900e204c45686a6825301347db80510eba1d8c34282970b961a0c2dc84ab017a18b409383c10ec20edc1d681a704a206a42ea85e50bc2178c36986d104fa2ba4094801121ed06a62e5875d009a1d8c34185b90d0a0a5c25581a704a2122413f8fb7017a014409381a9184a18b41e087610c4a189c202820f04b623143c382a9047209a45eb914f00850aa61db83b3047a008402a90f684b7083c3ae804d0ec61a0c244868504fe0a5c02881270352069c1288255184a1da43eb81d3191209a460081f780ce00020d3c04d1f6e1d743b18685052e172c34185b9095602f4028848904fe049c0d483c1032633845de862d01f61aa43b0875f0ea6171c1958249034e175431286270cce083c66c86310e4e2c641628801100e231440987e3112e23240fb870905ae0b7429d8543089e1d14229906b11b2193c325843f11b60aa423688151802096c1cd41a7878201343b0875d0bbe1b4c36885e50bc20b542718ad91ffe14ec22741278b961d7402687630d0616e43428297095602f402881931f6e069c6558127196d064e3af875d0aaa1a7c38d4127809a3edc651875d0ec61a1405e80510c5a03ec34184890ec214f441a85d50da61b44271812707de064c0c348358b961d7402687630d0616e4342829709563edc24483c100a2328c29e8251017a18b407d8835118a20bc1f5841308162f445598c9a8a7b01343b0875d0656092429e85d50da61b4416a84e310633f9c16346d990f6200229ec04d0ec61d843af875d0cce32bc3188fdb0ba20b5443c86d9118a2d020d3c0bd009a3edc028862d01f6172c3ae87630d0616e4342829709560f0413f81a70a7a33546708831110207ec3f188c51069220610b821919122b6c5eb48359002213443c88349063172c3ae804d0ec61a0c2dc8685052e12ac05e81a719c2014413f87610ebe0cac124900b05aa1b4c2ea866719b2200e3188fdc8f1f226440182c48a7b172c3ae804d0ec61a0c2dc8685052e12ac05e81a700a209fc2448fb70a7a23143c78801109a18b44188c3922ee09444408a058a76134a440c25501f60f04227818508a6062404a8c1300ce0212418c75d009a1d8c34184890d0a09fc028853d118a21e44268801106220d62e88051009a1d743b08b29152e14ec16384d505aa138c36c4831809a01443ae87630d061224342827f0a7a231440091768fd7102c1e4462d809a1d843ae85c70b720ecc1d282fd0a1e1b6229ec7610eba20bc3f183ef14de07fa028c04d0eba1d8c7db80510d061224651853d065f0fbc140c82f118a21342684193905e14ec5714051817a172c3ae804d0ec61a0c2dc8685052e12ac13f84891f6e069c140832f0782013482685e50bc62ba41d283b305fe1d8c3b085c70b7214340c980fb0042003c098805100a618b2140c5cb0eba01343b186830b721a1414b84ab017a069c13f8281065f337467082e503fe1fac3f18813118a2204400832e87732c8c195900a865f41147f24281809a1d743b18685052e172c34185b9095602f40d382810baa20c41e0827f09123edc0c9832f106a2a8c53580fb165244441dc4831809a1d743b1868504fe1a0c2448fb716be0fbc41891351656443a41ac5cb0eba01343b186830b721a1414b84ab017a069c1e0827f09123edc0c980fb065e33f41dc8d071656402a1dcc3ef07d62e0c2098ac317cd0cbe140875d009a1d8c34186851f6e0e941d982ff04fe12241db883115460b945ae840517062a342f5823e8503172c3ae804d0ec61a0c2dc8685052e12ac05e8281034f1d7c3ae8341034e1c7a140c0bd009a3edc3ae87630d061224342827f032603ec2dc82970b9612ac1e083b9065e0a04551883505ca2cac1f58413170641245f3902320d520d6026875d0ec61a141248fb7074a0ecc17f85cb0d0616e414b84ab078209fc2448b2316ba42d42028b8321a641721dccd0714d620c2197c7630ebe199c2e385b90a1a01343ae86830d0a3edc1d283b305fe09fc24482811546446431885d110f2231441787e307d607ec202820f065e410a140c04d0eba1d8c342827f0d0612247db8b5f07de44d44188b2a83272da41408b5e817b172c3ae804d0ec61a0c2dc8685052e12ac1e0827f09123edc05e819307723184463869f1069231e02687610eba171c2e083b3075a0e942ef86d30da217942f085e305fa04a409282cb195e2ba464d84d7001e2b640088afd08b62fe21dccffb035233843f28c668353013482685d50329064e026875d0ec61a1414b868309123edc0c98c1d03523182151cfc107d506a60358ca30a7a3f0a0c9c0bd009a1d743b1868504fe1a0c24481a9209a17540c941a99ff60a8a0c9c04d1f6e1d743b186830d0a0a5c7fd83a507660bfc1dc90cb04fe12242e083ad03522d7c55f8193163906a60268fb70eba1d8c2dc8685052e43841d68ffb074a0ecc17f83b92196171c2e0850d0ab6064c8878a97118e2c7463c83351fb902f63ae804d1f6e1d843af80bd0352281434f905694db14ec1958ffe940b) (q (ReplayFast.packedGroup 6 0x4636138847ea31741bc4428610a3133efc0fe51878f1620da8c2c89f11c146061129170a2f311cc2265171804608228b6c40b22cd45ae87783eaa2cf0fac5df882ca1cf102c873516384a611340659152a2c3006c1ee5157806208328a9c3870375453e02c832302994526296852507f5308660f8c210b9d44d62028628a24b0354067911b856a03e288cc6dd0d6d445e1139057041607bc18a83810601313e6278c4d0775443e295814ca21b0b5410550ed85ca07f2870c2eb03f920f641e880ea1bb1794868c5ef0bbd433e2d081baa1970b9c1634167a0761f140b350c18372035285bc35905620eea85ac5f907fd423614d908ca1670b940fc50a7841e07ea850c01b0bd6413415f83dd2133131485c50918a62052a83cc2e5058541ce33f87e6a0af17d482b4caf89ee32ba835c4f307d9417625f83fea0af089c1045051a1421d0a826c01b0bd61a7415f82bd03d9412e2638ae2a093138c268504789a210142718400a08b00c40158e36a08742cc1024c938872324a3a5c3170e960c02819c8290795408e24c8c9aa0371c8c38d83570e75402600880609feb0d7439d4fe78cf218ba183c31b0dd90c0e183839f060513ae20583c68813102427583ec9fc309fc0ff4fb7843207f2683c5e3084e0f72682c2e71635340611d86ec99ff08fc02d4cfd80320f72449c89310ed33867ef8c9499b317d466c4cdd8ece0f1a66cc22f05de082a66acfd9058d331e00a805e99830b9c1614cb788722a3a659c03118e532be17581168f2b1e544154cab802a10a48574ca38626207a64dc42307fd325e2f9842707fd325610a81d4992700545474c738be631ca644c02b005e385a642c2eb03fd32063d7811698fb1f4c1cd48bb917622d246fc77d11bd31e6424886a98e7109c2004c67a2220fb2630c53b09a931761de85e30bbd316659c871c98ab08548384c478d6e182c0fe4c4188160fb261cc8c50e8530d620983ec984b08940f44c1d91761742609c3dd080a300614083ec97f31dd45fac80505852fae0d6915a97cf0c5c18048b18bd622c25ebc4c701ed2f4638585de979717ec145822104112efe7e883c4977b0b0c5d9c6a51763220c3ff4bab81b2020a5c1c40d07d92d7627984f71d252d5625f82bf21712d1e10d81d49687083c0ea4b41a0261f7259ec29d04112ce61b0873a965744742684b2984fe2c863468686963b03647e9879101052c6e1618aed9fc2076246dc3bd001d233e83788af0d6d23163c088e2918717ac00d83e0917b1b7c35248bba0261342458c01b03e122a67de88a790f60fb2450c4d11133407c1e54891877e224244ac429004a0172448c02f21ed223e347889f10d521ce3ab916690cf1d848684863862e22ea410c76117e91b963ac86e4831f070c0c747418eaa1d023a1c7550e851cfe3aa873e81c3071c07040e3838e038a074c1c701d103960e380e48d271d6c349413d838a04f2397c7570e5d1a3e3ad868e9023208440847fb90421fea3e7c8210f9d20f64398862902721cc41e47d390e61f4a000c8130001201e40988068f93204c3e447b590261ed23d6c8130f591e5640987948f17204c3c547c790ce1f1a3d9c8670f651eae43387aa8f27219c3c9478990ce1e22437c8a110dd212645088489087228442147f791421fda41cc8bd107121b6467886c90bb233c42e4841919e210243ac8db10e9216e46d885a911b226445447c591321f123d4c8990f51222e45888948f2322c43c84885918a22123c3c8c50f0d220e46188a690ff230c4414633912218ca43ac88b0c6521be447863290db223431945d190fe17422d8c8750b6121ae43785b090d321b42d8481d90d616c240dc8690b610e6e40e839a8ef3206c1cd40018ef20002404c763009a20220e0c3bd1fe9039e0e380e6835707040d54aeb8b2642d2574c75f22d52b8e0e7917095b7073c8b64ad98032454a1efc01b07bd2b361de9162957f0ef48b04ab3838e4522557c75b21d92a8e026911a95330ef485b4a978a5a43024e1c31d13852a4600b9072951f0ef464b4a8d8ebe4242537c31d213103e60e780f881e7073c07940f1839e03c207bc1cf01ed0f761de83dc81eb073c07a419183960642226c3c1089906f60e481bc837307240dc43db877a0f6a1f0c3bd07c112d63ad84b487b30ef41ec4401877e10021fec3bf07f90ffe1df83fe829b07340a64149839a05220a5c1cd0295112e1e0844a889f0f04227473b8ebe1cea378c7610de11bbe3b086ee8ddb1d8437646eb8ec21baa0dbc1c9036d06ee0e481ba8ea31d743a847398ebe1ce239bc75f0e6d1cd63af87348e671d7c3994443839e110a535c3bd222d2366892805086b715d41ad487186be21c2463c5fb1f6d206610e839b10321fb645e87ec912f1c94390481f873616c4853881e902b20541cd48818736208440f4879835a033a41ac5f9095200ac201482f81d6026a3f1c27f04a51e5e236827c8ed321ec3eb475385aa0b1a3a2c32b0c970954128462d851e00a406a4451878211440bd80d48a7b005422242a984e2094212dc28f005208320fbc3c10bbd06a61a0825283271824548412982561b3409641279ff602f61a0875f0eba455a028c04d0ec61d843ae85cb0b720edc1d98fb70d061a14244827f052e12ac1e080bd00a2049c31680fb0252307446385d50c4a189c0c982510352) (ReplayFast.packedGroup 6 0xcd46379133030a023c40440918b821bcc2dc8557012233c417283b881231d843ae919080ab329c62582e300aa33a4318804d0ec61d74342827f21b1023e048805519d21d7c5b98aff162a191c5678b71011e2dfc65e409180aa172c2e0809109050e965b281531401065602687610eba0ecc1d285d523520eb467886d3032a2a8c46382fc832b46a41d68cf10ec61d74026868504fe1a0c24485d50b9616e42558cd11576065465343ad918e46a43ae804d0ec61d7c2ea83ad0e3a33e402a8ce90c621a1413f917d194d0eb65c28055235233a467c8631075a17ac2f188c723521d8c3ae804d0d0a09fc6538fd720e10eb68d487630eba013434283ad052e30b21d6d1a9197a172c2e0805508fa33e467487630eba0134342875f076e0ecc1d683a50142171c58a845b1812231c1248ca71406026c04e8011002e0d0c5ef823d191a0b240ba821514fa1bdc5414a038ec61d7402686850492172c34191a90b7212ac2eb8aa9161d171e2e5875d009a1d8c34191a90b720284255805519d233e4318868504fe17543b088c7194e29dc50185c70da245f467845c78eba01343b186830bae17541fb85c7001d29de8d488c70b96170402a847d19f20cac53b8c0900ce46a4653805519d218c48d485d5009a1d843ae87751fee201467882c705aa1b4a53bd1a9118e329c1db83b3075a004400b8bdf047a3234164821514ed2e2e82980ba961f027c8968b0f15a92d463228ac095ff1d7c57f8b8b0df22d425c3c4db07b52e161a085c10eba1d7c2ea871b235240da2e3c04d0ec21d742e385b907660e9407d851105fa1b4a417c011105d2dfe22d8c0896fb3f7c0eb47d58faa075a5b7c5d7001d2db63be886896d700c41054b699fc62d367ec82c2969720a41e44b4989a6212c8078fd11fc619041e54b1984fe093a58acb150c862c6259fc02d04112cd67ef81d89647008c0074a2b948228ac086895e94971bdc5254b1784fa0942589c46d08992c4602d861b00b92b96396881e87cf1aac1f34ab990f60fa255ac03108012a9e134801703d9233e17388ce91b31b7c39f489386ee1d0a3e5c6a90e81193e0098b1283270efc2ef40bd83860d2c03e87ca80af224c32740558ec61d7c46c91a900aa101402b8ce5017a33e4588866704922ad45538ab915ca1be40c94b11a35202f467c805719ca01543b0875f0eba171c2e085e709ae2c4458b8605173a1bdc5cf4b178ec61d7c58a86f717352c468d485e70b82171c26b80bd0b72155c02b8ce500aa1d8c3b08b990c0a2e5a05ed1a9227602f4678900d00ae339402a876107660eb416586df156a2c445404abd842e07ea55cc4050ec21d7c55c86090c0a2af2589c22503d9015e02a8405009a1d8c3b085e10c49015602b80552252014202bd1a90ec61d7c2e585c100aa1784333918d0cc9015602a91a919c9015658991a900aa02f489d8603156a015c67c4ab5a01a0edc1d98ab49627015446c8249009a1d743b087630ebe199c2ea86d109c61b4c586c2d5165502f62e085b90aae02f42ac4afb84aa2c6a55bc21703aa2a7683181fa9537417c44443d1900e0b1202ad1a907a2015467c91a90b9617042dc919b227611fc2ac8a8586820aa21e8c055235233e467887630ec21d7c1d983ad0bce199c33282550dbe2a1481c814f00a240341658c8d16360b9c57d913307a22022542c7630ebe179c333824911b1015e54d8a9c80ab2d2437986032352172c2e385c10b7201448068057161a202455b844700aa2a142ab8a9a950b1bcc8d485c10b72155c5424ab78bce0f448694809a1562022542cb150c060edc1d98b4b0c0e2a142148247153b2a748b98ab6950b0efc3ae85cb0b8e0ecc1d68447004a003c02a82d315092c3602883bf235223643b1875f0b96171c2e082490cd6199c1e7844708fe0776012914680af40345a486f30c0646a446c804d0ec61d7c2e585c70b820ecc1d2800500122cfc0ee82490cd6199c1e79107088e11fc587809700ae2c3458980fb06022cd41058b6896271bcc5014b0f8012001402883bf0b820eb486490c6961b1d843af809700ae2c3437b8b170ebe2a0c3b1875f0c0e2c4a586c763161e29f43038b0c961f1d8458741dda3521bcc59f900d0c0623641db83b30552438c0ee8b2315362ad6463823e95371d8c3b0875f156a45cc37b8b6b16da181c54d4ab58ebe2dcc5a68607156a1be454a4b4d8ec21d7c5d686f916c52c8e5a68b4a83bb0024028804d07660e940ee828f01960bfc2018b2302462da25a6c75d030627ac8984b4b8ec21d745d7917316dd2d265a591a911b21d8c3b0875f0eba32f467886df170a2e1c37c86f5169217441248829233a19aa5a5c5e711b21d8c3af8b4d0cce09245a54b4d8bce1bcc8d488d90ec61d7c2e085b90cce09242ab8b4c969745cc3af875d16952d363af875d168a2dfc37c8b7c96972d3437b8b4aa353468c0285185a30a1a3a8d3c2d505854696630907e8d671b7c35951a3809a1d8c3ae849d0d05468683483eaa33f0cac38e519d88a60f1a8cdc8d90ec61d7c3ae866b0cca09242ea871ca27723643b1875f0eba1c6c89d85d520b546660358774a32f0094200519584e2093a8c9c82307912b5e2f485de95ab00940074ad395ae2b4c37b8ad49757019c5d546cd8d9a1a8258ec0671639464628586d4a31f07547f4cfe90fad)))) (q (q (ReplayFast.packedGroup 6 0xffa93cc05b00c2132c57149139226042447f52778bc243423c1c2af09721a4228bc3130a4604f43c180e68a27145c2da8512a4eb149c286527381520dcc0d55271877e0f0425e84aaa4df0c5c15982010489168e2d181bca4db15242694fbb88da3eea935c52d0a4a100213bc5750ab509ce139827705a149a6268901fa03e0f22933c35d15d149964148886a4c7127c226505d877e0fc491091610aee0f7a34ec69d20ba42e2930c5ff2135497e252844ca4bb1e1402142f5805a0bd4106525b89ea134292cc7ad1055495e26580f6a4ab17d41055253802e11cc13d809aa4a3089400980230bca17d482b81ef0c9e493e1058381062a0132926c5eb03dd492e1348250a493111c20052478716168c0dd5167881a459a242c223063e0c640f481eb000612125aac5fb16a9479613091e4886b0a141248434a48b0944129826704c2485e14682d0a3cb099c2fa82270bca092482b820700060de40f7831505a110d611385e5049e09448f28435051a0c5490b520584d24812921c4bf0cf2093c130826b2171490613585e90cd148fe18d82d0a47b17948b25205a40a093a8efc57d23bd031615a80c501e948ee11b86e90c5d48e6134826b090d48de2ca87170ea148d61c4837f04a548ce299852f07bd45761c0915ca4631a04917c73b0e3d48b600d85eb240d477e63791df0e7148ae1bf8750a45347cc22652278d06489634582b7856e42e2911c5910776149c29283dea4432d442cc83df0a4a0eea8f9c01b0bd647ca90fc44d20fe0ffc20191c38b22470a90ec31703d5486e13585e90cd948662ce9152a40b0a5412891f5802e09a455391f5240a07c290bc35105a1485639386a6a4270d04908c6810e3d483e34a8666a41b000c903c251049e07b40f8920106a2481a902c3512409482e1a08184a4130d04390520786f6481615982d0a40715fc0cb520183e20c740f651ff802608d40f651fd89a647ee4a788bca3f3004c11a81eea3ef10641e351f584d2005c553831d03e147ce8b084a5169e113a85bc031216d47c6009822523d147be29986f0a3db00a42fd829d041947ae2bb83baa3d307b41ac81eea3cf142c09851e5844e17d40f680030415478e0188402a3c3099c12851df86ae09428eed1d903e1476e14891cea3b30d4412844858ba6082a240c4850b7e1202612c0131849475e36986db0a521bc23c5c78b10551e5e2358796a3ab10341e351578c02455a8e9c1390089474636f90bf0c21453e29a914ea3630a3c01485fb236245528e7c25306a6093a8e6c285057a093a8e5c291049d472619c817f238f0d7c12851c58bf61a2a8e1c52716e147061488208a37f0a440d451bd894e100a8ddc31b0de146e613791b7867609428dac35502ea431a8d9c469084a0eea8d6c601006246b28d8c209235f093c1bc8317232146b6104831704a60de48cdd19b04a546ae2ce81bca3530bbc16851a3852217ec8d190ad06fa06f4127802d041a08241779190a34716842d1868aa337093c8c8c2b906a60b428bec28f005245ce2fd8208a2df089c2fa862aa2bb0de4129513b84c2093a899c029222544c60e781cd0046004c112805aa25b073c0e49112a25343dc1e55113851e03325d7c5fd175d441e22983caa1ef407c26950e3880a018a86cc4f5205d434e10a81fb19c21f824abc1c9039a21ec7dc83ef03fa04340878956a19304e44c7c1cf039207344c788ff01562592862c6670cd20d74861c57d0e6d42fe8348886a16f18041ff50ad8522094a81cc11707de1ed441b5037804243da806c59907753fee2fb87470da12d56342868b16aa08227ebc13705aa04c267ec37d0b2e05ec0dc4cf985c64622417c0eb002220bc04c8cf186be431a674c0f919cb0ad41274cd18d8e0c1a410c325104132f63f9825c870b166c1c286cf0ea1329e129824f06a60aec13e4c8d88d61132637c3610cc61ce2625c537064e053254dc2190c222a6c0fe4c2d8a6e14ac36a4c098a4e14d40984bdf8a6e052a309c61b0c252ebe017850b08052eb629b86f0886b17940f54133886a18aa097c12f001204ca5cfc69f21052e761489194973711e467e4b998bde1a543434b97813e026415d80f6970b178423d8b7f8d2a19a25bdc47108992dce11782f10415013602690b696e301348b74b51809a45725a7c04d21592c5602690be8b9f013486143bb809a173a168c04d07750b3e16883a7059d2c3e0088027028216e257fc4f307d12b86132824e95bf01341278209041a099418b83ba959f066c1738a2e957714ec5bd4aa988a60146244844c809b01340284aa38656094a541c3a514cd29f60aa89e894ef04245124a1780ce1dd2509cadf15c21bdc56e4a03905222aa4a9c6a709a6253e80988aa918f0764404cb4109a51d8e88983c8809b468c026476189120faa3afc58f06ee43123aec9ab0212254a366c99f0216253a323c2d50b97138c59545c793e629440a98b4e8b83266450b815b142516e6075805c87730d0412843b796a22c121d9c691113e22fa1d6c21903f506565048a8b021625b2093c2e3058502467e58c94809b231c653875f0eba013467c8ffb024e0d040d48cf10e3e09fc172853b011f07fc02ac7e92026134a026c055009a1d8c3ae8685032a01441df804d0bbe170437985b90aae00bc0838ca704fe024416a86cd0802402c028832b22e6) (q (ReplayFast.packedGroup 6 0x4a7401d893493af0e8c1d883050b9216ec28681cf03962ffc66d8c45193e13dc17589d68ef717242dd850d2226336c6228c9f09ee1dec0fd511387460ec418281cf17261354426887b0f5e3ee40fd8bf7187e2f3c94e83ed126a00e408a4b9389e613d46294933889a114c8bc81cf03962b645489299126504a622684530782073c0e4853b0be204a462e85df20ca17942f089330696444c4f6913304fe0954894928e9267170c1d5873b0b92135c2dd83b10b9a14ec8948c21198601ac631855519920b2c3938b068253113422985bb0b8614ec34f855b126604a40e781cb15b217c45488b9304aa025c12880030656100c27184d507a2215244cc89909a92e4e0e585f103922e4c201800902fe0cac89490d795da320a5c9c4e321ad04a629d844d08a6073c0e585c30b761a7c2ad893315b245e45c985d50be217241d881cf0392072c2e683b5039a03ec955812902fe000c0108097087e2a44124823d0c561aec3454b938b92170c0e781cb15b2135c1d587370b76143c95491291992310c66184f50e4e2e4a954ccdf19ae4a263938952a1af13544258fdf1fa20f2c0ec8c8294a7308c9548c1a926711342298a530be207240e59297175e24cc5f790d7251200240bf832b1ffe0b1c271880507f620a42028427078e2fea944c5cb0805435e1d883ab076a0e8c16a82e317ee00c485b8c97041610145fd820f044e4a22499c5c90b7617342e18067182a24cc16a82e3183600c485b8c9704161014610820f044e1d8c60c493380ce30542e483b1039e07240e585c30746073459584e308060fec018842705fa135c366806f1265294e2e485bb0392435c31692a12556143c5298067182a13d4595929d839e07240e581cd2539294e9508bed14a62fba955c1c9039a00b407d82fb0255294e2e485bb039e07240e6810709ea143c4c78b2b122604240538a52a5432ffc0338c22a1af073c0e481cb25422ffc64f80671846034c067827f0012009c0bf8c450656435a950c5c90b76073c0e481cb039a4a845fb80671836033c004802702fe143c61f832b09ea4a747ff52a18392072c94c92a1065605fc07d92a900ce4a9c5f752a9982a4a9e27a92a385c62caa950c5f1254209fc48892a525461b2c34552a589ea0b8c7ff4911839e072405780b3014a2442951c27f0392073460a812f0d921a2a950c1c9039a4a8480582d505c604bc5f7806718294a862ea85f109c61af426a884d10f63ee41f681fb253f1014107862aa53b1d740378912a0cb17342e18c5d0bbe178424349ed839e07248324071839e072c038893b00de27b294dc5c9039e17340e6805b00c6005421e5299839e072414b84a501a54a5e0e781c9252b00ac24f80ce93af24d403789d6a5270d0c128528f97a6320c8698c98976f073c0e481cb000a00245db8098a50f31942068bc8a227073c0e481cb012e02740018bb78892033a576caed05892b4620682e8950f0a5c0664a23978e085461e49cb85c607fa495c29704a524167f28c5280af1c9c02b48f9994a2f6c64a8c8a8697073c0e481cb019a034c001844901310ba62e481cf0b8623e454381cd05d223e449542e9920a004447c800500060ba45e9813918860d2c0e681c902560b545fc434b800600140e681c905d223e4482801117a604e4621812b006e005c2e485bb0762073c1d585cd0b864a1c1648a2314ea028c10080cd18410ba60018005120a005c00881c9039a4a3c01b83c9104a3ee41748bc702560b549459293069607fc5e742e9920a000c002801700224a3c01b82e9179e4a2c1a5c1cf0392444c1d881c907562eda174c9cb00060014482801700222b441e4882b0fbe07641a588251f724a3c1558037061e0ec40e483ab25164a4c1748bb781460b2451142e9976e06fc07087a307360ba40ff5293839e072413f80a5019a2f124e5c905002e272a889d11317894a4641583c8a51f1d8c56849cb83960ec41d582c913952b460e681c9179a04e461e812b006e0ec40e783b5251e29d4511823d0402033456880a918314a3e1d883ab05914a2e945876496972d2c402528da07e0b1a945cfd107914a263b18bf2925724ac4c44a0d83920734506810912dd24160e688f90b92170c4829288925717242e184d8920b24ac0e781cd00c62f0c47c85c90b864a2c01b8904a51717240e785c3150f136449e492f839e07345438981006e24ba944c4e1131125e65a587e89257083c47c8bfb0b920ec41d585c3076a0e8c3b18bf303c2136457c48f9802a00645e188f9041e25e247cc01500322f0c00d800500060ec40e781c907560ed40e688f902722fbc09582c91256288c53a823d0402456c56880a917d923e600a80191786006c00183b1039e07241da81cd11f225bc4b0823d008a1e1c7de80a322262fb24bcc01b25124a2c1d883ab039a0b244bc528b8762073c1d58037059224aa944c3b107564a22943c3b107560ed41d19287003600645f9823d17862fdc10a9289859229d2943c5c907620eac2e183b507462ff464c8bd3002e320c11e8215120b136454f4071839e072c038807312094a1620c840b17a94a0e239866b0e22113a062c4c101894a0618e8315041549fe2ea835906ba19b2932c4190dbe0f249328610a4fb005c13d81f0a3bb174c11a82d104ce47728c1c1ad230603ec0cbc17f0aea065a93dc42f004a) (ReplayFast.packedGroup 6 0x31f40d552dd8392072c38286f915054b6e0e481cb0dee29f653e8a48a5b3073c0e583ab076a09f400c8098a5af11b400c8b13089e498c5a783dca5ab1a0439152d389e613421e2c3c525a32094413887b201e2aee1f58abb09a54b3e158827ca59b00241ff8403080a138c93452cb8aea33c2924d2bb24914b262c8850e98cf102c63352c78b3a06e2804c0f5201203da901c09524054b1619086f0a5870aec07c52c180d6000295fc46b089d4af686d91c321694aee20084bd08054ae60ec85d10c7e1a9a95bcae30982133434452ab8d3e1c8a558cab10a924272954c44f097641fa442c8850fad4a9681d87a91fb20414906c15b0589465e2149196a1ef43dc1e44293a01e134a143c293050e0b420b8c00502e2027a8f9c1d90e8a0b1267fc32b04a130862f4920c96bf11248f94b17884a42ba1efc3bd07bd294e3d487da944700447e249338be23172366c02b019d01c62e185bb00e215642ab86cd0ef70a5c0d4476b800a0262366c0710b8616ec2ac8557077204a40e781cb1522095429d88c7191504a66148067180901c603885c30b92136a047c76b109901c604783e30252112424485c90762073c0e481cb0b9a0ed40e6853b00e22b6446186cd0ef60f6c1f085e3088a40bc27184f509e62fbc607812f00420bec67f477b80e2073c0e58ad90d9a023c0e481cd0a76000c002877b21be05fc19582c5100a404c26a84e309ea04b45f7477b800a000c36681cf039601c456c808f07c604a424485c90b7607240e680cd04fe1dec096812b09c6143416a82fb16be2fda3bdc6cd039e072c0388ad9011e04a4244853b21b22fba366c129089201c446181cf03962b6404784890a7624cc0018005002a1b343bd81cf039244cc1d883b5047a0eac164902f09ea30fc5118a7a8ef707240e692ab02591b360e481cb039a437c0bf832b0ef61b32499c129089201c446181cf03962b6404783e30b920eac2e683b50a762afc1ed83e104fa178c222893321be094458b832b00421b32499c3e30762073c0e483b5003e4a6c899823e80e34a94529808f07c604a422485c90b76073c0e481cb0b9a170c29d8933013a02640088255000a10fc03892a9190630840358c6302fe4ac61958aeca553095420688c71799294e094844914a624cc952c4a50251294e0e781cb002e0262499c129011e0f8c244853b21be24cc0be80fb04a609fc14884d3109a3ee4952806714a54a965f789cb17ed24ce86f83e30b9216ec0e781c9039607340bf832b25622fb4954850f17de13d49528fff12262fdc49980a50522286a954c1c9039a4aa2958d0df039607240bf832b039a1b34954d2a905aa04bc955c4e3205d4aa686f81cb039205fc1959015a02a0b1a366c06707c617242dd850f182a13d494e8ffe811f04a404786cd126212749504b1787820eac1da800f157e05f458b497187620eac1da83a317e6019c60c4931839e072489946cd811e04a422481cf03960264001912d02521b34490c49d18451b3609484490396073c04c8005039214ec035849d18ca05fc064c32b202d023e094849d025211240478c9f0b920ec40e781cb0b9a170c1da81cd00da2b6404c8017002208f464384d917aa10fc10a82e9124200e44b8408f993e04a422483b1039e07240e583a3039a14ec9508bff00d23194047817f065603248ad82fd0d9a3112047cbff00d231949508c9f039e072400480fb019a311413f82e3011d03260e481cd04fe032480582d505c604ac62246cd85c63ffc366807300de24c286fd0df00ce01ac5f850df97da01a460b4129a53204a25fec74721bd04a622684530252073c0e58bfd185e019c6058ad9255632fa5fec44d0252073c0e585cd076a14ec5fe8ad908d642e49548bed186201a460b8555186e18c4837917b1fc63ee4403900f09aa138c958911318354ac695892b583fe0b1c959c27f15454ac60e481cd05aa0b8c0978c14a55304a42e683b5089a2ff423590b9039e072c56c81c9039a14ec033806b122230345f88555182218c48378fe31f72403c26a84e322262fdc0ff82d505c604bc5f74bfd889a114c1d883ab076a0e8c29d92b100ce4abc5fe81cf039645e454892a8a56317242dd85cd0b8644a461052a9825217341da90b900d624449578cc322264aa2957c44d255b114c955c3cb104e403c50252a99906318c64c8555042e1e6466451138bf60a44343407180e20ba2864c6310ba1415627b88a093db13dc7ff49d787620e8c17f4933839e07240e680a3021e244a3bdc12b20aa04b2094c129089a0f040e781c912661dec13f80d313ad1dee0948933089a073c0e4877b13da009c06749ed8782275e4eb85ef20c9275e8898bed00d627b45f8477b825224cc2268453078217242dd853b0a221dec2f9929707f64194889842722522fea3bdc53b025224cc22684530782073c0e4877b0bea41944eb90c90052033a864c5c90b7614449508b9322262f0c5f790c917d9444e0348067182e27b62aa86a093af17242dd81cf0b9a170c0e689ed004608c402d801522522fec0338c208ef7073c0e6877b13ae27b45c984d5109a21ec7dc83ed080a018c10781fb17ee019c60d477b93ae2e4c1d183b1060a17242dd850d0ef61354426887b1f72444c6588c0f18a64a740ff5113839e07341f69113178e00ec01e88fea227073c6428bf7179e))) (q (ReplayFast.packedGroup 6 0x12e428b80370eea26dc3f4820103f232d43a389d6834b07240e5858b148606945b083a506ee0dcc4f5867715b90e960e5858b13c6072452181a516c223141d2834f0ada07344c385ad16c6148c1898a65039e24e407181bf112627ac2c7874311c623943c08881095e0a845a9867915b9224e0e789390392290c0df86770cea2b745a982a10b1a12bc40f475f8b1e224a0d2c1cd0b16261c2d68b6314ca072c4f181cf1272072452181bf0756170c97582af06260d3c3af81a503460e6c3d18a008ebf0d3c2b684b9055e148c189881f0b6206843d28a008b5b29942c581cd130e072c4f181cf1272072452180e30b920ec40df83ab0b8616b4187830b152a2c7c9708a6f16c227ac25c873b0dda20841d286a9168a15b4290875e94cb162c0e48a4303960eac2e1875725d516b62c592ef25da16b40e689870396278c0e789390392290c07185c9076206fc1d585c3076a0e6c40b912b0f46254446687ed168a299454a80370e761bc41d286030c3a15b4439821f16c2074425c864501d22b1c036827c94cb162c97792ed0b5a2992977c1c91486072c1bb836f13d629bc58f52ed8396162c4f181c914860eac2e1834f25d71cec1d24a65839a261c0e589e3039e24e42e481bf073625444108b4492a31e8c5f445ad839e24e415582af152a4b845b0458b81c6073c0e481bf03961bd44a88153068e24542c585a70b5a147c290852314ba293c5328b5b25be27ac97392e911020aac1578a1120f6298a974c5c903920c3c4108a10a5cf17241d888e525cb1d0435486eca5bf17241d886c30dd92d6e0e481cb06ca0dac5188a6f13d5162e0e4895102a6073c48a83470dea038c1d881bf03960eac2c58a11006e0aac1878b5b13d64b7c531875b09724b8c1b28a3114de2994303818b01d21e7c51487ed21fe0c42971c30f055600dc1cd87a316c94b7e0e781c9122a06fc33a867714aa034c50e84af0eda0d9c5dd92de96b71bd418781cf0392054c48a82ab006e0d1c0df875506d622041cd818b11ca1e8c07485a90e85162e0e4895102a6073c48a86f501c606fc0e583ab0b862d6c2c5838f06160c4c5188a6525c2298c25c8a6f13d64b6c35486c714ba16243a088e30f021cec46052db8b920c1a537c5c90d8a0c1a2c5c95102a6072407181cb0b160d9c1b2836b143a28c44f582010d02275c3a3907f19e923161d585c30e75162e4a8815316b6073c0e4891501c606fc0e583ab0b8629bc15082af143a298c83d86790cee293c52a89eb245e12dc2c587390e8623044624a6f92a2054c0e486f5039e24540df8b5b068e0e6c3d18be9149e41ec531888111ae0eac2e1873b12a2054c07181c90396230453388730c8a28a453785c0a0f717341da862121712fa601c84b716cb062c0744b5b83921d6c3ac8a6325c229924a8c1cb07620eac16689d08a8f1a7c3904541a27210f2198c063006e2fa2071c5bb07461bcc071875106621b143618549066a07240e6812f0b860eac379873914862d945ad8b1f021e1c9c62843938392072c2a0433181c6170c1d586f30e7207240e58331072615060b0815b0dfe26ca1c9c6f30b760e8c3a886a9039e072c5b683930a8225440aa8903097212bc4f2867513bd15061f385230626170c1d586f30e7229f43ab85470a82073c0df81cb0b9a0ed4355860321721cac40f8ab302aa240c15789e49567073c0e4890f055e29121c9c5c307561bcc39c8a7d07ce16ec1d187510d522acc1c94b6d8392072c523815513cd29f60e481cb14f92ace0e781cb12a205541b98903138a12e433b89e492a3073c0e4890f097212bc522867514790f9e0e481cb039a25440aa895e87270e441c985470a8207240df81cb0b9a0ed429186ab0f02180c45190b90e4e1a3c522815513c90cc637985c307561ce40e781c9037e17341da81cd07ce42e44ff8331148624e45b2898716c62d843ab834f06260abc25c8b6d0f4a22040d08a0183162aca198c1cf039206fc19883330dea054c5328a67122a41ec53149ff839e06fc0e581cd13c628044ff890912aa27f4198833320f71d5c18982af097222045b6c8a50e4e1a3a1f3c6f30b760e8c07187510d52170c1d587390c060cd41f34a1393fe054c53248c182a615b453346f58392072c0e6896702a62552355c7590626148c5b686e487cf073c0e481bf03960734521893916ca278c4c38b630eae15b418985230dca22fc460889f0f062d8433a8b530b1a12bc3c040e38b860eac3798739039e07240df81cb0b9a0ed40e689eb0eaa4b7496d8a4312722d944f189870b1e15b41f382af05560a845b08a95142642e430f86210cf22d8c5a28b530a4600e425b80ab10d61dfc0c580e287cf072c4f185c307561bcc39c8b650ada0d3c0e48a430b1e0ddc0e68987039e24e43aa81bf0b9a0ed4971839b1102239483d86a925ca2d8485c83e716c618745a284b70a42207a1f3c1cb13c6170c1d586f30e722d942b686f50392290c2c781cd130e073c49c8755037e1aac2918b5b0f0212dc2578727168a0f9c5a983f119ad4b960df8881114a07344c381cf127217241d884b90f06207c30185230dde2d8a971c1c91486163c0e68987039e24e43aa85c9037e0c3c1898a9516c62bdc9708b6109724b1430186230d222d1445185210f014b862e683b50c3e42e296fc0e70efe1de263ec1090616) (q (ReplayFast.packedGroup 6 0x211e0e481cb030631ac0718251257e09ac2e483b10756170c26b82cb16051ff60e781cd20de41c443d820f042a0fac8718bc88fdf1a542f786848fa3129483f47a197e203645e446e3855e1a3a348c2af0972223a2d6c52319451506239844e8923036460b448b98c617242e69287087e0ba21d2c5650dfe152a1bbc05b17910cc6148917081c707240e5818301c60cc4635437589e60cba198c44f08a6094412a825320fe07240e5818301c631d4340833118f6015e3188056862307240e68969146e043452f41a587620eac16641a18b92073c0e585cd15b215020cec19d0dfe1be4534419d9496290a071c5c90762073c0e481bf03960eac2e181cd01c606940ce816102b6252c48081a1135e1d6c15784b906220dd44f5833106d61ce43a189b311c2427c2b2889f10361a4429186030de226c21bac1a5033a05840ad8311039607240d089af02c6038c1b981cb039e072448084b90eb606fc1d585c30eea1cec4d985650692174440e8637119a1cba1b9c1cb039207344a5851f0a4626ac96f89b08623072c0d2819d02b605840e483ab0b860c441a4873b13650c460ce81a502c2056c0e481cb0b0a27ac2c189a70d02266c1b381cd129616044d592df13620c4c0e78901034226bc25c82af02c6038c0df90770c0a268c1f8837719be3f041f441a1834a06740ad81610392072c0d085850b0627ac141c675134d06860d2819d02c2056c14181a10392072c2e683b5217223144d985650eae180c0e78901039a252c0df878110d21fbc41c8311134600e421083c306df07240e585c90b8613844d443118392072c2e683b52172180c0e78901039a252c1d883ab06e641ec4d88997006e0aac18890ff13390a0e0e481cd0396252c290852313460dcc4d841a1833a07240d2816102b6072c46289b306921d5c0e78901039a252c07181bf0b5212bc25b89a7134619d433c837313d6266c4d8836b05420c4c828419d834a038c0e781c9037e072c1d585c307ce06744d0890f03420dbc5b68313050616a425c84af148a28f433a86790e7627ac50c8a7d06ea0a841a79050850706941f3836f16da148c0d081c9039606744d08567039e243c07181bf050627ac2c287810b62238c3d283a50e860e445f4858b147200dc83d8a0a874b06941f3836f16da148c0df81c9039606744d0856703420a0c4f585850f02228c47181cf121e038c52288d90f050a0e0d081a507ce0dbc5b685230392072c0ce89a10ace06fc24885b10f4a073c48785ad147a0a0c33b8a19054202b45f480e5147e0e9451c4283839206742d68a3d034206941f3836f16da148c0e589a10ace06fc24885b10f4a206c42381cf121e17242e68ab305062fa42c58a39006a11141f1848a8b5b06840d283e706de2db429181c9039606744d08567037e12442d887a50f02228c0ac81cf121e17241d885cd076a19d43408a4515660a0c3488be90c0e28e4505858b006a1114122877522ae20143a9458b8f4a2d92248c1a5039206742c18a3d0d02094a1bbc7470b9216ec28642838c06067455981c9148a06941f381cb1342159c0e7890f01c617bc462878314fa228c44d87a3119a0a0a1b7c1a1039206740d281cb06ee12441b785810b0a290496f89ea834307240ce83ab0b861d5c0d04491839206740d283e70b920ec42908a3f14720e943788373156607245228377039e243c3018623141600dc07487a311461a421d2c1c9039e243c0e589a10b9a170c0368079227a28ea1b9c5cd076a0dca1bbc1c9039e243c2e683b5097212dc5228a3906e7187485c436f834a07240e5819d1342159c0e7890f07ce06fc2e683b50f0216c446a87a506de291485c92e10c3a282c51c82ab17d10dbe0d281c9039606744d08567039e243c1f380e30b920ec41d585c30d1a0abc39d86f10dda29f42f8828390e6190c3228a3b0b8228fc51081c9039e243c1d883ab050601b4074803705a6076c5054283875617342e183b504fa121c2f281db079a18a20d0c73b149106760e781cb034a0554481828313ca12e415781c9034227ac3aa819d0b0e0f9c07185c9076206fc1d585c30e862384471889f0d22180c198873914fa15943c085230de22db2198c3ab0b8648ba141c1c9039606844f58755033a073c0d281551206161c1f380e30b9a0ed40e690b9118a1d0c53e871f11c623942b28d0305062db4970861d066226da141c1cf0396240c0df83130a461e0439684af1102277c1508679138906860ce81cf039606940aa89030b0e038c2e483b1039206fc0d089e50cee19d446289c513be034c1b78a7d054202a42578c31186e1d5c3a38c330dda2db437086e315c906860ce81cb034a05541f380e30b920ec40e481cd03420a0c5b68a6f25be2754097810918ae1d1c3764283839e072c0aa8903138a02a425c82af0eb6057c2c383e7037e148c1b7878110361ff445187d105061a449398607021246220d0c19d034a073c0e58155120612e43ad858707ce06fc34089df01560dbc0d08b6d14de4b7c4ea89e10212147c3d041a18a4606821b7c1cb0756170c2b2873b13d106860e781cb120612e4157875b0b9206fc2e68781103616c445188470f4a1a4424880e70c0618141f18035088a27720cec1cf039606940aa890302be0f9c07181c907220ddc0d0819d06e60dbc4f589c513aa19dc53789e516da) (ReplayFast.packedGroup 6 0xd401b8039137627bc12f88d90eb20c4c40a909f08c21d0c4f5870b0cfa184c56b8246833f0ccc1d585c3033d063619983ab0b8606340cfc6f30e6d06360e580e113c6135c0e489ad02ba07344aa81cf1212063401a803713761dd43ee819f068a27040ea89d11386076c8aa8c18833f07340e580e112aa0ccc0e78909031a00dc4dd803913de097c46c83130eb2278c0e489ad006a0da447480e30b920ec40df85cd076a0e6c3e98461033e1c2c3098445048a091c3008ad6833f072c07089e3039226b41b481cd12aa135c1d881bf074627ac955858f035631f4083819e88c30eac2e1873684bf1724410418d8b920ec40c685890396073c070890904be07244d681cd12aa0ec41d18517020e04240cfc30113b106360e581cf01c2242412f80e70f3a427c3d189e3039226b41b481cd12aa135c354818d11b2145c084810b033e27644fd87410d9e27aa0c6c333039603844f181c9135a0da447480e3037e0e3c246839b068a27044e8865f031a1aec230448d839603844f188e909ae038c0e4875b0eaa2f044b489eb0e161944230c6c10bbd0e3e0e681cb01c2255418589d913a229bc0c6433384be072c07089e309ae07244d6815d06d2073c48488e5066616942b485c713f20e3c23089eb0e3e12342d380e70f3a162c84f87ca8b4f07340e58955039e242401c89ef19ba0f34664458b839603844f188e506921d5c0e489ad06d207344aa85c9076206fc3d1839b0626162637688d8891b03840e581c9135a073c48480ab13ea02a44e384d708c227ac199838f04be278c07186350cf21d7c8c2896888c3072c0e480e1135a073c484846113ea12340548681138d123607081cb08c227d4472833313f2072426b85690b8e16944f183490eae097c4d68369039a25540e78909037e31f44ec8a6f11b20c4c3bc839b0efe1f4c07381ab006a00e408589ef13f60fc454b446183960384472833313f2072426b85690b8e16944f183490eae097c4d68369039a25540e78909037e02ac63e89d914de236418987790efe21240738035007227bc54b83e309190e3e39488e48667072c07089e311ca0d243ab825f039226b41b481cd12aa073c48484d7037e0ccc37c89eb01ca27d4055858d18fa16b44ec8a6f11b1039637985bb074607240e584d711ca03844f186f913d61d4447480e30b920ec407289ff0de21aec93b4333839603844f183490eae07244d68369039a255426b80e30c6a17241d881bf0e5e232c46b909f11020c2c18989d911b229bc4f5858f25c9097e0e580e113c607244d68369039a25540e7890909ae038c31a85c9037e16bc2d584b3097212bc2e3896913ea196c32b88e5137a039439788d711020c3c18583131376276446c861f2375039626b81c903961be433a89ea81c3135c0718635039e07244e286f502a6245412f846101ca0e3c199836716b62364291858911ca230443988d111a6235c3dd877f0b4e162c09e818b095e019407045a789ae27140a981c9039e245437a825f08c2039407186350666162446088e510e623544a88a4f11a6227c1b38a1d06ca28c401a8037142249bc3018621155e25a22c4c4d7138a1bd40a9825f08c203940e481cb06d627ac1b38a1d06ca28c40e78915068e038c31a867712d212e42c485c10cc6294403c856b0b4e228c422845e8b4f073c0e4891509721b8a2c4c4b900ee09743fc87f30f46226c0748693006a00dc301926f142111860e781c909ae27140a9891501c6072c3ad875712d2299c32b865914a2027403c8bb884bf073c0e484d7138a054c48a82a1055e28744b48677039e072426b89c502a62454157896901c6072c15385c10cb6294403c865911ca1c7c0ce82a9182103960e484d7138a054c1a386f5037e072c1d585c301ca169c28f85230a42297446c8a4f25be4ba44f5888125ce1bcc39b92dc81cb072426b89c502a61bd40718635039603941858313146223645148a6f13d6063447288c125ba21cc46a88cb213e097c2c48a5d0d8e4b6a12fc1cf0392135c4e28153122a06fc3c084b90e8225a43548938831b17241d585c322d24aac39b40e5839e072426b89c502a624541a386f5037e1de4440881707361fdc421889f11ae25444ea92e301ca097c0c6881e84bf135c4e281530392073c48a834701c618d42d2868f12d2097c472872f033a19d433b876d14a9097e0e781c909ae27140a98915068e038c31a81cb0cb2195c2e08a5100ee097c3b1846081cb06fc4e28347102e27543bc889f0efe073c0e484d702a6245407186350396039403b80790b82171c32d86e312d127560e781c909ae27140a98915068e038c31a81cb096612e42e389690cb6170403b8cbc938b069457b49878396073c48489e309ae038c15382af138219644b4c1c9039627f40a98a62927317241d886ef0d2a038a46cc4d711b22d8a472c4d70392072c54148e38b920ec41d585c3059a136c57a424d84d60932470cff10f4e1d9246cc1c90396284a3bbc77709a123160e481cd00060014096488f8cba2f4226bc0e309ae223c83f825304a2113c33192109127178434a92770fde1c2c332488f8392072c0c18c6a908f1d1c95548118bde31723fec81111ad135e07181c90396060c63d85c90b86094c13f829118be211c635907f04a2127495f84890d0209ac6328c5b0ffa135c383870116b1))))) (q (q (q (ReplayFast.packedGroup 6 0x17241f88aee833f072c0e781c9120219d44d784b9055e0dcc0e6894b033e068a0d5c3ab0b861c3439c41a38766038a0cfc1cb039219d44d786030c0a181c4d189970392072c4d4899d07a6078c2f640e386261b92070c1c90396073c48080e1097212bc14189ae81c307240e588e7034626cc2b287570c6a0dcc0e789010b7606fc1d1819f0cea06ac4d7889d0d221df42c089ab01c219ec3a8871501c503860e481cd0396252c47392df13620c4c33a89af06e617242e686a90bee1b2493b85df0dca18142f380e0833f07240e581a3136615943ab863506e6073c48081bf134e160c0cf821e83471c34230419f839607244d381cd1296073c48088e70b7606fc1d186770cde266c06982a1015a2eec0cf85df0e2a1d442308c370d961aec4d9872b0e52267c4d8836d0b59067e0e581cf0392240432a8653133202744d2807b17d906762f8909281c7177c2f3836e81c33ed44d140db8392072c071863509ae036c471815b02c2068c4f5819d01c216942d48583134e067c4d983490e5e234c44f81ab8396073c0e489010cea1b8c4d7419f8392072c26b81a313d6036c471816102b6038c0ce80e10b06269c33d88e708c21c2c2ef865f04a106761d585c30de61cdc1c940e18392072c26b81a313d6038406d88e302b607340b0894b0a46073c480875901c618d40df81ab071a0d9c4cd81db033a26cc39788d50f0212e433b89ae833b038c070875909ae036c471815b02c207240e681cb1296148c0d5838d034627ac1b3899b03b6067c3fd8391039e240431a81bf033a269414e825f0b810a7603d825c83b707240e588e70756170c2b285631366269433e888f0e6d06ae0e481cb09ae038406d88e302b607340b0894b0a46073c480875901c618d40d588a503b617041a282a7033e16ac2b285631366269432b868f135d067e46b8635039206fc0e585b10e5e067c4d941db8396073c0e48901037e076c2d884b30972269432d89ae83b707240e5829c8357038426b80db11c6056c0e481cd039605844a58313039e24043ac80e3037e076c2e081ab053b15942b189b30cc626920d5c4d70396072406d88e302c206fc070875902b6073c48081cd12960c4c0ed85c10a46038c31a81ab1366097e32c821f8d2226ba0edc345054e22020d5c0e109ae036c471815b039207340e5816112960c4c29181cf12021d640718635037e0d24397888111aa0abc1538781135e1704259865b1349068e07084d701b6238c0ad81c9039a072c0b0894b0626148c0e789010eb2038c31a81bf0e0a16141b581a3136615941a4872f11aa235c3c08881096612e415389a5135e196c2e041a391c60dac06d85850e0a038426b815b039207340e5816112960c4c0e789010eb2038c0df81a30ac6269432b8663135e1704157834520a1068e07184d701b6238c0ad8161033e0dac2c2870501c207240e681cb1296148c3ac81bf1871067e0e581cf0392240425984b9134a195c4d7419d8cc609420c6c77501cb201416240e181b6135c07186350b920ec40e781c9039a03840aa815b121e257c52380e510421bc44338a390c0629145598aaf12a2228a072c0db09ae03840aa81c902b6282c26b80db01c2056c0e681c902aa257c0e7890f006e0aac52388eb01c618d42e483b103961bb437885f101ca0634074806d00ee01e42e08a3b0cc6419453e86bb0d7e1af434f819d145604bc62b418d8392073c48783b10b921bc40728603039a257c01b82ab0b861e7c3d1883911461a4c51f8a450c3a28e429090fc81cb12e425b8a450c3a28e2070c0db09ae038c07280e1031a0f9c0e781cb120626dc01b82ab061e0ec42e486f10c0618d41d5869513ca2abc45287f1043e074416989c8831b0ec42e480db0de2180c26b80e30392072c0b08997031a1a544d7418d839207340e584d701b605844a581cf120200dc155816301c618d425c8aaf11461e8c47080e881c3135c06d80e507621724378860301c618d40708821031a073c0e481bf03960f9c48189a113ca27740af85870eb612e455785210072228c40987810842158c812418d8762172406d86f10c06135c0718635039e07240df81cb039a058c0b08901129626bc4d1875b09722abc29080391146227c4098421000220ac0c6886b0ac60f2a0c6c0db09ae07240e585850b0227ac96f89aa81cb07240e58b6d02c226c2070c5c90762072c070886713cd038606d84d70b920ec40e481cb02c2219c4d840db89ae17241d881cf039603844f18909031a0aac15789bb12d2036c43388d881b7038c070818d09ae072c4f181cf12120abc4b480db055626ec15089c7072e07244d681cd12aa0e8c29180e5027a041c084886313b10396070818d130e23940e581cf12120a9c4e080e309ae278c15789690cb627cc2b484b3072a0e640e489ad0c6a06fc3dc87bb119a21a4397858d01ca27d206dc1cb039e242415589bb0542271c15389c1039a25541d883b5006a00e406e80db13de1884123824504f60a745f6418d839603844f184d7065a07240e584d701c20ccc0c689ad039e242405489c7015627d434089eb0eaa067c0d1819b13c60da40e689550b920ec40df81ab03b623641c78815213e4b920edc523062644ba0d5c19f039603840e489ad039e24240c680a9138e135c0d1833313c60da40e6895511d2038c1d881bf076a) (q (ReplayFast.packedGroup 6 0x17542e9917b0ba21f7c82f906903b20fbc12a84e3049e09fc34081ff05aa1b6a3e5c6a50f73138c16a81a18dba1b5a077c7b901de1f2c0bec65708e60aa48bc91950a8209c40d0837b02fa0d0c33c83570cd51f2e3e5853b089e41fc229849d079639a473288270e4e223435347cb89a6212c7e883cb08a6113424e8e6925123992395c2d50b0d19be2a0866e87a3441c22740ef81de1cac1e887b98e8e1d64337854d0f3e1e76195876d8a76405a3acc2a922f24654138867925051bbe13685d50ba617b4337853b0a9a134c3cf885506560cfc40382c705a20b54360c6e90da519be2ea86ef089d0f461e18657034217b4360866f0bae1a4c1e886310fca38c42d686f51a510f462eb8e7b07a216b469686f5881a08543b143d18c4e138c2ea85d30dea1b6c36b92350dba1ba4352876d115a0cac1e846f59c6a30dc34982d522ba0bcc58d876d05a2173c5a4863f06ae4a940ac89d2834311cc15491950a8209c437a81a106f605d41a1466f8cde1a4c313863109ea387c3ac847305521504138817503411b062eb8e450d82138c27a8e130f3a38942d68d1d0f4b10343d1d2d107911e762ea85d3066a1524936901110aa18c44038e41058e45e48ca82d50d021b6a360c4d1183a213431886c08e57195c2ea85d31c6e1cac2eb87e51c4e191470a85ad1a3e10341e487299056209c403900f111a0b1426986ff0d4d03be32b87290f3a03ba3cfc5d504a20aa462c479d84da1d1c00286570ba61e7431384e30b0e42a416a915d06360b440e581cf15f6025a3cec74718321e74709862709c6161c8ae82f305a109b613691b68f3b174c17184f509a2213443d8fb907de07fc244827f0d151de619a85491ffd03be349862709ea03bc07d866f0c62387c23982a904e205c2077c62709ea138c00480050cae17542e987590ef21b6c36b874d246a491c09781cd064e312c0a0839705a21db430b861904da0d5402f809f01de1dfe23883ba8ef30b548ae82f30eda0d0c2e7826d239e027c13f845303fe2e841e5476d84a209b416890bb0b861d7e2ad80da8eb319bc3f28e108e5317542e98e370e521cae72987470e56161c369875589c61b743a1c4d1129e1a92395cc1b05aa457458d82c304aa20148db901305a2134417984f51c291ca63f28e2701f6191470a470da38641fa37ac3a906a60d540d0c5d7089e11340d0809c8ddf11c480d46e38a560fea364c49d22f11b1e8bc85ec8d8321ec72083ef091245e235fd2ad20fd1af63108e3a8d5721549364693a0224424348c53b08a6113a347c10503b206248a2467788a6101466e466f8c8a388a32bc2630512093a322c4f50c4f1344426884b10f63f441e58aa907dd188624e861fa55e41fa309c01323b9071e0e38690817b15ac05e4607838a1aaa2e3c5eb20b917061de92228b730dec8fa45b1877a48822d7c42323650a862f782a0853b12ec14e45ad802240da2d5d2c319d116a68d691568267178c09945a7850a44ea2d2c0110b71038e29180e2848700a459e424184860ebc12045a384d630822c7d1b123d916362f88b728b1707248d145898bca45ba2c3c69f20f9158634f8ffa8abf0a448e245178bf6423226bc56d10e512de192886689670e0443141db805a076a0d1c5e9034512361af920288c318048f144218be649ea1f3c5e924f90e2e1c585a28767180455a439ba26249421ccc53310410e5e1938bac872b0ef491943938a5233421c8c5e717350e3e1938bde871b0dfc91b43738afa31ba1b7c5eb22c10db60168cd886d341ac140c4f305010d9e20c83c88667082c10682230442485a155c00f00ba03ec191814a854f0efc30085de85431a54313429d8b7e171425e8b86850711b456c8173089d097e2b085b30abd087e145820c83c713ec1f641db8bfe0bec10641bf8ae61cda0d5c3570e1e1cda0d1c01704f607b20d0c4c101ee03d4008800f013e0094575419f8ba6118c1ee84bd089903a6849873a81c3036c2dd81cf039206fc0e585cd076a0e8c0e689ad1202252c1b980e1035626cc2b2819f0eae269c25785830b621f040d189b101d21c543a886a90d56068430190b9135d03a60e481cb01c206ac4d98565134e160c2e683b503b603a44d790b90cde31741b740e98392072c1b981ab13661d5c0e78901134e12bc0df85b10f4a0abc07480e700ce40ec3d4810483b707240e681cb1296073c48088e7006a00dc01c8997134617241d885cd076a184c1238245088e17ac84541a386e607240e681cb1296073c48085c9076217341da8a6f25be267c4d5830b021a04f401a80370072265c4d18623088a1bbc12285fd23c5067e0e481cb135a036c07081ab136615941b981cd1296073c48081bf0cea26bc3ad82af09721a044cd81a1033e26c453792df133e04bc4d5830b021a0db42c08ae518a106863ad81c9039603840d589b30aca0dcc0e6894b039e24042dd81bf07461c543a886c90d9626ac4cf812f0b020434348872718ad067e0e481cb0cf6239c2ef819f0bc60dba0cfc1c90396036c4d680e1035626cc0cf8675135e26a433d88e70bbe33ec32189a507ae0dba0cfc1c9039626b406d80e1035626cc33d88e70bbe067c3548675135e1d6c1b981cf120206fc1d585cd0b860ed430186050c0e268c4cb81a31356160434886450c8626644d281df04fa0f3c0d0847c8347) (ReplayFast.packedGroup 6 0x143a23dc47b0775284e0188421046245c4105839314252a5e20284e307652a5623383bb09261132541c5d703b9280e50186a494fb41fc22685910ae2156a537c49b08cd29a604b8bd7013d299e0048005085e0182532c1cb039e025a433c40b10cd298e3c487dc94ab08bc1034a5186b24762445d25b081a407a384c7270e111f6644587d8949f0b8c5234a4b8816464a524c1d70ed31da41f54a4785862c6c40082551f723f8412749ef8baa174c4f74a459ffa1342521c2cf01dd2906206876286b70d6c04f4a3f8ba627aa51ec40d19b90fa6227844d0a76122426a902b07d11dfe00485d323b60a4432b820d04a60de4168446788ce1dfa51dccf1013504ee0048291027528e61aa90c68e231c441ab8736946f086c9324a31a0fe4aa48064a2b96960b12514c2c3021a040a513c7470e35287e011820a92ef2bcc50f810b12ed06de2cb81b692fb17842ea85d30b6a1d34368c6db23761b424adc95b144e04244be414b8632052a4adc10f021a256a510c09906be026a50ec40909c105260a4897a94330e1c0de4a1387e23f9a508c2d5040d173e0eb8b4d0fb50d8e2ea83630b9e1c72500c189013d219e2068d268277174c129824f04120834117915d232103be0778867027527a644686a4828f051c09c897a90cf27a443389d3985226ee14885a890cf00c42e988671056228e3ef8807117d226e33c866a90cf0f2c229914082770f0c26e80ef13d204ec73085d310ce226c70d802d13760f243b1882b041e228a4ddc40b1cd5230619582a89137496c44d8e6a90cf174c2f089bb1c3600b443388c107922be4415861b1147201c45148c1805a17842eb85d3080a1034694801104620184105811b001d219e2f08e1b005a174c4608867238126ee27a89bb13a504ee1e184dd01de27a409d85ed08e6150429d8a011cc6134c4258a0b9fbe3f4444181d70c170f2430586a494030f0c2f6863503e62bf480b869309a6254c37e8349109615a43978fdf1fa2220c46881d703b20f2435287ed054a103420591509137102c80f413b81de27a42f0813b1136399209dc5e101de27a42e9813b005a1a4c433820b05aa0b0c4ffc80513fb20a480989f9879627d634884d290cf083c11891150ec6219c2068d28827703bc4f486450bc20f0c26e813b182a387c34984f30c62388471186570ddf1d1c37749f38e4e069c16149ef8e8e1b4a4f5c7dd100a22fe45f81d68eef17542e986d70da614ac2cd850e8c9313443bb884b1fbe3f440ec8649079522fe10788a3a21a0b0a434c84b10aa3f7c434413b8bc2180c45084d11602114c4258513089e1e9c7e8888311461aa4964810502060f243528e651c3e14642b5813b080e1b9422f8843117d27a671e89e193c230640f9904513c9279e118806093cb127483f92bd08990f4641483d093c338ec3228e1313c2390c4f1c29103b5278646b8e3a93bf00b42ea85d305f61d1c2c3820b0da6140c30c83250de10f461e8901093bb1d1c33749d9a2f61f7c10a8c9512d241c24ebc40d079125464a8840093ab13cc60e49d3983a13d473046c98a9a113a35ec7dd03ad0f4629d83d089bf1b7435244098ade15dc22740ef81de1af4364840909be39824e8c2a9232a270e1958ba289bf270c73784df1c95271e20084050ec5137e27184f70ba6386c0178401080a1d8c26f82171cd5270e73789c30bc213444258883117a39aa4e1cc1d1377271c736489985d607f48398a928d93102407783c31376226427186c91386134c29d844f08a60f2c4e0882a8d9326dc2e98c331cce12743648b7b20fe0fec2f6842b0c2a0eec4e4c5950d0522664dd89c51131271e43388a0938b13444e1c8551383201c83c49bd8a76113a44cce67093a41fc226853b08a622624ddce511836392424e907f089a114c95e83cb005e209c70a900f09ee3182204c6bd01de10224dbc49508ce11324d8c53b205d26b683489a9a026257e1f7894b89124692204c95f081217844a589a89357102c1e490ef20d526a640f8e74934f102c4d2d16b079126761e490ef07d922762eb848f80224062204c99d1cde22742798fe30ba244248079069099e102483583ef0ac6101c2c1848f1856309c63c499d91ae26724d0c44f089a14ec244902e933b39e444dc89b0d25266e3ee899991564ae24c3c215192a07ec4b4c2551631257e7288e4b11af13cc31346bd81de235c35e494b85524654195827f1fdd1af635e8e3c91af390c27986271c7903be07788d7129638f24aac6dd0ac125462718c1c92971784154832b1c9639ac10b893983ae24567ef87ff0589243e84384d09213161c136923f0ac1240e20288e692030094217840091d71ebc08a48e9858608545be87fe91cf142c472c02f0801137e202842f0ec6085469244dd89be16f426e48a39fbe220c45148e3842e075a46cc2e32569235e07788d71c791d4e2ea85d31fb222343a948d79cda233644d88c19fc645ec884888d0fbe228e353864903b11d4e35386a50e4a1b7438e86d306561d4a44fc4f518cd2276736889b90ce223e1e58881905621ce3ef8869900e47ca433c6410c7a0764431c6a7109322343ed484585aa138c2c348399ce218c473648219cd218c4732481f842e102c3b14817a2f60b8c409d05f1fb61fe695981fe8fef45ec3ef81d904aa09441958fdc8fe745dc12847d38912))) (q (ReplayFast.packedGroup 6 0x11c483f80d50b2e156a347cef508e61a3a377c79f04e61b1c07d8ed3203e3cbc64186350cae423462c86ef16560b94796479fa10e1f4c3cf4b358ba6272e252892b052e41fc38b868a8fa71eac59a810502b21dd23cfc8690cae1b1c07d827318c64b4c59a8ef7139614ec3cf907f1df218c43e94c599906138c27988531e592d6e3188fcc95bb1dd487748539fce161a0bed179094a05f23cfc9dd0e8e214c2a6879f09c60cfc48449cb89ba0b3c31a8657211a1a3c4e58add1eaa32643774add8efe277c66249cb8c6a477c58387271eae33243bf46c78d8e17ac2368add089e14ec2f3868f09a6403c7f1907b01f91b1e3638273139617a4759826924960cac83988031d6d272e36385e904e600141348a65049e1dfc13f8fe10fd241cc5ad90c913963d4a5adc9cb1ead1b1e1f18c8104e61b1c7488273188602844db86570efe3a7c85d821703ae1f5c7ef8fb910ee2d6c0be8eb296b7180c31a90b916b63162877c2170fba1fa4871c1d512d22af285dc27318861dfc74f8eb10bc23acc59a853b20fe122419784f31d6a1f4c4ee8c598c623ada363c6c718b1427e0ff827f035131667f08273213e421c62c509f9fc213d413992a311561f7495c908d99061dfc78b5087900a1f748f95073877203f20bec75902f940ce91a834296b7085c2e98abd03fa09fc17286850e8e3ad2363c60316b640cc36349b1891226c2806c21720191dfe2e980090efe0a44832c20d062e08227f0c4f520d2404c4a58b60990303bc63cc009094a31e483f49a9900226a440248538e8e277429d854d09aa214c3cf49a1990220023b6cb61022e02d40ff436381d6016a139c61f0912269c30f89a104e61a4c2f285e9094a39cc3188e7704d2093c925868106561db433742738c3e12244d08fe106c6103431384f309c61a4c4fa80fb0bca17a46388f0f1e1a351c31882731e213f8632289a10bca17a4764862709c613cc34986311fc127d603592c1204a0f1642a89f486c70fac41983c5201e27d2139c0050e8e161c33782f305f211242a682730136027c0768363218d40b608380fc98fb122404749a193420f8c63e902d089e14ec87b840b20ca41cc2f084d3109621547e8888300020f2c035901120f63b6c83ec63d0d4d41ee07d855520ef3a643188e9ca0e73a5c07d90451db141968169050a0bb1d1c3425051889e40de29d9036a08b01ac800503790d2134a4d0d02d134140ce24489b1089d40b65ad860308a6187c24489a5080e0f2c413900f09a6223441587ad114213b42798b7d020a1a942b38606a03f1524944500d85c607f2804c13702293ff620587a29ff70bc41064fe785f224227f0cecb189a3b3432b858722ba24227edd2c11e853ed60008f43906e21544af4d0380d64092678ced901f63a5a674c1a906824b5266cc5d3244d334627a902d15e532f609b8102996b44b4651c5d3051e096c12191af22a931f659e80ee98f7122430f4c7992560a5c637ccfd01a9319e104820d062e091a630d25f01dd316662c85e30bce3d0a62ccf290bc23caa610c2f123211f660368a428c9b1f64326488f90d2134c29d844f08a6223a077c0ef00da308262bc84d1ffe2c463d78a4982ba045a417c21b082629220b9c2e7224103be0368a4301de022c2368e3908e20b3c00484dd105e03ec5888e2881170014227844d1012130407b8b97075205cc0454be985f6082a577caef1c3d18e631c860e901300144048ac7813602641af8ac6947f41a45b0428384624432077c0ef050603ac4048a3f0fa12b963d68102947f00242248179019d2026002844f02e60262141c0ef01f601b45728be901de03ec5728009000a20bc589828308da0a740e780ed089e14ec2c981730a9e0eec04f843704aa0f6c2989009041e20240e9482f80da290c5728e1709ea496c595901305c628fc72340ef80da20bc0778c219c762fa65218be91ca920be41780fc9823001496c8a6497bf083c2e74b3589a640444a9884b0c7e2cd2077c06d01fa20bc52180ef17be2fa6236868e97bf03f441782cf09ba38a4347847116232c445ebc001254a2dce42a84d2962338a43f28e5f04da21a486384d302b2273a417c00901d620bc5ad8b11039a04640a080cf0946119a588c009000a2c42417c0eb000a113c5b9882e81df0b3c03680ef1c4a38e43f28b1308da3914244844f0a76153480b90310656390c3a3879e97a3086c5e0c7750d792eee5a081d6977304e410d8a538206294c0eb4bad9d2a35544458f2697471dd45cdc10502b2134a5c3c00901d62a1a5bec10324b20f2a5bdc40d13492dce2ba809896db04e420c83670f1601125b2c5d30e8e48945fe4b638436474a5b0c4f507dd2d6e23684730bd91a3e227853b09a6212c3d38fdf000a1a3a5acc453206526c627a89b08d8f2c4c3634b5384aa2d3614b824e96970564082408f89ea023c92d47678ece0d9a5a4cb3d1e4920b6067838703710fa627a840b15e60fa44168453177d2d162528b12967b129430f4b1f88a644a258ccb1308da12244d8844e96071dc492d4af788162bd61e490ef15e713d41f649a990f626a2572c06d14862b92577c6311c452bae72786311ca52b9671c8e3b1c262b7623689a189ea2682563d0c7012a2b1a045d0c701162b1e2ba844e956b16cc2de850e9567025c04d857f218d2abe16890bb0b92) (q (ReplayFast.packedGroup 6 0x3f227f6c44f08d2406a7f0c0671c4936be22d9026976301a40004adb84b20762208caf32056496a1ebc7a70ffd03b622d9108811703b42f185e50822022c56d83d71d2203ec8b743d795b6022c07685e522c20f5a56dc08b01da10442f285e10c8a454456d80fb078a01a476d8e2523461a4a5d1c18b139d06460c88355238d2b6e004916b01f9022e07684110bc617942f0808b1b96374c349863120a6375c59a8d9094ef174c004911e8edf18c43b787088ea7016c56d806089bf174c0048fec85db1d1c2b085870ea61b7416a87e70d4a2ec495a417d93de05e644184de81db10446d7817d174617a42f5908d0bd617a42ea85d301da05e407d8a7700d2019c77a8e291fc23f8c60e8813111a138c27982d505d93f863188b351df129de2ea85d300023ef481d8fb5115a3ee47ec84e309e64ad416a8bd705db1a940d08ef682f3458400480fd02f2019c2288e1682f300047e68855115a41ea076c5eb0baa174c0bc80fb05da29dc7f887e50f561e9c40288ab10960b0c16288bd0d4e1a9426884d305aa0cac39286dd09c614ec0764a779dc209cc71442ed820e0bb20bcc5eb09ba03f40bc8e9f04e60bb470b417989ea3f844028b2b011e496c162848910960cac83f87a704a205e408181e514ed42360458ded011642346ec91611b5203ec6dd8bd7203e01ac6f88b351b29423600482731b2a42346d480fb20e636ea846c5d309ea42ec5954ba3882236bc0be908d082217542e98ba322d203ec8b785e7231201a40338edb1c4a468c7f18c1d1026223427184f305aa46128d1c631166a3b7a8c4c5d50ba600047de903b1f6a22b47dc8fd909c613cc95a82d517ae461635281a11db945be8958ed2a2d310445d19161001203f474885e71d3245a4033916b9c2611464958297094a11428b4cfcd0c621b1c74e51619fc24506171913b8fd2201495a4ba3882217542e983d705da44ec07d914117463fc43f2880511561e9c16282c3117a1a9c352884b06560b5439286dd09a2134c271853b0dae1c847a551419da209cc712513b9d1e09cc70942ed80ce2f5c000903b1f6a21544568fd909e613b426986a70d4a0b1416183a5061a0d94176886487af104408384f50fe203f4033913b059e2cac047925b0912212c83f844d0f4e05e41eb8a77020544ee78b82731c714236208808b1b96179c6e990531b2244ec9538da501f636dc80f8b351bad414e045841120a6369407d8db720e701ac5eb50538822022c08384f501fa307436386311bad05f60459073211a17ac8298e5902fa4a9c75880fb22563bca829c0670fe22f5c8298eb0a11b022c839908d04e63c749538e9701f63b64895c06917ad4236794808b20e6448403387750fe22f5c455908d1db141ce6f585eb1ba136be7fe91410bd236bc208808b0c8a0f1403490732256451607d8f0ca0e701a422d83cb10521744318914520e5454603383c4a28b03ec3638ecca28336bc2088ffd0c8a3a5c07d8ed9227b01a41e24daf88223ff46d7513b9b2209cc6e4512f857a42e26d7c08b1ba217a430f8e050c8a36bc07d8dc1190244321e2d02500020f12895cec90bd23a5a890ce3f0bd6396288fc291049e077c104510d894a366a452c74705222d523f8c4f51f6912d625a821d0fe22292883c45b09d5104620890ffa10e2e8e80987ab174543f60348774a1770b5487850739b823c3403386311c5e2cd47884c218522093c129820d04120de4610441183a241cc1678873210e21a4456917b0f563f8426984d10206041435386a50a76139427681c50ace1d5c37d8313089e152c1eb83cf10ca216c57c87c11036104409e508d8bce178c07d8ec90d8e1a9c3938ecca0e741cc31a8873210e21a4456917b0f561a9c26984d1020a1bec2b684d709da232c42d854aa0f7175407d86a709a61c9437d853b24123ada839c08b20e603ec4478ef51b7621cc434825922f64b4c2688b1b0c623bdc27182d50b0e3be2839c88f011621cc843886922f63f846d48eb304b24b4c3188b1b09a23ad44228eb6a0a703ec779505183a217b27f6c29123b6093c10482b904f91f1e0938fed201902e682980b882d705ac3e388049013102c834882910113fa67f481d69fcf09140f44ce989f6045a05dc47322f2150413882a9232a05c42c9867901764a0c2ad4813902645ea640c06b25823f3481288ad20f931862aa907e98230b8c7db489785c623a2429c06b1f990146229805107d520261f58aa909d51e6e318911e8d8f155483f85d501df155467440ed8e421b5c7c8408b8d8e03ec045924b04d202ec51c8005049e2a4415a829714d2299404f832b0bd6137480b82c50a7620043ff907f10f6220c24484a107d60fbc3528467080a138c36e81410a7102ee0028471089e15d404f408b8d8e03ec1f1800501de178c58985e708da304414e8489089e3184404853b0142035c817808b09c613cc07690b9112e2dcc3cd88531db61f9405d48538a7640bc27984e32022179c60880fb0c6202ee2e9885300d602ec13f8253239e1a141bf8c59871a1d1c1a148539dbe214c76e489781de11b482846ef8a76225c353468f8fae1f6c7dc8fd9157a4acc1624273801232d20beccbf19463d42077c2730dde03bc0be8f2a81df1b1c377827301f61a3c07d80ef0f3f466484340ef87c603bc59a83e3001203bc63084a5052e) (ReplayFast.packedGroup 6 0x220c30581fc91730b8c946439988020e6436b447b883233720bbc177117111de23b847aa4fb04e40814b6388322d8a93dc00913ca49ce24e807120fd49465289281059148962298a00a37b105c1e448c18aaa1502282c45311b105ae0b582c685570aac02f42738a0a46f209dc13b04e623042f4808b1f2a174c9669225095239b2912c273118204ec2f4808b1f2a470c08380fd000228a4033845302e237fa460c621118123662aa844e9183022c2f4813b0c3e23042528e64918304ec04585e913ea0f1477f80671bee05c42298a2884e74894460862124a238f48e1880720be09cc46c8f1a9487290c6cc50e3842e438a91bc96903a9230691b813b24a248948e188071e7a000403388c11b9d49469128873238548de31092258276022c91b92511f2a3cc491285e10f8e3e4a928c08b020e223c63c8e3aa48f1f1c7cd52378276022c91b8f951e6217847c9902b1416019c3ff8df31183230416252378276022c91b80bb0116223c91fc3c500ce373291bc88f1e6948ce0348d98a45f095413f8ab6a44b022c73082731eb10216034845b031602141e552238fd207f2910c45b00ce409290fd2b300c9485e1b0871ca407174c00491baa3eb0f0c31a91b2a3c729bc2a8854d152947761c58182a38f00048e14a139426240253bc06b19b918f608782c682ef00244958297095205dc06a413b8276041c07e8a2908a6116c045863d0a76113c0b88df3235e20141618a7705c6377231eca2909a6254c807863d1fc528a645083cb10561eb44038a289387270c12751c589ee0b9c45dc8bb1525470e2e98009236129be83f8a6f089d42760cd8454919f1b7c27b88ce88ab4274269413b8276022c22a8f31235e201416182c505c60cac8568f1a828f051c6a9413b8c42223c08380fd0c6a0f0c2f6808b190e04ec3638f191e7227ce17189f2a377127c94b921ea367002424e89e5089a170c2e681cb039e2a4424351b190aa20ac82351af8ba600248a2c8292026411e82383c888ab041c07e814f0116174c004908722d621a43d58829080a134408281030796138c27484f1021a115420089519636333c05e48d5a32610144a84461a0fe118422648d182be135245cc009095224ac41a829701aa0df49634461889242dc8e1846090bf10ac417c4ff08011f4e8ae92350db51f0627a88a089bf0b8c3ba913a82fb0cac0c6415b867e094a06fc5d52035022e06f817d0116056c2f585e71e79056e0ad80df02fa022c7c185e91e4d12be74880fb1da50bb62f18f2682fb022c0ad80df095e1f043e985eb203e3d0426f8f1b02fa138c27982ed1e7d05f659584d105aa0b94425817d1e7d137e0458c8b0c6a137a3e9c08b02b6037c25787c11e4e41cc72b892b052e0cac12782c504d2201487e8de88f8346b42f587819d2a03ec76b44af895e17ac31a80df0116322c95384df1e3512be06f815b01163c9c9538a771e9d103e8a28ec881bf037c0ad808b081e17842f18f82881f421c3d581c310e622b43c4886901be22e40e8815b01160b3c081810509a6134435386a50ace1394276875706261f042f38fa722f61bec26b88d111aa1eec3c0813d081e086c02184af105d1f063ab856707c613747c0917b0df6135c46888d50f761e0409e840f006a110457c477d84aa4ac206fc0df0fa6266a06fc8b9210e21cc43484d309a21e243d588ad25a6139427681c30206041435386a50ace1d5c39687270a960c4c432885f10b61f3c3e0877d1036063c09e80e3081e086c06f8042a35b3abc07d8ef0a34b053c07e51a3865642b27f9cff3201946264d082c6a2fb08c48be48b990e6215492d477f836e42241c5872289bf1dfc26f41c59172063a0e1c1c3038a03fa891c0e3224604f27e0c40b22d50a0e08281570589056e1418fc108160f24415882710521eb4403900f111a1744269810505860b14353834f06ca1c1c0ad84d70ffb1ff419b4fc18506022c7e08b87a31217a45c351899f4e179479e4fc190e621a48b59087105622b496984d309a2101c3d583cb0d4a16042b18607020532067e08af2970f178479d49cd9e0e17847824283939a1794141808b170e36bc6fe840b079220ac3d68807020a0b140ab8000970f2734925832b1fba0b1440287ff1052220c83e83ca939b0a0c0a786350786022c5c38481059e06444668dcf08b6062c4e64b878506053c03688cd1902290c16783c30c6a17b404580fd09ba2e1c1e48af9104e20a430a888d0ba22c148c2c6370d4d2e1e0048405081a35542d28119170d45be42b881aa20f1b744f74283a30a0a0c2f2916f011636fc782840b220e2094415882910f63ee440385d10c623c2c53b8ee5256a0fb416a82e509c6161c7845185850645bc2f2808b1e0a492c205832b145545be14180fb22de0f0c26e83c30c6a022c24085e5230a116c6fe8af71b59461657e83cb03ca20ac40387f2a2df0a0c8b7845302e309a40b8924aa2df0f2c4158807175b45dc92542838116233476b88cd0c6a0f0c045800901f617b42e98bad1d2a13d49538b2b05063c6a8b5c873252145a641484eaa23f447c2f485eb1bd9447e6e585e71ba5423682f8807256933a6195892a905b20b40684795833633a2358c6b103c502163ca8084a0f7116c66e5053842e1a3c0eb4809901243ba2d0c5a1037140ae3ba9086970312245c0502784b2)))) (q (q (ReplayFast.packedGroup 6 0x46cc1d183ab0b761724201907f04d6144412880fb0e320d0a912cc5101f631d25b6c5f916da17e433b8903001248948d8880725fa41e47d6530f9d8603ec7835225920600248d892fd1eca3b0c91280fb1cda4b04783530d82720452985c70f0cd94bf605d91269d9f3c4c07d8ecea5eb0f5c08252e79dca03ec7514a679d9603ec787442f9dd603ec754411d885e240411c811d14cd4abe3ba91c2a22f00240029116a5270e8c1d592928cef17f433b92ae93d700244f55127800a449a963c26b23954abe97a85fd16da4abc97392c71e354abe5b681f325fa4aba5b6c903017607449638b6d260b4c147b252e7801246c451487ad0fbe114c08281d900fa4b9a3f6c807236108763f6821c970b09c45c24149820e00d409c8148a24f481c13583ab0762449a97ec00925f94c261eb8102a60f15cc3325305994a481c78d530380d622e2980d01324d909ce2fe8272a5ff215c27e52f58bfa4bac97a52fda5c246c297ac5fd25ea2ebc05d800d0bbe1a7c24e80fb12064bf497f87e501763d0467a9206a5ff240c07d92fd01761e046359206a5fb3c1c3f28faea40f00141359206a5eb17f433b80092362201c97e92f51d294bf64818ec2a1ef152487b52fb8746170c1d5875f86861d7a97cc2cd04d607c297bc46f0a9e113a97ac2c504d633fa979c82906cd4bc62fe92ef801a426a976c20f03ad193632681d4a1c7417c3ef90e2a5d70024974c87323614676173919c86c700240028362a5cf00143d687df100e04140ec82c303120954171809f1bb923464688caea5b301ac0cd92d9207520f641e8336a5cb0b540974903919a240a971c549066a4276035909ca5c3201c3ef8009117d243e64284f7121d4b7667692051c014b6e62992051b65240e2fc8902a5b31ec408b52cd9dba03ec74d49038cee240a92ccbcf240a342a898d27d24b20d9a553c5bf0b6e130c2ad844a9207240c96c92db259a001400480bb0c9e2a9c9568009078644c4924cec101f63c12553c0bb001200146d79249249e089c5538c04a49302ec00280090c9e0f0c96e9131a2620d9c413900f09a2138c92485c913754b7e27b8a4521954b7667189baa2632f6c4dd464fa262193a96dd2cd16db2db400492ad25b52db600491c11376083c1128b6d17b54b3696684a91c9602ec00292892442377296dc0bb0012001467191b10c9e1eb493e8d80a5b3240c957cc8b13763c6a8face9d01f63b7a481d2af23ea240a386d297093e1c34931507184fe41c2481d2c712064abc05d8005259a4b6407d84a91c5a48849448dbea5b302ec00284a91c3648849448daca5ab2e7c7624903a59a053c00491b101fa4b0496c92db0c6249b419a884b1fee3f4496a890307914b6e2548e70a5b300248d892c1100e4b3405d800d213641e496ac4a91cdd4b4609c80d911f94b1e00492b985c6474e8d8880705851e2e20c821906ce1e2c8e952af8cee4abc95c8780a57b384c07d8e24a5730b8c05d800d00124ae47a0863111a94ae65cf8f3f256b13dc59552af8cee002496684a91c7a47c696091b0885f08e421791f114cd19de004849d24f60ffc33b844ca503138c41a51f1871e18aa327d1f123020894327820b03de0ac41c0928105a14ab611391c0a49f415c11381ef249e07b2955d28100994a9665292051bb94a462be8486a51348141348a64a44b00248e3d12d02ef0a3c2d44123824605da8e1c2e5227546be22d83caa33b3a2c1718eea974710148ce4b0984aa092a3dfc2e31f9d190e2fe909a8277129414b8ca701a102ee3df80bb011604ec07d85d5001a174c3218eff15ae46bc76a413b81161efc09d85d5001a174c3218ebd15ae2c2474946438c862e8c07d808b0f7e02ec8d7c88f1df52e8e321808b02761efc584c88f1d71190e04587bf0176190c07d8ed50f7e022c05d916b1b7a3bec30f84a50d8f48847154643811604ec3df8e930276022c3df80bb1d0645ac6d5845b079620a475c85d10d8e18c475f4417876e185429c40bb882e190c87f80ba901f3e542f08f928c87233404587bf1b5e190c2f2916b1be9190e40787e501161efc79c8bd700d62cd471d44178c86105c05dc08b0f7e053c1e180bb0bd213748b58df70322062c03489cf031a079467f40bb81161efc584814f07863cd405d82cf09ba37340c88ba296131efc0458b090bd23e52584c7bf01163cc2321c643161141463ff88831179190e04587bf0c6a180c1e185ed09ba1f946d7916b1bf62cd43218d969613203c1e186030c6a4142407c08b0f7e3cc43df808b1b5e45ac6f947bfa38e04ec2e983c3238646bc96687ad100e22ac16186a709ba041408181c3058a1a9418983650a461efa3e6c5d50ba6142c36b47bf865615b41a4875704a6094491280dd066e1be43408b0881bb203c40587bf0f9a205409e818f01ba01b4062892ca44b079416741238012048a52dc005055209c452d516b800a09a49258a5b86560b1440287ab1052041491283ca882f04ec439908722d620ac45687ab082a105c20c83cb0d4a3fc408181050ad60c4c3dec13d08be210c3de412389520a5c41a812301a9190e2f2814f00d64b043ba903b204a22b440287a908a61a9c1628105089e1134321832b02a6164c921916314b5471e8e391af238620143d68282a50f0d44166528384d2270c925460b900220143ff8fb91052) (q (ReplayFast.packedGroup 6 0x13d4173931718ae058c0af89a12195315e27a8c5709a92c46588884c9afb481c7d64d4d99b63cdc9278f9c94b73c6464f92051bb521060a380bb071f00345cf41478cee21040a38a5b1afa3af430f8489134e19dc420814714b635f405d8ebf23ea00240028489134a1014206838f01f63c446a6823900c207bc8f4813f05990e3e00480051d9a34ec11c8061071e17bc3154ebf9082051c52d888f1d79202e40583369d7b3b1c07d8f0a9b573aac07d8eec9afb3c0c07d8ebe94b7296c92d8855082221cc20592a7028e02ec00480050c8a3d047b48fab19ea493a626c40518431b743154a5b828e19dc6108f39189a3d842fd8a5a989b337c05d9207240a45047d18dfb105246ba610c1472645296e66f80bb00120014327924f1afe44c47cf4a45844e4952500c4f3148a3f924f5ced501f63a4a0a3ca0113d6051c42080bb14b603ec61086310f0231ac90280ed1b7d30863c09293261d296e0a388410176296c3188781189248140768dac94b71e047618c49240d27ae50089eb028e21044398855105645ec26984d107960f2431885430e0e1394203930f058a296c40287ab0eea04145768073180e02f2500c9eb111e187c0a3884101761a4c3188a0101f60f14252800518424a4c9448e3100ce370a610d2bd2366019c85d8db69403187c25286930912210405d83c5134a102c6268a01244a46cc577920500ce36c2500c695262a449c70989f380ce36924f5c147108219dc05d89510d26223c318829892a33ae407d8efa89e3386407d8e2a89d3001427480fb18ca3b549028dbc89d33a4c9448daa85330a6499880fb1d26311490342999d7a03ec77f417185ee0a641064147828e496c4258855100e220c35382c50dfe1bf48084147820e03f40a3817109d213c4083933a89e319dc4a890551ebd13a6439867710aa27e426884f71f2d05c60a386770176418c50089f31f41051e420933d09d24cf40a3810701fa19dc05d8009000a28a422989510bfe13c4898864f02e2449c687845b1af913c62ff86770012321c61041478d52041c07e8677017600241e184dd145213c422982d512a217fc1058147044e4cac0b8845b1be9254622980bb1e324cb40b8845b1bb5051e0838f33059e1634118814689d319dc51493470bfe4b844f58855105627e43d584d309a20f2408281030a8613a4258810d12a14d1e33b887313f23d6299ec6070c170b8c30582c28c0f0b8c35484f1965628a416184f1100a1ffc3d588291106041408183c90d4a15ac258860694030b8c33b8005163628a4161825508a620143d5877513fa041403a8a011be54cee2fd8009267a43c4148825304120cf45f34f479e8e4cec722534189e62712420c8410fca02ec9a393410fca053c05d8daf1e824a4c7d753478fca02ec002913d13ea187c9a29289094a391285dd0bb0a814d162528da0a6833d0467a92051c0521069a087f70fca21cc42a882b111e13441e584d3079213b42728cf319ee14fc203881d17ae2104034816315da190422f49f9905621544fc53418fca19dc05d814f26823ce49498fa319be36bc9a1d2051bf54d063f293229f4b053c40392c11f4a39a2991c67710e6215441589f91f313e9699b91550bfe0cac8658fa4a177164c99182712175493e2fa924ea67f48146fc47098c621c2299ec00923b60a442fd8253266a083288bc5f5222d4cee2fa9337851e473c99b533984b6090c8ae8be696bb3cdc5ae82e70ef127b617389eca66f455412d933586f20d0a4e4c4491392156a999c2e709ee4b62949d20704d64a4a998cc651dfe481c76a532f99c63e9c9038f3a989b3a5c62692071d914cb67ae8c9f240e3c62995ccd31f36481c7994fa199b63e849038f36a65315247cc5327999a163c73053258b2a453634a914ca64715cc2ad5321878a4c7e89e806b1b3d1ece3d98774a63b09bc19cc33904a104060a8810086b71504239827b06b60f9a814d02909a14c6e1728a46a5d709544e1c9c304a148de34a8628a26b083c89a516fa0a20b0a85dc4730cd92db61078fea95e3085c46846778cee00245b690bb15e20b8c831916f0f8e0b0c40288071052404c8d889f90be63ea28b7d06305c644ec414901313f23cfa578d0bb0cee00240028af122de0b9483c8b1b100a201c12a87ab105227f48d888d1020a0f2c2f98217031201f4229809f1bf945be1f1923710e6215441584d309a227e41e583c90a7e151428d84b109fa33ac677916ea46f21cc42a882b13f242ce76280fb1e112bc62fc90b28243053c07e83c305861374167880515e21eac8098121020a134c0aa8a24a16742ec5b6867721660b9400491b120be201c3fcc7f91fc942ce966800923624b040918e42a0c713dc4e248d191a23f94195825104a6095413f81d520c642ca468c8010ffe3ee47ef923721651ece27b87b32026234285dcb6d0cee42ec975931b10e6215441584d113f213dc7b3531ba56a3c82975d31b0bf24baa98dd0bb16da4c442fc89031e3e00248d88a5b0f5a3fc46e45319948a330298bc4f705ce40ec42887b11fb2045c0b090caa62b09c42398668a627322c4dd50bb8c0200248d8880721760b0a95ac2e725694c4674780fb1da146ce74c80fb1db52db62fc8b6c909f213c0b446bf893e1afc9314b6d96da19dc05d83c3236607da97ec06719f146ce00489e5093a) (ReplayFast.packedGroup 6 0x1b842f983bf0d42203c33785e50bbd19be79f866f1e81203e2f981f7061e27d42f2880d8fca3912370c1210fca4ad44478fb08c0f17bc303466f866a4b7a303c1210a0a223c30385e50d4207da303c10716ba3ce2282c7e51f310a661138242824317c414c81210a0a19bc30380310dc2179464591f1194638f2303c66f0c061b842f286071e351eee11c801303dd1ee601888a3236119be34f85f10dc207444398855115a46c4337802b100a1dd487e806b14851b861df91648a0b0a6409086030a0a179440788cd1e61141614c8121199a17c42828f310dc23d6484d8757800e002c92746e18be21636171909b000e21ac87e8bf48a0b0a640908ccd0d3e17c484d800b0a0a16340b88e6100d64b0481d8855115a3f64337c6a509a21ee4161417184860a3c0b8919a8a0b0a640908455949e3d62090c4550a0a19bc44785f1061e17944fa8c1923c60482337c4ff0dce158222ac5050bc217943a3869f111e2cd471d806b033644f46e6826d0cde14ec2a684550e76467a282c3c122c90a663f282991f32141440281271ed2145e8d182c48a0b404c26884e3106a466473842998be20a6424e814f09e341fc2268a7d0a76114c1fd84d3080a2efc425429989e20a647b044f189e20cac49589f51cd113c617189ff058d13a61718f1a885f01a445c438f84d60944334866708de06aa1a3c2c72602201214cc5f1029e27e499b89f51f4a1f7c40391f31c8a30dc01885a90b1a0a6219bce53093e3d82187c02b23750a6621a9244824344f46c840dd861e210414c80dd0242141492489ab21650c3e282812101ba0a6442085ef001242cc27984d110aa4d0497392e1255a1e0214cc6770242141406e8950828f3aec07d8efc81bb051c05d85050242037414c830f0c3e12241ba800d24c2002419b86351f390cde8938ece861f0a6406e81470242141405d8005061e4a241c7842f09e6228422988d91b72449c22d8ee8861f051c14c8ffd017603749a081210a0a0c3c1c785ef14cd0c3e00280bb2512003400483c32136449c7679117061e03ec96d92211c410c3e6e282e1a44238ca14cc0dd03a2051c09085050cee02ec00483c3053213a488b922109e10b6e34a862481bb003405d8147061e498409085050de600241e18517111e4b3427989ab09a233c442588550bea1e9c441880724a2070c26e8b2b0d4e1a9430f88a1020a040c16282d505b60b843ab85690dc20d1c10680dd066d0c3e18781210a0a223c988430f8a2e051c7fe81210a0a02ec006830f19e245949a092cc861f051c09085050de627e430f86f50f5a1f7c4038489020a040c0eb82c3058a0cbc1a3830f05ba139419b813d0f76203228bc1210a0a19dc44789ea80a341a4028441f88762c3a1adc00506b50db65ab89f702a6295a090c14f01fa048420f89a70a2e36bc0a3867701760034004800524c20db496e886b13564a246fe4517800a002400680bb028e053c07e8121134e0db4930841f0a2e074405d932f135635f24d3c41f0242269c7d08daf028e02ec00692a526822e7c96e4fa1828e02ec0068b9f134e107c09081d1017635f49a093049afb33b46be49a7883e048433b80bb000a145c6d7886ba51237ca28bc41f024219dc05d8ccd240e3e5220fc0050012003405d8147029e03f4090886b06da498428b861f091236bc20f9289134e26ac846910c934f269c703486b828e02ec0068b9f0a2e051c05d841f024236bc004800507864a244359341211a445c6c9486b800a02ec0908147251200241e183c5222e4c7a1b6d24f044e0db41d5901c8a2f107c30f84890a2e269c4354517828e187c24480bb083e00348b283750a2d21ae00280bb02424a241e280691816481c7024517800a02ec0909289078a01a47058c0f240d107e0a780fd0242107c4358daf028e187c05d86770012001494485a717fe493c92185fb23b6145c8d4833290d7107c0908677017621ac05d867703a24cac006814724c23e844fe917d915622f2435c009000a493c8938cd6883f051c4fe88050242074433b80bb001200141e19289083e21ac6d789f5222e365a435d0792659107e00280bb0242051c9448677001a107c6d78b9f1bf1107e0a380bb0242074433b800d173e3e82090c86b21fe46cc09084f313561344426885510f64b045c1841f1e7638f48be8d54883f46cc87f841f1e3546ce435861f09120dd4090d0ff083e00248d985fb024146ce0a380bb001a2e7c790486b8cee46cc87f8f30824343c416a8120907704dc097441f883e051c9a080bb001a20ec87f8b9f1e7d215e97a82c49077051c20f93410176003430f888f13ea2e7c2528e42883f46cc2828677199e332c798887310aa20ac26984d107960f242a2853f0962146c40d886b10ae20ec27e88d115e2085420f51b38cee187c44789f5094a38ea8d7cfd920f144d643d8fb907d644d40fd5131a0fe1c4c3415117894a0a5c226907f01a2093c2a684c7247142ee0b184d4a11b13cc7ed5063a25a0a3c8aa8243049e0cfc11791909d7b1c9475e505589e60b948468f429f3b0a442fd905716aa094c38a85de9d7b095433645058a0a13d408380bb10822bdc92d864510aa4a9c43993191d793afe84688369d7b3cfc7b391171f511416282867710824ad47cb4a2984d60ee2282c147020e03f42828a2882c31ec40b081169343))) (q (ReplayFast.packedGroup 6 0x94c128827f04aa1efc55b806905be005c700445585c63fcc43541e783ce4b0442a92e30bfa0efc090842f1ed21a7c2ef845506561a7c0a787470e461c7429d857309aa156427185b7094e25f45b2445580d640ec7ec82c705aa427429d92e31ed21a7c96088ad0e8e27bc38d86dd0e4a1a8a217c06b09bd079e2fe83bf0242037435f869f0bbe10bc19581e71256182c72541e7877e3d8c73582e30056003c12881e704aa2c6c79d442f877e1afc34f85fd0bbe037422a84e91c960b8c21782c71b3220045418fb91f6e3492274c3bf0d3e17f42ef83bf01ba00ac0078121078613a42f681e7169913a61df8ad72362201c43984e9058d11560908f6308aa39aa35fc6bf06560cd44958e708d7f17f43f28f691ce21156171802b0fda0b1a16cc45505b20a0c7cb84f705ce4b64993445585b20a0c40742d985061afc79882d902423e4c22a85ff00d60a448c087671af11afe3cf82d888ab0b64141806b09be3d6216cc2d9050605c473042d98506048406e82d90ba6176c7c98ccd1cc23d6422a8f31240a44046f98d7900d2163610c8cf888ab1f1c7ac42d985060b6422a8e6102420a0c7c980dd1e623d64171858d0bae44046bc84f19f6e2e841b344558506141216cc45505070b6427880310c020a0a278c9f505b217ec27882d90242041c99c8e67238a398a278c2d909e200c42ff8283878a46c43d68807050513c616c8171111e0f1403580691c76365c19bc269239505c62ff8029051e44b47fd817085b30b6419b84f102421afc1e2806b1c9a471472844f1866e0b647af84f705ce4b64724892b094a0cac83f853b13d90cde16c812101ba1b8419b86e105c621042e9830f09e2137c40689c290831b8427887d310820cac12884df101b01ac0348e4304d2367a3e9c5f9061d13c637082e30242037427884df138601ac12a83471ce913c617184f10f3701a426f44f1878200ac931800f1386024c12a8e07068f085c8c7433785c6137c4e1806b00d2399c6fc8a4304d23cda16cc3470fa6048453883470bfa1f4c187879b111e053c16c85e909e227d419b901f1c9d1f4e1a385fd0782053c84d849d09e11e6e1a3888f05c604843cd89c314e2053c24e89c90cc211323cdc5fd061e0b8c1e0909b09be270c0358069101a09ac1348da10f3636721a3c88f068e1f4c78c85e9024227d453347d385c60d1c2ea85d3111e137c4e1806b00d21f4c59a8e3b04d2365a3e9c9c3029e296c19a87792016138c13f8253239e1f4c1a14a5b9e7209a46fd4347911e0d1c89e8a5a868f0f045cf82e3111e137c0348b0f066a0d1a587cf3919be4d0a538c5d3093a1d1c2268bfd0d16131432982b69393174c24e907f089a15c44e4855b098a1d3466c4a679c9229262e98297094a093c343844d057a4262521c2e307822924163832b04a2094c12a827f231e2adc10a8a4294930b8c40081f91f724034521cdf5144635ea40cc49d21b5181e00b928885bf3cfc3708f1a85b338dc9718f2282430b6409089a10b4a13d430382df1116361216fc5f50462269c12182d525b239ba16cc81905be04842d285f505b2089c121888b160601ac69242d990320b7c090860302c213d492d888b160621545ec8bdd05b2355240cc5a5065b17d4118833085bf0f042d285f502420b7c1cd8227247a090c44589f50fca34b216fc3c10b4a048416f926110320cb4509c029196920661e085a50bea048427a80dd0462008c4d38243001e0b5400892d924b644f442a88731b210b7e2d285f5024213d4301814f266e0b7c16a89a7065b222c44789f51a390b7e0a792d90ef2223c7a342d98f6a1f7c40381d703b2284c16282a505b20b7c196881884970cac125416189ea0b8c0b08c5702c6057c8c4416185c613d481d885102c222e22d2c1210b4a292427a925b11162c0c42688551486358a524c5a502422924445913d111e353c2f29258878f2aa41e34a4989ea0b8c7a187b5100e284c0004a438f5e201c1718a1394920b1a2d2c1210c0e19142d28011254e37722d2c1210c0e191427a80dd24b62c0c426884b10aa01ac3d78fd1100e21cc1e4840514263f142eb85a5024e4a922d2c01f1e36373c17190090b49284e0938e4a8c8b01a458146078c8a048214ccbb11e8505762f2924e8243181c14c81210bea13dc1738031262e4b7c8d8815d0f6a045a21ac5f5142504860908607053216a401885f5086a47c473745a98062471a21ac2990c0e04844fa85f5061e30cc3dc85a92642390c21a924a934f17d41188a1e8533269c14c49f7805217d483149a789ee0b9c98b92df1622134214cc1211f2e181c2fa8121111e27d479b82991ccd25463d78a7090d70efc45c842f00d6380479f8e6f002e3f52420c8b9085e01ac6198e43240a367a41ac06b012107e610a88010ffe3ee47ef81f912d23252303c60702424ad441a88410be63cfc2f292dd19da36bc5d88fad0b4646c2420c5f313ea0c3c7218c330bca481499048358be6223c7b3812709be201c03591b1005639ba303c1210c0e203e7cb84f705ce4b7c26892d9065621343d7880f12563922407c841195d181e3038121101e041c2898303029e20d427b82e725be22841958453089e15448b18a2f1083057498b48358242336c79b85e5227a4cfa407d2b5111e3e5a370c7b30fd22014337cc852566432a303c6070242) (q (ReplayFast.packedGroup 6 0x2df2048c47d07820f0c2e685c32472095422985bb0392072c1d583b507460734048809318b2036c0c08249168600846cc8177002209f4330865b12e21a142ef871521652d0e19581cf039231fc0018011019a437c5a190df07620eac1da83a31832316c61e8bf30336062c8304c7f9f8a31fc60c8d0318b531fe0ec90e907952d0e0e781cd19ba1d942028fdf1686018a4b8c3b1076a17e42f7897098b3316423e4971847e4a6a049c3c30b9a170c91c809108fa0f045918093039e0724899801112e20fe462cc4490c3d0fe60be80da81270f0c2e685c324720eac1da809108fa0f04591801104fa196c330802304aa444c22480db0656092484585d90412083410782d503aa33543ed409188fa0f0c2e685c3247209541fc80710892024466f84531f92024a305cc1b163a2fda049c3b1039e07241d583b507462fcc58e8c192266033c01380d318fe0b7c61e409188fa0fe4224807107820f0c2e685c3247209542298093001e0244018802f0c162f3c44a8bc68c170f04007802f006231647e58b47192a32a42f9860a98b331fc44a8c3c812309c462c807104aa436c0488a3d190d436e038825519bf3f245e64c598782003c038853b18b22f545e7802d178e335e27a885098b301c462c855519ba01c42068cd716b6337a62cc07121b60a4462c50db947a327a62cc3ab0b9a0ed41d1825318b22a5223ec3c30b9a170c8c6847c87f307240e58181078617342e1923904aa0fe404987d121b62f345e28bc900d63f22886c2e51635436e22981c9039606041e0800f0fa241fc24e90daa1e3306c61f8c5f266632c286dc48921b612248b390f0944f1a7c51350f18b92170c1e184e107620eac1658c9f005a052462250dba2ce321c632883518450fe683f80db04920f0c2e685c3247209541d583b504fa198432d84a507f142fe10d821918fd0fe685f907f0912114c86d83f90bde43c48868b1d185e45b4611510d97c245b45ea50f1981645b45ff50db81b607240e5818121b60f042ef90f121f71c5434250f18b760e8c3a88684a1b70eac1d185f710820d0a85fc3c3003a05da859c6cb0ea1428e01e88fca0c70f047e2500da50a2f842068cd2a01314ec19580da9ff70b1437e86a69fe700bc8f347bb8bca1eea7edc57709b53f562f1862a9917104c30890bf07d908ce2f5801b0466322c031499d881626727d2c7a724f93e8600d8b6d232207c2183c533060d052e298814a9f3b14a49624f478bca43ea75dc1b90376366e01381309b3300840954d7da6523bea6bcc563103b207442e854a9acb17a40f64ce38bd607b266cc2fd060217fc1044a67899a299a65ac261046607b2651ca172445322e15d81ec990b1804327463d8c7a214262bd3090585311e0eb81d91fe2041435382a5069a097485184d6986f22bc7dc887b09e60b94623906a85370a6c17a4bf585f600b41054bbd8246003a4bbc5f30bbd256e4ad8976953b085454e81d685170b8c5de422b851608ac1034be7a41a134a141c29505052f662fd8bd897bb15247a04bd9a39a1a125dfc02d02552db600d924c96bb3d947a7845b1bb92d5e2fb8686956f2adc12f4b3580222c8a588c02f13c9254627b8951022d2c3e54c855a95d30c7c0954ab78ab62a9e2b8844c952b1a2c3448a718bde42e22d0c0cd0b420342102c029040929be1d490c694cf0b0407a4a5b8bca2922521c26903d127b6161880110f6078a4f3c099098203045cb42db8bc20b6a4e9c6690cca0d8457449c98ac22e7c2c3831b0bc61bc24d0c413054525f618f81308adf15bc29285910775240685783dd0a4a47aa473c46d07b92296246817e81df03bc630489585c627f489d486b8bfa3d12309c2330c25217e2f491268eb712f455341c78eb6071a420c3c12135193e011864e823b17cc08e480f8046279a3abc5e50ead20362fd90f08fdb17cc42f42a18bc20a823dfc01511291d2e2f989008dc717f4473458f9262163a35fc01101d6007c02f460ba0fe113429d84530c150a6614c855314dd191629a86e28c17214466e84e3080a0fea215c42b16e10a66537854f152905de1e0800e82e305dc57b860b053205dc09081711cd601ac5814171934205c47d4460b82ee058414c81211ec50a660bb83e90d7e0a64014802302ee0484305806b1116349a305c7f102ed0a6630583c101ba003c00b817713421afc27a8121053227d40bb81210c8a366a14cc1710532381a305c6bf02ee268427a81210c163f6c4478e3e8c1705c43058f448d7f05dc1f4817702c2048435f83c10e9613d43df8d65003e3f6c72647bf911605da3a5c17702c2048406e800f002e19146ef46bf82ee0fa40bb84f50242058478e860b90e63d0a2d4c3bf1fa913a65b681ec88ab0a448b9425b914a1152121c25b048645540b8837917cd10be250907e85b3490c342428385120b420bbc28302ee0b620f3c6550d0905de0f380310c0247c40f3842f0b5204840bb91c51cdd115614890f104121d2c5aa41779f52338c27b82e725b205dc735442f83ce00c430091f103ce10bc1df926114261a7c018812108aa18d445244558c020efc73687b915ae38f2217c1e7006218048f881e713a618040a7933685bf09fc3df41e783ce0b7c0359317085e3d9a16fc1e705be392c7b38ce925bd0b7e0f383bf024203743708fa91cde00ac00784550656) (ReplayFast.packedGroup 6 0x73c0e58a91039a018c47f82e925a2302a47fc1cf03962a445e18067204a114c22d924117c50ba60e7841904320ba447dc0d9123923de0e781cd17a6307c65f8c9917f6036410c813911e923ce05483b107560ed41d18bc7189e106462148c58762073c1da81cd048a08fc012801300b920c60e781cd002a10e402e475d8682155406d4151839e07240a8801f150d124617185ce82a31b340a8443f877e02a42e485bb0bc631cc8b2851086ef02a41d881cf03920e8c0e682e305fa25b45048919021600e454583f1125d0c1617189c283f300f447d415182a24a640548c4882a312440a8869f03f220c40e781c922660ec41da8305081a0ddc4998c99247a08f46418215087d12460058c90887f02a41d883ab076a0e8c55784f509210dde41881f9060a104c0e781c9226602a42e485bb07620ed41228377087e1d74647850f09220f944ab87d703ad12460e781cd09211d7666a81a516d91246491803912e510fe05485c90b7600ec01e850f039e07240e688f301520ec41d188ff021e0bf447b430582a21a7c18280a90b9216ec21f850f12c110fe0e781c9226602a41d883a305f90c162e485cd088a24cc21f415183f2073c0e49133015217242dd851502a21fa4402830509220b8c1738cb0892333a41634305839e072489980a918a630fc3fc81cf039244cc3d94151839e0724899883120d20c1446283ef07da122406780090f660ec40e781c903960ed40e689130eba00e401d896512e608f43ba8a9100e201bc0a8849117e123163d984fb05c632c23d9c0a918a60b9461f4305a0d2073c0e4913307620e8c05483050f66073c0e68935130600e41f647b381522e4a337c0a9187613ec63b41f99062073c0e4913301520ec41d18c9f188a0bf433780db06560d0463281f919b6432c3d9880483f302a46228c9f05c64a340548c45193e0b8c0e781cb00d233345ff83c115b207e466a88c48cdf20c40388fbf168601c40548c45039e07248998c9f05c63edc66981f919b640fc33741f981523114171923d17aa07e46434b43878200345a18bf297ab02a40938c44906302a45e381c9039e44cc5e783b107460bf417186cd17aa0a5c12980d30656122441880a9178e138c27d858717c932460e781c9150d316627a8f4297e716ec2e183c10ab1214e3188852977f1e143b24b25800642ba568cfbf03f52b360e781cb00220262547cc6503162ffa4dfc9bf217e32a21bbcc9f06ee2f3a4dfc2150432323a494c9bf00f224a2512c5c90b9a0f8c5124a4d82d21f0c7e94a25887e2b42462c5c9076217341da8445048a24ba453c02702ed1e862e481cf0b9a07345df843e8c8f229c40044918392072c0c0443d88d62b321bbc4131951080e1d881cf03960eac2e685c3003617ac1b78a9125f2120a054c37707c617241d881c903960eac2e18491001200b4010820309b60b34054832b02fe10f43234797842a2f02323c3b5076208f40a98a7b18be2f2410a8c5a887b17242e685eb0bca10f466a8af881531244013802d06ee17241d881cf03920eac2e184db059a191c0a9892d058a289462f8c17100202ac0548c5884071244101864700162b02248c20306ee124400680fb01162b0223ec4e310a1080e1bb83e30b9216ec0e481cd0a1a2a3c0978797005a0b543d080fb0116080c4c582c3100a1ffc8098fdf09a614ec06d85fb0522177c104824f0e2a083c12a8685164a415c921420386ee0f8c0e681c90b9216ec286812f05aa080c83f853b223a134a101c37707c607340e485c90b76143409787a1151e080c2fa85c301f6262c04587970ab2177c5f980da84070ddc1f18a8f005a073c0e681c90b9216ec286812f0f42170c26d80fb1316022c16a8797118a173423e80db06560b1c400887b149a42bc222805b0406177c5f9c7150abd2c960e992d3192129361f185c9039e17340e6843d00ba335406e8a4c88fb0ddc1f181cd039217242dd850d025e1e8407d808b05aa2a3c2e1853b0ab2113480a832b04a60944100809117e6198423e8c8295fb0ef45cf4ac1973e262a547c5c90b760ec40e483a3039a143417f812e949b41ac662497b95460b123d0c5c90b760ec40e483a3039a143417f802d02591e762138a8e86ef0ddc323c0fb0392072c0bf879d030112460e481cd0256191c096437787560ec416685c30b92136c2dd81cf039a0554632802f125a25ec2488c5b0f42156406d832b058a20143ff90131fbe13440eb84e3041e00dc46283768f43073c0e581cd111e4a5c6318c170f7e2b643d04491839e24b40e589cf0b9a170c0e68a9117e201dc03c8ac115fa48e413587bf09062f2494b849082ab0eac1d882cd0b86172426d81538392072c4e78a2502aa054c80b498b8b764bea4c0c69f15ad25860e481cd149a26044b0810f131529365268b25021628b2526c10d021229327e5c13917b5335666a900d1971337e2fd8ad699bb1b7c54d4cd5a01a32fc2098bd298ff2a4c33f8fe298b307240e6887b1f720fbc0ff84e325c92566086810f12b11b360e781c909521b325f9c3b10756001480e476b839e072c3b54bbf80b608c421e4b438b7607240e585c3030205fc1a0855692e30ec41da90428f2f00b42e485bb039207341df800d177e04b417d850c88fb095423e466187560ed43cb447d9f9201c495880da8123037404840938272)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73c0e583f1180a027412a8acd11f10fc60e781cb06232a44602425b89ee21420b3c19b02cd05fe06e817e80cb019412d831106ef01c481e43118392072c06e8180838f073c0e5809d038e079c04c8249000625c212dc25b19750b7e19588b88597335c65c425b889e14ec226849d02a6122412d406587460eac1a185bb0b86036c2ae825300e20a4413f844d09124a6416581531836019462f42cb85be054a12dd0d9197108fe33c866883cf00440f38acc834b073c0e480cf000629920a9c1a502a5079e0488a64838f072c0e78a9082a702a42e185c909b6073c0e589cf125a054c61d81e7187a071c05481c9039601c403780db03022fbc195800514ca095457641e78152170c2e484db0396273c0e7892d038e01bc5488bee838f1dc4269810b8a760fe203cc5c907621bc407484050152073c0e583ab0b9a170c1da83a3039a0bf411f8a9104b6079c0858c4f17de314c3d986df13b624dc54d807700f22f1c5628b2d0f7e48e2085c25b047e17e407483bf0b92073c2e681cd0216138c17483f50bd6111c009805b001e083c05d8cbf11323312085c25b05c6073c0e5823f01520ec41d182fd03920eac2e685c3076a07340858a2f121a25744cf851f059613e44e1826b21721cec51983110ada071c31b88128597072c0e78a91181e019c26f410b839a17241d886f101520e8c17e825b05c6042c0cd823f06ee1b7c0e781cb152231c41658c0a86ef073c0e58a91181e31dc165c06705be06a2085c98502162cea12dc0a907620e8c17e85c90de203a40e781c9039a30fc65481e719620b9c36f8aa1130a28d4598810b07e22cea0f3c0a907620e8c17e85f9077e426c1bb81e6847f02a41d883a305fa172437885f9077e07241d581cd059608fc61f84e112b508fe1d883b5047e0eac16580a907460bf42e486f10bf203a40e781c904b6313c61e8217140e245c53980ab0f6629e41f881e684b70ec405483a305fa172437885f9077e096c270c2e906ef02a42e485bb13de144212dc3b107560b2c05483a305fa07240fcc1cd12b5079e34f86d6824302a460d8c15185e1f1c60c40e983ce17cc074840100120fec2dd81c90396170c09080db02fe12742ac415589b61e72090c34106560ec42e481e70be6048437680e90e960ecc0a880a9039e072c1da81550baa18ac11e8a9121be43c43ba8805015222e44824155876217241df85f30dda0fec3a583b30b76170c1da85df2126437411e849d0c5e156433a80de824302a41d880e907660e8c17e858681d3079c1df85f301520ec41d585c30746138c17485d50bc203a409082d506021b3c38e8a6d01bd04861df81e70be6170c1d582e90baa03a4271815121e607e41bb832b0682178c2f085e504b6055409043778e8e1c720aac5e302aa32649818c6282ab17841bb864902aa31d21bbc5e50b4a316a12dc0a9188630f43248c5083f302a42e485bb0a21048660b8121183d079e1df81f907661804174803101520ec41d1837706021b3c12d829103ce093a1bbd0f303f10ba605485c90b76426c28841f98152073c0e688c500c607e41748bc7179e2f843e38bcc85d302a41d883a303f223141d583b509c20ba461f8c4f187a43bc3ba807100d6036c1a08c3a85d323144df80a907620e8c17e82e9141a02a41d883a305fa26fc1df85c9075617341da837719520b9c65884190d3e17f464c85df0bce1bc416590b914fe181454042e9839e07341744377839e07241718377141224640558a8889c326fc0a880a90762073c1d181cd1836305417e82e305d324bc48c803912d907e6462815101520ec40e781cb0b9a170c1d18a9105d2000c47f88f503f2114c24384830bd61d740f690df04aa0bf430584e1182a163461744e18152072458e8bef18162fc410c819b05c628220fcc36f03f2138464c8bf7183632b420c806720f507e60e781cd181632fc6178cfb01b2116c49d81f9123d138627081cd043223cc20c813912dd23ce10c8c1f11e62fea47ac3b50b9a000c47f90b9039e07340318be111ea23ec1b78bd291ff09ac6b248fb839e072c5488bc302a22f14920922117c523d60a881cf039a018c5e28bcf01522f1c0e58a91076207242e685c30746120c3ae8bc905fa066c1718a331412182451642e9839e072c54881cd118a018c1df8151015207242e685c3076a0ba400788f50bd60dbc0f6845304aa09ac85c84830eba23dc47d8bc7178a2f845e18bc90336062c4d789970c12268a47dc1cf03962a4405481cd11f630546178bed182e086409c818b129923ee0e781cb152202a458e8bef18162fc410c81390336423a47bc60b179d23d60e781cb15220734462806309c223d447d88ff121623dc64c80bb120607b41358cac92172f4c05d890303da09ac5f148f7843223da47fcc1f0176240c0f6826b186123ee65f80bb120607b41358cfa91ef231447948f5839e072c5488bfb0176240c0f6826b181923ce0e781c9039a036448588f50212328a270c1cf039a018c05483b107560ed41d18bc7187e313c5f78c1511e6086447d42e9839e0734462806302a202a41d883ab076a0e8c00d85f907fe490c2708bc7187e313c62182e9182913862e485c3003613840e781cb1522073403188f711fe2f3c6548bf71836106406c893c91ff073c0e6806311fe2f143c58c2e91ff17242e1801b09c2) (q (ReplayFast.packedGroup 6 0x1c40c0800500ca17242e18155007207240e5807103020ec41d5810f24f604a413482c9030609242fc80db039a01940e787bf00120ed41238c67069625aa087c071007207240e58181000a073c04b927b0251043601c834119e9036e0a98139039a01940e787bf03962f6c56c92971786019c5e2407980f2400403880db065640540a981c9039a043c0868966824317cc83a40ff8bd6440a03cc07901fe49cc42840ff80f201940e581cf15b2054c05483b107560ed41d18aaf17fe214494e8071254224c417e8b3680f300e403c834101fe036a074c805219501e605485c90b7601e428786cd01d2073403281cf0b76170c2ab83b10396214409480191522299484b897e81d3073403281cf015216ec2e480790a1e1efc7e5815280f316ec2e1855701b60cac0a981c9039a0fc201cc5bb0756170c1d1875f00720564074807918ca19bc03281cb039e2b640d58fb481d305440744111802a418a074c03900ca072c0e78ad90356044409080e902a613ec17392d8824301940e581cf00722b640d58159032904460a980650396073c01c8ad90356056403c8c23186613ec7da403980ca044400c815118520564676807918d601ac7de87af258220dc2dd85cd095605642e480a90a2a33340a981cf039207343ca84fb03c60bac489898f080a329401c8bdb00460172088cc6b00ca06ac0ac815302223ef443d81510242065660781c7186504860f184050406054c03c80a902b217242dd8515076207241d583a3039a0b4c180895a822306ac0a880e980f231945478111184501e60328079003600641d180a902b20ec418085bb0756170c074834301b615741298251259e127464640e980ca006c00181cd039e1efc1de83b1076a17e4074843f07aa091c1748b6b0696065203cc06507560e8c18880db068601e421380e880f30eac1d1831101b60d0c0e68065039e1efc054815907620c041da807921ea01942f583bd0b9a0ed40f688ff049242e42fc90fb0bbd01e62fc81cd00ca073c3df83b1076a091c1d583a301b60d0c0a880a902b20c045b5807902410c462dd85c306ee15620cac31103290dde4c585bb015217240ac851100ca0ef42e683b50bf212741fd8427191a113485c83cf2262177a188c31102a50d2e4df8be1179a085c5e7419582a607240e6819486230c44087810d211d0c460a981c9039a25cc0848a0e8597054c0e481cd0696054c0e481cd12b1079e2f98c5c8357054486f41a5a2222d820afc5d30e8e27bc100868482b3057c1da85cd00ca05642f385e321720ef405485c90b76170c4c5855917fa272424e850e82bf0eac2e1806502b2179c39d83a301b6289c1a1415980ca0ef456040cf82a602a41d881c907560e8c0e682fd059a256a032c06501ba033a032c1c9039601941bb818081ff01c442840e1827240ec3d480fe8127004c7a3406580ca0562048c1ab0ccd0196049807100ca1f4486f406581c201c40498065019e024403681e714ca44e424540e180e2024c03280cf012201a403580e103ce29940af8bc520fe2894490415f819e024c070806501220692070c0932532437a049c0e117b6033c03284530126054a0acc0cf00ca114c81240e18b9a170c032847f03ce033e1658cbb01c2318c0e481cb019e14ec0c0800901b6054c05485c90b76073c0ac8bfb00ce307c94b80cd226632e42878249193213d494e89c282b3038463181c90396033c29d8181000a036c19581cf012e2a4412a90d681c332ec067853b00ca07240e583ab0b8601a4035815f02b22fec60f80e1136a11cc0a8873919921bdc4d942cb8216033a0d2c4a50349033e16585c30b9a0194188806d08fe054c05485c90b76073c0e481cd07ea4a5c65c850f09ea0fe45e9840320fe033c0698071005209fc0008fbd193220dc7dc8ad107da07fc01d89128807054c27a81cf0396112442889fb00de250a1fcc1530b861734032831100da11fc94b8cb909ea02a42dd85c90a1e073c0e6801f00ba016c20287a1041e214464c929d20b10fd660f831100ce4002165c5c30b9a0194188806d08fe054c0e481cb00060014165818100e2112442884e309ee13d46628cb90bfa100a165c31118c601a416581c7183d0b2e2e185cd00ca0c44036847f02a64a5c165431199762fec18883f5039217242e184d914b10fd60e783110b92170c26c894102a60fd460f831101b60cac051903b1fb218f21fac31101b60cac0a980a90b9216ec0e481cd252e32e428784f507e3264c52e81091ffd0d2e50d810912e90c460e781cb1522019422483c1039e07241888c1f176e0d2c51180cf034a09fc0148255251d0c460328473198601c43ba831118c615548648cc88623054c0388c83213a05fe1958251013b09547e4406582a6019404e817f11b2318c1888c1f089e113429d848902c90c4604e817f02a64a5c226844f136232e20e3c18b022105fe04e8cba8223054c81d87c50221027604e8377089d059690f909c813b02740328c6b0392072c1a0817e813b019404e80691fa61f0c0a8806902a630a40c58111833605948048166813b073c0e5831100ca05441f8814f013a437c0c6409d80ca05441f8809d18522b340a9806b033642747de853b0f5e036c0e382d51f96044204ec1cf03960274566825502a230a403587651fbe23e21f8c32b2346036c03887651fbe) (ReplayFast.packedGroup 6 0x4a221adc01703460d6c8829252835717a415481ab232918261e08ea2896b182425a491d882646842e84919852e093c05280d0922700ac85a49098b6e2422488c01f01d61682486c02d02b9025e11c8439012d1c7e128871f0afa2ce2253c427094d242e4ef8b9e870f0e1c8d54659857a196485c49098942489a482cd511e52086478b403b8076428c49e403b807600dc4c444cd9c72085469042c1899a0b045384903829615448af45278a4e14a416d49018b6e171428748fb8f5a22b2249c4630235042e249810a8b87170c45e48f981324b2c04d4185820a06248bb818491ef04140c481848f3b006c3ce48f58e4a403c5028a2691e70bac80244a78bc610041ff83d50bc60ec221fc4a7087d237e27b9029195d2316202904911c91dde1cb8776913317fc4c0488582e2350a418c2e713d9203e36f8b788d6317fc11182f1040d0ad636f84fb05ce1ac205fc2692512093c2eb80bb001e0ee41368ab3017e0ad453480f70b7e431a1cec5e922f211cc13d9253094a110c334430186020e74166416780ce059a12fc5c52149032e2cb880f0ab6097c0658aa690270b9c4a8480f8b2e454a05cc06701b202e47de47c580d229323e1c5930976046a3dfc261246a043a3d9c5330dd91e8615983af0742072a1d8c599076110862f180150e96324c5b384210a4a15dc2cc83d502351abe35786a48623179418890948ee30efc4bb464f8bd6193a283c77109a1126e283849b07f91e5682890788f070b0c1eb927c81530ef421c8015192602a4591476b8bee41723b4c84b20263f7c4cc46d995ce1b64865475f88b647523aec6df2315013618a8253009a0942056c0ad03f51d5e030909107bd1d063008b6a8def09ac47f8251049e07c490082b307011bc61728fb68d371d1c5fe92270d364262305c5f90c164354212850702351b9614181a88d9f0a0c12746cd88261da45a346cb88d6497a1d9c3b9245e06a20e7d0b7076612ec0e746ada4fe07c2337d1870089198620c86288c7b2214308462985ca3372311ca030795184e32f871c8c1700bc1ff45cd8a0210b447243c7a0d220a41e383ea8b93155490545c78d4a170e44188768b83125422640ad815a010a2ddc46d089d16e6034903a8b630ad492b45af804203ec0bb45a586a24cd2024c4cb009203da2c2c32304790dc62c283710d5a1d0446f86e48b4715b41a7818e8a7b0d0c1bd824e87130e243a8437987c214f41ec41938bf2064a0e4c379039116361ab810e81cf1e0c8a580e68b07175c2ed86290c4a0acc2b7c325021d15761a98557867e043a29bc34306f6465228ac78d0ffd029626380a4897314dc19386ec81cf12e4073438186a20dec0874039803600c4300820916d62db46718381007113e664685e7257e048421e44bd98c206a42aa921287e70fcc25e844489c3113426cc121089d12b6236815289334444835448b80d23f820b9c173219511de2f785e1246d119e29984bd023511860d6812a88933a842798ea8887f126408d42af8b0612b46bc40e7855e039a026c3810099059e0c581668863009c0d6812c80cb009c032442b8116177a201c1ff20da045a1fcc2db24e22e621fac6230d021b521f8c801058508b642f8176845308a4116810e87ab12ec21883dc877714942864007800e177a1dac9b70a9a046a01cc03925550a0e01c8282876300e448043ab807228c21d1c0390add0dde01c8fa0869700e45884333807210aa14cc03905310c4601c875685fb00e423b415d80720572174c03913750b4e01c846085a300e48f142cb8072119a164c03912110afe01c89e4850f00e4199427580724b5a101c0390c2507e601c924483db00e42d141e380720a1a0e9c03916bd073e01c85c6839b00e48f241cb8072466a0e4c0392321071e01c85c0835700e42dc4195807216c20acc0392459055601c85ae82a700e4914415180722b7a026c0390099052e01c8b70825300e45a8412180722d3a08dc0390775043e01c82d0821b00e4085844d20fe0f342b783fa81b700e408580db0241042e231844c81eb00e401583fd01b715bc83f40cf88d6179c0018009191a42ac1ee40a9934e203c08d814a814b023496140978036338c5b685e506de42bc32d86290c5e17c429783210dd901e613a82bf19c501c607a8ae319c901960d68b77025a0c640a6403980ca054c01c8b0280cb01e408580398392072c01c8071030201943b58009089e32440944065821e036c01c81c9039601c40c0800503060cac0e78065012e04a4950810d0589019605485bb007207240e580710b92036c2878183065601940a981cf039a0924067846d254213d408682c7253a244c16580a517d904360a984f51351033e06780db00ca02a42dd83b10b9a0ed41d184ab025211e413490b902a2444c17e40cf81b600e40e481cb00e20604004800503060cac03280a90b760ec40e783ab0b9a170c1d1810f019e025c56c847904aa0434255834104d2092439c82c902a20b541808cd9058e24cc10787ff0d963f7c0e98ad3122230620a8c1c907620eac16480a90b76172406d850f03f2054a067c10f00ca07240e5803900e20604004883108a6036c0a98129254241fc24480cf049e0954330905711ee0b8c51f913a819f0a4405485bb0b92036c28780ce821f07240e5803900e206040048c9081b71b3401c81c90396))) (q (ReplayFast.packedGroup 6 0x1f1c10b8feb05aa0b940bc41838baa1bbc26941798176179c2ea85d303ae1f743ed9013111a0d7c26886a503423b3a0a4c0bb0bc6179c7b58fa70176178c2f38183081e05e43f2814925821d9445687a71fbe311a0c1c0bb0bce178c0458f9b0ba60b8c0c141798176178c2f3817883072cac62b84e30272465c6c4417980d605247d341238412048a0b1c2d517bd052605d85e30bce022c7cd92031ce5048e05d85e30bce022c0918f5d1eb621a443988ad09a614ec45e86a71ebe1c943938a271ec1048e00482bf0176178c2f38f651ec621cc4568123117a3d9a091c855115a134c353853b0e4a1c9c5138f688177048c39185e502f2048c0c18123029202ec07d87ec8177048c05d814902c6002415f8ef0891b3bd407d8eb282f302ec04585cb1e49048e104848d02f202ec04586191e4a048c30a87c715ba01ac0b148138336204a474c7951e59186600482bf02f2048c30a80bb0b96085c3e381d71d5e1f7407d877500d63bc20bcc1790412123605d808b00123d3415f8f4e82f305e408391a503a2048c05d808b0baa205c47486191dde18c47bb848d1efd23a600482bf01760b8c2f48f830f2a2cac318828b1f0a138c4aa8f8682f300240bc8163057e02ec8d6417983a202ec04587ed11d2186480f87951efe3df43aa82d5024a0b0c2b081790ffd1d562c3875513dd23a630180bb00120afc3f287951f0e3e1428586e30b0e158417991ee8fdb02ec04580091d5a0afc757472180ce40ea30dcbbb09a5186679285e91ef5068627181a082c702ec0458ead01f63bba091c1230176022c7bb81631e4a17a452d41638176022c0b18eef01f6186c75641638c32041c0b180bb01163de450988731e9a215410b835f03ad186e0a487c714263d3230cc0bb011631e47bb46158176022c72a8009057e395a2e5c00912e910d600482be882f28e42df80f687af085c7f541838e4605240c18162876f0b944744183830621cc45688550fca0d7c62383d723e5060e43988ad10aa1794167818306bf1f6c7ec87dd0f5608be5f381048307174c00481d904aa060c0e3d0490801060e26e8615076e1a9a0b1c5e10bca02ec04585d51d5a3dec07d8eef059e13743f28f7f10e6215445684d309a21a94353853b09c61b743928f770e361c8483f844f0b3e0cac0e382c51bce20143ff82cb0f563f7c08181d9026e095420b41498176058c39185e50b9600241718f1701163c941738f2d0fda10d40a48d5082c7172c17182d50e4602ec0458163134e3d343a584e310d213420b1c5cb05ce0b8c16a87230176022c0b182091e99058e05d81630412357a0b1c5e5017600240b18f550fda052616784dd0291058e4398855020e02ec2ea85d300121d04858821f0486083c30c861b045e0a340eb90b70802043c3ee87db09c60e1c3ba8fd909aa0b1429d8163065609441af81831dee1a0436945cb92ee1c8c2f080bb011640b44bf85cb0176022c16187ff11062cac58d86a709c60954393874b07723dfa4bfc0bb0e4625dc81685e112fe0b0c40287ff0f56220c58d927d0d4e095439383b91aed25fe3c18d728b97172c7bd49778e46179405d89770f0635424bbc0bb0bca022c79285cb8b961d2a4bac2bf1e4d25c681d87a924f91c8e05d808b1ef2002415f8f80850f0bc4143448d91b215541a083b90e4612344b8462da0fe18b467e91548a7b0ebc1d3827d0a7a09424b9c4ff07f525c607d91dc8ffb120424190b90aee32da159c6ff0ffa1cba11ec575236908061598201047925be129826d03c50ffe1138b6a8763465c214896f07620ffa4b7c29d193525b610d81d68eaf00543ab43f98bb60fe24b5c3bd1391248e01089228d3717dc34d4301862a0c023dfc2670f7d02fe00b80be80cb03ec03240f5893e03d24b3c02b177925962ec913092c3041c8ce42c98cae0b224a6c94d11610ed62a883b486ef17ac1bb45278bde149a1adc3c106b5193e00a864e893700bc24d46f78bd21bda4aec013190910c607d843088570034215422d83da08b21eac5e307a9256e2f3900280f3006c03c49598bf2408a142c28517b10b6e2f782da91cf0064473422b8bea08aa4abc013196904762f2811c83930c5c0e449138952244a3e1c5710f851c462b98710853717ec14d458b8b1e162a4a8c28515c1253600d85eb157e499c336466f882608643378c34894f17cc253494392020e8a104c5fb0012203414891cb041241940e4825292833e94425493d90961e9c42687af201e04e481d8101022523962fc88e48b3716642cd868a927716642cd868290bb12fc345485985c60b94891481590ba2162194c2cf0651112622484f709ea3d7a405c80b1029206e97f881a926f165c1be817b037524d6132810e9263007c06a45598aa241fa23fc5710ab216dc23f492f8ae2164408d43f5920a35c410b8d5e834f069c16241c784b22bb20cac15308c611a40e3819520fd0bde141825283b71b8c5d7850b0be600bc17d81db07ea2fa2178c2f705e2043a496c46b0bce10f429683e09247182400f89219b4e019c70a484f8a92213c93648c792a63af4463491f80c60c7c84846098c12247c74f40518816439c02885d08c1318244908a231c2a004c13481ab001e024c75380251d4a3a8475192890baa248c73f80ef1d5618c4525492393ea3a8a490c91f22d63a7a48fc0130bd6) (q (ReplayFast.packedGroup 6 0x175c2e985d515ae087468480250549092e2eb85d30baa05fc56b85e10ed2447c10e8d091b9a0094271824b1b924514455880505861a9445e82d505c61b746ea87cd1b49092e2eb85d30baa05fc56b85e10ed2447c6e685e7049622ac268884b1fa20f2420290b7059e137459586a505aa18148ab86791609092e2eb85d30baa2b5c10e8d091b9a009441490130de908762eb85d30baa2b5c10e8dc90832175c2e985d515ae0f24413900f09a2138c1258dcd00620a962eb85d30baa2b5c40c8dce849710644d282478912187c6e7421d883217542e982190c52375497987e9110e07f430882d505c61b746d287cd0dae37342718c0082ff087468a817f1bc2091c377824b223d091e10e8d1502fe378448a832b042a173c0eb82e30fae0a947dc8ded0bc638143f18abc82ff05fc6d8802d043a245419585d30a4207446ff825104a6095415892cf163607641d382d50fbe082c4fc82470bc637b20bfc38711c60e1c0bf8914870f041c0f989150656022c2ea85d30d1e284c12982510a4201ac12a81d11b862c6c96791c905aa0b9c1c583870db6382a10ec9150656198c36c821d1bc2269c16a864a843b198c36c821d122a0cac171864b8c962c6a331c21d1c0a198c4978de08cc71f1c331911e925f022c2eb8b23105e00542f6421d8116175c6d88021206a24bc10e882f0bd908764978db10ba6180c36c8231134e2fd416a8e0b05861ffc7ef821c925f36c4010808b0bae378415290351bd9245616287ff1fbe022c2eb8915223e37b42f181d71c0a086c10b8d15154a378248ac2c5100e27e46ff48e3a23e1bbc6e986631bc220bc3b38d14905f022c2eb87bd80262c8a290d11f0dde1ef46fb840b134a122429047bd8dde447c33182e91bc11bd62e990471b99148630f8dfe854b198c70286ef0baa174c3de86f51a2a1d2c6fb852109e6382c152880511561a9436e91a70dad0a96414901307960a9426946f59b62198c37785d3042a1bd46fb802f138d1ef633186ef09c61486450812724d2134410982150962212c3d38105020615ac29087bc8deb198c37a86ee8feb004c0458b6e8cc7198c6fb840b0786180c2f6824b1a2a004c04585d715ea40646d846638bae0f0c30185ed04963454009808b15a9092e20c89790786180c2f6866303ca3edc16a83ad043200d487682e31c1636c41cb824b1bed0e5e04583968cc73edc16a82190c06022c87682e31c1636c433183979fe60e5c3e64663875a106410c80350786180c2f68df7088229d40ef824b849620a4331424b84fe201412582c48627101437142a588a614ec2278dfe843b1da42f085e31bda076412a81d7054a0944127832b04fe0b140d388050ffe0d343d588291106097408183c91fde1a943fa8313007a08723fcc4f317511fb627985068f9713cc7a147b18d3611323b4cdfd1c0a179c6f5888f0ddd1c8e2e98297049e195434346ef8bae17542e986d91c0a2b5c6e846d98bca17846e9468f9bc2284c6ce466393ae34522cec08b15050b7e12a82df04a116363ee87e9130d06e60088176823f167408f81b886f70dec2c64619898e24ba06ac02701a9185618e83808b97023482545bb86c2198c967456d96ae0e32100c3170401109626380f288072c4c24b81a081a717845bf40a58fa2497c252892b052e33f412780a501a50f4e48a896c822f08a48b840b5a39a42e2059c0b50806045c81c87b1016640ea05ac3d3106e0fbc05a80b11f9d0f4e82f8001015e07fa1afc5e316ca17144b542758e8e161c7ce86d2838f022c13a4125a552113c237811a822b0374092808b000a067c08a88e708da2c4c0d084d8822b045421a81c70bde3cca0e3c35f09e6071c2f78dd086bf17bc2fb8f448517066c46f41c780d2141a0d0c08b2042239c5898183881214b40bcc4a3023504962f78f28822b10d408a8ed51db217c42fa8edd20aa3b42091c2e50ff1045606e84350116001407d85ef1e523ccc67884f51e86304c58c87b520be11ac6e8800100ce38fc08a8f1d0bfe048c7a241158012001417181fd03fe0454986820f04fe04dc6ab8ca700b5048e316915509120cac36c40e39532112a05dc32b0305022e0d080e30176178c2f5808b024627ac7998e930fca3ce41048f190f2a3cdc3aa82d5024a0be489d82c921fa3732091c0e30176178c2f58009057e3cec1048009057e06840bc80e3017617ac2e98e950f023c6c80f87951e823cfc091850b12d506860bc80e30176178c2f5808b03423ccc1048f1905c61e545b48b2b1e6e0a2c31884e30dba158479c41c58baa174c5b487cb09a1068600482bf01c602ec2f585d304123c6c1718b2b0f06138c8cb8d5482f302ec2f580e30bce022c79a8009057e3cf20a4c4a10235051e5df8044824f075c5a084d08247109441740e381c607cc09140e38246038c34780e311c6048a071c12302921da426884e301c6052405d85e301160d7c26981d715b614ec10a81271f2616ec6fa41278176178c2e980090802465c1e7844f1b01038e05d85e30bd6022c2e9800901c6051c167886909a2138c200919707a609040938a7b01f608546a34127817617ac2f180e3059e022c0a385d30012090469b821503ae29ec3ee83d32026071a071c149024e1ffc4418fdf100a1eac1718c5716362b6c14592b5020a1a9c12b80e30ada07120a4c1490246) (ReplayFast.packedGroup 6 0x285c877411384b60fd2055c03b093a41fc2a7844d0aa6040415f82d30fa636a470b8e9f00ce02ac243819303da3ac456e8e908157127483f854f089a154c080803b1b521f4c70b80670a7617e4261847d07f500ee2fc80b1093a41fc15f85530a9e1134080853b004a0b4c8bc803b1d6e3acc318865701560ccc1fd84e3164d02ae74f844721320f3a01dc5f9093a0a648a48645136e45e4058907f057e154c2a7844d020200943e9846f0076489c1c59179136e41fc29d84d3201e044c32b813901ee02aa01dc46f0bf2127414c91490c8a45e483f854f089a154c080853b057e009405887d3066610941fd81bd09c6110c26a900f0076044e6bb8d73014718c47f1403b807621343d7878710aa04e4000803f0146044a237c49d22f241fc2a7844d0aa6040415f802505a602c42fc87d31cbe391c6908e5b0c62195c23784250802397426688f288df396484c8219079f41c4343425b920a1d3c10d8f5081b712742fc825b01b6323422683cf08d20402232cdd91a1a08646f544479d3e34d410c8eb0820312742fc810b01b6055408d83fb09fe11ac080425b816212742fc881907f600943ad907f089a15c42ad84870326096a212c49d0bf2154c14c833312e510062f28606819f0b8c163832b019d0f3e2ca8908820302c424e85f9037a13140804293875a2ca4397425b8b6a164422383fa837b02c424e85f90d0e44dc200838882cf0e34129410d88de119408d4101a44e0e243a8868707424262067c25104a60a540de88a48163188405840ab92c6263405588fc8163033c24e8c61057e00bc08085f920fe15342a8844d0a22046c322853b021a00943e983c1016245e4235842502ce38a46ca82930b71059e0b38d4125a236ea0b3c06b02ce096c0bf8147973e37ba058c0cf0202127415f907f0a9a1544017844d0a22046c29d8c610fa61f340588f8f1cb6204c77a40b1893a0afc226907f0a9a1544017851102361f3406781010bf2191429d8c610fa606dc08680250dea2c4c58b83cf02fe0fec27180b104b6019c0348e30819f127463082bf005e040483f853b089a00943e980cf1a36387c7089179032611ac6c78e1d099e01a43b340cf893a318415f802f020241fc29d844d004a033c7448d2f22f2064c2358da31d0e133c0338766819f127463082bf005e040483f844d08a614ec0359025099e033c589912b1b6104062fc849d057e41fc2a68551005e1134288811b08a614ec63087d3004a00c431a87cd0202138c1fd8405066605540a384f70c3e133e3d98b72828f133c0a38d4b1a5629dc6ba414782721da40a38e511cea1e2c72e47699dd63c3c3c58ef6828f29dc0358f8b1eaa08640a344cf9c423a2c69c8ecb1d6a0a2e03587668203127415f844d20fe15342a8802f0a22046c31a87cd0bf2191429d8c610fa606dc0868025051602c471087691d1502c62298c610162352c695806b02ce345c23690251ae902c609c80b11c66258c267884b10aa1e9c0808000816304e42678963131a215405880008f9b17e434d874709fe1b9c854428b893a187c1458635093a0afc83f854d0aa200bc2268511023614ec086803118c21bd42fc84d5109a212c42a88af1fbe1ecc06d8b13162e17ac913873d0f9a3a3c56d8da68f9b0b9435c47b3805e3a049608c888517127430f849d057e41fc29d8c610fa6009401887b301b61f3417584d5109a1ebc9868d41051634823e6cee11abe24f426a47b38c6a127415f802f089a41fc2a885110a7617e4913873d09aa213445782e70d7114462fc85c5098a130c5fe851107f51da603588508e9f0854482472f8432183a391cd3302e234fa086c5f9093a45240868a1c8deb000c15f4193893a17845cc914d0d2a100437a838912ca064a37ac49d229a10042f083c120fe113484283330d760b6a200c49d0b2a41fa06dc49d084e178c06d8b25192d036e24e80da864b0c9414183f98dd208ec15043258fde1d343a7927107f2043c192847684430884111810e872711ac49692bf07c22a6426d431b87260c6c3d984008ddf1d7454b8c7e8db714c4098456fa15e3f6c1ee407b857215ba03bc077120e01ec4f8407780ee01f449f41b3a4be1f44252857122fe03540d9855a8db3185c8f7468f80a614d422346639dae05c474a464b881214b408d4615809e16aa302c06b1b2515a601287f48a43174c34286870b3e1d4228bc829202623141e4445f89ee141a20ac21b19150cc6144861485630fac30784891641091e2528722843b043c1418ae082ff05fc2f382470bc21da410e82b10b9e085c6ec820f0ba6086c1988d0c85630874123817f0bc21da42f382b120a637621c3c7d70fb63ee47ec82c5256607ea158c2d5048e08740bf85e10ed2179c15885d312da075c686820f143d0ac63ed8fd90a2d0a9641587ea848f08740bf85e10ed2091c1618a0b0ffd091e0bf85e10ed2087450582d510960a940bf85e10ed2087415882170ba6083c10d83871bb6342c0128247208d0e1e10587410046343a158c17f0bc21da410e8763082a075c3ed8fd9058a22343ee882907961a9c1a487d50dfa15a439788d31086117a152c17f0bc21da420582470791092e2718c40848f220410ec17f0bc21da42eb85d30baa2b5c88f821d08161fac412887b048e0faa10ec5d70ba617540bf8ad70bc21da488f8dcd0496)))) (q (q (ReplayFast.packedGroup 6 0x451435e430b8ba241a416b430785d2011216bc4f3170504f623b8307054102be6a2802308a9011602283bd015e04f42f5830b05ae3c1c3188b9f1e1513ae38382c486170b5c783830b1e16106e43b888324290c2e0578045077a04f42f58b9e85af011421a813d9dca3b5c20d803505ae3c1410b87c7024e075c529861b0b9e147c3ed830b027a16047ec888d0f6e0b14353885b07490b5e20d80451dca108477d82d7254e3a1216bced71dca106c02285e30872180c00a803509d2083c2b78fe903ae294c28c82d70fb621644f444e9802a0fd40a0856e883b13d4337441b9dae35147728415842a075c54e87db04fe3f644bd436b884e1b8a057cf09015e4ad474240af815e01147728f0926823bec214836b09c623921b5cee5138a3c220a6d1d120d502be7848ee5008a31a46368d45029a17ac00d82e509d24d0477d80af1e0a1bc410c86290dbe1fa43f087e7200a106c20e901311063f6433f86f91fca2a4c35a836b09de134c351856518710bae279841323a230d2057c04500363b9425382af00563a1448788df1c5a13dc0578506855f00bc253414d9dca351478483b71dad02b627b82eb261a41b4870407589e61052022cee518d231b477880dd008a13c403a814d1df64a9c7428021055e3c143f5899d1056138c27287ad015a3f5c0814359826e04c2157c02101ba179404987bb047217c41ac82af059a138c18a897c855f30046268742815b102c5b482c3100220143ff887b1052404c44183eb09d6134c35386fb055d01d67788ed70cc23bec26e881f1e0a17c405684e3148e3b5c06e82d5059e0b8c4768e85004204c409b810316fa1ea43ed903b00ea003a056c81f1e0a02b460046619de203742fe80252572474c8d88e8505aa1eb465e8ff2815b101405644f1808a3bc47728f0909e219840a6c013029913c62788f091dca19861728efb09e62caa278cef11dae3c2477282e5008a13c41eb8f0489e3009417285f323a5053606e83bf15a902b63018127119a1d0c10789cd184101167788ee51a8a19843b4814d1e0a13c416a82e31d0a011477d85fd015905366a280dd0ee63bec445840d18023a141e484e31056201c36b91a702991b5e34f87291e1505362f8874f0dae002c37386e9029a04c23b9c5f10bca02b43038dbf23a600ac0f68e2d24423c1a056c0dd05aa0b8c742802f1fe646c409b8ae4808b086420c80dd06ce30044d2882509c61e1c7dc8045015a04dc6cd8e2c8ed319846a28ef11dca3b5c10a8a41112e1d8c77d83131d0919867788d451dca3c241db8ed705ca19843ad8f051df61794303868d1b7e3c1c22d922111424a04716475b881a0da23a7c5e522851ce641189d6807b0b9c27d8cc11062173c400803d11d501d60088dbf00ea0762386c0a91de2180c46689cc8cdf04e433743ed90f63ee41f6929f03f91ade61086b68df318c41358f068deb0d9c5d083ac8d1b09ac4e1467b9802138c33285610da214cc477435f8bce0d7a123c24714910a4e2448292856f10dc15b46658bee1d1c2b0852f0da114b622792a925210176298852d00b9108e21182508c9b104c20c8de688771b9c21d8624832f44bc3424187832e061a322c27b01a5188617287728c3b006447c45b98896052624a81488b6712fc646457f8032027a288c33505890d862f3895b257e0d843344179892e05e20d0c1a1038113fe334866506c30d840df44cf803213e2266c0f30982323224ec5b30b6a136a24dc00501160f72249c4e107b911f6135894c88df2d9c2e99196888717ac303443580361bda219c02710f1109601583fc884724dc83f437399fa41fa1aec3730e720d7445840c78afe28e2061c0c3018e01721fdc2e30f050fde012801511b50fd601080608397072c12791cf074209f21edc1c70032003c1fb8b1282532ad423680191626113c094894307b50f3e19a8938871700640bb434b802e05da199d13f0c324a5216fd2350ea103e60188601238103d62df85c509b6108c85783d9000612ec64d40db821600ac89f849f061e498c38680f50b22155458985d301b632ac07c42b78866046a14cc67b20fd03e641680f922360e8486041bd890e11320dbc4690925064e33286710bbd05ae40390ca8203498c2b8913e81b700bc24f849b08c60ff4280811a819f0ef456140b1a0524c32055c54f20fd00ee1a5849d089a41fc29d8453225200ec05884350dea12742fc87d302ee0ba4226907f156e29f401284530a7606dc2db859507f6036c345913722f22c4c13f868d056e477c30e8401019e04040558eb710a63aca080ce5f1c8e396c2668798815701ac05540cf9df23b846a08ef51da618c462a40ab81561004067832b04a209540808ef91eae20d4797410182023b8477a8ed3042a18c4326410180021aaa067d09d11723b82055cd411aee066c05584f71aea1b5416a833502d502ae5588a5f0df2298201dc435093a17e43e982d320fe113429d85530a9e040401d80ab0326121c26183fb09c6135442a900f100e06f439080cf1c8d06f60678dd883271274226907f0aa6064c055803b057e153c080802505a61f4c0f681bd1c8e3d446ec8d5f1e2e019c5e841bd893a0b4c15f802502261f4c0de8dcb25fa38e20dec49d089a114c83f853b057e00943e981bd04b639646f58b1d00ce0b7a12dd0e316e506f66908d0d1ae2) (q (ReplayFast.packedGroup 6 0x36c0aa83fc89c30b248ae858689b3006423684e111cd0306060861c897f00642368b13089e178c09083dc89370adc24d44b7802a13e20c1c1830ba63eec00c846d09b22c4a0c1c5d31f764084589819f03050ffe2b6868887db11ac00e43d580d24aba1d8c749203506e601081b8872f17dc1cb439b90e60e6642a92d2872f17ec775437b92da086c209863c868b0d14405428d8e8e0a442af876b097e02d2114c28d04510da62ce822486cf0ef448542f586f6483a08bc33b022d090e12a8b1c82a3090c016828f05ea473c0a8416382c620321b1c20f06c50c9601788d486373ee443d874703fa07ec16a827f0b0e2e043454311802a022c1de8ad4861710e427442e78d3e178484992ef000f001c17343078a161b8c1cb856105e61b6217dc7250a76289a173d1b900161a7c2f087710e8e1a548a687ef052e0a54144825f0b060c9486642b58dba1a8a118c50b0dc6185c2b042278a46216210fc5e7043d089600a80250761087e23c803c83b711dc68082da82bf0ef42f385de815f22bc057412784aa03e623b8ba301a502c61958b08815f44641f640a98dba0b6a03ac4b900c1011634a85e10e2a1c3c82d87ee807b09c498582a8807301142fd803d008a00e405480f9008a01d401c80a905f63a140578efb007a1a7c1888af71e0902be01e8045007202a434f8311077e00c444c85a705221a743b54039807a00e40228f0b0c624b1c78340a99e1201d416a80a9015e45bc78240af807a006c0228227121a0c045b640a99e123bc40548075008a0b547828ef1117613dc74284f31df600b48e940a9807a01141cd8d450162011403a82d50062474a03ac03d008a02a403a80af01f33bc41de85eb24c102be0578efb007a011403a80a90d3e0c44782840b15ea3a145fa82230e8e475a057c03d008a01d4054869f06220efc0188741054e226410f822307321a748eb86c302bd01d601e80451e1201d4778864f1a8a1bc477d80af1e0a104c17582b5041e18a2057c6f11df600f478484f3008a089c3308b2a815300f401c80451e1618c478381ed101901d678480751e0a0b9c03a8f05007a01143a0820f044a49946a24075807a01141cd83ff148a351477d802d06cd00f6022803d0bf601d201ec03d05aa00e402282c3100a02a478586311e0e2e742c78dbf142e38b2054ced7007a0b5402282c30ffe3f7c05783bd24c2179c2f18f0512da35143a3829100462d5203ac0a91df63c2401e82d500ea3c142798a930d7a22d2054c0751e0a3c2401e82d5015e3b5c16188010ffe22bc7ef8a9312da1be203acf09015e3b5c3378efb09e62c3401ec0af077a011401e8f05046201d42ff92610b0e27bc148876b0a5212dc103407580ea17ec0224075807a3c1478486df1dae01141838efb09e601d46a28023024d00f605783bd0bc600f40ed916501f100f676b80af008a02a46a285f51e1219bc77d84f3007a3a1401681278416083c09340f9808a17d407c8038846300e40228f0b0c623c1c8f68b9d052220347168dbf22ae008c01680671df635147428413190103e678586311e0e47b434a8291101a1a1c342800307aa167c25540af9dae011477880af06163bec11880f905aa0bec74284f5165508c67788ed7015e0c2c77d80450bfe3c142058af71d0a2fd4107876281f30c2c77d80450bfe269c6a2888b13ae3a14415802d114502be7788ed7008a3c2405782d501f23bec27983690eb64b4c45d84051a8a213478282310e1a22bc2fa86b681f30114018860101f2083c27840af9de20c6c78280af05cf26ac77d40af9dae3bc4057820f008a180401891570b121b9c74282e723a51b9e06e86d7026e294a36bc12b243204c22c4c28f00890c6e02289a71a8a1bc4058c75b1df502be02287411df60da43ad840b1a8a269c7824039808a0c6c05780390bfe193c6a285891df61b5c16a82fb1d0a13d405846d78b123bec022831b015e00e42ff864f1a8a1b5c1138f05082617448348af313c63a1236bc045063602bc01c85ff0c9e35142c48efb003617ac07f8bf504160954742802909ea38b46098453163a09a46df45898de2073e16a8b6880733c2436b8f09063602bc0228039041e089c782875d080a073c1b7431b86363bc21b3c88b1d090c6e022831b0bfe02bc7f188770ba2403c7e885891df6496c7428bf5044a089c6a283671e09162602280310bfe451218dcf091fc6403c18d92d31df50c6e43b8fd101ba02bc02283bf06363c141b387bd1a890c6e018860107fe0c6c1e484050b1102be76b80af1e0a011437385ff1fc645ec7ec87df12da351401188be815f3b5c05786e703b63bec02285ff1fc645ec80787df24b63a149768bf483b701140548d451966076c2718e8512821342373c6e71df6275478446e79e123b5c3738f05015e011430086f105aa1bbc63f821b0df3138c8cb8d448de343cc02246e79dae3c24057866f0daf275477d46bda0264b4a337c5e3008a17d40188cb3084e138c093820f0e820c6c3154661808a0b541738629841600b474240af9dae3bc405780450c52083c3308efb14963c141188a411a89198602285ff006213c2314c0450bfe2fd4742830b1df6146627a8c1c861701142ff87b8815f02bc76b40f981f20112057cf090faa011410780af041e011410d8f050bea1464018830b1df514668e0804489e3) (ReplayFast.packedGroup 6 0x4a603592328243007c052410b81b2104c10c8107a4ba1d92044c10702160222059c4f505c602ca085c8d908e215544608c61020309b41a092310351030646c85c9012a0ee2044c10701120404085812101823b4a090c0890202048476a81070782042c06e8a230f4a34f2090c7d302170404083808900763b54085846d162612fc22784891db214ec090808b21b239f41da81b91a7a104c10c814d1dba140c270410b81120404769810b020202247698089020200ec76a810701ba06e469e840d20aa0f1c76e913b05aa0eaa085c8951cf90406083814b01820224083814b0202042c589846d089e14ec24490310251048600c812111cd04a61f1812908da113c29d8b130912138486c8e8a8217041c0a5846d089e1544364810b003226dc5cb826d218d0406060846d089e14ec25f810104b63bf20a5c10702960f040d080a48297022408381650296223c136865720aa3bdc1d582d522ba0b2408784e305e602cc740416580760592083c0c3020d04ee2718430820f0d1c14e8107011204ec82a8edd0d3e24cc2c486cb068d04ee0448107068e0a747699055112a3b7473e802702761a7c1e0861f09122694205819d1db10d8e27a82e31e8644ec3da905f20d21db21a3c0c30112041c6db8e2500ce0a7482a877500020ff476e430f81ba12ba14ec0c30112041c01d8ed4822b08548c74107861e041c08a800500120a7208ac111014b02940138114861f030c1874333973e3712187c089061e223c8298ef2861f18740834165911e3bba083c0c302ca041c044830f20aa371434f89331b82085c8718f4309c617dc2c3831b05aa0fc2187c08902ca223c6dd41658186041c044905502ca40ac0338e330d3e24cc71790e310aa3d0c30084e31c620964395834682cb40ac033814b911e38a2083c0890186041a08fc0fb1585041e01d8dbd0ada38aa06dc03b1ddd030e46c81a9077216ec25e408981120594061814f018102260b280c306c616d487f83c101b6022408f81611d22037451180a48113053c0a5849f0056498c41680890b5219dc79686e11d21036e0b280c3004e43fc0a780db0c52041c08a42bf88261cba08ac4a51232497a083c3630782288c20f80dd0ca5036e0b2802721fe059415f8b488187030c06d816102ca43fc08a8da50c5201a40838e9a822b030c0b280270d9604ea083c0010d3e2154499863c8187036c0b090ff0186041c6d28e91022a34c20e3cdcb0f4a342208ac0690cc1041e0b280270186036c1f190ff029e0f040f9801d0322041c0e3800f0d3e1104120811501ba372c6a889050316104c4dc40c381b6058487f80c31b4a44f474840c382ca007c09d816521fe036c0e380c300d2372c7fe8dd08187007c0008775106e21547a1913b09a6138c16a853b20fe113c24484a3021a0fac0a08405026204bc00280c2838f18740b241078c5244ac6ea40db82ca43fc08381c701b637343cd8e92838f041c0b290ff0fa6047e79281711d25041e0b290ff020e047c06d8dcd00d2071a14ec08b072604ea08fc16521fe047c14e814b1b9a44f4792429da1fe0a7418792630856114c1998f2d1baa356c23d86b68667498c229842b21fe0ccc95780691ba234248e1882923ed0cce1ea8dca853b37341ea8f36823f059487f811f1692052e2fe830e823f0594013814f053a498c24f913f0a7615440a5842509c6140430c84d50666034442681b1023e09fc7dc90a700c5052e216814a853b43fc79b82e5058627fc7924165853a059487f83db08da2c4c22784890a7640c481784e3208a138472143db82ca43fc36184f121fe4abc4708dd4853b059414e83da87570f045cf858713de14a41da844f08e20eaa168cd5903723a6214ec16121fe0f04314829d05a238e47218e3f1c26037420581b9078e3474443913b04320b543089107173d0b460b090ff00d61dd49608f4309c60b442c18f2c85a303742c18e9b037219846ad429da1fe18a41e082d11c720a7472142d1a1fe18a4035877525820b421fbc2d522750f6e87f86c302ca00043ba862905a344ec7a182d509c6161c4fc8f2c82cb0594377410b88da126c0dc410188da00641e083db0216040423783a901ee28820b2d0ff0de211b4227853b162612240a7826d020238ec0358165038f1dd4284410185a2071c1fb81008de343fc36186d90dce285c26f8509a55e44ec16a803b1d263cdc2c384e30a12140c42881b713791bbe87f86ef21fe27d437346ef80763c92373c03b1c751b6601d8dcc8d8701a40358d908d6f21ac799469d8ba21a6e809906909e6257a329c3c10ca63cb2337c40d078d194e2c485f7173e1d1c92f84a50ca61a0a23dc06908f510ae2f9830e822b0454215441f9446107c07e4661881a28f455482a286c70d8c226907f0aa20b2a1b1c4a302f20b2c364429d8fb245920d0c26d002203ac5118ab301fa095457681d906561f5c129896f1f7209fc09f836303f5030600c846d16260a7422780c10341193e5cb8a6f01ed18f630085888c534abc3e584f305ca470c40382c7202642ea30ec5ef1395180650292be8beb066409745b9a57e323429d84892061162692f84a50d3509d62fb82748b071cac89d456d942e421a27bc5510b7113c6000877507fb3d0c422913a82ab085c65141018b8a16f400c846d218e2e5a06dd13f0aa2040424f92630056))) (q (ReplayFast.packedGroup 6 0x2c41df857d0bfa426c3f28f868afb15a47c2857d1e4e04747c087951f0915f617280651f0e0cd43bc8fe509c620043a58fb91ff23e022b4c0b1077e15f405d81710ad2160c2d485fd21361b8c7b4840521ed16a6058857d0176160c78d8f670bf204747b18025228a45f22c1c0b10b0615f62be82e90bf216a42d8c7e51ed116a601286f3119a45148d887dd11561eb4623459d866a213a2c1c95d262515f61748f4e8ae72ecc16245699d46257474a41619e7e04747d440bb9e9e257479340b18ba6022c05880bb02c215a42b2c025077e451c0918dce82c302c405d85691e4d02ee012808b077e451c2e98035017623348d88bb102fd048e03481228177019404583e302c23e1c19a802b0ac6395a058c08b0ba600941df80b105d23d3c0b88ea30b9a02ec78d811d0bd23d8c7b286311ed208c48a38f670dd612045ae86df09ba2e2205dcf4f0116174c01283bf228e15cc7b1914514161f9440288ab10963da405d82c4816302c42be85651e9d15f62be8565804a15922bec82f1e4d02c601280b10aca3d3a2b9cf4f0baa0efc3a5927709c62d7445045658ba62352058c02b004a022c1df91470252203422a829105aa083c3ba80b08ac7285c0724529877e19dc8804117867e0a4408b451b9f0a3d3c7c08af11e4d14263ba87dd168d14065cc838922990eb67dc83ac89e301a47e644e19b722c7469f44cf80ce2d6a266c3352081132e76386311d85132650b91c2896b380c3188dfe895f18c47c144a98e061ad224fc2d5251902c63ee880503aa02c4163449b9c96019471e448d9d2a0194751447b877e16742ef446f80261bda21dd2f30ba110b63938f4882c7058c22a442b84d6093a08ec11d084b0efc556441f8f1a1d92183c4c50ff90ace2b282b28217019c085423184620c1a1b8c69f0cc90d86235836084eb1a7c13a42ad855a12d2186c30d06e10e3e2ea838e8727179c1c944198be210ea01ec5d500790ff626784cc87b3132c30a435d8afa0d721cec0dd09190d6e0118922844f000c4f341838032060a08fc35b0739021e045889c80cb074408f4053861a089a027c3bf22b2142c371843100a614d4032402b8bf20efc4b384a912260a5c015868701a2093c264804f010e4b0a1afcf7706be3e121e9c21711a21d8c1898e00876713cc59343458f56404c5cd42b589720a82093c00110563f240938bc084270ef48ba41c380d237a208fc11f02970a5c495877d049d048e00091b0823f02240a58039023e070c09180fb04260b8c15a421387663872091c123038702240a58039023e070c1e9821307660d7c92480b306890f4e17282b595f60ee20e1c089029600e408f808b001a002400280dd07a6129c0e183d905690f4e8b283d91f0907060338de8823f02240a58039023e070408f8123824602240a58039077a178c1dc916504aa443473741c1876639aa08fc089029600e409181c107a602cc1de81a907720ecc13f82551d82434c08f8d8087a702240a58039024607040e1c1c30166178c1de9165077a3b141e9811f1b090f4e1dc8255035209fc86941c38d7a1fa40e141c1824602240a5803907a6019c0e0834508320ff41094419877a02242fe81a90766426c13f8dfd0b3a2a746c043fd85ca06a41dc83b304fe09546fe81ff033a1f846708d80838302240a5803902460f4c03385e3077a02241ec82b5084217cc84d8e011b0a070401788971d890f660e191af0fcd0d161d98f9284270ecc7d441c385ca427a091c1230112052c3798c271856084c72b41238112052c01c83d902460ee41d9826d04aa3e0458d82d505ca3e1434f85f10dca1d1c36041238112052c01c83b904aa07643eb87dd0fb63ee43d58fd90386048c1dc825503b21f7480983410de6084c2698cef0a76211a109c3db0fba20140eb81d9042608441a243db9052404c1ed434585860b1416e834487b302240a5803907b21bcc6f48c0718060fc6439885510560f6e26984d107960f242c085630a3612c440e43d980ce0f4e04e83b8868f0ef408f431b8d3e1d1c90b81dc82970c6c0a58089068d0ede23c919504e200f40af86730cd10d7e04592f0844b17e41124347868e414c7354347811600340358b9f05390c6e0a5808906361e7c045800d26824594737431b82960224004800501ba41cc72b84a71cc10ad68b28f96854b1d1c2fb885d0ed50a7656e92af1f51098e1de8b9f12d6097c1af415b8506056c08741dd8e8e1a7c423871d0ae61cea0b0cf771bd206746b74127841e049a0a5c14b01121e7c0ee8e6b042e2bc4737869f02c2386c56e812904da438c12d888922f6098c73685f70e8e0c6c36987d70dba075431d860c84c7465413882a51cae0ef41c8847900322b0c04dc5b10135077698d8e6f0d3e07747368933119a395a12dc2d505e60be44e18263021d077698d80071cdd06862f383d8800f17c434f85e1000d059615a8560800f001c8b2414b829602243cf8165034239847368e6b077e085c0ce8d250b1a438c41489d91112077472b8019001e00bc3e38e1a83bb106431c91f683431e7c0a580891cc217cc0ce8d25042a0edc44b81d71cde386c3ee869f126600bc8a28e5682cb1e7c0a5808902ca0aa41958e611cd606741e98d2482cb17840b287711cc106761df81dc82cb0114154414d880a010a03dc47700f60b6a0a5c0892056) (q (ReplayFast.packedGroup 6 0x39f21bac5fb0d563b4c63084890a5a0dd4796452d8aaa0f0434f916513ba289c849852c8d5717ec148908d23b6094c796833f0e8e0a1431d467793563cfa27bd1bf013213dc01c806b0146164c000882b1e4e1fac79d44f781460a44129832b09ee2e74355818c89ef13dc2f6838a8b9f3a443308d3089ef0a4412985fb0e2a1c6434292a9016910b685c911284ef13dc15b40a38b9e028a06fcf410c623cf2051c0a30136028c06f82770b260a44129832b1e82200c79e44098c6224721dac631034906067a5842d12a5037e05181810132164c1f181c9237e0a4406f802d0072094c8cc832b100a3cfc8658e948303006423689b711b21b2420440a38b261abc0518f411b9e355406c809900ce3f4c3c885930412162c0e4802d23963a5412a92e319ae01fc01c853b0301028e2c9867700ce375c0e483b500063f6427c80a31ba51abe1de80990b261abc6e780672076403c3f6925b1e7e242c74a46af8cee1aae2c98101091519de3ba8805076b17ec0e48291000613e48ed91cb04a609f419587a114220b1a114c3b5089e41fc25082ca841b17fc1788023041608a4106467380d6019c6dd466584122cd2329cd150c623462327d1db0c7a472c88991cd04f918f62fd829123b6195c129833d0c770bc452a810e8c73397c3188e5a8c5334b43188d28814f010c05383ea8c3338045cf8e0282030404238c8c10185040606188d908e231842aa81008c2b019c8134425881a4a2a06fc3bd084a037a204c64f14762e5a1c5c3c121150dee36f837a8183058c1c540998b9e164c1748f310b260ba46a980c10c2a3b540e48003001200b42048f251c76162c14891cb04a645446e689b70cae025407b853b047a2c7c04c44099c76102413b84f90aa63734033903b0f1e0cac1288253259e28648e446159c763ce40e4802d25c63a4a0c0c1890301184681982528c1b00b40e4460b8b1602548e545cf804607222e6c96d14c62d8a22ac53b11ed025604a844e83930a448e5880d08aa072412945bf95462bb22c9c291239614263be825284ef0f042368b1302c62a941c58277089e089c0ba90ac84ef0f042368b1302c62a941c5844f044e164c13b4095812a060221fc8bd11f63fc2083c067020d0d9e03382590a11098e21f860a81bf1d1c34f85ff077a20441b382630bbe2ad448080df16ca097c96444d98b7e42f2083c0d9020d0fc62298b1c82c7022c26c40c184120302070c06700d636f2060c0e105d23cc41748e3b01823b5403582910eea2cbc12940e185d20fc41de860d154a173c69180e11b2e0e2c25f802d1cc62ee470c40e1818238ac2e6818b01c2386401681628b9f0304308879f077a2a946de809b071600b42e746118b9a40aa306ce61205601ac2fe43f187e203044478e550f3e3bba1f8cf770de6332c6678e6120e60fc208bc5fb0522045c12945fda37e00e22e7cdbd1d0612fc77e91c5051a3c022e6c06700d239840608e2a8b93208c8fb45bb8a76231a0dec0eb0022016a055c0ab037916a62df85c509b51676205840d1b01128e2ad85b7094644922c1d2c10d551026227907f08a611b42448dcd00ce2c744b484088afb06c41a144c1898216aa2b4c6810e3d122e361848b1b6d0be616a82f305f224d44e1456580021f2a1c8d2bf1362323204dc01908f20e44138809b232910ce2d584328ab3019c20445458ede1d1402b43d587aa373a29fc06902c1030606080c28a5301a46e74497892e16aa28dce3700ce3722266c44d20fe154c0db4429898e1f0c21944258bce4982204c0d917163ef20bcc1790ab10fce002839287bf403c300435f86be0aa21e9c46b089a19c41b0437988120de21b7c1b91ab90a4e209829286bf45e423991950a8209c4188c711113506962e8901309ea252c0d2429385260faa155c45300ad0a76086844c844b000c646892d07e610f20f1cc3520d243220b0c413115104765fc850711561aba05dc873115902c6195928c804b02c401283bf0072048c00980bb085217ac1ef836f0aee058205dc123016200e405d811d00260f8c212867701f63e0475786f7102e3e0c3188f870f2a0d7a05dc12303a2109404586770175048e0918225004a078c79382ab1e7e17f433b91b10f5a201c161810305aa0b8c09b8ff31d29078e01281e305390aae01282e50bf2474a14ec0b10072089414e8f8505563e043a584e30a164a8c75742ab804a0efc10b87c70b9e3abc16a86e301f643ac7f9429d844a01947c381f30d520b9483c851b100220143a588af2026138c35c84d50e0a1c047fb4225804a0ba47a78f1b03c717e497441618dee181c24185c5098e0aaa0aac1e304a502c6058812386220892058c0b10ad215f40aa8123077e17f484d802502c21b8c20285650a5246c496090f71ce105862fe8171004a3a5429491f11c35048e1df85fd2136048c3a5850b02c1048e1df85fd2136009433b914702c2048c1e98dfc82c305c43f28ec682ab00ac2b4857d02aa0a7401283bf0cee451c0b883e31e7e33ac67781611c0214a473792c110aa20ac26991bd1a0613442a2853f08ae206a14ec025077e19dc8a38129255d055601283bf0cee451c03281550be6474c1728fb10b3a38020aac025077e19dc8a381551c0201a414e4155804a0efc33b914700560b9409484cd00ca39c470181551f55159633b85648afb) (ReplayFast.packedGroup 6 0xdac74a82e3060a44ec12a82850032026c68382ab1e7902e60918d55077a08642e89005050a0b8c00c8e95070a43e2059c007004600ec79c80b30c623cd41af82b9096e0ff436c8f331aa6090416780d90432245a059c0071fc6174444692151e6a0d7c50b86d881530bcc3694041824a0cb2003c007004601040548f1b1e2e04044fa8ed0800f01040548023011202e40448f270166001c5cf81650c062e1c9108dcf0cae09b40ad92a70dd2123412d89ee82cb1d1c2fb869f0d52022479386f30bda3cec31a840b10da300446e84e309da1cfc2b083710da214cc5ba40078e8e17dc34f808901ba4a9c2468165000e3cf49108dcf0cae09b40ad825b0d8105963a385f70d3e022479d840b0cf502ce7f18c1d111a23d427181648153008c05480410166008c78d40b382023b4403580b30fda3c82059c3bd0d3e2e7c3a388110116179c78e8fed0a761ec424489a121b2353c0678e8e8153010405480b30112008c24680b904da0ef45cf825b0ea902e69a08f3e8153010404480a900ce373a054c04101120ef481d8fd90fda0b0c79f82d50eaa2e7a028c80511563fea020c0410152008c0c0835f00a23c5c7918f1f01ba432431883c7034a103405c8e8e80a301040c080a906be0d8c0288035038e03740ba8692838f3cbc7958e91203e0c3c0dc4051815201040c0835f06c60144035830f038e187c24489a5081a35646ae817507a243220e3cf2f0456106c7954181808202a401181811e2e146c1e24181815201041b181c703024154113806b00ce122c1878dcb1baa369497b931d0c4e187c01082f909c6128424a81310282046a113cfcd0eea0004402885513f23cbc27584d2838f071c03380b30eea00042e7913b13f23d0c6e5803f1aa1060602880671b96374c6eb816f93fa4322028cfcd000227e411540418152008c0208b1306be12fc23681630912113c29d90d900a23c8c78f8f1d1d1e18c448e80b98372353a028cb13091211b4227853b205e138c86c903106be058c028803502ea4042028c46d089e14ec1af8b13094203044db865700320f8c0118227006603dc58a85751442156c028816f0302094c12d8681185a04ba020c0230172010478f8f230a362d6a020c0a906c602a405c804106c20d5c7e6806709160d1c6d243619bae3a741a3912b1dbd0d5e3188e99068e1f9476d404186ae3f34020907686af019c6e98dd705a318c420d404186ae3f343ba800122763d0c168803f89c60b543b287851fa6420406c803f07ca010402143579ab235742678d0883eb16d425084cc819317dc3a68908817302a464692bf06c214ec33c80c904a502de010805d1fb5010602081f5026e17d405b403f85aa019c3b2878501b2156405c81f5033220ec01f410b804205da054c02302163c6c7a080a902e218d4154919504e209fc1828e9507be3cec5c3869506ad0f7e79380dd0dea35540109147073313741b7c2cf11d902a67938dcf00ce488450b8fcd00023cf445588551056134c1e487eb0df6101479d80a90d450d5e069866706ae430a085cf41021605c606f841b1e79042e0118f1b02e217dc0af85e706ea373c1b7810a86eb179c1ba410b9e763d040118f1b1b9e042c6aa92a707310ed6809925a87333a5406783858fca1e021bac01908f20aa413883e10afe19b42bd83550e6d0dbe03387750fd20dbc244914d17321aec13f90a705410dbe7de86950bee0a8c202913505b609fc35d87ee82e31a84408836f02e2037a1b7d06f1e363cfc61b8f3a824b128434a85e1054211dc2998467021a4c1c092432da0fe4c9428042df8d422042168cdd70c62374a15cc69506c105c678d8f3f05ca27440b8428d858620144e88285942e373a115cf2f0c623caa0bac0df05a218c41b78e9c82e313246e7416b97321fbc25082de81231a542ea82a904e22e1404840a380d238a204cc64d1bd502561ef903a80a311b44db844f02ea2e5a011c59300a2008c71e40518046164c02889e11c7101460e480990b260a44129832b0046000c27c8e41005a384c0b58e4300a20ed472240518bf60a342f18840804702642c98051014602544f181c9004635544458e94812b02642c9829100a2028c0e4802d0046094c6aa832b081a3cfc0b08e9480a3014404c8593012a028a0b0c4fb0c8e432a04ac1c9004600b48e5858b0412058469880951d3627d44fc8e7d000218f44f94095881a423427982d7115239f44198067201e369426a853b0129058614882530656072401191cb23b617ec0b884f502d60584196833d0c7625448e68285057208ac32786c505aa122431782c7080a2ae4400432d911634f20b0c88b1ab5014604c859301460cb40e4802d0046058474e8e971a620144330863100ce3a645ce8da482c3072401183e91116355a051c593065a028c04c8f2f1e4e07240b0802d00463ca47488d5125c63b4c27a8f2f0bf60a448ed91cb04a60cac19e816b1e5a18f431d8dcb12a20a1411582bb01b21cd479583850e4e251a0b5c16b0f95058679781c9001200b40118e911aa213d4971841302c23b4c66880670a76182c6e5432d8132164c05184f706ea17f429680990b2613dc19681710132164c05184f706ea278c74a432d865a0e62296c0990b26028c27b8f2706eb0dd4080852c873301ac9608399084a356a296c1c9022e00b44fa8d3d1116))))) (q (q (q (ReplayFast.packedGroup 6 0x110c01fc03f030e0b0c1d2804e80e737cc0128d10809f00fc0c382c301ba0d3c8958039030a116c7ca83bf004a360c1fd8ec3005e003c1f2806700e639b4082804f0f56470c7d6434f830e00fc1618df31bfe122c1df802505a234441b0802b069e0da21b0c767255e1332161cde91eee0efc0128d6f07f644ac7578039005e03ec00782c31f0e0b447c1868d03fe0b940e08f85009e395a161cde9225600e41fd8eaf07720d0413383df23060d820c3c03f0586061c1d2c26b04a20d9619582fb834e0b14392880516b2486a0c3c03f0586037427592a705f644ac01c818508b63b0c0f3806700e639b408281ad0f5647244029177030d079e000818d17f24004456836503cd061606e83cb225220ac29d87ad100e061217dcdff096a0b44187834f06d224ac1958a01034e405c17d8e00869f0ee41a081a9063609fc3108e00861f2f5c2ad42c39bd24a9c8958eaf00720b0c13581ff0d1a0ee412881c105aa3e1c1958e5716ee069c80b84e30df63072161cde9225600e47c182d11f0e156c0d481c1052e395a0ffc26b19fe063201fc435007e006c1de830f03fe3e540128d8307f644ac761930f21f107fe00d85eb077a0b44276806900ce00e41d281ff069e06a413f862125aa456457e8e6e83ff0b8c1fd82c310023ee40ff827f03523e640128d86874b3f8c8bd9011183a205c7ee85c7111a27042c0851d074a1a9a276c4df225640ec0c692af20021ea4807888d02061344353851f0b020e961d2881509f90c3e01f85eb077a37cc07a848b1bfa1e543218e00807f10d400d83bd0a360c3c953912b1d8600e49879159019e39b46c1806717f21c8401f900f09a10c3e00d85eb077a4a9c9a082d1225600e42ad806705ba0d3c96a9159061d0d3e41c915909950b761688fe3202230745b48fdd0f52223427682dd020a1a9c1a7852c8ab700045fc818d2002215445682dd09a21a9c276872d0a5b20f41d2451b8bd60ef46ff934105a218620f3c1e70d4d142e7f18fd9175914062ea8606895f12bc7bc44f7967a3992275c87716d2171c8c987390f4e102c029810289b3448445e81c51cb913561e58d3484e700047de883711123ee413944cd9bfa179430c44c99c1644ac789428584b60a1420c43bba4ea0eec8574293a2f621dc837905f10fe0a4a260c63113a9128e6b692d31ae906f608184e306b1032e0de87d124be06cc2b880cb09450f761ee90bd07c112be2f4801b087a11ac496844509b20f8224dc549007103d62f985eb01ea006c213879d1a0e15bc2bb839505b6120a246c94124b5122e6ff82d11c05119e68a82d11a3111566fd82d11bed10ee78a82d11e2510ce78882d11e190cb66e382d11b850a4e43d8292813302646864079802e0cb403c44299caa398c21d8d22811b0234185417982f2106e1f090af086e06da20cc23901261eec21c8a6b1926172c48f430f877a0c3a189c3bd173e0c4a201cb9f1e010ff63e880c9161d0fa682a8d9e87cb063419583df800a1d943d38455200106f6252925f0fa206f421942b988d624b415c843d07c211142d989d287a3312c16d914f05410f1e6e18db122b236721dbc46b02a50ea61d483531fcd0e162268a95098a1a220f2c1e50fe50dc62578f8686d737c43188dec844f0a0c113433984ce0ce21b4c1290071035606a84c122b5089e113824e86c706b483340a38ce6028c6ca43618382395a0aac55d02a90bf6124831a84f706b4013812a84bf1dac152912e848b1d1c34f82a50d16097c25585990da1068e17e809e80f317ac23c827b034648043348079048905e62da817886af0a5c12783bd0d3e2e7c499876b054a179c8974349a68239e2196c4790c890c4e9a08f12861f2e7c9a08e6e832f0a0c0cb824e861718ac25c806285e72e642cf87ee85673ec43188fac85573e543188f98851b34b44538d3a84c700bc2fc895904c649ac58b4201840204f2142c2390872007c3ab42738bee0a4a12dc5eb04720c2a118c0a518f23f12115cd1904323822113c25304c20cf408741e786920aca0e3c5e7076d06f62e284288303008c24d4175968a12fa0b1c40302c505c600f81bc82a30544011416f83a2008a08dc58f004502ce14a826f0439001e01180071c6e02cc044849a8167001c0598e3d02e238e430f88d713f205bc24484a1092a390c0008e41134a0d7c206840b0916347471f92f70bc21a5420c811a82e3001c71e8e4502de390495f853b12a6404437e901682df001c1688e448167001c3738e3c800f008c05980071e3200ec78d410784da0d0454281dc8167001c05980891e62041c05980891e4e0efc2fc816f06820ee40d4812304fe188479f416f8072198c0b2c02f23e1048e34f8747173e184c18d4107816602240838dcf00ce00946aa82850fd2048c0afd2af1e7d048e1df80890d3e2e7c49982311e76304474a41078bf202cc044801906d23554839803911220fec74a40b98c6203b2059c0b3000e02e4798810702463a54171828c824717e479380dd077e00bc0079145236244ec4e0800105aa3cfc033850b0dc63fcc1398dcf257630243478b850235041e0b88f408173001c01d8f391e4a02e41af816f1e6902e691f8f248167001c0598f311e8217e40918d5502ca3cec10c80b901be0dd40af8dcf0d42019c67c810706263a520b2c0071e62048c7a081e70d42) (q (ReplayFast.packedGroup 6 0x232438441698a920cd43e48168850b1f6472342738e4a482212dc157210d02ee05d9214848f392c115c56d1bb907d66ec80671c8d07ce6ed80671c91079e0f38e2700ce36e20f3c0690c0907866de8a171c5506ae6fa92771bed062642481d8830f1a542f78527127614320c2c29f06fa456a0abd0130c01055670592771c0d032e01380ca828f0a2417a410ba0aa37ba05ccd47163a38ba055c0a50fa21294495829712ae0e341c240a7835a0352028c26702a9011e30385e504d2094400b804700a10266009810a80df255c009824f04a247fc1c081f0809308e43dd8439050a0c8418f862f0c560b04031402f805e00ec0244051874e29441d44049805e0144303808b04d20564127835f002e195c14b806f09ba02640dc8047050608d40f4831506420c7c0248f7b254e3aca04cc269013101be01780510c0e17941af8657136e42e4925832b04d2056426e8fdd00de069c31b8aca809309a412782970cae181c045834b0ba6140400b89f90c3e1eb42508681020a1b4c0c485131522027c024853905950266925832b002e29a40c48856808f181c045834b249609a400b8a5106aa07a40238a9080a300bc01d805080df0954128832b1fba18fc0d34051805e014418d802f00a217940378099014e02ac0c2861d22563bbc3638efe8157061405587e503ce3e8a055c0b91ddd029e1e08de713f21154403916520f237e204cc02f02b2054c2348b3904aa114c03780510bca0f0404c803f014e459425e8f0120f24ad44028e83142e096c0528e2a814f00bc0ac825502a6114c01f80a703c23bfa053c1f5005d0266017815902a611a459c806f00a217941e0845522ca12f46fc8dbd0c3a401c6cb406f813200bc02885e5028e02ac8959055078201bc8b2861d09920b8477b406fa256029c4fc861f00021294033806f1c61051e04c802f00a2179482a80ab0782055c8b28147066618744fa8d9e82af0cb43f28df10c3e27d49a240ab805e014404c83c10bca17bc02990d106721a8411382370dd2442c3158697080a02ac60084890cea138c1f586d501b741a41fb4099805e056412a815308a6014406d803f254e055c04c8e8904b6352458e80a51c61055e01780db02a6114c0ac8255007e1794168855b00ce026482a83c102ae459430e8e3282af4a9c0378e8d052e06ca06dc02f0782415406d8e0b247a38343f281ab0659036e06d802f07820b4495385e521a208ac34f8db51b8e096c052830e81b700bc04cc15902a611a459c834e80a300bc02883b704d61bdc1278251002609fc195809905f60b142578d6d075a200204cc26b04a20cac127827f0dee004c0f6885f076e07cc18282fb20160b1416a8801100a3ee43d589ad03f6040c2718359088d014604c802f00a2055c0c280db22563bfa06dc2d103ce44ac1e080db030e48841238e2a83cf3c0c6d78f7e830b014c0c28f7b22a213da0c2c2d11efe116c0c24157805e054c229815904aa00fc2f583c102ae3bfc0c381e185a23c0a0c3cefd0f2a100a0abc0530242061c16881571cc9061e734815780ce13b2028c09922564a9c017805102ae187c4fc8ffd094a00043d1806710ce38bc1618e1c82af44ac82a80a70de6014c77a8ef70ab6162405140a7a2564a9c0538297024206cc74040a7a256055c0538e5a82af44ac168855b00ce397a028d12b005e415495383c10bd601443798053173e0c4c745855b009e019c0528e3280a3056412a815308a644ac9538051086604840ab840f1d9239cc0678b1d1b11055e89582d10ab6019c73b4051803617ac895905500a210ec1fe806f1c62029e03381e680df44ac168855b00ce38d2028c01b22564a9c09080a703ce019c1a48e7b1c3e17dc2d78d290432104c149806f00a1029e89592a705a20b742ad80671c4616bc07d828d0432104c139806f8f121eac021806f0209026601781f3014e0edc13586f709ba094419582fb002611042328099153e078457c40a7805e029c4fc87ad100e041416289f90002055c0c38ffd08aa014c6de4187830e014c6e04273910e22ac8c282be814f00bc1e080a71bd637b43ca82d11bde37c42fb87b1173e1d1c3aa92430d0a0b5417e89c2814f029c1158df50f2a37e2115c5eb07824a9c82a8db31c160b4470780530666013c052907307d1013e0ac826104ce056c0a98469003617ac010813f046a49e41fa83cd009d029e00d85eb07822e7c2fb818708aa4a9c1158e0d1b621f946e183c70b5e119c10c829304e6029c028422b8bd60f045cf818700360b4411583fd1b8e0c3e8398da084574a9c1688db5029e04842d78da10456346416e830f0826029c44388ab230a183a053c41320d21e240534361864607aa1a7c4bd03e90c6e2f283c121a21a541c741218242114216fca1710410b0e00985ae83eb0b7c0d5c5f102b2099c0a9822703ea08dc3748133036d061e70282d11c1102e678180b91dfd05e618d825080a723646308555068215a40d4404f82f2029201fc069083e3f1a017c03f0356005c029804f01ba061c01782d10fca3e5401c80251122360c1fd8ec2830f09a430380bf060a00940438eb8805f06ac00b8f99077e00940078d87005e142c1fd84ca80a700fc027928324960cac1628573100a1eac414810313ae1fac029404f807e06ac94182d505ca013c7c18f8505a23e1c3aa8606809f) (ReplayFast.packedGroup 6 0x2dc0718153076e0eec0db835d072a00dc07980ff089213cc0658de31eea133c72840ff82ce03fc6b481e31ee9059e7b78631183903fe36f8b79174e104c3938d6a81e7359c7b88f6b082613cc40740378bf601f41db85ef015617dc04784ad032a101401b853b0fa241fc24480f309e62bfc07f883310f619fc83781671ed63dcc38086b282cf18c472980671f7903ce7b68d691ee210247ba403780fa02ac1db815308a617dc2fd80371ee215147ba4037815617dc03e80b701c6006c0cf83b702a606dc1ca8195080a334429a85fb0bde174c2fc83bb011e12b427980ff0766059c6b38f6b1d4e0bac36f80cb132a03cc01b894482cf054c229814f003618c46b58dab1d56229c0ac82431ca503fe6ef8d0b1bca078c6f040b7811e02ac03e801b0bf2174c15c808f00fa12b405581950bee17bc2fd80b7072e34fc7738ee91dda13cc0f140b781fe059c6b58f751ede02dc6f24167836618c42788de281ff359c7b88f6b1bc202de279853e811f01f40558195003617dc2f785fb0ba6023c85783e1083610dc229846b06ba1284375904d01c602dc12a887101fe41fc29d85950b2e1644344824902ce015c7b884f306d9059e7ba8f6f1ee613cc36f8b27174a18dc5d340ff9dd2015c77640e38942154c83f40b782b201f2047c0ab00fa006c2e9808f08d624b44e9867101c5023e24e807d095a059c197819301fe17dc055819500362db42f785a9225e080c3a88689094a4adc244808f0bf6054c05b816884070e7c943419380fa12b40b3832f0b52006c05581950bde17ec11a90a1250e0ddc0d5815300e248d405b868918fa05a20b3c07d0b5212b40d5815300e2094c32581b7052a14c4101806281c7136c7ed80e2815717dc05582810466064c33e816684670a640c9c5d30bb201f400d84ad0bb6064c189831b03a62a641ee84db217a118c2988233152a0cb438e832f849203fc19888b0865b2ce47fa88b08637176438d857920350c4e85783e1083610dc481846907610a060ca82778bee17ec7b392d30bee17ec7b385ef23f63d8a055c1950bee17bc2fd80ab1ece3d8c6b184f3050230d2055c19500fa17dc2f785fb095a02ac6ef8de31a1613cc61a8833201e17dc2fd84ad25a6378a055c19500fa17dc2fd85d90ba6054c23582770156394407787ed00d2389a13bc45302b203bc12a8b1d05f634fa0cac07d0bf217ec7ac84ad1bb606546b081590356054c12a83f11c9106562fd85f900fa3d640ca8f61003605640a9822d04aa114c02b8f5c832b17ec2fc85d900fa3d641898ee3095a17dc7af804f03560654750844906061dfc5678e48832711ac21e892d04ee1534398819308950c4e2fc85fb0bee3d642f78f5b00fa006c2ec85af076e3d7418980ef1ec10c4e3188f5f119e3a82187c6f71eb90bee0ac815304aa114c01f42f5802a0e4a170c02f1e4a01947bf42c3842a35ea160c1ab000d09ce2528930836718c43fc41ab852e24ac15f80a5094a1f440d9801f18dd05563188f5680fb17e42fb85ef0bf601f4139815503560b0446685f90bde174c1618f9b05c23e4a161c8cd0bee17bc2e982c311ae3ecc170c4730b761502161c5f70bde0cca160c02f0bde001c59e8f3a835717e42fb81ab005e0c6a0d5c21715e2207c0d541558bde17ec2fb85f900fa09cc01781550bde17dc2fd85f900fa09cc160802f1e5a0bec7c542c189e60cbc24492d3202600bc1608f2913363e248bc8f8085834b4c61b884c84e70bd42ed85d301ba09cc7ad8f5f05c21124303848f1e3228dc6b042738586102c3f58827201e4b4c4d28c7b1ecd01f62fd85ef0bee17e403e830f005e09cc6508c9d1eb63d7c6ed86df05c2139c27782c10b8615cc0a791fd0c461c1c22c845710390b8636f874284e700bc2fb85ef0bf609cc161cf6d11ae3d8a139c02f0bee17ec2ec840b0fd6464c413900f09a64b4c1398f750e0e0b0a139c02f0fd6209c80792d31bc6134c29d888d10561eb4353827305c10c3e01782f59eaa0c3c7a6407d8bf217dc2f782f500fa0c4c0aacf2505f63de203ec2f5065a05542fc85f700fa085c57881ab8c3644543488f9680fb23342fc85ef0bb617640d58f93167a398c39080670f5240947e4807d0209055619688cd0bee17bc2ed85d9103e0ccc59e88d702aa15b473a433387363ea2196c5ef000e2cf479d831b800e2cf42fc85f70cee3cc2189c2f50bee17bc18988e91e510c4e2fb85ef05f63e2c6f587ed2256019c7798f810242396217dc065042e2bc40eb861b1f221f6c7ef888d10ee1bec35342f58bf217dc2f785fb05ea0bec7aa830f9ea20bf68fd92d285f717ec2f785f70bf20bd42fb85ef0bf60bec78e89ab1e410bee2fb85ef0bf6174c4668fc11eda3dac27988a108a6231c4de8f6285eb3d347ad8f5f0dbe47f4311853b08a6113c7ac42e1917a3fc477542dd85820b7416288050f5620a41e4840b1dce3fc46ef42cb805e0b0401782cb05bb3d547a886df0ae50b2e01782c31dce377c17d8daf1ed50b0e2058a2a85833b8c7ad8f5f087e376a15ec24f0d120af41c242bf814a497c25287d1052e2d344e5801f0e2e1a24068865b05810a7e129921120fd0a4e129907f08d615a2146cea100763a8a0b4cea71d5618c40b48da7095a1fdc747423184620054052416982d239fc09084cf1c2905a619a854902d2))) (q (ReplayFast.packedGroup 6 0x12c005802f1ac5016e005805b23c20bda02dc00b067600f413086ce8097002c2d3804b00a300f40fc404b8016007c11185fb23960a448df820704d2094c16a8369016100f619d8556803f163c005802f169a0a5c495825504d209ac130805103520cac6b1802f0026007c11a803d011607bc18f805b01ae4a9401c806903160b1428a807e807b00bc1099101090213745ae88f08017002c01e8065000e0a5c0d4803912560cac5a6804b04e2373c04287c50ed60a9429d8659144d02161ea8f3e80970194003829712560cac0158b4d04be3cc479f80ad1e7501168dc821d0742056a01ec045004a046c7ac800b0236012c01e83bd0bce2e7c7b3811b015500f60058045007a012a03bcaed1e3500f601e869f010a00e401282cf09ba01dc8ca8297052a0b2447684e30236420c142806b0a0d01de26e869f03220dbc8418077169a0a5c07f4077806e091434f8635210605fc02c82490122289c23f866b14ce01da048c63502fe19743288bfd018a01de03b8929159101660918250807b0214012803d12560944154800706d2027201ec11b059e137402c88ed006e18d4379832b05ba021c2ef803d0e1e031c58389cf09ae21d44654085950a046c0d48297010902368158006810b001c6ee856d0301012e022800b02363c6c012804b007201d63cf814b1c95012e0d48341052e392c7b28f590c2a377413681dd01563d9a022c11b1a9e052c0118d62801701d40058d63001601946aa400b808a002c40880150bc6324c53584390d3e15dc025892b04a6094414485ef0b960c2c11d815b04da120c18385c50dda1892025c00b10221a7c2f7843914d6178c00a804506760cfc38a804b0d0a1a64183810f04760234127404b868200e400588110e1e0cfc19d869f087210842f1804500ea0a5c1248283000e08ec03284e91c9606d475185130892012a005c0450bde01d4005869f0e8e021400380651c9602440bc832b06760d0414180390dd201ac24f86d281230214129876b0d321d1c2f7868b054a0cec19f810f004a1ba4255859b0ac102163a3869f0bde2d3414b892b239e06a43b5833f0d32056c13e86e901522442005c00b00eb27dc011400b808a002c78d8f4f119a3d92005c045001601940038b4d052e09540d480391e7a373c0428f2680170114008826d0cae056c11d800b0bba1994012807500ca001c00f829701d63f140b881a9019a046407e40759e363d647b38f4f1eca13cc324404b8336297c50a863f1ec9002e136865702b608ec00885ef00960244868862b001601d2048c5ef04da195c0ad804b09ba11ec043823b0d7e008c0038065059e0166289812e809709b432b815b047601642eb808b010e185c33291470606012c194405987324342022c1b3030600942f781b3030e034c0a8819f0042016409e8005001a46e493b804501220944129927904760a0a02cc14100b2076a09ec021025a04c41c1813d04760bfa02cc0590569067e26e819e836717bc173419f859e001c0328025030e04be2248b0081a717bc2f08695004a05445a6829712562b848dc825504e206a43b582f306560cfc0698045021e00e40c390d104760034150813d09723aec097819f038606cc0328f4e83673c5c26f8e90833f2bb43314195905203e20c1cc9308720b6c29781da81b701940178037000e24ac19f8297239e2d3434f87470ed6097c3458699091209f40ad82c90dd2138c36980db07dd03fe32a876a81df019403e40d3808a2042065d16921dd02de90790c301a5025617987510fdd01f60158006806f17bc2fb8037012a02dc9a080cb016e40ac2fb807d030617bc01b8095016e4d048298e0700ce06ac73a40cba0a63ea205bc037005e17bc00380b703563cea05bc037016e0254017800719d202b205bc037005e001c2fb81ab1e7d02b661b88b2812b00dc2fc85f7012a02b47cb85f90bde2bc47c940ad815a025601b802f058201f401b85f9005e060c04480950bde02dc7cf8df5035612dc73184cf1f3502de2fc803700fa060c2fb81ab016d025601b8095015a17bc2fc80cb0bee23447cb40cb842e0b0a056c037005e17e47984095806e00bc03e85f90bee17bc0448183012a001c79b8f331aa6032c10c80ad1d2502562fc85f7006e00bc044807d030617bc04a81ab016e0f4c7cd40b7a1de02dc5788df8816f285c5788e66812b01f401b85f9005e060c04485ef035602546878dfb0c62276204ac0951cc635ec0338796812b18d487190ef05be45ea01bc07d0bf217bc2fd8095006e02dc0c180ff1eb63d746ed80ef1ac20d9c0d58e4881df01f42fc85fb01fe00dc04a8f5d016e060c6ed825921ca01f400a85f90bf603fc01b80951eba02dc0c18ddb04b217642e986311ec206ac24980ef08a600fc77140ff816e06ac01b80ff00fa02dc0ca869b133506560c185f70bf6394430a8de28327079c2d7892082cf019c6d340ff80fa02dc0c185fb012a17dc7b88de10aca03ce03381ab1c9d02de2fd85f70bf200dc7ac839b1ecd00de01b85fb1e3600dc16040ab85fa3d8a04ac5f90bf602547ac85fb00fa060c2fc809508d6497c0f9803720563c6204ac07d0bee17ec13b846b24be16e40c18de31ca2023e0338094806f01f42fb85fb0036065405580371ece3da426086f71ec900de055819500fa006c2fc85f70bde17ec2e984ad011e) (q (ReplayFast.packedGroup 6 0x254005802f009a18e405886310186001c759902b00ce01ac1b5839d03710056060802f009a0254061800b002a05d42f18493192610e4231846900e2031c0628021068e331c02e853d041e072c0a4827f20fe07ec29d8054818b00bc02680b10c620254003800b1b6215b457740c1805e013401d80b10c620254061800701ae03ac0738021018a03041a38dc30b063672075d161248d039e8298ec881af00bc04a804d016218c4017800701ae15b473940d7805e03aa062c02f009a02c43188095000e414c7c44095805e01340039053001600bc0618041012a0bd4026800701ae031433c844d0cb6094419582c5100a285c4478e58818b035c017800b0186010404a804d06be02c407e844d089e1a0406284ff01ce0c4412840e7805e013400382550cbe2bb40ec86fd0e061f745da8949142e039a07ec02f000e03f4128825515da076437e886281fb114c17a832b058a20144148a170796396206bc24f04aa094c195802f009a2bb4003404180820fe406b8253239e013a020c16b01ae08ec02040d7852a178410e826f028e094204ac0d7005e01341af80c3012a00ec17a810b1bcd02561af803b05ea00bc00380c7012a379c6ca8da9004240ac3399087263a03ec3d589ad05f206f204ac02f0129034e0a4844c818f00bc06340c3805e013400380c301a60d7c07e8d270ada344a07ec02f009a034c1af803b000e43bc07e8d0f142e348a07ec02f009a001c069835f21de20240ab87751a42019c68640d3818600bc02680b10c62001c8298d88818700bc061804d001618a40039087111e055c69040c3805e0134003902b005e019c06b80c3016218c4017804d0016194c25f8d728187013400386950bc24c5412d8d0c816300bc005804d000e00ec0698d7f0162030c6bb8d2d119a3634093835f00ce3462058c00b005e034c0268d2d01fa362c0ba8d19011e02c207ec02f009a03ae829800681a700bc026800b000e034c06b902b149e414c73b8f8d00ce3b347048163019d035e01780aa81a70334017804d000e034c3d59013068a041426884d30ace16042a5886510c21f3c43786350162168c0c786a704ae0622069c02f009a001c3ee88ab1336075c0ec86a70d4a18cc1078211069a1b743fd82a101620972066c02f009a0232063ca4f000d030e6bb88091b1502c602680070ada02c4026800b000e18a4527908715de43f41a38e348163013400580072056019c31c80ab809a0256447800680a3404c3d584d316960f6a027c7ef06fe087411d8094809b013c015804d00a2052c74a9141076a3cc204ac2a10dd20252048c00b0c6a293c2654051969a0954495832b009e046c03b404d969a095414b91cf125600ac027802700a20cf45f5917f01f606b415d8489021e013406a813f0862118427182d50236024458d8f1a81232c6c7988ebf07dd013603680eb0099014614b91cf1256013c005834303620144026806d01a90146495800b052e473c1a18185004e2d3412a832b009e03ac01c814b003f007c6e7404f80160294090892b052e12948e78273068606c41b9404d8016361c6888631232a360a00fc18b00d21d94830878d033201fc06b80cc8017007c08d801f001600f411181c90076045c96385fb23960a448df802d04a61ac4103832b039a0b5418a80a916da1c5c2278453058e20144038829202613542518c59110900f62d38050803f02440058089003e00f41e0924b006e0164495808900a6079c128826704a60a0c14a8261007606440588013046a013c8fc85df009a0c7c04e8753004206d422485130156054c23182930832074c91340ab89ba26445998a5706da042473f404fa496064404485d50bd602ac3bf84dd06061124289836d1666258473f403d8016022400f80530122013c06185d30bd6179401e87231abd00f604484dd00a60afc844832b0076031c18184490a260b2c5998a570c12195c1148109007a05144c840c780260cec3a380a904920a0c11a81e9062a09d2061c053009e0afc01d808907821bcc3038b9f03ce0c0c2248513006e177c05887150e3201bc4ab8249007a02a48fc860300920c8418f84dd172226445ca8b33171a148c186404f857e0cac01d8089006e02ac303884103ce02c4009804f00de255c01082cb007a08e409f9278816335843f68d688157022c2f580991abe34fc4fa8d1e81530b6415e409d8e2a1c4c385829e81230274005825106560ee40448b4d0152002c044809d169a0ee41288091002234fc68f806b02f9024604e83b9001646dc11485bd218e027c229808901560944195801f01220b1416784dd0e76201458388290c7e0f2c7a940ab801646dc1dc80ab003211b404f86c9218d02ae00583b901122d34128832b0153079c0c6409d84aa02460058089003e02440d580070016022400f8053007602747718d3f002a21cc58d902b18b21f2c16a819307563baa04ec00710e6421c0ec88550f561f6c7ec822e812302240d58053000e223c723879f1dc102260178088803f002c00f8759018606ac02dc0070097079c815401f801608b413583b7002609441b28d5e8017016c1d3804b003e002c0178091002608d447f8e4b013a492c0ee802f002608d472583af1bba3d9c03380a916da0c7c3a9802108be3a8a054c02f002608d447f8f4f16ba409204ec32b068200e4035818c8123) (ReplayFast.packedGroup 6 0x144071805480c301340aa8f5280a30a448ed861100bd013600584150099013e05289b70cae11b400c80f7158d013601780150083002c01a8021814a001a00ac021002a013c0508041237e17ec148833706d2094c8e7832b067e088402640418016013c0108015008201446ee82690c0e10041dc85eb1ec600e41458f4e80a301040108f650016013c033805100720ee412a8775163a22ac83e40518016013c06c806700823d943b2878d00c21904028406180ce1d943c680d9031601fa028c18b0101013e01080150082002c0278f651c960a5c5a6802b035209a47ac80391bba01a43b28fd10ebe3d3c1ab87ed1ecd013e0108015237e163c148833706d2094c0e4805f065600b43a387751c3603a4737404d893e081a00ac11b008200547ac802b1e36091c08d8041002a3d640158e4b1e3600840268f4f003240ac03580390772041c44882551ece3414751404d8082046c7b288cd1e35005608d80411e360084026803903520a5c12383b904aa041c00a8f66809b010408d80751e350106010802f00ca001c0158f3112560cac005803701b63cfc17284f3138202b47f288371e76200416b82ed015d00860208021001600bc06f804d04fe2a72026c041004200bc06f8509049d010608d829105d20aac0e491cb00be094c01687bf0e7a0cac26582230d6201040b982b280830a442fd811b0b4e081c59f91cf05e2132c27d82b280433da43188f64802b07645a092d2801700840058015009e01046c38f691f5e33dc679802f009a001c41c8091210e1dd48cc805100720d1c1b8404f802a008402086311eca00bc0268007001601841b88839009e339c815806b10e6421c42a882b0f56134c26883c9079604142a1870709ca101c05e8aec80c3002c0108015008218c47b2802f009a20e40038d83205601ac5278039068e132a027c021002a002c15580251b0e18c46c14021802a0104037846f009a001c0278073010e377472580251eb240ac03582a9065624e41078039058a20144149195263a0a0c1da8ea325ce0084067813f00c23d3c20283c8810f013c020801500de11bc0268e4b0ada001a039c04f00820054037846f009a392c0038011045501c612880b304a5013e0668015005e01c401c931d009a001c037800b010e019c027808d05aa0b8c04a919504a601cc19e821c812b023417282e305aa002c00a806f005e0134003807100724c740438067009e09fc1418073055209c400880951f523b049248021027e366409881af02da140c0d1409585520cac8278abc80e7019c6fe80731b5a43bc01080fb068e04fc834813104960702046c00b002a01bc017804d000e01c401c931d010e019c02789d107ae37f2027c5e1009e0a0c1fc80b704aa09c48868e00810f0054017807100724c74026806f0016021c735808d009f013c129408d802a00bc02680871cd6002c738807100724c74037827f05060fe411d8e6f05420b944e08fef0dba22dc2544087805e013400a806f004a39840388039263a001c10b83d721de438c24882d505ca41a44448e1b1cde008407d83470bee395c2058c410562138c141813f026101c600a802f009a01bc01280070016053c066812900d60aa413891950a6e00447308305074e0d5470d809f010e114c23c81471cae032c735406f802a01bc017804d000e34942b6801500de00bc02680071a220aa404d8271065635bc49c82c5041e085c40281951b0101be02080151ac5010608d92c7052217ec08d81c92396000c016804100be01743df405f8236472c1488253039a17ec16c855e80bb088c3588207060207ba020c00b002a072401684cb0236472c1488253039a0cac17482ab23b617ec8c085a70bd6077c1b882070b3a0bc40b082b2802b010400a8047866e046a00ac00b002a017c01d80c300820174008806f04d2181c023824f010e0a0c304823518b207a440381e480df002c00a805f0076030c0d58aeb00ba01041e0800700e201ac03785ad011a21cc62c408d9d5618c4753407183560232037ceed0c623ba202fc35f0083010402f80c1002a342c0d58d1f011e019c1e28d5e8083002c02f80950082013400a80c100760bd40378f4d03e60f12037c095000e0bd4037807100ce223c72340719bb23ff46ef406f812a023202fc0c1002a06ac0378de101e6017a037c00b002a03040d58aeb0c623794033805f811a0054060805d0026002c01d80c30356017c0ac815304aa114c03786311ca63794033803f0fe23bb42d78eaa80df3784079803f0fe23ba42d78ea680bf0054060800b00ba00ec06180c7091203140d5849500e2128402f806f14a20b32037c4950912004c0d5803700761eec06b824f03d21a04141833903ce01bc7e1808b01ce026422440e78baa022c04c84b323ad035e13387bf032d017e2028013061208d402f80630042051418f83190a1e28743dd91f924861ddc2248aab055a2e3a062c01303560312063c013006e00ec226907f0ae2121c2db84c3098e131455b86870d0616bc19c8227071208d491d8063063e0c643bb91f8818b0a8c208819281873d843188f5c8183002c08d80b18b4e4b1c8e5829100aa094c2db84a1039a10b2055d2c702350256009822c80bb002c6b386311ad5015608d85fb23960a4412981cd015248d43df86b10ea1005601780ab005e01340038015149e)))) (q (q (ReplayFast.packedGroup 6 0xb4975809c803b002c01a80a5002a013400e800309f20d7c0228007007600a4016858d00c2028c33781e101c243f46cb402d808a00a40168015001600d4052835f00a2016a026c00b006a029400a835f008a001c01483f3009a40aa030c7970015013606e80a2803b011400a800b006a02941af803b005205dc026825300e21b5c0a18323064e0a8400e85e708d6323424a83790291013600a804d04ca05dc0058035014a0d7c022803b005a00a40288061092a01bc2278937025604d42c2852b0746049422281a1003901be00a800b006a0fb2030c249089a41fc32d83fe809b05dc0228015001600d41af824f00ea0072022c00b006a02940168029002a217c2f481ed04d6093c1288295008a01348678422809b04ac09a8061221d011600a826b0bd2002c01a85a503d60c5c0a3926e805b00a400a800b006a0294022839f00de06ec016885f0bd207b41358061009a4874095402d801600b401a80a5011200a400a875900b501be2a8842e80c30c7c1b0402d8052005408d802d007a217c13582ef090a093c14786d6808700b45e5829b021e0bbc2fd829b0442082a014c091008600a4080404380c2010c0378255012a0e1c0ea404380de0954005809500c207543ee87930fae1e1c00a8271012200a408d8635007601ec0508de510ea3d8403380d9175601fc41f866f008612c42b5845c80f70244014806f04aa002c08d8095011a0054138806103aa1f7401d8793015a19bc03d845308d6029c7238dd900ce020a03dc00b00de095404a806103aa1f7404880350052046c046801504e21f5c01d80ad0cde4bdc071808f263a02a4129833d043a050c43d80fb089a113c244817b0d9a0fbc1f584e3080a04b403d82251ea102b67248a171bb502a6014811b011a02440378255012a0054138806103aa1f7401d80a9014e179c646846b257e19e427f40a9852a01bc1248015263a0954005809500c207543eb878704e2023401a826501e200a408d80a90482053403d40a992361c1c37e8925037e249a053c00b014e19bc72480d91bb5029e72380d91bb1023e08680d280c301bc00a8271011a002c04a80910052046c10d8215041e005400580350076038c0538e4d1eb6377c030808f022501860338060814f00542f0869508ee442c0928533053902860378255001602540ea87d71f721f74048803b011a00a408d80151cd2394c33781fd1cbe0b5407d8c8d08d64afc27c84950a9e000c0a48c0903420e8c36d409d822a002a048c00b012201bc12a8095042a32543eb8fb903f609fc2df409580520252048c029012202560468006812300a408d808d1c9601bc00a827104550236037801504e2002c01a8297014d01be014806f011a093c03a8297001600d400a835f0076001c128832b02360244162902b127220140f9866f022502461dc8015263a021a046c24f052e00a4003827f153a002a043c5e1016d01d600a85e708d608fc646406f8052093c14b827f00de002c54e800680df00a4127825106560a5c003811b002a002c01a806f1bba026c7a782c512722014107821b105203e47b1406f849e094419582970052046c2b18e4a80c3198400540298052005498e822680b30c7c19181ee805300a4111831d062e0c8c0308059002a0f9c01780fb03da04c42718e4b09a2403c3908ddc80c30054014831d07ce088c18b8323002a0edc02c802f01f6002c0f6826b025604c412782510846138c13f89370912113c22988a11bb21564723405981f609ea026c31515d100a600a85e901f607b4135842b077209440f5832b062a0c7c8628461025600a4963804b802a17a40178e4b031a019c9524029802a09ac33c8422802b00540308053009600a4306804c805300a4025811b00c200f41d385a7001600d400b8269249629a420b8ab2809b005402685c10096013425d84c52225013e2e285b7036e054a026c061002a012c08d802900160134169844d20fe114c29d854d090e056412a804f00b22c74715848d1c2101666de848d1b45013e014800b009e41146cb848d1b1d013e025811b05f60052026c04b0392012c08d804d0bca17ac2e984890052018400a803d0446002c01a80310522472c02f8253040e095438b832b05aa113c229804f00b22c7405c8e2b1c522bdc7084059801636ec5bd8dbc809f012c08d85eb005200fc027806b2519013e0058d9722ce3652026c04b0236018401e804d00060a442fd805c809b072402540298096046c0308015007a088c1cf800b006a284c14780290c0e06a410282ef0c5a125c2d0404b8016005401a80a500c2013400a8053009600ec72490731dc5012e026806f0096391c770806b00de01840268015078200043ba908d1e8620147aa84e30b0e0b54163832b00b1012e01b8061002a013c0258007003605642f5815304c2099c234815b00e608dc0f783211faa04cc481814920fd01ce0ac82670bd607dc04e8153151a118c91380a903a60cbc908404b809a012a027c015001600d4027406f802a27e400a80610016013401a80a500a6223c00380bf03ce0002030c01500aa01bc039806080df00540058035014a01bc0a9844f206e001a037c04d002a01540058035014a2bac229846d00de019c58e902b04aa0564003406f802a0154026806e80e7002c0268015007601543d280c280df37843188de480ab) (q (ReplayFast.packedGroup 6 0x2c0e2406b80164042030c00b2211016e0058fe280632c740d580448057002c0d2402380161a72008c00b0046004403040239ec6002c43b888322f6201c45e90110d4e0b147b3853b0e4a0cac37f85471ed1004600880231bba00ac0358f588057008c0378ddc8047110c008cf4f001603740158f59006201ec0118fcd00de0d6c008402b8bca00ac02d87708057002c2f9802b064a3a8a015c02b08be3d9a03dc03104d6024a036c00b0a3100ae1df85e50be200ac2ef406b80da03d2015c06b1eb200946b18139020625c43d487ab00561f6c402850123e63c6a03ac00b16d101ae27a806b26323d9a035c69f1ed2496c246884b10aa358c44192151eca11bc03a405b801600ac06e819d1ac617642e887ab0a2e016a015cddd00ce00ac022402387c60f0c3e0888b00d6008c5ae40318062358a03cc00b22f500460088ddc806b00d426840718bd6025c024406f80e201ba03bc00b01d901d64398f1a80e301c4895803880e300fc3d590130206496c268813702763a8a037c04500ce0052035c0451eb200540338ddd0016227c7b184f509a2215440384011e360b14324832b05523d92030c7f71e35016e93e8ea28047358c0118a228063002c39c40118022003c011c5d70c0e0ef41cc40218656002c7ee401d85d2002c01080230bca17ac0b78031003a3f8c807888d09b100c62d3820d04ce309200ec00b0ba220a400e4021804620bc2e980210062016c00588d480b7002c01185e50bd639742e18e588043002c01185e50bd61744414801d1caa39740108d20803b0f24433801c8043002c2f585e500421262026c00b13a9011672580450083002c020801b0fee001a020c00b0082394c43b888309f248547274041808201346c984ad008901360368041005a391c1db80530097079c00a40418016010408081e71f9901060058041039e0eaa022c02d1c8d01060058e5100762754724403f8016174201ac00b10f900b600586928053002c3fb4021881a104c72c401f8016205a00ec00b085100660178065000d00567e6800b8032002c016801d002a3c6c1358b4d04a20cac025400b805a007400a800b006a008400f8041023e09ac128832b007602940f981f50cde0392010c015001600d41db8020803f007c00e801503fe3c5a00fc00b006a00841d280148033007400c81d10236007c751902b03a2046c00e8019002a002c01a80a51c2a0d7c0b3401f83a2046c00e8015001600d4014803b014a0d7c81581f3003e0e440fa4029a056074408d801d002a002c01a814b1c9601ac03380391bba4c74542827101363d3c2e680871ec5007e005803b006a029400e81d1023600541af81f31116002a00ec02f003a001c14b802b001600d40528019002a3a54798841d1e7631f45cc401d882a002a00cc03f003200740148015005e019401c8007004e2d34495829704aa09c4195801e803300dc0168019003a00a401c8f4f009a392c035804502ca3d62026c01d005a00545a6892b04aa09ac1958076807f006400e8029007201bc030804d005e01bc003800b007e00a400e803900b60074014800b0002400441589d71af901be0148015001600d45a6892b052e09c4137857d01a90136014801d00720054026858f169a24ac7b482710656213c6ee404d802a02ac037403f802a00ac026806f007e278c35082a680df007401480391ed2160c72540619f0e160c72b404d805600bc0038029003a00e4005804d00b701ac2c693011ce10136015802f00b50116212800a807f17a408d40198032006c37b80148033013400a8019008a11e4229801d0052002c01c811b1bba01a40c58765007e1e3412a808101b22d340c0404d808a005400c847908a60074014802f00ca00e40038dcf16a600fa022c00b006a005400c847908ea00a42d5804d008a00bc00a801908f20074014800706d2018202dc061000d01160228015003211e4229801d1bba016c00e80290071016e034800b007e062c3b282550f1a2d3404080d91c95011608d80150bce006c021827903e20d44148824c8033005400e800b008a230c0d0811b00b6006421382cf01de00d41208f1b1ec6086c53d4019802a179c1de805b173e0114461811b003a002c00c806500de3d8c7b3837b1eb101be00a85e7077a016c5cf804507c2001400188c3001600d4449818707a20804098401980b600542f3804507c200641de8b9f1186046c00e802900723c6c00e808480b700740148045118600e400a85e707c200640d083d9009a016c08d800700de1dd440285111ed101364958b4d06a60132037c00b002a179c02283e1003206841ec801d005200e400184050b1a41a4030806900b60a5c01580d10ec237ca022c04500de007401480710072046c00e85b080e3011423e8014808b0ef400a85e7173e01bc00e8029001600d401c80710036011403c8f671bba01a43f68f5904c615e490d4071803a0ef400a85e7173e01bc08d8f1b1ece00a400e8015038e052c1b48775023901be01b80150bce0ef42ef802f003a00a401c806f00ca087c294802f00ca1a7c0af406f803a00a401c806f005e40040308bdc80df00bc00a85e706ea01a400e8029002a380c6e7849b118d016e00e8029002a002c01a809b06d101360c28342808b17a40218cdf04f21ab2016c0ab0029007600e82d5001600d40528045000e) (ReplayFast.packedGroup 5 0x2c0368001005a002400284a7003e012c005808b001a4ad48b28f5e805b00240028001094e007c025802d00b6019478c80711ac10196025801f00ca00b4000800b0116001427a801107e601bc5358439192601c4234856f1e3e0b3c39985250e4e2c2a037c001003e012c00883f300b601940058d6724b6253c90a405b8016016c025801f00ca00240028001094e002c09c81030f5622ac90a804d809a3d7202dc94100b501960168001003e012c791806500e235aa032c00b009600240028001094e007c2468f60805b00b4434805ba4b6002a016c009000a0004253801f00963d84016804d87e60042016c04b0012001400084a7003e02ec7ae4001803e0374025802d001613d403780dd0096007c02d84d1009a21540008065024207d2037c04b003e03740148f1680cb007c02580dd1e9d016e816800a80970024002815d023500e6036800a803f007c005402582360024002808b0b4e00940f891d90b4e17fc14340258bfe01ba005c04b0076002c10480108017012c01d804b004a00bc005800500b60abc07d803900fa01940408d8100fe3eaa040c02f20a601f202dc00b0096016c01d80fb0072009406e802f00fa01946b78f8700ff08541e7405b8412012c02ac03b0021012e104804b00b600bc014800700aa06ac025808b001a4d0479f8b9f0fca3d02025c04b005e002c03c807e809708240088209001603ec06e8ee101024c4404586070356012a040c209001603ec04081ab07e6058c0228ee90c2a36e2040c00b00ff03ec01c40558412002c07d80551dc600bc0148ed480ab037410480551e9a1f9417040558412015403f802f02b209a417d8dda80ff015403cc0290581015610480551e620044032850480ab082401780108017002c004805503923a8a02ac02f001600a474a400b8412002c02a828d05ca01d202ac2090046002e0058ea9005e00a474d400b80160fcc02a406f84ce0a1a02ac06f011600345cf800b00aa05a2037c00b005e00340148231000d002e06e800b1d3e00bc0148e908017037408d800b1d6e001416886f71d65002e06e811b001200140ae8eb101160034930800b1d69016e00881ab20e60112026c02d009a3d5401ec05b111a403c0378606805b3d3401d8f4e803b01fc028807f005a00fc03c803d0446201c509808103ca0072040c8070bd61dd433981e5002e290a03fc02d0bca17ac01d802f1e9a00fc8348f5100b6403c045802b1d3e02646af841315750066514807f003211c4008407f877209ac08d40198ef6006203bc07f00ee376a03fc01700c2114c134844f249608f404f407b80f63d6a005c00b0b8501ee00585c880df))) (q (ReplayFast.packedGroup 4 0x403c80610026001408880990832005a002c001078201e403080130036003c00c8027008a056412a85eb0c0e0edc00f800b000a008c58e80571bc1008e02b8d66803f000403c806100260f0400d800f0032009c022815904aa17ac303907309c1006600083c100f20184009801b001e0f8c0d58032802f0edc0ac825502a6114c2f58607006e01cc0028057002a03cc6f04013800201e402a8f4d00260f0400780231eaa00f401f802b1d3e009c0fa8774802701e400180170026357c2468e9f000237648958ee1002a01d401a836303e900160088019000a379200cc02900323d5c2568f228033000402a8f61003235ac0dc806d1d55006602a87a51ec100160028014801b17ac024400b8032014a004c043023500160338069008a048477640018412007c008803b003e00e4000808b001200140068f5b02360744012800b1a99009601c8001001a007c0128f5a80174ad4005400d8412016c025801f0072002c045800d005a01347b0402d8072007c04586071bb603747a6802d0e4e48540d3888d0656004449587210081016e016801f0072074408d805b01763d8202dc1d10236007c01c800b01160034026cb9f238a3d7a016c01f0072037401681d1023601347a6404b803e00e408d8f18805b007c01c8009000a07241878f188003) (q (ReplayFast.packedGroup 3 0x1400085fb0392011c2c791db2396017c08d8291015600240018369044e06a4129805d073e1ac40e68521245616dc05a400580220006000811b000a002c058400582360074148825300be014438a838a800300ec00c8079002e179430380050002376c007801302b2095400680311ac1003e03c80050002003c00cc07904d60edc12883650025005e002800100f2005c1db846f00aa004c03d8d60802f00140008079002e00ec0ac825502a611a42f58607009e006c6ed81ab006e035c03980450b9607dc02c8b1d1ac208d4350806301920ada00bc005000201e402a8013001f01dc7ae400588a6113c29d806a8003) (ReplayFast.packedGroup 0 0xa4000802f000e00844954001802a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41647 : (runProg 6 (evenMask 217) (s41647,get4 s41647 0) p41647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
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
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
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
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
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
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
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
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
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
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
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
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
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
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h25 h37 h41 h50 h51 h57 h58 h69 h74 h85 h89 h105 h117 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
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
  have u26 := (R u58 (R u25 (R u10 Z1317 10) 25) 58)
  have u32 := Z1625
  have u96 := Z1626
  have u42 := (R u58 (R u41 (R u10 Z2146 10) 41) 58)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s41647 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3555,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z967,Z5185,Z967,Z967⟩,⟨Z1815,Z6068,Z1815,Z1815⟩,⟨(R u113 Z2617 113),(R Z7014 u37 37),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z269 u2 2),Z3774,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R Z1172 u21 21) u55 55),(R Z5349 u26 26),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1973,Z6352,Z1973,Z1973⟩,⟨(R u119 Z2833 119),Z7297,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R (R u10 (R (R Z481 u2 2) u9 9) 10) u42 42),Z4751,(R (R u10 (R (R Z481 u2 2) u9 9) 10) u42 42),(R (R u10 (R (R Z481 u2 2) u9 9) 10) u42 42)⟩,⟨(R Z1409 u89 89),(R (R Z5632 u26 26) u42 42),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2224,Z6684,Z2224,Z2224⟩,⟨Z3119,Z7459,Z3119,Z3119⟩⟩,⟨⟨(R Z666 u69 69),Z4992,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1603 96),Z5784,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),(R Z6857 u37 37),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,(R Z7742 u37 37),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1016,(R Z5236 u26 26),Z1016,Z1016⟩,⟨Z1844,Z6132,Z1844,Z1844⟩,⟨Z2673,Z7066,Z2673,Z2673⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨(R u32 Z1209 32),Z5376,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2017 119),Z6415,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R (R Z2942 u89 89) u105 105) u122 122),Z7323,(R (R (R Z2942 u89 89) u105 105) u122 122),(R (R (R Z2942 u89 89) u105 105) u122 122)⟩⟩,⟨⟨Z550,(R Z4792 u42 42),Z550,Z550⟩,⟨(R u96 Z1452 96),Z5660,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),Z6738,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3156 u117 117),Z7499,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z738,Z5062,Z738,Z738⟩,⟨(R u96 Z1645 96),Z5855,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),Z6900,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3395,Z7789,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3672,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1038,Z5262,Z1038,Z1038⟩,⟨Z1867,Z6244,Z1867,Z1867⟩,⟨Z2744,Z7090,Z2744,Z2744⟩⟩,⟨⟨Z333,Z3863,Z333,Z333⟩,⟨(R u96 Z1247 96),(R (R Z5436 u26 26) u42 42),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),Z6548,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3030,(R Z7371 u37 37),Z3030,Z3030⟩⟩,⟨⟨Z600,(R Z4884 u42 42),Z600,Z600⟩,⟨(R u85 Z1512 85),Z5702,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2305,Z6783,Z2305,Z2305⟩,⟨Z3234,(R Z7545 u37 37),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5097,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5951,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2479 112),Z6940,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3439⟩⟩,⟨⟨⟨Z191,Z3738,Z191,Z191⟩,⟨(R u85 Z1122 85),Z5302,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1950,Z6300,Z1950,Z1950⟩,⟨Z2779,(R Z7137 u37 37),Z2779,Z2779⟩⟩,⟨⟨Z374,Z3884,Z374,Z374⟩,⟨(R u25 Z1373 25),Z5541,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6600,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u58 Z3055 58),Z7413,(R u58 Z3055 58),(R u58 Z3055 58)⟩⟩,⟨⟨Z634,Z4927,Z634,Z634⟩,⟨(R u96 Z1560 96),Z5743,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2347 u105 105),Z6809,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7604,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z923,Z5142,Z923,Z923⟩,⟨Z1763,Z6006,Z1763,Z1763⟩,⟨(R u113 Z2549 113),Z6966,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z985 u81 81),Z5196,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1820,(R Z6072 u37 37),Z1820,Z1820⟩,⟨Z2647,Z7026,Z2647,Z2647⟩⟩,⟨⟨Z286,Z3800,Z286,Z286⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5355,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1977,Z6368,Z1977,Z1977⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7302,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z518,Z4763,Z518,Z518⟩,⟨Z1413,(R (R Z5637 u26 26) u42 42),Z1413,Z1413⟩,⟨Z2234,Z6717,Z2234,Z2234⟩,⟨(R Z3130 u57 57),(R Z7466 u37 37),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z671,(R Z5014 u42 42),Z671,Z671⟩,⟨(R u96 Z1607 96),(R Z5799 u42 42),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2407 48),Z6869,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3357,Z7754,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1021,(R Z5242 u26 26),Z1021,Z1021⟩,⟨Z1848,(R Z6138 u37 37),Z1848,Z1848⟩,⟨Z2677,Z7072,Z2677,Z2677⟩⟩,⟨⟨Z308,Z3847,Z308,Z308⟩,⟨(R u32 Z1216 32),Z5395,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2022 119),Z6426,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2999,Z7330,Z2999,Z2999⟩⟩,⟨⟨Z558,(R Z4806 u42 42),Z558,Z558⟩,⟨Z1463,Z5669,Z1463,Z1463⟩,⟨(R u112 Z2274 112),Z6743,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u58 Z3164 58),Z7525,(R u58 Z3164 58),(R u58 Z3164 58)⟩⟩,⟨⟨Z748,(R Z5066 u42 42),Z748,Z748⟩,⟨(R u96 Z1649 96),Z5863,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2458 48),Z6922,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3417,(R Z7806 u37 37),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z174,Z3684,Z174,Z174⟩,⟨(R u85 Z1070 85),Z5266,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1899,(R Z6262 u37 37),Z1899,Z1899⟩,⟨Z2754,Z7098,Z2754,Z2754⟩⟩,⟨⟨Z345,Z3872,Z345,Z345⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z5474 u42 42),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2073 112),Z6566,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3037,Z7383,Z3037,Z3037⟩⟩,⟨⟨(R Z613 u74 74),Z4903,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1523 32),Z5714,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u41 Z2314 41),Z6788,(R u41 Z2314 41),(R u41 Z2314 41)⟩,⟨(R u119 Z3251 119),Z7559,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5116 u26 26),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u42 42) u50 50),Z5970,(R (R (R (R Z1736 u2 2) u33 33) u42 42) u50 50),(R (R (R (R Z1736 u2 2) u33 33) u42 42) u50 50)⟩,⟨(R u112 Z2483 112),Z6946,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3758,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1127 85),Z5306,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1955,(R Z6317 u37 37),Z1955,Z1955⟩,⟨(R Z2783 u117 117),Z7144,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z379,Z4172,Z379,Z379⟩,⟨Z1377,Z5574,Z1377,Z1377⟩,⟨(R u41 Z2193 41),(R Z6612 u37 37),(R u41 Z2193 41),(R u41 Z2193 41)⟩,⟨Z3087,Z7418,Z3087,Z3087⟩⟩,⟨⟨(R Z643 u9 9),Z4935,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1575 32),Z5747,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),Z6816,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3319,(R Z7611 u37 37),Z3319,Z3319⟩⟩,⟨⟨(R Z930 u81 81),Z5146,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6026,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2555 113),(R Z6993 u37 37),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3596,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z990,Z5203,Z990,Z990⟩,⟨Z1825,Z6098,Z1825,Z1825⟩,⟨(R (R Z2652 u50 50) u51 51),Z7053,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z291,Z3809,Z291,Z291⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5363,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R Z2002 u55 55),Z6394,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2865 u55 55),Z7310,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4776,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),(R Z5647 u26 26),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2238 u105 105),(R Z6723 u37 37),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3141,Z7478,Z3141,Z3141⟩⟩,⟨⟨(R Z718 u74 74),(R Z5036 u42 42),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1629 32),(R Z5840 u42 42),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2428 112),Z6887,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3375,Z7768,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,Z5253,Z1025,Z1025⟩,⟨Z1856,Z6150,Z1856,Z1856⟩,⟨(R u49 Z2686 49),Z7077,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z315,Z3854,Z315,Z315⟩,⟨(R u96 Z1229 96),Z5408,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z6442,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3018,Z7356,Z3018,Z3018⟩⟩,⟨⟨Z562,Z4840,Z562,Z562⟩,⟨Z1476,Z5684,Z1476,Z1476⟩,⟨(R u112 Z2281 112),Z6765,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3192,(R Z7531 u37 37),Z3192,Z3192⟩⟩,⟨⟨Z767,Z5070,Z767,Z767⟩,⟨(R u96 Z1653 96),Z5868,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2471 48),Z6927,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3427,(R Z7817 u37 37),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z181,Z3703,Z181,Z181⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5280,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6274,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2771,Z7105,Z2771,Z2771⟩⟩,⟨⟨(R Z349 u69 69),Z3876,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),(R Z5511 u26 26),(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u42 42) u57 57),(R Z6572 u37 37),(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u42 42) u57 57),(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u42 42) u57 57)⟩,⟨Z3046,Z7398,Z3046,Z3046⟩⟩,⟨⟨Z620,Z4910,Z620,Z620⟩,⟨(R u96 Z1546 96),Z5723,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2335,Z6796,Z2335,Z2335⟩,⟨Z3260,Z7591,Z3260,Z3260⟩⟩,⟨⟨Z883,(R Z5122 u26 26),Z883,Z883⟩,⟨Z1751,Z5980,Z1751,Z1751⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6953,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3460⟩⟩,⟨⟨⟨Z251,Z3762,Z251,Z251⟩,⟨(R u85 Z1131 85),Z5339,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1959,Z6326,Z1959,Z1959⟩,⟨(R u119 Z2819 119),(R Z7151 u37 37),(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z400,(R Z4596 u42 42),Z400,Z400⟩,⟨Z1395,(R (R Z5591 u26 26) u42 42),Z1395,Z1395⟩,⟨(R u41 Z2202 41),(R Z6624 u37 37),(R u41 Z2202 41),(R u41 Z2202 41)⟩,⟨(R Z3104 u122 122),(R Z7445 u37 37),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z650,(R Z4945 u42 42),Z650,Z650⟩,⟨(R u32 Z1579 32),Z5752,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2376 112),Z6842,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3323,Z7625,Z3323,Z3323⟩⟩,⟨⟨(R Z934 u81 81),(R Z5158 u42 42),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1796,Z6042,Z1796,Z1796⟩,⟨(R u113 Z2603 113),Z7000,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,Z5224,Z999,Z999⟩,⟨Z1834,Z6114,Z1834,Z1834⟩,⟨Z2669,Z7059,Z2669,Z2669⟩⟩,⟨⟨(R Z295 u69 69),Z3823,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1191,Z5370,Z1191,Z1191⟩,⟨(R u119 Z2009 119),Z6410,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2873 119),Z7315,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z539,Z4787,Z539,Z539⟩,⟨(R u96 Z1445 96),(R Z5652 u26 26),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,Z6730,Z2242,Z2242⟩,⟨Z3150,Z7492,Z3150,Z3150⟩⟩,⟨⟨Z724,Z5058,Z724,Z724⟩,⟨(R u32 Z1640 32),(R Z5844 u42 42),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2432 112),(R Z6893 u37 37),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3385,(R Z7775 u37 37),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z159,Z3654,Z159,Z159⟩,⟨Z1031,Z5258,Z1031,Z1031⟩,⟨Z1860,Z6168,Z1860,Z1860⟩,⟨Z2737,Z7085,Z2737,Z2737⟩⟩,⟨⟨(R Z322 u3 3),Z3859,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1238 96),Z5413,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),Z6534,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7362 u37 37),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u10 Z567 10),Z4854,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u85 Z1500 85),Z5694,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2292,Z6777,Z2292,Z2292⟩,⟨Z3208,Z7538,Z3208,Z3208⟩⟩,⟨⟨Z773,Z5078,Z773,Z773⟩,⟨(R u96 Z1657 96),Z5879,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),Z6933,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3433⟩⟩,⟨⟨⟨Z187,Z3718,Z187,Z187⟩,⟨Z1114,(R Z5293 u42 42),Z1114,Z1114⟩,⟨Z1942,Z6292,Z1942,Z1942⟩,⟨Z2775,Z7131,Z2775,Z2775⟩⟩,⟨⟨Z354,Z3880,Z354,Z354⟩,⟨(R u25 Z1363 25),Z5526,(R u25 Z1363 25),(R u25 Z1363 25)⟩,⟨(R (R Z2184 u74 74) u105 105),Z6584,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3050,Z7405,Z3050,Z3050⟩⟩,⟨⟨Z627,Z4923,Z627,Z627⟩,⟨(R u96 Z1556 96),(R Z5737 u42 42),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2343 u105 105),Z6801,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7597 u37 37),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u26 26) u50 50),Z5133,(R (R (R (R Z908 u2 2) u17 17) u26 26) u50 50),(R (R (R (R Z908 u2 2) u17 17) u26 26) u50 50)⟩,⟨Z1759,(R Z5997 u37 37),Z1759,Z1759⟩,⟨(R u113 Z2512 113),Z6961,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3491⟩⟩,⟨⟨⟨Z262,Z3767,Z262,Z262⟩,⟨Z1139,(R Z5344 u26 26),Z1139,Z1139⟩,⟨Z1969,Z6344,Z1969,Z1969⟩,⟨(R u119 Z2823 119),Z7165,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z405,Z4741,Z405,Z405⟩,⟨Z1405,(R (R Z5610 u26 26) u42 42),Z1405,Z1405⟩,⟨Z2208,(R Z6628 u37 37),Z2208,Z2208⟩,⟨Z3109,Z7452,Z3109,Z3109⟩⟩,⟨⟨Z657,(R Z4981 u26 26),Z657,Z657⟩,⟨(R u96 Z1599 96),Z5776,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2386 112),(R Z6848 u37 37),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3327,Z7735,Z3327,Z3327⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z5173 u42 42),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1810,Z6052,Z1810,Z1810⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7007,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3559,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,Z5186,Z971,Z971⟩,⟨Z1817,(R Z6069 u37 37),Z1817,Z1817⟩,⟨Z2628,(R Z7015 u37 37),Z2628,Z2628⟩⟩,⟨⟨(R Z270 u2 2),Z3793,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R Z1173 u55 55),(R Z5350 u26 26),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1974,Z6362,Z1974,Z1974⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7298,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R (R (R u10 (R (R Z483 u2 2) u9 9) 10) u26 26) u42 42),Z4757,(R (R (R u10 (R (R Z483 u2 2) u9 9) 10) u26 26) u42 42),(R (R (R u10 (R (R Z483 u2 2) u9 9) 10) u26 26) u42 42)⟩,⟨(R Z1410 u89 89),(R (R Z5633 u26 26) u42 42),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2225,Z6686,Z2225,Z2225⟩,⟨Z3120,Z7460,Z3120,Z3120⟩⟩,⟨⟨(R Z668 u69 69),Z4996,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1604 96),Z5785,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),(R Z6858 u37 37),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,(R Z7743 u37 37),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1017,(R Z5237 u26 26),Z1017,Z1017⟩,⟨Z1845,Z6134,Z1845,Z1845⟩,⟨Z2674,Z7067,Z2674,Z2674⟩⟩,⟨⟨Z302,Z3831,Z302,Z302⟩,⟨(R u32 Z1210 32),Z5377,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2018,Z6416,Z2018,Z2018⟩,⟨(R u58 (R (R (R Z2967 u42 42) u50 50) u57 57) 58),(R Z7324 u37 37),(R u58 (R (R (R Z2967 u42 42) u50 50) u57 57) 58),(R u58 (R (R (R Z2967 u42 42) u50 50) u57 57) 58)⟩⟩,⟨⟨Z551,Z4793,Z551,Z551⟩,⟨(R u96 Z1456 96),Z5661,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),Z6739,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3157 u117 117),Z7500,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z739,Z5063,Z739,Z739⟩,⟨(R u96 Z1646 96),Z5856,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),Z6917,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3397,Z7790,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3675,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1039,Z5263,Z1039,Z1039⟩,⟨Z1868,Z6254,Z1868,Z1868⟩,⟨Z2748,Z7093,Z2748,Z2748⟩⟩,⟨⟨Z335,Z3866,Z335,Z335⟩,⟨(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u26 26) u57 57),Z5448,(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u26 26) u57 57),(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u26 26) u57 57)⟩,⟨(R u112 Z2067 112),Z6550,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3031,(R Z7372 u37 37),Z3031,Z3031⟩⟩,⟨⟨Z601,Z4889,Z601,Z601⟩,⟨(R Z1515 u89 89),Z5705,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u41 Z2307 41),Z6784,(R u41 Z2307 41),(R u41 Z2307 41)⟩,⟨(R Z3235 u55 55),Z7552,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5100,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1712,Z5954,Z1712,Z1712⟩,⟨(R u112 Z2480 112),Z6941,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3445⟩⟩,⟨⟨⟨Z192,Z3739,Z192,Z192⟩,⟨(R u85 Z1124 85),Z5303,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1951,Z6310,Z1951,Z1951⟩,⟨Z2780,Z7139,Z2780,Z2780⟩⟩,⟨⟨Z375,Z3885,Z375,Z375⟩,⟨(R u25 Z1374 25),Z5547,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2189,(R Z6606 u37 37),Z2189,Z2189⟩,⟨(R u58 Z3056 58),Z7414,(R u58 Z3056 58),(R u58 Z3056 58)⟩⟩,⟨⟨Z638,(R Z4930 u42 42),Z638,Z638⟩,⟨(R u96 Z1561 96),Z5744,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2350 48),(R Z6810 u37 37),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7606 u37 37),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z924,Z5143,Z924,Z924⟩,⟨Z1765,Z6010,Z1765,Z1765⟩,⟨(R u113 Z2551 113),Z6969,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z986 u81 81),Z5197,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1821,Z6078,Z1821,Z1821⟩,⟨Z2648,Z7029,Z2648,Z2648⟩⟩,⟨⟨Z288,Z3801,Z288,Z288⟩,⟨(R u119 Z1181 119),Z5357,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R Z1998 u37 37) u55 55),(R Z6370 u37 37),(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7305,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z519,Z4768,Z519,Z519⟩,⟨(R u32 Z1419 32),(R Z5641 u26 26),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2235,Z6718,Z2235,Z2235⟩,⟨Z3132,(R Z7467 u37 37),Z3132,Z3132⟩⟩,⟨⟨(R u10 Z676 10),Z5015,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1608 96),Z5809,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2409 48),Z6873,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3359,Z7757,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1022,Z5247,Z1022,Z1022⟩,⟨Z1852,(R Z6139 u37 37),Z1852,Z1852⟩,⟨Z2678,Z7073,Z2678,Z2678⟩⟩,⟨⟨Z309,Z3848,Z309,Z309⟩,⟨(R u32 Z1218 32),(R Z5397 u42 42),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2025,Z6428,Z2025,Z2025⟩,⟨Z3005,Z7331,Z3005,Z3005⟩⟩,⟨⟨Z559,(R Z4828 u26 26),Z559,Z559⟩,⟨Z1466,Z5674,Z1466,Z1466⟩,⟨(R u112 Z2275 112),Z6746,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u58 Z3165 58),Z7526,(R u58 Z3165 58),(R u58 Z3165 58)⟩⟩,⟨⟨Z749,Z5067,Z749,Z749⟩,⟨(R u96 Z1650 96),Z5864,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2462 48),Z6923,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3418,(R Z7807 u37 37),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z176,Z3697,Z176,Z176⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5267,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1919 u69 69),(R Z6264 u37 37),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2755 u50 50),(R Z7099 u37 37),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z346,Z3873,Z346,Z346⟩,⟨(R (R Z1355 u89 89) u122 122),(R Z5490 u42 42),(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u112 Z2074 112),(R Z6569 u37 37),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3038,Z7386,Z3038,Z3038⟩⟩,⟨⟨(R Z614 u74 74),Z4904,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1533 32),Z5715,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2319 u37 37),Z6791,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R u119 Z3252 119),Z7566,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5117 u26 26),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u42 42) u50 50),Z5972,(R (R (R (R Z1737 u2 2) u33 33) u42 42) u50 50),(R (R (R (R Z1737 u2 2) u33 33) u42 42) u50 50)⟩,⟨(R u112 Z2484 112),Z6949,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3759,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1128 85),Z5335,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1956,(R Z6318 u37 37),Z1956,Z1956⟩,⟨(R Z2784 u117 117),(R Z7146 u37 37),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z380,Z4212,Z380,Z380⟩,⟨Z1380,Z5576,Z1380,Z1380⟩,⟨Z2197,(R Z6621 u37 37),Z2197,Z2197⟩,⟨(R Z3099 u122 122),Z7421,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R Z644 u9 9),(R Z4939 u26 26),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1576 32),Z5748,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),Z6817,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3320,Z7618,Z3320,Z3320⟩⟩,⟨⟨(R Z931 u81 81),Z5147,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6028,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2558 113),Z6995,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z991,Z5211,Z991,Z991⟩,⟨Z1828,Z6100,Z1828,Z1828⟩,⟨Z2664,Z7054,Z2664,Z2664⟩⟩,⟨⟨Z292,Z3810,Z292,Z292⟩,⟨(R u85 Z1188 85),Z5365,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2004,Z6396,Z2004,Z2004⟩,⟨Z2866,Z7311,Z2866,Z2866⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4778,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),(R Z5648 u26 26),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2239 u105 105),Z6725,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3143,Z7481,Z3143,Z3143⟩⟩,⟨⟨(R Z720 u74 74),Z5042,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1631 32),(R Z5841 u42 42),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2429 112),Z6888,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3378,(R Z7770 u37 37),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z139,Z3647,Z139,Z139⟩,⟨Z1027,Z5254,Z1027,Z1027⟩,⟨Z1857,Z6162,Z1857,Z1857⟩,⟨(R (R (R Z2705 u21 21) u37 37) u55 55),Z7080,(R (R (R Z2705 u21 21) u37 37) u55 55),(R (R (R Z2705 u21 21) u37 37) u55 55)⟩⟩,⟨⟨Z316,Z3855,Z316,Z316⟩,⟨(R u96 Z1232 96),Z5409,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),Z6444,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7357,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z563,(R Z4842 u42 42),Z563,Z563⟩,⟨Z1482,(R Z5687 u42 42),Z1482,Z1482⟩,⟨(R u112 Z2285 112),Z6766,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3205 u122 122),Z7533,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z768,Z5071,Z768,Z768⟩,⟨(R u96 Z1654 96),Z5869,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2472 112),Z6930,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3428,Z7835,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z182,Z3704,Z182,Z182⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5286,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1924,Z6286,Z1924,Z1924⟩,⟨Z2772,Z7106,Z2772,Z2772⟩⟩,⟨⟨(R Z350 u69 69),Z3877,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z5516 u26 26),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u42 42) u57 57),Z6578,(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u42 42) u57 57),(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u42 42) u57 57)⟩,⟨Z3047,Z7401,Z3047,Z3047⟩⟩,⟨⟨Z621,Z4915,Z621,Z621⟩,⟨(R u96 Z1547 96),Z5727,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2336,Z6797,Z2336,Z2336⟩,⟨Z3264,Z7592,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z905 u17 17) u26 26) u50 50),(R Z5125 u26 26),(R (R (R Z905 u17 17) u26 26) u50 50),(R (R (R Z905 u17 17) u26 26) u50 50)⟩,⟨Z1752,Z5990,Z1752,Z1752⟩,⟨(R u113 Z2506 113),Z6954,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3465⟩⟩,⟨⟨⟨Z256,Z3763,Z256,Z256⟩,⟨Z1133,(R Z5340 u26 26),Z1133,Z1133⟩,⟨Z1960,Z6328,Z1960,Z1960⟩,⟨(R u119 Z2820 119),Z7158,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z401,Z4734,Z401,Z401⟩,⟨Z1396,(R Z5592 u26 26),Z1396,Z1396⟩,⟨(R u41 Z2203 41),(R Z6625 u37 37),(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3105,Z7447,Z3105,Z3105⟩⟩,⟨⟨Z651,Z4946,Z651,Z651⟩,⟨(R u32 Z1580 32),Z5766,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),Z6843,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3324,Z7626,Z3324,Z3324⟩⟩,⟨⟨Z936,Z5160,Z936,Z936⟩,⟨Z1798,Z6046,Z1798,Z1798⟩,⟨(R u113 Z2604 113),(R Z7001 u37 37),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3617,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,Z5229,Z1005,Z1005⟩,⟨Z1837,Z6118,Z1837,Z1837⟩,⟨Z2670,(R Z7060 u37 37),Z2670,Z2670⟩⟩,⟨⟨(R Z296 u69 69),Z3827,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u119 Z1192 119),Z5371,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2014,Z6412,Z2014,Z2014⟩,⟨(R u119 Z2876 119),Z7318,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z541,Z4788,Z541,Z541⟩,⟨(R u96 Z1446 96),Z5653,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2247 48),Z6732,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3152 u117 117),(R Z7493 u37 37),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z735,Z5059,Z735,Z735⟩,⟨(R u32 Z1642 32),(R Z5848 u42 42),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2433 112),Z6895,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3390,Z7782,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z160,Z3656,Z160,Z160⟩,⟨Z1035,Z5259,Z1035,Z1035⟩,⟨Z1864,Z6234,Z1864,Z1864⟩,⟨Z2738,Z7086,Z2738,Z2738⟩⟩,⟨⟨(R Z323 u3 3),Z3860,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1241 96),Z5414,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),(R Z6538 u37 37),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3026,Z7364,Z3026,Z3026⟩⟩,⟨⟨(R u10 Z568 10),Z4859,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u85 Z1501 85),Z5695,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2295,Z6778,Z2295,Z2295⟩,⟨(R Z3210 u122 122),(R Z7540 u37 37),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z774,Z5083,Z774,Z774⟩,⟨(R u96 Z1658 96),Z5883,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),Z6936,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3434⟩⟩,⟨⟨⟨Z188,Z3733,Z188,Z188⟩,⟨Z1115,(R Z5294 u42 42),Z1115,Z1115⟩,⟨Z1943,Z6294,Z1943,Z1943⟩,⟨Z2776,Z7132,Z2776,Z2776⟩⟩,⟨⟨Z359,Z3881,Z359,Z359⟩,⟨(R u25 Z1364 25),Z5529,(R u25 Z1364 25),(R u25 Z1364 25)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),Z6594,(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,⟨Z3051,Z7406,Z3051,Z3051⟩⟩,⟨⟨Z628,(R Z4924 u26 26),Z628,Z628⟩,⟨(R u96 Z1557 96),Z5738,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2344 u105 105),Z6804,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7599,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z920,Z5135,Z920,Z920⟩,⟨Z1760,(R Z5998 u37 37),Z1760,Z1760⟩,⟨(R u113 Z2513 113),Z6962,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3493⟩⟩,⟨⟨⟨Z263,Z3769,Z263,Z263⟩,⟨Z1140,(R (R Z5345 u26 26) u42 42),Z1140,Z1140⟩,⟨Z1970,Z6346,Z1970,Z1970⟩,⟨(R u119 Z2830 119),Z7166,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R u65 Z443 65),Z4742,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1406,(R Z5614 u26 26),Z1406,Z1406⟩,⟨Z2209,Z6654,Z2209,Z2209⟩,⟨Z3113,(R Z7453 u37 37),Z3113,Z3113⟩⟩,⟨⟨Z660,(R (R Z4984 u26 26) u42 42),Z660,Z660⟩,⟨(R u96 Z1600 96),Z5779,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2387 112),Z6850,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3328,Z7736,Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5178,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1812,Z6062,Z1812,Z1812⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7008,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z983 u81 81),Z5194,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1818,(R Z6070 u37 37),Z1818,Z1818⟩,⟨Z2645,Z7022,Z2645,Z2645⟩⟩,⟨⟨(R Z272 u2 2),Z3794,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u85 Z1175 85),(R Z5351 u26 26),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1975,Z6364,Z1975,Z1975⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z7299 u37 37),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R (R (R u10 (R (R Z484 u2 2) u9 9) 10) u26 26) u42 42),Z4758,(R (R (R u10 (R (R Z484 u2 2) u9 9) 10) u26 26) u42 42),(R (R (R u10 (R (R Z484 u2 2) u9 9) 10) u26 26) u42 42)⟩,⟨Z1411,(R (R Z5634 u26 26) u42 42),Z1411,Z1411⟩,⟨Z2232,Z6688,Z2232,Z2232⟩,⟨Z3121,(R Z7462 u37 37),Z3121,Z3121⟩⟩,⟨⟨(R Z669 u69 69),Z4999,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1605 96),Z5786,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),(R Z6861 u37 37),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3351,(R Z7746 u37 37),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,(R (R Z5240 u26 26) u42 42),Z1018,Z1018⟩,⟨Z1846,Z6136,Z1846,Z1846⟩,⟨Z2675,Z7068,Z2675,Z2675⟩⟩,⟨⟨Z303,Z3832,Z303,Z303⟩,⟨(R u32 Z1212 32),Z5380,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2019 119),(R Z6418 u37 37),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u58 (R (R (R (R Z2970 u26 26) u42 42) u50 50) u57 57) 58),Z7326,(R u58 (R (R (R (R Z2970 u26 26) u42 42) u50 50) u57 57) 58),(R u58 (R (R (R (R Z2970 u26 26) u42 42) u50 50) u57 57) 58)⟩⟩,⟨⟨Z554,Z4794,Z554,Z554⟩,⟨(R u96 Z1457 96),Z5666,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),(R Z6740 u37 37),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3158,Z7522,Z3158,Z3158⟩⟩,⟨⟨Z740,Z5064,Z740,Z740⟩,⟨(R u96 Z1647 96),Z5857,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2456 48),Z6918,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3399,Z7796,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3677,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1040,Z5264,Z1040,Z1040⟩,⟨Z1869,Z6258,Z1869,Z1869⟩,⟨Z2749,Z7094,Z2749,Z2749⟩⟩,⟨⟨Z336,Z3868,Z336,Z336⟩,⟨(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u26 26) u57 57),Z5451,(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u26 26) u57 57),(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u26 26) u57 57)⟩,⟨(R u112 Z2070 112),Z6562,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3032,(R Z7375 u37 37),Z3032,Z3032⟩⟩,⟨⟨Z611,Z4891,Z611,Z611⟩,⟨(R u32 Z1521 32),Z5712,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u41 Z2308 41),(R Z6785 u37 37),(R u41 Z2308 41),(R u41 Z2308 41)⟩,⟨(R Z3236 u55 55),Z7555,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5104,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u42 42),Z5958,(R (R (R Z1734 u2 2) u33 33) u42 42),(R (R (R Z1734 u2 2) u33 33) u42 42)⟩,⟨(R u112 Z2481 112),Z6944,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3446⟩⟩,⟨⟨⟨Z193,Z3741,Z193,Z193⟩,⟨(R u85 Z1125 85),Z5304,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1953,Z6314,Z1953,Z1953⟩,⟨(R Z2781 u117 117),Z7140,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z377,Z3886,Z377,Z377⟩,⟨(R u25 Z1375 25),Z5548,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u41 Z2191 41),(R Z6608 u37 37),(R u41 Z2191 41),(R u41 Z2191 41)⟩,⟨Z3077,(R Z7415 u37 37),Z3077,Z3077⟩⟩,⟨⟨(R Z639 u9 9),Z4931,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1573 32),Z5745,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2351 48),Z6812,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3317,(R Z7607 u37 37),Z3317,Z3317⟩⟩,⟨⟨Z927,Z5144,Z927,Z927⟩,⟨Z1770,Z6022,Z1770,Z1770⟩,⟨(R u113 Z2552 113),Z6970,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3593,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z988 u81 81),Z5198,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1822,Z6082,Z1822,Z1822⟩,⟨(R (R Z2650 u50 50) u51 51),Z7030,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z289,Z3803,Z289,Z289⟩,⟨(R u85 Z1185 85),Z5359,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z1999 u37 37),(R Z6372 u37 37),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2840,Z7306,Z2840,Z2840⟩⟩,⟨⟨Z522,Z4772,Z522,Z522⟩,⟨(R u32 Z1420 32),(R Z5643 u26 26),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2236 u105 105),Z6721,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3135,Z7474,Z3135,Z3135⟩⟩,⟨⟨(R u10 Z678 10),(R Z5029 u42 42),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u32 Z1627 32),(R Z5838 u42 42),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2410 48),Z6877,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3372,Z7758,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,Z5248,Z1023,Z1023⟩,⟨Z1853,(R Z6140 u37 37),Z1853,Z1853⟩,⟨Z2679,(R Z7074 u37 37),Z2679,Z2679⟩⟩,⟨⟨Z310,Z3849,Z310,Z310⟩,⟨(R u32 Z1219 32),Z5404,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),Z6430,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3006,Z7353,Z3006,Z3006⟩⟩,⟨⟨Z560,(R (R Z4831 u26 26) u42 42),Z560,Z560⟩,⟨(R u25 Z1472 25),Z5677,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u112 Z2279 112),Z6747,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u58 Z3176 58),Z7529,(R u58 Z3176 58),(R u58 Z3176 58)⟩⟩,⟨⟨Z761,Z5068,Z761,Z761⟩,⟨(R u96 Z1651 96),Z5866,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2466 48),(R Z6924 u37 37),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3420,(R Z7810 u37 37),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z178,Z3699,Z178,Z178⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5271,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6270,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R Z2757 u50 50),Z7101,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z347 u69 69),Z3874,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5496,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u112 Z2076 112),(R Z6570 u37 37),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3041,Z7387,Z3041,Z3041⟩⟩,⟨⟨(R Z617 u74 74),Z4905,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1534 32),Z5716,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2329,Z6792,Z2329,Z2329⟩,⟨(R u119 Z3254 119),Z7588,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5118 u26 26),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1749,Z5974,Z1749,Z1749⟩,⟨(R u112 Z2485 112),Z6950,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3456⟩⟩,⟨⟨⟨Z247,Z3760,Z247,Z247⟩,⟨(R u85 Z1129 85),Z5336,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1957,(R Z6319 u37 37),Z1957,Z1957⟩,⟨(R Z2785 u117 117),(R Z7147 u37 37),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z391,(R (R Z4444 u26 26) u42 42),Z391,Z391⟩,⟨Z1385,Z5581,Z1385,Z1385⟩,⟨(R u41 Z2200 41),(R Z6622 u37 37),(R u41 Z2200 41),(R u41 Z2200 41)⟩,⟨(R Z3101 u122 122),Z7422,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z647,Z4940,Z647,Z647⟩,⟨(R u32 Z1577 32),Z5750,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2364 48),Z6839,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3321,Z7621,Z3321,Z3321⟩⟩,⟨⟨(R Z932 u81 81),Z5148,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6030,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2574 u122 122),Z6996,(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,Z5216,Z992,Z992⟩,⟨Z1830,Z6106,Z1830,Z1830⟩,⟨Z2666,Z7055,Z2666,Z2666⟩⟩,⟨⟨Z293,Z3813,Z293,Z293⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5368,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u119 Z2006 119),Z6398,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2867 119),(R Z7312 u37 37),(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4779,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),(R Z5649 u26 26),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2240,Z6726,Z2240,Z2240⟩,⟨Z3144,Z7488,Z3144,Z3144⟩⟩,⟨⟨Z721,Z5044,Z721,Z721⟩,⟨(R u32 Z1633 32),(R Z5842 u42 42),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2430 112),Z6891,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3380,(R Z7771 u37 37),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z141,Z141⟩,⟨Z1029,Z5255,Z1029,Z1029⟩,⟨Z1858,Z6164,Z1858,Z1858⟩,⟨Z2734,Z7081,Z2734,Z2734⟩⟩,⟨⟨Z320,Z3856,Z320,Z320⟩,⟨(R u96 Z1235 96),Z5410,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z6446,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7360,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z564,Z4843,Z564,Z564⟩,⟨(R u25 Z1485 25),(R Z5692 u42 42),(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u112 Z2286 112),Z6769,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3206 u122 122),Z7534,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z771,Z5072,Z771,Z771⟩,⟨(R u96 Z1655 96),Z5871,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2473 112),Z6931,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3430⟩⟩,⟨⟨⟨Z183,Z3706,Z183,Z183⟩,⟨Z1095,Z5287,Z1095,Z1095⟩,⟨Z1936,Z6288,Z1936,Z1936⟩,⟨Z2773,Z7128,Z2773,Z2773⟩⟩,⟨⟨(R Z352 u69 69),Z3878,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1360,(R Z5519 u26 26),Z1360,Z1360⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z6580,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨Z3048,Z7402,Z3048,Z3048⟩⟩,⟨⟨Z622,Z4916,Z622,Z622⟩,⟨(R u96 Z1548 96),Z5729,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2341,(R Z6798 u37 37),Z2341,Z2341⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7595,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5127,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1754,Z5994,Z1754,Z1754⟩,⟨(R u113 Z2508 113),Z6957,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3488⟩⟩,⟨⟨⟨Z257,Z3764,Z257,Z257⟩,⟨Z1134,(R Z5342 u26 26),Z1134,Z1134⟩,⟨Z1962,Z6330,Z1962,Z1962⟩,⟨(R u119 Z2821 119),Z7161,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z403,Z4735,Z403,Z403⟩,⟨Z1403,(R (R Z5601 u26 26) u42 42),Z1403,Z1403⟩,⟨(R u41 Z2204 41),(R Z6626 u37 37),(R u41 Z2204 41),(R u41 Z2204 41)⟩,⟨Z3107,Z7448,Z3107,Z3107⟩⟩,⟨⟨Z654,Z4973,Z654,Z654⟩,⟨(R u32 Z1581 32),(R Z5773 u42 42),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2378 112),Z6846,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3325,Z7632,Z3325,Z3325⟩⟩,⟨⟨Z941,Z5167,Z941,Z941⟩,⟨Z1800,Z6048,Z1800,Z1800⟩,⟨(R u113 Z2605 113),Z7003,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3618,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1014,Z5230,Z1014,Z1014⟩,⟨Z1838,Z6120,Z1838,Z1838⟩,⟨Z2671,Z7062,Z2671,Z2671⟩⟩,⟨⟨(R Z297 u69 69),Z3828,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u119 Z1193 119),Z5372,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2015 119),Z6413,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2892,Z7319,Z2892,Z2892⟩⟩,⟨⟨Z542,Z4789,Z542,Z542⟩,⟨(R u96 Z1450 96),Z5657,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),Z6734,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3153 u117 117),Z7495,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z736,(R Z5060 u26 26),Z736,Z736⟩,⟨(R u96 Z1643 96),(R Z5850 u42 42),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),Z6896,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3392,Z7785,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z161,Z3658,Z161,Z161⟩,⟨Z1036,Z5260,Z1036,Z1036⟩,⟨Z1865,Z6238,Z1865,Z1865⟩,⟨Z2742,(R Z7087 u37 37),Z2742,Z2742⟩⟩,⟨⟨(R Z326 u3 3),Z3861,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1242 96),Z5415,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),(R Z6540 u37 37),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3028,Z7365,Z3028,Z3028⟩⟩,⟨⟨Z590,(R Z4861 u42 42),Z590,Z590⟩,⟨(R u85 Z1506 85),Z5696,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u41 Z2301 41),Z6779,(R u41 Z2301 41),(R u41 Z2301 41)⟩,⟨Z3211,(R Z7541 u37 37),Z3211,Z3211⟩⟩,⟨⟨Z775,Z5091,Z775,Z775⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5918,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2477 112),Z6937,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3436⟩⟩,⟨⟨⟨Z189,Z3735,Z189,Z189⟩,⟨(R Z1119 u21 21),Z5298,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z1945 u37 37),Z6296,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2777,Z7135,Z2777,Z2777⟩⟩,⟨⟨Z365,Z3882,Z365,Z365⟩,⟨(R u25 Z1371 25),Z5537,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R (R (R Z2186 u74 74) u105 105) u122 122),Z6596,(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122)⟩,⟨Z3052,Z7409,Z3052,Z3052⟩⟩,⟨⟨Z632,Z4925,Z632,Z632⟩,⟨(R u96 Z1558 96),Z5741,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2345,Z6805,Z2345,Z2345⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7600,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z921,Z5138,Z921,Z921⟩,⟨Z1761,(R Z5999 u37 37),Z1761,Z1761⟩,⟨(R u113 Z2518 113),(R Z6963 u37 37),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3495⟩⟩,⟨⟨⟨Z267,Z3771,Z267,Z267⟩,⟨Z1147,(R Z5347 u26 26),Z1147,Z1147⟩,⟨Z1971,Z6348,Z1971,Z1971⟩,⟨(R u119 Z2831 119),Z7293,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R Z4744 u42 42),(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R Z1407 u89 89),(R (R Z5618 u26 26) u42 42),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2214,Z6668,Z2214,Z2214⟩,⟨Z3114,Z7455,Z3114,Z3114⟩⟩,⟨⟨Z663,(R Z4985 u26 26),Z663,Z663⟩,⟨(R u96 Z1601 96),Z5781,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2388 112),Z6851,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3333,Z7739,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5183,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1813,Z6064,Z1813,Z1813⟩,⟨(R u113 Z2615 113),(R Z7010 u37 37),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3561,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z984 u81 81),(R Z5195 u26 26),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1819,(R Z6071 u37 37),Z1819,Z1819⟩,⟨Z2646,Z7025,Z2646,Z2646⟩⟩,⟨⟨Z285,Z3799,Z285,Z285⟩,⟨(R u85 Z1177 85),Z5353,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1976,Z6366,Z1976,Z1976⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7301,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z512,(R Z4761 u42 42),Z512,Z512⟩,⟨(R Z1412 u89 89),(R (R Z5636 u26 26) u42 42),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2233,Z6712,Z2233,Z2233⟩,⟨Z3125,(R Z7463 u37 37),Z3125,Z3125⟩⟩,⟨⟨(R Z670 u69 69),Z5007,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1606 96),Z5787,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),(R Z6862 u37 37),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3352,(R Z7747 u37 37),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1019,(R Z5241 u26 26),Z1019,Z1019⟩,⟨Z1847,(R Z6137 u37 37),Z1847,Z1847⟩,⟨Z2676,Z7069,Z2676,Z2676⟩⟩,⟨⟨Z304,Z3842,Z304,Z304⟩,⟨(R u32 Z1215 32),Z5381,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2020 119),(R Z6420 u37 37),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u58 (R (R (R (R Z2971 u26 26) u42 42) u50 50) u57 57) 58),Z7327,(R u58 (R (R (R (R Z2971 u26 26) u42 42) u50 50) u57 57) 58),(R u58 (R (R (R (R Z2971 u26 26) u42 42) u50 50) u57 57) 58)⟩⟩,⟨⟨Z557,Z4797,Z557,Z557⟩,⟨(R u96 Z1458 96),Z5668,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),Z6742,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u58 Z3163 58),(R Z7523 u37 37),(R u58 Z3163 58),(R u58 Z3163 58)⟩⟩,⟨⟨Z747,Z5065,Z747,Z747⟩,⟨(R u96 Z1648 96),Z5860,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2457 48),Z6919,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3412,(R Z7803 u37 37),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z173,Z3680,Z173,Z173⟩,⟨Z1041,Z5265,Z1041,Z1041⟩,⟨Z1870,Z6260,Z1870,Z1870⟩,⟨Z2750,Z7097,Z2750,Z2750⟩⟩,⟨⟨Z344,Z3869,Z344,Z344⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5459,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2071 112),Z6564,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3035,(R Z7376 u37 37),Z3035,Z3035⟩⟩,⟨⟨(R Z612 u74 74),Z4892,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1522 32),Z5713,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2311,Z6787,Z2311,Z2311⟩,⟨(R u119 Z3248 119),Z7556,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5110,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5966,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2482 112),Z6945,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3756,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1126 85),Z5305,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1954,Z6316,Z1954,Z1954⟩,⟨(R Z2782 u117 117),Z7143,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z378,Z4124,Z378,Z378⟩,⟨(R u25 Z1376 25),Z5573,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R u41 Z2192 41),(R Z6611 u37 37),(R u41 Z2192 41),(R u41 Z2192 41)⟩,⟨Z3086,Z7417,Z3086,Z3086⟩⟩,⟨⟨(R Z640 u9 9),Z4932,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1574 32),Z5746,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2352 48),Z6813,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3318,(R Z7610 u37 37),Z3318,Z3318⟩⟩,⟨⟨Z928,Z5145,Z928,Z928⟩,⟨(R (R Z1786 u33 33) u51 51),Z6024,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2554 113),Z6992,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3595,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z989,Z5202,Z989,Z989⟩,⟨Z1824,Z6094,Z1824,Z1824⟩,⟨(R (R Z2651 u50 50) u51 51),Z7036,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z290,Z3806,Z290,Z290⟩,⟨(R u85 Z1186 85),Z5360,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2001 u37 37) u55 55),Z6378,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R Z2864 u55 55),Z7307,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z531,Z4773,Z531,Z531⟩,⟨(R u32 Z1430 32),(R Z5644 u26 26),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2237 u105 105),Z6722,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3138,Z7477,Z3138,Z3138⟩⟩,⟨⟨Z695,Z5030,Z695,Z695⟩,⟨(R u32 Z1628 32),(R Z5839 u42 42),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2411 48),Z6885,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3373,Z7761,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1024,Z5252,Z1024,Z1024⟩,⟨Z1854,Z6146,Z1854,Z1854⟩,⟨Z2680,Z7076,Z2680,Z2680⟩⟩,⟨⟨Z314,Z3852,Z314,Z314⟩,⟨(R u32 Z1221 32),Z5405,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z6432,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3009,(R Z7354 u37 37),Z3009,Z3009⟩⟩,⟨⟨Z561,Z4839,Z561,Z561⟩,⟨(R u25 Z1473 25),Z5681,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u112 Z2280 112),Z6764,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3182,Z7530,Z3182,Z3182⟩⟩,⟨⟨Z763,Z5069,Z763,Z763⟩,⟨(R u96 Z1652 96),Z5867,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2468 48),Z6926,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3424,(R Z7811 u37 37),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z180,Z3701,Z180,Z180⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5272,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6272,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R Z2759 u50 50),Z7102,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z348 u69 69),Z3875,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5501,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u42 42),(R Z6571 u37 37),(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u42 42),(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u42 42)⟩,⟨Z3044,Z7390,Z3044,Z3044⟩⟩,⟨⟨Z618,Z4909,Z618,Z618⟩,⟨(R u32 Z1535 32),Z5720,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2330,Z6793,Z2330,Z2330⟩,⟨(R u119 Z3255 119),(R Z7589 u37 37),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z5120 u26 26) u42 42),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1750,Z5978,Z1750,Z1750⟩,⟨(R u112 Z2487 112),(R Z6951 u37 37),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3458⟩⟩,⟨⟨⟨Z249,Z3761,Z249,Z249⟩,⟨(R u85 Z1130 85),Z5338,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1958,(R Z6320 u37 37),Z1958,Z1958⟩,⟨(R u119 Z2818 119),(R Z7150 u37 37),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z392,(R Z4564 u42 42),Z392,Z392⟩,⟨Z1394,Z5585,Z1394,Z1394⟩,⟨(R u41 Z2201 41),(R Z6623 u37 37),(R u41 Z2201 41),(R u41 Z2201 41)⟩,⟨Z3103,Z7444,Z3103,Z3103⟩⟩,⟨⟨Z648,Z4942,Z648,Z648⟩,⟨(R u32 Z1578 32),Z5751,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2375 112),(R Z6840 u37 37),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3322,Z7622,Z3322,Z3322⟩⟩,⟨⟨(R Z933 u81 81),Z5152,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6038,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6999,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3615,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,Z5217,Z993,Z993⟩,⟨Z1832,Z6110,Z1832,Z1832⟩,⟨Z2668,Z7058,Z2668,Z2668⟩⟩,⟨⟨(R Z294 u69 69),Z3817,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5369,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z2007,Z6400,Z2007,Z2007⟩,⟨(R u119 Z2872 119),Z7314,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z4786 u26 26),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),(R Z5650 u26 26),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2241 u105 105),Z6729,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3147,Z7491,Z3147,Z3147⟩⟩,⟨⟨(R Z723 u74 74),Z5057,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1636 32),(R Z5843 u42 42),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),Z6892,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3384,(R Z7774 u37 37),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z158,Z3651,Z158,Z158⟩,⟨Z1030,Z5256,Z1030,Z1030⟩,⟨Z1859,Z6166,Z1859,Z1859⟩,⟨Z2736,Z7082,Z2736,Z2736⟩⟩,⟨⟨(R Z321 u3 3),Z3857,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1236 96),Z5411,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),Z6448,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7361,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4846,Z565,Z565⟩,⟨(R Z1490 u21 21),Z5693,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2287 112),Z6773,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3207 u122 122),Z7537,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z772,Z5077,Z772,Z772⟩,⟨(R u96 Z1656 96),Z5875,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2474 112),Z6932,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3432⟩⟩,⟨⟨⟨Z186,Z3716,Z186,Z186⟩,⟨Z1113,(R Z5292 u42 42),Z1113,Z1113⟩,⟨Z1937,Z6290,Z1937,Z1937⟩,⟨Z2774,(R Z7129 u37 37),Z2774,Z2774⟩⟩,⟨⟨Z353,Z3879,Z353,Z353⟩,⟨(R u25 Z1362 25),(R Z5520 u26 26),(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R (R Z2183 u105 105) u122 122),Z6582,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3049,(R Z7403 u37 37),Z3049,Z3049⟩⟩,⟨⟨Z626,Z4921,Z626,Z626⟩,⟨(R u96 Z1549 96),(R Z5732 u42 42),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2342 u105 105),Z6800,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7596,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u26 26) u50 50),Z5132,(R (R (R (R Z907 u2 2) u17 17) u26 26) u50 50),(R (R (R (R Z907 u2 2) u17 17) u26 26) u50 50)⟩,⟨Z1755,Z5996,Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z6958,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3489⟩⟩,⟨⟨⟨Z261,Z3765,Z261,Z261⟩,⟨Z1138,(R Z5343 u26 26),Z1138,Z1138⟩,⟨Z1966,Z6342,Z1966,Z1966⟩,⟨(R u119 Z2822 119),Z7162,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z404,Z4739,Z404,Z404⟩,⟨Z1404,(R Z5603 u26 26),Z1404,Z1404⟩,⟨(R u41 Z2205 41),(R Z6627 u37 37),(R u41 Z2205 41),(R u41 Z2205 41)⟩,⟨Z3108,Z7451,Z3108,Z3108⟩⟩,⟨⟨Z656,(R Z4979 u26 26),Z656,Z656⟩,⟨(R u32 Z1582 32),Z5775,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2385 112),Z6847,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3326,(R Z7733 u37 37),Z3326,Z3326⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z5172 u42 42),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1809,Z6050,Z1809,Z1809⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7004,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1015,(R Z5235 u26 26),Z1015,Z1015⟩,⟨Z1843,Z6130,Z1843,Z1843⟩,⟨Z2672,Z7063,Z2672,Z2672⟩⟩,⟨⟨(R Z298 u69 69),Z3829,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u119 Z1194 119),(R Z5375 u42 42),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2016,Z6414,Z2016,Z2016⟩,⟨(R u113 Z2930 113),Z7322,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z545,Z4790,Z545,Z545⟩,⟨(R u96 Z1451 96),Z5658,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),Z6735,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3155 u117 117),Z7496,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z737,Z5061,Z737,Z737⟩,⟨(R u96 Z1644 96),(R Z5851 u42 42),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),Z6899,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3394,Z7786,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3671,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1037,(R Z5261 u42 42),Z1037,Z1037⟩,⟨Z1866,Z6242,Z1866,Z1866⟩,⟨Z2743,Z7089,Z2743,Z2743⟩⟩,⟨⟨Z332,Z3862,Z332,Z332⟩,⟨(R u96 Z1245 96),Z5416,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),Z6546,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3029,Z7369,Z3029,Z3029⟩⟩,⟨⟨Z599,(R Z4869 u42 42),Z599,Z599⟩,⟨(R u85 Z1507 85),Z5700,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u41 Z2302 41),Z6780,(R u41 Z2302 41),(R u41 Z2302 41)⟩,⟨(R Z3232 u55 55),(R Z7544 u37 37),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z777,(R Z5095 u42 42),Z777,Z777⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5946,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2478 112),(R Z6938 u37 37),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3437⟩⟩,⟨⟨⟨Z190,Z3737,Z190,Z190⟩,⟨Z1121,Z5301,Z1121,Z1121⟩,⟨(R Z1948 u37 37),Z6298,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2778,Z7136,Z2778,Z2778⟩⟩,⟨⟨Z366,Z3883,Z366,Z366⟩,⟨(R u25 Z1372 25),Z5540,(R u25 Z1372 25),(R u25 Z1372 25)⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),Z6598,(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,⟨(R u58 Z3054 58),Z7410,(R u58 Z3054 58),(R u58 Z3054 58)⟩⟩,⟨⟨Z633,Z4926,Z633,Z633⟩,⟨(R u96 Z1559 96),Z5742,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2346 u105 105),Z6808,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7603,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z922,Z5140,Z922,Z922⟩,⟨Z1762,(R Z6000 u37 37),Z1762,Z1762⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6965,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3496⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3773,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1148,(R Z5348 u26 26),Z1148,Z1148⟩,⟨Z1972,Z6350,Z1972,Z1972⟩,⟨(R u119 Z2832 119),Z7294,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R (R u10 (R (R Z480 u2 2) u9 9) 10) u26 26),Z4745,(R (R u10 (R (R Z480 u2 2) u9 9) 10) u26 26),(R (R u10 (R (R Z480 u2 2) u9 9) 10) u26 26)⟩,⟨(R Z1408 u89 89),(R Z5624 u26 26),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2223,Z6672,Z2223,Z2223⟩,⟨Z3115,Z7456,Z3115,Z3115⟩⟩,⟨⟨(R Z665 u69 69),(R Z4986 u26 26),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1602 96),Z5782,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2389 112),Z6855,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3335,Z7740,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5184,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1814,Z6066,Z1814,Z1814⟩,⟨(R u113 Z2616 113),(R Z7011 u37 37),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3553⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41647 ok41647)
