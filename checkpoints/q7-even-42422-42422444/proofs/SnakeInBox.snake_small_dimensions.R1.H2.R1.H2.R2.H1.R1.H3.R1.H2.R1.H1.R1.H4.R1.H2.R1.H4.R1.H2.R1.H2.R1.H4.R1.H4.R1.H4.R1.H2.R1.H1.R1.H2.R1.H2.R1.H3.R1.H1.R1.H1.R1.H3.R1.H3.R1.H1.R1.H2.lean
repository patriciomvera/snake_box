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
private def s27822 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 756694358065217564) (lf 2113542) (lf 2113542)) (node (lf 1417261) (lf 909809593067249686) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1107970178647539732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114751195)) (node (node (lf 86321394720907) (lf 954862087988478004) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987412501) (lf 9076428662987640897544) (lf 64324987412501) (lf 64324987412501)) (node (lf 103366625961301253300994070) (lf 1107967979624480790) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3227925)) (node (node (lf 10256777044238889312262) (lf 1144050655733727352) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4094124061) (lf 7231763265011608305676) (lf 4094124061) (lf 4094124061)) (node (lf 16980353181) (lf 90164651507748) (lf 16980353181) (lf 16980353181)) (lf 3342661)) (node (node (lf 14966841487) (lf 7896026202248525037592) (lf 14966841487) (lf 14966841487)) (node (lf 954873085387358340) (lf 5682272792713718054926) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131957301805228) (lf 1062960569982206002) (lf 131957301805228) (lf 131957301805228)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 774711505823563816) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877965025444) (lf 90167738400801) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465169) (lf 91267250044948) (lf 5436465169) (lf 5436465169)) (lf 2089087)) (node (node (lf 43433863553039) (lf 981884785264377910) (lf 43433863553039) (lf 43433863553039)) (node (lf 93696104730989123407757334) (lf 74771488473096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 738675004639838234) (lf 5973385241) (lf 5973385241)) (lf 3391773)) (node (node (lf 101715094462601) (lf 7895909104260166680592) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091053) (lf 693631311784656908) (lf 16980091053) (lf 16980091053)) (node (lf 17114587343) (lf 909817290185850916) (lf 17114587343) (lf 17114587343)) (lf 3162451)) (node (node (lf 6641602578041397330052) (lf 6862999537914772619308) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12101460473106039095304) (lf 738668411999256590) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 13577380161132188794928) (lf 1062957271447388228) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 878296495001272336))) (node (node (node (lf 22541666230281) (lf 819749701120606252) (lf 22541666230281) (lf 22541666230281)) (node (lf 1450033) (lf 4698030113) (lf 1450033) (lf 1450033)) (node (lf 16174948497) (lf 7785201684) (lf 16174948497) (lf 16174948497)) (lf 2105597)) (node (node (lf 44531361882121) (lf 954875282128011340) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639543) (lf 738665110377365512) (lf 8120639543) (lf 8120639543)) (node (lf 51133398278219) (lf 909811792090644506) (lf 51133398278219) (lf 51133398278219)) (lf 3162411)) (node (node (lf 120407060603027) (lf 7896161305839299887120) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564847) (lf 7453232280287582666764) (lf 1564847) (lf 1564847)) (node (lf 2105553) (lf 882796791127900198) (lf 2105553) (lf 2105553)) (lf 3473761)) (node (node (lf 100617059377319) (lf 9150485875051465343020) (lf 100617059377319) (lf 100617059377319)) (node (lf 927853687049044106) (lf 8707745986390446866446) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1675407238955171892) (lf 1062960569982271562) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 1116982327450206224))) (node (node (node (lf 900812294652502148) (lf 927837191689322542) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879686289) (lf 141303082745926) (lf 11879686289) (lf 11879686289)) (node (lf 120960776315076) (lf 738672805616582678) (lf 120960776315076) (lf 120960776315076)) (lf 3547567)) (node (node (lf 936845489248239752) (lf 1080980469741125716) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16711622809) (lf 74774575726600) (lf 16711622809) (lf 16711622809)) (node (lf 6241869853) (lf 909811794909413402) (lf 6241869853) (lf 6241869853)) (lf 3522871)) (node (node (lf 121506572230797) (lf 6420241640352802766872) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105533) (lf 909804095509413900) (lf 2105533) (lf 2105533)) (node (lf 16107765928) (lf 1107976775717765158) (lf 16107765928) (lf 16107765928)) (lf 3178869)) (node (node (lf 101716168335497) (lf 738667307118895116) (lf 101716168335497) (lf 101716168335497)) (node (lf 121509793849541) (lf 738672804676943892) (lf 121509793849541) (lf 121509793849541)) (lf 1144050661371822262) (lf 900809545872900120)))) (node (node (node (node (lf 1597573) (lf 819744752848519196) (lf 1597573) (lf 1597573)) (node (lf 3020201997) (lf 84667898535962) (lf 3020201997) (lf 3020201997)) (node (lf 12322848423588720623630) (lf 90164651393044) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 139654889947322)) (node (node (lf 95118293082253) (lf 1080962877555081268) (lf 95118293082253) (lf 95118293082253)) (node (lf 103366442524836) (lf 639585917232857096) (lf 103366442524836) (lf 103366442524836)) (node (lf 135254830153943) (lf 882787998121885718) (lf 135254830153943) (lf 135254830153943)) (lf 3211543)) (node (node (lf 14429659287) (lf 6420151563962208682000) (lf 14429659287) (lf 14429659287)) (node (lf 8389107765) (lf 738667307118788620) (lf 8389107765) (lf 8389107765)) (node (lf 6376087631) (lf 90167738515492) (lf 6376087631) (lf 6376087631)) (lf 3490121)) (node (node (lf 122058542629006) (lf 7822257240352062128152) (lf 122058542629006) (lf 122058542629006)) (node (lf 43435608825863) (lf 675618017215954958) (lf 43435608825863) (lf 43435608825863)) (node (lf 17114734767) (lf 7785300018) (lf 17114734767) (lf 17114734767)) (lf 3539325))) (node (node (node (lf 4764803079) (lf 900812295390167080) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 882796795087323174) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 111055640870932) (lf 7583965257) (lf 7583965257)) (lf 2089207)) (node (node (lf 1216014783430647814) (lf 1144014371850010678) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 105015642742935) (lf 6124994647185017716744) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384981) (lf 738675006787321882) (lf 14564384981) (lf 14564384981)) (lf 3522845)) (node (node (lf 118759605084310) (lf 7822176171160722800656) (lf 118759605084310) (lf 118759605084310)) (node (lf 4228341807) (lf 6125057699778824273932) (lf 4228341807) (lf 4228341807)) (node (lf 761889) (lf 90167738777636) (lf 761889) (lf 761889)) (lf 3342675)) (node (node (lf 810742502000967812) (lf 7822230229749414133804) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13490495625) (lf 747675608972312590) (lf 13490495625) (lf 13490495625)) (node (lf 1974481) (lf 9076861041537218084932) (lf 1974481) (lf 1974481)) (lf 819744752043212816))) (node (node (node (lf 84122371432581) (lf 927836092177694764) (lf 84122371432581) (lf 84122371432581)) (node (lf 7583703087) (lf 111059332055090) (lf 7583703087) (lf 7583703087)) (node (lf 185823505596499) (lf 1107996566926999572) (lf 185823505596499) (lf 185823505596499)) (lf 3195139)) (node (node (lf 82209907429036952849072136) (lf 1080976071694614604) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 738665113464373256) (lf 3825541145) (lf 3825541145)) (node (lf 12765570287955624935450) (lf 7453367395972985421850) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3326251)) (node (node (lf 14698111115) (lf 6641530511643681980440) (lf 14698111115) (lf 14698111115)) (node (lf 499745) (lf 9076545758776975998988) (lf 499745) (lf 499745)) (node (lf 1597603) (lf 882796794214907942) (lf 1597603) (lf 1597603)) (lf 3424615)) (node (node (lf 100067236438178) (lf 8855419034664868462636) (lf 100067236438178) (lf 100067236438178)) (node (lf 44535388921925) (lf 78070829072398) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147479) (lf 1107996566927343690) (lf 8121147479) (lf 8121147479)) (lf 878287699444989976))) (node (node (node (lf 13624254603) (lf 963877534318641198) (lf 13624254603) (lf 13624254603)) (node (lf 16174686353) (lf 1157554860163170378) (lf 16174686353) (lf 16174686353)) (node (lf 120960776315076) (lf 738672810045767702) (lf 120960776315076) (lf 120960776315076)) (lf 3260685)) (node (node (lf 46731190542357) (lf 1135023665269669972) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064487963) (lf 74772294189064) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389369933) (lf 1107970178647998490) (lf 8389369933) (lf 8389369933)) (lf 3350935)) (node (node (lf 120956816408716) (lf 7600833261072361553944) (lf 120956816408716) (lf 120956816408716)) (node (lf 1153025970829459632) (lf 1107962482066505740) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 68727060930605) (lf 107756837699634) (lf 68727060930605) (lf 68727060930605)) (lf 3252619)) (node (node (lf 11879653541) (lf 1062926485121409036) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849485) (lf 82468069883924) (lf 121509793849485) (lf 121509793849485)) (lf 2039929) (lf 927848735823216664)))) (node (node (node (node (lf 1335443) (lf 954852741669879836) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 90163309215777) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439694991) (lf 90167738400788) (lf 122609439694991) (lf 122609439694991)) (lf 14020102025498824900668)) (node (node (lf 6346382602072256233604) (lf 837769597188259894) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12617949348) (lf 639585919380340744) (lf 12617949348) (lf 12617949348)) (node (lf 135254830145686) (lf 82471157284886) (lf 135254830145686) (lf 135254830145686)) (lf 3424537)) (node (node (lf 963870386017198226) (lf 7895891089861657165840) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685107381) (lf 76970511728652) (lf 12685107381) (lf 12685107381)) (node (lf 8523604047) (lf 882795692421578788) (lf 8523604047) (lf 8523604047)) (lf 3260747)) (node (node (lf 270353) (lf 7822338307344378200092) (lf 270353) (lf 270353)) (node (lf 5839118407) (lf 693632413443768334) (lf 5839118407) (lf 5839118407)) (node (lf 16107815086) (lf 135247850012722) (lf 16107815086) (lf 16107815086)) (lf 3506559))) (node (node (node (lf 2617434119) (lf 954870334661230632) (lf 2617434119) (lf 2617434119)) (node (lf 97318524477583) (lf 141298384814118) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448521) (lf 135247849472020) (lf 14027448521) (lf 14027448521)) (lf 2089151)) (node (node (lf 13892722831) (lf 981886984287633466) (lf 13892722831) (lf 13892722831)) (node (lf 1107989974287311014) (lf 9076473698983914684424) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368585) (lf 7231871359099246788634) (lf 14564368585) (lf 14564368585)) (lf 3309861)) (node (node (lf 50031738724379) (lf 7822194185559232315408) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341871) (lf 7453223273088327909388) (lf 8523341871) (lf 8523341871)) (node (lf 1827037) (lf 1107975676206415908) (lf 1827037) (lf 1827037)) (lf 3539287)) (node (node (lf 3154452519) (lf 9150395803058917769260) (lf 3154452519) (lf 3154452519)) (node (lf 1663051) (lf 909805195020877838) (lf 1663051) (lf 1663051)) (node (lf 2023667) (lf 111058459639878) (lf 2023667) (lf 2023667)) (lf 918823943845543952))) (node (node (node (lf 110511187370117) (lf 981879287706239020) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288670225) (lf 107759924707361) (lf 3288670225) (lf 3288670225)) (node (lf 64327135158293) (lf 129750157590548) (lf 64327135158293) (lf 64327135158293)) (lf 3293443)) (node (node (lf 97316511015049) (lf 963883580894396494) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639145) (lf 747672309632122888) (lf 12416639145) (lf 12416639145)) (node (lf 14967070923) (lf 9076680874462378754074) (lf 14967070923) (lf 14967070923)) (lf 3162419)) (node (node (lf 15944730714125) (lf 7600761203478323494936) (lf 15944730714125) (lf 15944730714125)) (node (lf 401441) (lf 76971317280780) (lf 401441) (lf 401441)) (node (lf 581671) (lf 1062940778772873254) (lf 581671) (lf 581671)) (lf 3285391)) (node (node (lf 22542605918217) (lf 9298113875234985246772) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458688525) (lf 909805195557945358) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986667575) (lf 1108015258625015916) (lf 7986667575) (lf 7986667575)) (lf 878296495538143256))) (node (node (node (lf 1155085) (lf 1116988376039227438) (lf 1155085) (lf 1155085)) (node (lf 168229171806259) (lf 5239505895649074839560) (lf 168229171806259) (lf 168229171806259)) (node (lf 48934106587159) (lf 747680007018823702) (lf 48934106587159) (lf 48934106587159)) (lf 3244303)) (node (node (lf 1243039680132481045) (lf 1117010366271782998) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 3959840795) (lf 909801899304763400) (lf 3959840795) (lf 3959840795)) (node (lf 14832853197) (lf 747687701452734500) (lf 14832853197) (lf 14832853197)) (lf 3473729)) (node (node (lf 10403111055) (lf 8855211858086892765208) (lf 10403111055) (lf 10403111055)) (node (lf 46734412161093) (lf 9076861010750892507148) (lf 46734412161093) (lf 46734412161093)) (node (lf 1639371844329504812) (lf 107759924707378) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3424633)) (node (node (lf 11879653513) (lf 1062927584633036814) (lf 11879653513) (lf 11879653513)) (node (lf 130306960629957) (lf 1107967979624251412) (lf 130306960629957) (lf 130306960629957)) (lf 16712130777) (lf 963877532842246168)))) (node (node (node (node (lf 11074084997) (lf 1080953531236483100) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884133) (lf 141298250596388) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 91264163037204) (lf 1712209) (lf 1712209)) (lf 16980484317)) (node (node (lf 7527046286980775231620) (lf 954863187500105782) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 30239992635415) (lf 675614712372822024) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901719) (lf 82471157383190) (lf 8120901719) (lf 8120901719)) (lf 3244315)) (node (node (lf 84628054144109948558278664) (lf 6420169578360718196752) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12685058221) (lf 1107962482066096140) (lf 12685058221) (lf 12685058221)) (node (lf 1827035) (lf 90165456977956) (lf 1827035) (lf 1827035)) (lf 3457357)) (node (node (lf 29140078370853) (lf 7822320299542938452008) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 7231862345302922264590) (lf 1646665) (lf 1646665)) (node (lf 1657395039200706640) (lf 107759924723780) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 734172510832263184))) (node (node (node (lf 1122313) (lf 1134999476013858856) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 91268122820646) (lf 12819226791) (lf 12819226791)) (node (lf 16174948557) (lf 1107993268392067092) (lf 16174948557) (lf 16174948557)) (lf 1056893)) (node (node (lf 927837190414786698) (lf 954873083104755784) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1515577) (lf 8707556831907562078216) (lf 1515577) (lf 1515577)) (node (lf 14564270233) (lf 747682208323780634) (lf 14564270233) (lf 14564270233)) (lf 3424553)) (node (node (lf 10537361555) (lf 9150359758868735950864) (lf 10537361555) (lf 10537361555)) (node (lf 17114325179) (lf 9076536751577721241612) (lf 17114325179) (lf 17114325179)) (node (lf 1810649) (lf 91264968441894) (lf 1810649) (lf 1810649)) (lf 3318163)) (node (node (lf 3691372583) (lf 8855274919476792344620) (lf 3691372583) (lf 3691372583)) (node (lf 181425459019851) (lf 1107963581577969678) (lf 181425459019851) (lf 181425459019851)) (node (lf 68727329169461) (lf 135247849734214) (lf 68727329169461) (lf 68727329169461)) (lf 963859940119330832))) (node (node (node (lf 110512261243017) (lf 1144008874291871788) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702697) (lf 8657715270) (lf 11879702697) (lf 11879702697)) (node (lf 102762089264516544363790356) (lf 693636810684973078) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3416479)) (node (node (lf 114910844559501) (lf 963886879429279828) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416622745) (lf 74771488718856) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 84670180540442) (lf 1810525) (lf 1810525)) (lf 3309875)) (node (node (lf 85837127663781805736280084) (lf 9297861658262689251352) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564849) (lf 882782497476739084) (lf 1564849) (lf 1564849)) (node (lf 16174882985) (lf 8707773021182350671910) (lf 16174882985) (lf 16174882985)) (lf 3457393)) (node (node (lf 92919941079177) (lf 74775447896072) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 78073110872078) (lf 59928551661581) (lf 59928551661581)) (lf 140204444672215) (lf 878300893584719896))) (node (node (node (lf 42334217805837) (lf 837768497676632116) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538661834789) (lf 630578717978099720) (lf 33538661834789) (lf 33538661834789)) (node (lf 47834326425623) (lf 82468070113302) (lf 47834326425623) (lf 47834326425623)) (lf 3457297)) (node (node (lf 47832447000599) (lf 1080983768276009050) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466222637210) (lf 1107960283043348488) (lf 104466222637210) (lf 104466222637210)) (node (lf 16980353237) (lf 8707610890496253411364) (lf 16980353237) (lf 16980353237)) (lf 3178821)) (node (node (lf 14966546575) (lf 7379481339386699038744) (lf 14966546575) (lf 14966546575)) (node (lf 117111747322053) (lf 882783596853755918) (lf 117111747322053) (lf 117111747322053)) (node (lf 132507057627309) (lf 129749620408370) (lf 132507057627309) (lf 132507057627309)) (lf 3187075)) (node (node (lf 163831125229612) (lf 5503197204) (lf 163831125229612) (lf 163831125229612)) (node (lf 8707854109071898132676) (lf 84667093172244) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114833139) (lf 1116982327987077144))))) (node (node (node (node (node (lf 1138821) (lf 774708756574732316) (lf 1138821) (lf 1138821)) (node (lf 3288703013) (lf 82468875280406) (lf 3288703013) (lf 3288703013)) (node (lf 8707854109071898083468) (lf 747687700647411732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114554555)) (node (node (lf 95117487743115) (lf 954870335466537012) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538661720085) (lf 5534662808028219293704) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215052822) (lf 882787995034877974) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3277077)) (node (node (lf 1252047979033059334) (lf 5756068777307456864272) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 8389107771) (lf 639588117598289932) (lf 8389107771) (lf 8389107771)) (node (lf 9298154428528259072156) (lf 909817289648783396) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3342663)) (node (node (lf 104463940632718) (lf 7379535382582227583000) (lf 104463940632718) (lf 104463940632718)) (node (lf 954875284410613892) (lf 7231799294908138962958) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 138554371571884) (lf 111058459639858) (lf 138554371571884) (lf 138554371571884)) (lf 3441021))) (node (node (node (lf 1006706695) (lf 810740302842593320) (lf 1006706695) (lf 1006706695)) (node (lf 1062946280693858444) (lf 90168611471396) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436448841) (lf 1107976775717404692) (lf 5436448841) (lf 5436448841)) (lf 1720445434923499582)) (node (node (lf 43433863536647) (lf 1080963977066709046) (lf 43433863536647) (lf 43433863536647)) (node (lf 101717107859607) (lf 74774575480840) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 7231862351899992031258) (lf 8120901705) (lf 8120901705)) (lf 3440925)) (node (node (lf 119307280507017) (lf 8043483056850111528976) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091037) (lf 693631313126834188) (lf 16980091037) (lf 16980091037)) (node (lf 1827023) (lf 909817292467552292) (lf 1827023) (lf 1827023)) (lf 3227987)) (node (node (lf 810742502202319010) (lf 7379508371979579588652) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12101460473106039078920) (lf 9076536752677232869390) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1974509) (lf 107759924822084) (lf 1974509) (lf 1974509)) (lf 783715955024183312))) (node (node (node (lf 40133852274697) (lf 900814494413422636) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719405) (lf 8657616946) (lf 3288719405) (lf 3288719405)) (node (lf 50033618231379) (lf 135247849635860) (lf 50033618231379) (lf 50033618231379)) (lf 2105593)) (node (node (lf 82208726765350394861289480) (lf 954875284275494988) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825639465) (lf 7453223270889304653832) (lf 3825639465) (lf 3825639465)) (node (lf 52232909905995) (lf 84670180376602) (lf 52232909905995) (lf 52232909905995)) (lf 3244331)) (node (node (lf 12550627475) (lf 6198808653873847435288) (lf 12550627475) (lf 12550627475)) (node (lf 17114325167) (lf 747674509460684812) (lf 17114325167) (lf 17114325167)) (node (lf 1153043565163249872) (lf 7453367402570055188518) (lf 1153043565163249872) (lf 1153043565163249872)) (lf 3490145)) (node (node (lf 819750800968704162) (lf 8043708252224643252268) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 981896882577490058) (lf 882783600075374606) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023543) (lf 111058459705418) (lf 2023543) (lf 2023543)) (lf 1134996725959720976))) (node (node (node (lf 900812294652559497) (lf 954858789453594670) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686381) (lf 141303753916486) (lf 16174686381) (lf 16174686381)) (node (lf 14765719765) (lf 738672806958759958) (lf 14765719765) (lf 14765719765)) (lf 3358983)) (node (node (lf 10403111059) (lf 1080980471888609364) (lf 10403111059) (lf 10403111059)) (node (lf 9150418326558640242840) (lf 1107960283043086344) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6241820749) (lf 9076707896060143026202) (lf 6241820749) (lf 6241820749)) (lf 3359035)) (node (node (lf 121508719730843) (lf 6641602569237720039448) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515697) (lf 76971317444620) (lf 1515697) (lf 1515697)) (node (lf 16644636840) (lf 1062940779310055462) (lf 16644636840) (lf 16644636840)) (lf 3277173)) (node (node (lf 12416524455) (lf 882782497342234636) (lf 12416524455) (lf 12416524455)) (node (lf 130305886871749) (lf 747680004065902612) (lf 130305886871749) (lf 130305886871749)) (lf 1117028513516011702) (lf 918823944382414872)))) (node (node (node (node (lf 1204363) (lf 900809546141335580) (lf 1204363) (lf 1204363)) (node (lf 7315234853) (lf 84671053053978) (lf 7315234853) (lf 7315234853)) (node (lf 12322848423588720590862) (lf 909817289648668692) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 138554707230906)) (node (node (lf 112710479126669) (lf 1116991674574110772) (lf 112710479126669) (lf 112710479126669)) (node (lf 103366442524836) (lf 7231763262812585050120) (lf 103366442524836) (lf 103366442524836)) (node (lf 122060287959190) (lf 9076680872263355498518) (lf 122060287959190) (lf 122060287959190)) (lf 3277079)) (node (node (lf 118209782161559) (lf 6641512492847125954576) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094009373) (lf 747674506507747340) (lf 4094009373) (lf 4094009373)) (node (lf 8523604059) (lf 1107975676205875236) (lf 8523604059) (lf 8523604059)) (lf 3539273)) (node (node (lf 122058542596238) (lf 7896044216647034552344) (lf 122058542596238) (lf 122058542596238)) (node (lf 5839069255) (lf 693632411296284686) (lf 5839069255) (lf 5839069255)) (node (lf 17114456239) (lf 135247849734194) (lf 17114456239) (lf 17114456239)) (lf 3359103))) (node (node (node (lf 1543626759) (lf 918826693899681832) (lf 1543626759) (lf 1543626759)) (node (lf 4228243495) (lf 1157532867514368038) (lf 4228243495) (lf 4228243495)) (node (lf 5436416017) (lf 5503336468) (lf 5436416017) (lf 5436416017)) (lf 17114783967)) (node (node (lf 9731956875) (lf 954865386523361338) (lf 9731956875) (lf 9731956875)) (node (lf 135802505322663) (lf 675614714251886600) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384969) (lf 738675009069023258) (lf 14564384969) (lf 14564384969)) (lf 3178789)) (node (node (lf 972878684850667656) (lf 6641602564839673528336) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8523341883) (lf 738667308058443788) (lf 8523341883) (lf 8523341883)) (node (lf 729121) (lf 1107975676206137380) (lf 729121) (lf 729121)) (lf 3391829)) (node (node (lf 1368103) (lf 7896017206044386557996) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 9076545759876487626766) (lf 14027399305) (lf 14027399305)) (node (lf 1974449) (lf 1107993268392460356) (lf 1974449) (lf 1974449)) (lf 837759150552727568))) (node (node (node (lf 92918464454789) (lf 954857689941966892) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288703017) (lf 141300398080068) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 129749620506644) (lf 1744981) (lf 1744981)) (lf 3227907)) (node (node (lf 82209907429036952849055752) (lf 1117004868713644108) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639529) (lf 9076536749378697986056) (lf 8120639529) (lf 8120639529)) (node (lf 14832853195) (lf 882790194863439898) (lf 14832853195) (lf 14832853195)) (lf 3359023)) (node (node (lf 14698373275) (lf 6862891440528599253016) (lf 14698373275) (lf 14698373275)) (node (lf 466993) (lf 882782497342373900) (lf 466993) (lf 466993)) (node (lf 16241934498) (lf 9076680881059448520742) (lf 16241934498) (lf 16241934498)) (lf 3178861)) (node (node (lf 1384489) (lf 9150566939844758159404) (lf 1384489) (lf 1384489)) (node (lf 51132458688581) (lf 1062927584633339918) (lf 51132458688581) (lf 51132458688581)) (node (lf 8121147447) (lf 129750157590610) (lf 8121147447) (lf 8121147447)) (lf 756694357796782104))) (node (node (node (lf 10403045515) (lf 981891932828155950) (lf 10403045515) (lf 10403045515)) (node (lf 32439284441139) (lf 7785300001) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 9076536757075279380502) (lf 1761367) (lf 1761367)) (lf 3293453)) (node (node (lf 46732801155093) (lf 1144030866671910996) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341811) (lf 1062924286098456584) (lf 4228341811) (lf 4228341811)) (node (lf 6241755165) (lf 1062934182240288794) (lf 6241755165) (lf 6241755165)) (lf 3375425)) (node (node (lf 120958896808090) (lf 7822194189957278826520) (lf 120958896808090) (lf 120958896808090)) (node (lf 1614019) (lf 1062926485121810444) (lf 1614019) (lf 1614019)) (node (lf 62129722466349) (lf 909834881834975282) (lf 62129722466349) (lf 62129722466349)) (lf 3277175)) (node (node (lf 101716168319113) (lf 78068681285646) (lf 101716168319113) (lf 101716168319113)) (node (lf 130305886871693) (lf 909809593067159572) (lf 130305886871693) (lf 130305886871693)) (lf 113643749955258445950812216) (lf 954852741401444376)))) (node (node (node (node (lf 1597587) (lf 954870333855924252) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 882795691481792545) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893197967) (lf 1107975676205760532) (lf 13893197967) (lf 13893197967)) (lf 14020102025498824769596)) (node (node (lf 7526974222789667537028) (lf 900819991971561526) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103366442524836) (lf 8707502788712033533960) (lf 103366442524836) (lf 103366442524836)) (node (lf 1777753) (lf 1107967979624644630) (lf 1777753) (lf 1777753)) (lf 3473689)) (node (node (lf 1253401) (lf 8043465042451602014224) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 909804095509004300) (lf 12685107373) (lf 12685107373)) (node (lf 14967070935) (lf 882795694703280164) (lf 14967070935) (lf 14967070935)) (lf 3293515)) (node (node (lf 1351843) (lf 9298077833243826683932) (lf 1351843) (lf 1351843)) (node (lf 5302181895) (lf 9076491716680959082510) (lf 5302181895) (lf 5302181895)) (node (lf 139654084542638) (lf 909834881834991684) (lf 139654084542638) (lf 139654084542638)) (lf 3539327))) (node (node (node (lf 4764917767) (lf 963862690173468712) (lf 4764917767) (lf 4764917767)) (node (lf 11879702695) (lf 909818389160312865) (lf 11879702695) (lf 11879702695)) (node (lf 16174948559) (lf 107756837699604) (lf 16174948559) (lf 16174948559)) (lf 17114783967)) (node (node (lf 11745222795) (lf 1116994973108994106) (lf 11745222795) (lf 11745222795)) (node (lf 1107989974287310998) (lf 693629112761401352) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16711885013) (lf 747682205236772890) (lf 16711885013) (lf 16711885013)) (lf 3326245)) (node (node (lf 155035032059931) (lf 7895981161854204739600) (lf 155035032059931) (lf 155035032059931)) (node (lf 12819325111) (lf 738667310205927436) (lf 12819325111) (lf 12819325111)) (node (lf 1827033) (lf 882796790993535014) (lf 1827033) (lf 1827033)) (lf 3359067)) (node (node (lf 30239321546759) (lf 9297969755648862617644) (lf 30239321546759) (lf 30239321546759)) (node (lf 50033081294923) (lf 78070828908558) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727597867093) (lf 1107996566926999622) (lf 68727597867093) (lf 68727597867093)) (lf 927831143100301328))) (node (node (node (lf 92919001391241) (lf 1080958479508570156) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703081) (lf 111055641034785) (lf 7583703081) (lf 7583703081)) (node (lf 64327403610181) (lf 1108015258624950292) (lf 64327403610181) (lf 64327403610181)) (lf 3318163)) (node (node (lf 114910844559503) (lf 963883583041880142) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416639129) (lf 747672310437429256) (lf 12416639129) (lf 12416639129)) (node (lf 14967070875) (lf 909811792090808346) (lf 14967070875) (lf 14967070875)) (lf 3195187)) (node (node (lf 51129237069845) (lf 7895909108658213191704) (lf 51129237069845) (lf 51129237069845)) (node (lf 96718788214909369626001440) (lf 1062926485121548300) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 196820500791334) (lf 91267250307110) (lf 196820500791334) (lf 196820500791334)) (lf 3375473)) (node (node (lf 31338833158153) (lf 7896161326730020814902) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551710733) (lf 909805197839646734) (lf 59928551710733) (lf 59928551710733)) (lf 13798732086666477617206) (lf 783715955561054232))) (node (node (node (lf 24740957921293) (lf 1135002774548742190) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 630578715964833800) (lf 1482805) (lf 1482805)) (node (lf 65427317907539) (lf 747680009300525078) (lf 65427317907539) (lf 65427317907539)) (lf 3375377)) (node (node (lf 1243039680132513813) (lf 1135024764781297750) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 11584834534455804051482) (lf 9076707886164538376200) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16980353243) (lf 7231871364596804927524) (lf 16980353243) (lf 16980353243)) (lf 3506497)) (node (node (lf 12819062935) (lf 9150359763266782461976) (lf 12819062935) (lf 12819062935)) (node (lf 178125984563269) (lf 1107962482066882572) (lf 178125984563269) (lf 178125984563269)) (node (lf 1639378441399271468) (lf 1107993268392067122) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3449251)) (node (node (lf 12416524425) (lf 90162369667092) (lf 12416524425) (lf 12416524425)) (node (lf 121509793800333) (lf 738675003700232212) (lf 121509793800333) (lf 121509793800333)) (lf 16712130745) (lf 981874339165716504)))) (node (node (node (node (lf 13221568645) (lf 1116982328255512604) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 1157536165915082788) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465229) (lf 909818389160312852) (lf 5436465229) (lf 5436465229)) (lf 16980484285)) (node (node (lf 7527046286980976582788) (lf 954870335600754742) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65424633258023) (lf 738665108095533064) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401625) (lf 1107967979624742934) (lf 5973401625) (lf 5973401625)) (lf 3277083)) (node (node (lf 84628054252200188107210772) (lf 7379400270195359711248) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058205) (lf 675616914617319436) (lf 12685058205) (lf 12685058205)) (node (lf 14967038159) (lf 1062939679261245476) (lf 14967038159) (lf 14967038159)) (lf 3359055)) (node (node (lf 160531650773029) (lf 6641611587432091074604) (lf 160531650773029) (lf 160531650773029)) (node (lf 40136939708425) (lf 738668408912248846) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657395039200706608) (lf 1107993268392083524) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 878287698908119056))) (node (node (node (lf 22541129293831) (lf 783720904101576748) (lf 22541129293831) (lf 22541129293831)) (node (lf 11745419407) (lf 1062940778772611105) (lf 11745419407) (lf 11745419407)) (node (lf 14027432081) (lf 111055641034772) (lf 14027432081) (lf 14027432081)) (lf 1056889)) (node (node (lf 1187857) (lf 1080973872671359048) (lf 1187857) (lf 1187857)) (node (lf 3825655861) (lf 9076491713382424199176) (lf 3825655861) (lf 3825655861)) (node (lf 16711884953) (lf 9076545766473557393434) (lf 16711884953) (lf 16711884953)) (lf 3457321)) (node (node (lf 10537361547) (lf 7822230214356251344912) (lf 10537361547) (lf 10537361547)) (node (lf 12819292335) (lf 747674507313201164) (lf 12819292335) (lf 12819292335)) (node (lf 1810641) (lf 1062940778772709414) (lf 1810641) (lf 1810641)) (lf 3375457)) (node (node (lf 3154436103) (lf 7896107278036934131756) (lf 3154436103) (lf 3154436103)) (node (lf 120410416455883) (lf 882783596988366862) (lf 120410416455883) (lf 120410416455883)) (node (lf 1675407239156768852) (lf 129750157590598) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 963877532305375248))) (node (node (node (lf 756688309946753156) (lf 810743601377476654) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879702673) (lf 17247649862) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726248130400632852) (lf 7453178242589612261398) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3449251)) (node (node (lf 936828446616682632) (lf 963886881576763476) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16711622837) (lf 909801896485994504) (lf 16711622837) (lf 16711622837)) (node (lf 6241869909) (lf 1107970178647900186) (lf 6241869909) (lf 6241869909)) (lf 3326259)) (node (node (lf 85837127663781805736280076) (lf 9371648634557661675544) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105535) (lf 882782498282045452) (lf 2105535) (lf 2105535)) (node (lf 16711753897) (lf 9076707902657212792870) (lf 16711753897) (lf 16711753897)) (lf 3482023)) (node (node (lf 11342766245) (lf 1157516372826439688) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947084) (lf 1107963581578231822) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140204444672183) (lf 819744752580083736))) (node (node (node (lf 1206988891270283277) (lf 900818892459933748) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 33538661834773) (lf 7231754255613330292744) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426781003799) (lf 909809593067388950) (lf 65426781003799) (lf 65426781003799)) (lf 3490065)) (node (node (lf 47832446984199) (lf 1135026963804553306) (lf 47832446984199) (lf 47832446984199)) (node (lf 1548349) (lf 1062924286635638792) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 747687705881919524) (lf 14832803997) (lf 14832803997)) (lf 3227973)) (node (node (lf 12819030159) (lf 7527055291976643887128) (lf 12819030159) (lf 12819030159)) (node (lf 954875284611965122) (lf 78070023356430) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 139104127393965) (lf 7785201714) (lf 139104127393965) (lf 139104127393965)) (lf 3219847)) (node (node (lf 19998818348) (lf 8657715220) (lf 19998818348) (lf 19998818348)) (node (lf 8117504253868195217548) (lf 909811792090447892) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114833115) (lf 1134996726496591896))))) (node (node (node (node (node (lf 1204357) (lf 878297595318222876) (lf 1204357) (lf 1204357)) (node (lf 7315267629) (lf 84671052955674) (lf 7315267629) (lf 7315267629)) (node (lf 1695823) (lf 90163309215764) (lf 1695823) (lf 1695823)) (lf 139654890143962)) (node (node (lf 112709673787531) (lf 963869287243235380) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325524299813) (lf 6051171642093026263048) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804250415255) (lf 882787995840184342) (lf 135804250415255) (lf 135804250415255)) (lf 3293461)) (node (node (lf 100615582834835) (lf 6198790635077291409424) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074925) (lf 8707502790911056789516) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 90165456814116) (lf 1826911) (lf 1826911)) (lf 3424585)) (node (node (lf 122056126677134) (lf 7527109335172172431384) (lf 122056126677134) (lf 122056126677134)) (node (lf 47834058006599) (lf 675618014128947214) (lf 47834058006599) (lf 47834058006599)) (node (lf 1135039063399170220) (lf 1107996566926999602) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3473789))) (node (node (node (lf 1543577607) (lf 819747502097350696) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877965025420) (lf 1157560355171254308) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7583965261) (lf 107756703334420) (lf 7583965261) (lf 7583965261)) (lf 1720445434923302974)) (node (node (lf 1215997189231337478) (lf 1116992774085738550) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 135802102669479) (lf 1107960283042840584) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973286937) (lf 738675005982015514) (lf 5973286937) (lf 5973286937)) (lf 3473693)) (node (node (lf 119309428007063) (lf 9150287701274697891856) (lf 119309428007063) (lf 119309428007063)) (node (lf 9298010295745849426076) (lf 693631313932140556) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 2089183) (lf 9076707901557701165092) (lf 2089183) (lf 2089183)) (lf 3277139)) (node (node (lf 774711505958748292) (lf 7527082324569524437036) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14027399365) (lf 7231871352502177021966) (lf 14027399365) (lf 14027399365)) (node (lf 16175177937) (lf 1107993268392181828) (lf 16175177937) (lf 16175177937)) (lf 878297594512916496))) (node (node (node (lf 40134926016521) (lf 918828892922937388) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719401) (lf 17247551538) (lf 3288719401) (lf 3288719401)) (node (lf 185823237144659) (lf 1062960569982205972) (lf 185823237144659) (lf 185823237144659)) (lf 2105585)) (node (node (lf 82209907356971112272592904) (lf 963882481382768716) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825639449) (lf 738665111182671880) (lf 3825639449) (lf 3825639449)) (node (lf 50033349713947) (lf 1107970178647736346) (lf 50033349713947) (lf 50033349713947)) (lf 3260715)) (node (node (lf 14698111123) (lf 6346382606463792283672) (lf 14698111123) (lf 14698111123)) (node (lf 2089151) (lf 8707610877302113878028) (lf 2089151) (lf 2089151)) (node (lf 1990851) (lf 882796791933206566) (lf 1990851) (lf 1990851)) (lf 3514795)) (node (node (lf 95668787273890) (lf 8855392013067104190508) (lf 95668787273890) (lf 95668787273890)) (node (lf 981897982089117834) (lf 9076680867865308987406) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69827109511255) (lf 1107996566927065162) (lf 69827109511255) (lf 69827109511255)) (lf 1144003925214478352))) (node (node (node (lf 9597722763) (lf 954870335063883822) (lf 9597722763) (lf 9597722763)) (node (lf 11879653521) (lf 111056177938465) (lf 11879653521) (lf 11879653521)) (node (lf 14497259716) (lf 7453223278585886048278) (lf 14497259716) (lf 14497259716)) (lf 3178765)) (node (node (lf 10335994003) (lf 1117009266760155220) (lf 10335994003) (lf 10335994003)) (node (lf 1531963) (lf 882780298453483528) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 1062934181703204890) (lf 8389369941) (lf 8389369941)) (lf 3391803)) (node (node (lf 121508719730829) (lf 7379472332187444281368) (lf 121508719730829) (lf 121508719730829)) (node (lf 2105529) (lf 1062926485121712140) (lf 2105529) (lf 2105529)) (node (lf 1941613) (lf 9076861025044543668262) (lf 1941613) (lf 1941613)) (lf 3309941)) (node (node (lf 11342766217) (lf 882782501436162060) (lf 11342766217) (lf 11342766217)) (node (lf 112713566560397) (lf 82466727706644) (lf 112713566560397) (lf 112713566560397)) (lf 1144050661371592886) (lf 918841536568459288)))) (node (node (node (node (lf 1335435) (lf 918823944650850332) (lf 1335435) (lf 1335435)) (node (lf 7315234829) (lf 747687700647411745) (lf 7315234829) (lf 7315234829)) (node (lf 114912858300559) (lf 90165456699412) (lf 114912858300559) (lf 114912858300559)) (lf 139654218858682)) (node (node (lf 112711552868493) (lf 1135006073083625524) (lf 112711552868493) (lf 112711552868493)) (node (lf 12617973941) (lf 639585918575034376) (lf 12617973941) (lf 12617973941)) (node (lf 135254427492502) (lf 82468875583510) (lf 135254427492502) (lf 135254427492502)) (lf 3375385)) (node (node (lf 12282159251) (lf 6862873421732043227152) (lf 12282159251) (lf 12282159251)) (node (lf 8389107757) (lf 76969169551372) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 882795691616272420) (lf 6376054863) (lf 6376054863)) (lf 3162443)) (node (node (lf 270365) (lf 7822320290746845429784) (lf 270365) (lf 270365)) (node (lf 47833655336967) (lf 7231817309306648477710) (lf 47833655336967) (lf 47833655336967)) (node (lf 17047617742) (lf 129750157590578) (lf 17047617742) (lf 17047617742)) (lf 3383707))) (node (node (node (lf 2617368583) (lf 927833893154439208) (lf 2617368583) (lf 2617368583)) (node (lf 3154436111) (lf 91264163037217) (lf 3154436111) (lf 3154436111)) (node (lf 7583965201) (lf 129749620244500) (lf 7583965201) (lf 7583965201)) (lf 17114783935)) (node (node (lf 96216999387275) (lf 954870335869190202) (lf 96216999387275) (lf 96216999387275)) (node (lf 135801968320663) (lf 675614715594063880) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885015) (lf 9076536759274302636058) (lf 16711885015) (lf 16711885015)) (lf 3227941)) (node (node (lf 118759605084296) (lf 6862963493724590800912) (lf 118759605084296) (lf 118759605084296)) (node (lf 4228309039) (lf 7231862344203410636812) (lf 4228309039) (lf 4228309039)) (node (lf 663585) (lf 1062939679798427684) (lf 663585) (lf 663585)) (lf 3424597)) (node (node (lf 30239724216359) (lf 8043591158634331406380) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270217) (lf 882783596854001678) (lf 14564270217) (lf 14564270217)) (node (lf 16175177937) (lf 111056177938502) (lf 16175177937) (lf 16175177937)) (lf 878304191582781456))) (node (node (node (lf 110510650499205) (lf 954870334929666092) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288702993) (lf 107757643005985) (lf 3288702993) (lf 3288702993)) (node (lf 64327135158341) (lf 7785299988) (lf 64327135158341) (lf 64327135158341)) (lf 3252619)) (node (node (lf 79724190736521) (lf 1135019267223158860) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639513) (lf 747672308289945608) (lf 8120639513) (lf 8120639513)) (node (lf 121510733373595) (lf 8707745992987516633114) (lf 121510733373595) (lf 121510733373595)) (lf 3457327)) (node (node (lf 8043618171440365453450) (lf 7379400274593406222360) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 466977) (lf 76970511974412) (lf 466977) (lf 466977)) (node (lf 974919) (lf 909818389160575014) (lf 974919) (lf 974919)) (lf 3244397)) (node (node (lf 26940786663461) (lf 9150666019036560490540) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710789) (lf 78073110773774) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528440148023) (lf 1108015258624950354) (lf 66528440148023) (lf 66528440148023)) (lf 878294296514854936))) (node (node (node (lf 13624270987) (lf 1080959579020197934) (lf 13624270987) (lf 13624270987)) (node (lf 168228903354419) (lf 8657993810) (lf 168228903354419) (lf 168228903354419)) (node (lf 48934106587207) (lf 7231871356900223533078) (lf 48934106587207) (lf 48934106587207)) (lf 3326221)) (node (node (lf 46732801187861) (lf 1080981569252753494) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576115739) (lf 74774575890440) (lf 34638576115739) (lf 34638576115739)) (node (lf 8389369885) (lf 9076861018447473901594) (lf 8389369885) (lf 8389369885)) (lf 3408193)) (node (node (lf 990895282651873420) (lf 7895981166252251250712) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1663171) (lf 1107962482066604044) (lf 1663171) (lf 1663171)) (node (lf 68726792233005) (lf 107757643006002) (lf 68726792233005) (lf 68726792233005)) (lf 3375481)) (node (node (lf 12416524453) (lf 78073983025166) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323589) (lf 82468875190292) (lf 130306155323589) (lf 130306155323589)) (lf 13872528070710259286072) (lf 954870333587488792)))) (node (node (node (node (lf 873787397950750852) (lf 963859940924637212) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 130304007577741) (lf 90164651393057) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972559) (lf 91262820859924) (lf 14966972559) (lf 14966972559)) (lf 14020102025498287898684)) (node (node (lf 7527046280383705464964) (lf 918834390481076278) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 639585921662042120) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 909809593604456470) (lf 5973401685) (lf 5973401685)) (lf 3490073)) (node (node (lf 13745439023113) (lf 9297843639466133225488) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107357) (lf 1062926485121302540) (lf 12685107357) (lf 12685107357)) (node (lf 14967070927) (lf 9076680879959936892964) (lf 14967070927) (lf 14967070927)) (lf 3342667)) (node (node (lf 1368227) (lf 9298113862040845713436) (lf 1368227) (lf 1368227)) (node (lf 5839052807) (lf 6125057700878335901710) (lf 5839052807) (lf 5839052807)) (node (lf 17047339182) (lf 107757643022404) (lf 17047339182) (lf 17047339182)) (lf 734170311808974864))) (node (node (node (lf 4765048839) (lf 1080956280485314600) (lf 4765048839) (lf 4765048839)) (node (lf 11879702671) (lf 1157536166049300518) (lf 11879702671) (lf 11879702671)) (node (lf 14027448465) (lf 1062957271447273492) (lf 14027448465) (lf 14027448465)) (lf 17114783935)) (node (node (lf 13892706443) (lf 1135009371618508858) (lf 13892706443) (lf 13892706443)) (node (lf 1107986675685179542) (lf 693629114103578632) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14564368537) (lf 7453232287984164061210) (lf 14564368537) (lf 14564368537)) (lf 3309863)) (node (node (lf 1270064576834273307) (lf 8043555114444149587984) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819325103) (lf 8707601870102859120652) (lf 12819325103) (lf 12819325103)) (node (lf 1827025) (lf 91264163135526) (lf 1827025) (lf 1827025)) (lf 3391835)) (node (node (lf 3691323431) (lf 9371756731943835041836) (lf 3691323431) (lf 3691323431)) (node (lf 181424653697099) (lf 1062927584633176078) (lf 181424653697099) (lf 181424653697099)) (node (lf 68727597867061) (lf 129749620506694) (lf 68727597867061) (lf 68727597867061)) (lf 954852740864573456))) (node (node (node (lf 110511187435657) (lf 1116987276527599660) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703057) (lf 141300800766022) (lf 7583703057) (lf 7583703057)) (node (lf 64327672045637) (lf 135247850012692) (lf 64327672045637) (lf 64327672045637)) (lf 3326211)) (node (node (lf 97316510998665) (lf 1080977171206242382) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622839) (lf 9076545756577952743432) (lf 16711622839) (lf 16711622839)) (node (lf 14698504347) (lf 84667898839066) (lf 14698504347) (lf 14698504347)) (lf 3227955)) (node (node (lf 85835946946058649289785356) (lf 8043483061248158040088) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564861) (lf 76973598982156) (lf 1564861) (lf 1564861)) (node (lf 16712081609) (lf 1107976775717666854) (lf 16712081609) (lf 16712081609)) (lf 3408241)) (node (node (lf 89462576903014139050622984) (lf 9298113888429124780108) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 44535388872717) (lf 9076707889463073259534) (lf 44535388872717) (lf 44535388872717)) (lf 136905775538391) (lf 878297595049787416))) (node (node (node (lf 42333143965709) (lf 1135014320159031342) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579237) (lf 6051162634893771505672) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232641470487) (lf 9076545764274534137878) (lf 52232641470487) (lf 52232641470487)) (lf 3408145)) (node (node (lf 1237015) (lf 1144031964036055126) (lf 1237015) (lf 1237015)) (node (lf 12685107355) (lf 1062924286098554888) (lf 12685107355) (lf 12685107355)) (node (lf 14832853149) (lf 747687702794911780) (lf 14832853149) (lf 14832853149)) (lf 3522881)) (node (node (lf 14966546583) (lf 9297933715856727310360) (lf 14966546583) (lf 14966546583)) (node (lf 178126521434181) (lf 747675606019375118) (lf 178126521434181) (lf 178126521434181)) (node (lf 139104396091597) (lf 111055641034802) (lf 139104396091597) (lf 139104396091597)) (lf 3506553)) (node (node (lf 6789194545579406164104) (lf 107756703195156) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130305886822541) (lf 84665750994964) (lf 130305886822541) (lf 130305886822541)) (lf 16711884985) (lf 981891931351760920)))) (node (node (node (node (lf 11074117765) (lf 1134996726765027356) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884109) (lf 90165456699425) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465225) (lf 91264968343572) (lf 5436465225) (lf 5436465225)) (lf 16980353213)) (node (node (lf 1171471) (lf 963870386754863158) (lf 1171471) (lf 1171471)) (node (lf 65424633258007) (lf 747672307484491784) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973385289) (lf 1107967979625021462) (lf 5973385289) (lf 5973385289)) (lf 3293467)) (node (node (lf 84628054252200188107210760) (lf 7600761199080276983824) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 9076473701182937939980) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 90167738679332) (lf 17114587351) (lf 17114587351)) (lf 3457359)) (node (node (lf 160532187643941) (lf 7600842279266732589100) (lf 160532187643941) (lf 160532187643941)) (node (lf 48933166948361) (lf 738668409717555214) (lf 48933166948361) (lf 48933166948361)) (node (lf 13577380161132188794928) (lf 8707773037675025088580) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 756694357259911184))) (node (node (node (lf 40133315338247) (lf 810742501865848876) (lf 40133315338247) (lf 40133315338247)) (node (lf 12819226767) (lf 1157554857747251238) (lf 12819226767) (lf 12819226767)) (node (lf 16174948553) (lf 5503500308) (lf 16174948553) (lf 16174948553)) (lf 1056881)) (node (node (lf 9346855575561) (lf 1117002669690388552) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655849) (lf 6125057697579801018376) (lf 3825655849) (lf 3825655849)) (node (lf 9150562459341049888920) (lf 882790193923768346) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3506473)) (node (node (lf 12550643867) (lf 7822320286348798918672) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 7231871351402665394188) (lf 1564855) (lf 1564855)) (node (lf 1777873) (lf 91267250143270) (lf 1777873) (lf 1777873)) (lf 3408225)) (node (node (lf 3691307015) (lf 8043681230626878980140) (lf 3691307015) (lf 3691307015)) (node (lf 981897982156300482) (lf 7453367389375915655182) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1675407239156768820) (lf 1108015258624950342) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 981874338628845584))) (node (node (node (lf 900803498022609028) (lf 819750800632234030) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16174686383) (lf 129749620408353) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400518164) (lf 693636811490279446) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3482023)) (node (node (lf 936845489248256140) (lf 981901277938794580) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12416524441) (lf 74772294025224) (lf 12416524441) (lf 12416524441)) (node (lf 6241869901) (lf 909811792627712026) (lf 6241869901) (lf 6241869901)) (lf 3359031)) (node (node (lf 85837127663781805736230924) (lf 6862945483724127797272) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548473) (lf 882782500563746828) (lf 1548473) (lf 1548473)) (node (lf 16644964552) (lf 1062940778772971558) (lf 16644964552) (lf 16644964552)) (lf 3506545)) (node (node (lf 97318121824393) (lf 141296371548168) (lf 97318121824393) (lf 97318121824393)) (node (lf 100344827939109294114897932) (lf 1062927585170522126) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 136905775308983) (lf 837759151089598488))) (node (node (node (lf 1207006484530069517) (lf 918833290969448500) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 29140480991253) (lf 630578719320277000) (lf 29140480991253) (lf 29140480991253)) (node (lf 65427317907527) (lf 82468875419670) (lf 65427317907527) (lf 65427317907527)) (lf 3522833)) (node (node (lf 1252030384833748998) (lf 1117024659922944112) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 4094124085) (lf 1107960283043627016) (lf 4094124085) (lf 4094124085)) (node (lf 16980353229) (lf 9076545771971115532324) (lf 16980353229) (lf 16980353229)) (lf 3260741)) (node (node (lf 14966513807) (lf 7822203197156533583896) (lf 14966513807) (lf 14966513807)) (node (lf 7822338331541218279556) (lf 78070828662798) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 138554573168844) (lf 135247849635890) (lf 138554573168844) (lf 138554573168844)) (lf 3375485)) (node (node (lf 19998916652) (lf 7784898580) (lf 19998916652) (lf 19998916652)) (node (lf 8707800064226900869260) (lf 1062934181702746132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114833083) (lf 1135014318682636312))))) (node (node (node (node (node (lf 1335429) (lf 810737553593761820) (lf 1335429) (lf 1335429)) (node (lf 4094009381) (lf 909811792090505242) (lf 4094009381) (lf 4094009381)) (node (lf 43435743043599) (lf 882795691481792532) (lf 43435743043599) (lf 43435743043599)) (lf 139654890143930)) (node (node (lf 112709673787525) (lf 981883685752750132) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987297813) (lf 6124958618387998687240) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068439) (lf 8707745990788493377558) (lf 135804653068439) (lf 135804653068439)) (lf 3326229)) (node (node (lf 12282175639) (lf 6346364587667236257808) (lf 12282175639) (lf 12282175639)) (node (lf 4094074909) (lf 9076437672385918910476) (lf 4094074909) (lf 4094074909)) (node (lf 6376087639) (lf 1062939679261081636) (lf 6376087639) (lf 6376087639)) (lf 3457353)) (node (node (lf 122058542629014) (lf 7600896311467144855576) (lf 122058542629014) (lf 122058542629014)) (node (lf 5302198343) (lf 675618014934253582) (lf 5302198343) (lf 5302198343)) (node (lf 17114734799) (lf 129749620506674) (lf 17114734799) (lf 17114734799)) (lf 3506557))) (node (node (node (lf 2617319431) (lf 837761900606865448) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763625100) (lf 882796790993436705) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436448785) (lf 4698030100) (lf 5436448785) (lf 5436448785)) (lf 14093889002893308837950)) (node (node (lf 9961593105863934074886) (lf 1135007172595253302) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 135802102669463) (lf 6051207670890045292552) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901657) (lf 7453223280784909303834) (lf 8120901657) (lf 8120901657)) (lf 3490077)) (node (node (lf 101165338640520) (lf 6346436645261274316816) (lf 101165338640520) (lf 101165338640520)) (node (lf 4228341815) (lf 9076491715581447454732) (lf 4228341815) (lf 4228341815)) (node (lf 778273) (lf 1062939679261343780) (lf 778273) (lf 778273)) (lf 3293523)) (node (node (lf 810740302977712260) (lf 7600869300864496861228) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14564270277) (lf 747675608167006222) (lf 14564270277) (lf 14564270277)) (node (lf 16175177905) (lf 1062957271984472132) (lf 16175177905) (lf 16175177905)) (lf 810737552788455440))) (node (node (node (lf 40134926082057) (lf 918841537910636588) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719377) (lf 111055640870945) (lf 3288719377) (lf 3288719377)) (node (lf 185823505580115) (lf 111058459639828) (lf 185823505580115) (lf 185823505580115)) (lf 3162371)) (node (node (lf 82209907429036952849072140) (lf 981896879892283468) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639541) (lf 8707601867903835865096) (lf 8120639541) (lf 8120639541)) (node (lf 12765570287955625000986) (lf 882790194058133530) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3309867)) (node (node (lf 12550627467) (lf 6420169582758764707864) (lf 12550627467) (lf 12550627467)) (node (lf 516129) (lf 747674511742386188) (lf 516129) (lf 516129)) (node (lf 1990819) (lf 8707745999584586399782) (lf 1990819) (lf 1990819)) (lf 3539297)) (node (node (lf 100066833784994) (lf 9298113870836938735660) (lf 100066833784994) (lf 100066833784994)) (node (lf 1679437) (lf 909805195021041678) (lf 1679437) (lf 1679437)) (node (lf 69827109511223) (lf 9076861044835752968266) (lf 69827109511223) (lf 69827109511223)) (lf 734172511369134104))) (node (node (node (lf 10403029131) (lf 963865988708352046) (lf 10403029131) (lf 10403029131)) (node (lf 16174686377) (lf 1062960569982205985) (lf 16174686377) (lf 16174686377)) (node (lf 14765695172) (lf 8707601875600417259542) (lf 14765695172) (lf 14765695172)) (lf 3244301)) (node (node (lf 29139004497941) (lf 1117009268907638868) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124083) (lf 909801896486158344) (lf 4094124083) (lf 4094124083)) (node (lf 6241820701) (lf 84670180638746) (lf 6241820701) (lf 6241820701)) (lf 3522875)) (node (node (lf 103364630364300) (lf 7527046284777389129752) (lf 103364630364300) (lf 103364630364300)) (node (lf 2105521) (lf 76973599145996) (lf 2105521) (lf 2105521)) (node (lf 68727060930637) (lf 1107976775718043686) (lf 68727060930637) (lf 68727060930637)) (lf 3342709)) (node (node (lf 97318121808009) (lf 76970511835148) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306960629963) (lf 882787994900283412) (lf 130306960629963) (lf 130306960629963)) (lf 1144050111280234678) (lf 927831143637172248)))) (node (node (node (node (lf 1597579) (lf 927831143905607708) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 1157516374705487908) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448463) (lf 1062939679260966932) (lf 14027448463) (lf 14027448463)) (lf 2072701)) (node (node (lf 95118293049477) (lf 1144013272338382900) (lf 95118293049477) (lf 95118293049477)) (node (lf 12349513892) (lf 7453124191697502322696) (lf 12349513892) (lf 12349513892)) (node (lf 1108007568621101206) (lf 1062931982679851030) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3408153)) (node (node (lf 14429905047) (lf 7822104113566684741648) (lf 14429905047) (lf 14429905047)) (node (lf 8389107741) (lf 882782497342128140) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 7453367401470543560740) (lf 8523604055) (lf 8523604055)) (lf 3244363)) (node (node (lf 270361) (lf 6641602571436743295004) (lf 270361) (lf 270361)) (node (lf 4899528711) (lf 693632412638461966) (lf 4899528711) (lf 4899528711)) (node (lf 17047617710) (lf 1108015258624950322) (lf 17047617710) (lf 17047617710)) (lf 3441023))) (node (node (node (lf 4764852231) (lf 954855490918711336) (lf 4764852231) (lf 4764852231)) (node (lf 11142112670088899641358) (lf 91268122722342) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448525) (lf 7785037844) (lf 14027448525) (lf 14027448525)) (lf 2089183)) (node (node (lf 11745239183) (lf 963872585778118714) (lf 11745239183) (lf 11745239183)) (node (lf 855785096552431766) (lf 675614718681071624) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564384921) (lf 747682203894595610) (lf 14564384921) (lf 14564384921)) (lf 3260709)) (node (node (lf 1269787) (lf 7379472327789397770256) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 738667309400621068) (lf 8523341879) (lf 8523341879)) (node (lf 106390194915959185433296928) (lf 9076861023945032040484) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359063)) (node (node (lf 25841275035655) (lf 8855247897879028072492) (lf 25841275035655) (lf 25841275035655)) (node (lf 972891882211803272) (lf 78070023602190) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16175177905) (lf 1062960569982206022) (lf 16175177905) (lf 16175177905)) (lf 900809545336029200))) (node (node (node (lf 92919001325701) (lf 963864889196724268) (lf 92919001325701) (lf 92919001325701)) (node (lf 7583703085) (lf 1062957272856887364) (lf 7583703085) (lf 7583703085)) (node (lf 46734814781461) (lf 135247849734164) (lf 46734814781461) (lf 46734814781461)) (lf 3260675)) (node (node (lf 97316511015053) (lf 1144026466477916236) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639157) (lf 7231871349203642138632) (lf 12416639157) (lf 12416639157)) (node (lf 14832853147) (lf 882790197145141274) (lf 14832853147) (lf 14832853147)) (lf 3522863)) (node (node (lf 1286173) (lf 7526974227183351070744) (lf 1286173) (lf 1286173)) (node (lf 1056825) (lf 909804095509250060) (lf 1056825) (lf 1056825)) (node (lf 974887) (lf 91264968605734) (lf 974887) (lf 974887)) (lf 3309933)) (node (node (lf 31338833174565) (lf 9297996781644673400884) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 1107963581578133518) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826975031351) (lf 135247850012754) (lf 69826975031351) (lf 69826975031351)) (lf 774708756306296856))) (node (node (node (lf 13624369291) (lf 1080971124630487086) (lf 13624369291) (lf 13624369291)) (node (lf 168229171789875) (lf 1157560360003092588) (lf 168229171789875) (lf 168229171789875)) (node (lf 65426915254355) (lf 747680006213517334) (lf 65426915254355) (lf 65426915254355)) (lf 3211535)) (node (node (lf 1243039678521868309) (lf 1080981571400237142) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4228341787) (lf 1107960283043250184) (lf 4228341787) (lf 4228341787)) (node (lf 14832853205) (lf 1107970178648277018) (lf 14832853205) (lf 14832853205)) (lf 3440961)) (node (node (lf 120958896808076) (lf 8043555118842196099096) (lf 120958896808076) (lf 120958896808076)) (node (lf 1613893) (lf 1062926485658894348) (lf 1613893) (lf 1613893)) (node (lf 1639378441600868396) (lf 1062957271447273522) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3408249)) (node (node (lf 11342749833) (lf 909805195020738574) (lf 11342749833) (lf 11342749833)) (node (lf 130306155323533) (lf 82471156891668) (lf 130306155323533) (lf 130306155323533)) (lf 13872528070710125068344) (lf 963859940656201752)))) (node (node (node (node (lf 9463472261) (lf 981874339434151964) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 90168611094564) (lf 103915460010125) (lf 103915460010125)) (node (lf 999913480378728590) (lf 882796790993436692) (lf 999913480378728590) (lf 999913480378728590)) (lf 114852675792886373586534460)) (node (node (lf 7527046286980976582794) (lf 927841589735833654) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307680295) (lf 9076437670186895654920) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401673) (lf 1062931982679949334) (lf 5973401673) (lf 5973401673)) (lf 3522841)) (node (node (lf 48929945329673) (lf 6198808649475800924176) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091067) (lf 76973598736396) (lf 16980091067) (lf 16980091067)) (node (lf 17114587355) (lf 909817289648947236) (lf 17114587355) (lf 17114587355)) (lf 3391821)) (node (node (lf 1351717) (lf 6641602578033813061672) (lf 1351717) (lf 1351717)) (node (lf 12027664488512367419398) (lf 738668407570071566) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1974385) (lf 1062957271447289924) (lf 1974385) (lf 1974385)) (lf 878285499884830736))) (node (node (node (lf 79187223900077411688054791) (lf 1116985077504344104) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 105015105872015) (lf 91264968343585) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 107759924707348) (lf 14027432137) (lf 14027432137)) (lf 1056895)) (node (node (lf 13892968591) (lf 927851485340483656) (lf 13892968591) (lf 13892968591)) (node (lf 1107989974220062870) (lf 7453178234893030866952) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885001) (lf 747682206042079258) (lf 16711885001) (lf 16711885001)) (lf 3408169)) (node (node (lf 155037179789339) (lf 8855211853688846254096) (lf 155037179789339) (lf 155037179789339)) (node (lf 1564859) (lf 738667312487628812) (lf 1564859) (lf 1564859)) (node (lf 2105567) (lf 909818389160411174) (lf 2105567) (lf 2105567)) (lf 3490139)) (node (node (lf 2751782919) (lf 7379535393577343860780) (lf 2751782919) (lf 2751782919)) (node (lf 181425459003467) (lf 78073110609934) (lf 181425459003467) (lf 181425459003467)) (node (lf 66528305913909) (lf 7785300038) (lf 66528305913909) (lf 66528305913909)) (lf 954870333050617872))) (node (node (node (lf 110512261177481) (lf 1135001675037114412) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702701) (lf 5503500321) (lf 11879702701) (lf 11879702701)) (node (lf 64327135043605) (lf 7231817313704694988822) (lf 64327135043605) (lf 64327135043605)) (lf 3350935)) (node (node (lf 114908697043081) (lf 1135020366734786638) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416622761) (lf 882780298319118344) (lf 12416622761) (lf 12416622761)) (node (lf 999920078253801626) (lf 1062934181703106586) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277107)) (node (node (lf 85837127537679366701088780) (lf 9150287705672744402968) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564857) (lf 1107962482066341900) (lf 1564857) (lf 1564857)) (node (lf 16712081577) (lf 909818389697478694) (lf 16712081577) (lf 16712081577)) (lf 3441009)) (node (node (lf 10920724719606218145800) (lf 630578723279699976) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 51132458639373) (lf 1062927584633438222) (lf 51132458639373) (lf 51132458639373)) (lf 136905775538359) (lf 810737553325326360))) (node (node (node (lf 42334217707533) (lf 819754099167117364) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638579221) (lf 6124949611188743929864) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426781003847) (lf 882787994900512790) (lf 65426781003847) (lf 65426781003847)) (lf 3440913)) (node (node (lf 47830433718279) (lf 1144031966183538774) (lf 47830433718279) (lf 47830433718279)) (node (lf 12819325083) (lf 74774575988744) (lf 12819325083) (lf 12819325083)) (node (lf 14832804045) (lf 747687703600218148) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 12819062927) (lf 6862972505321892069400) (lf 12819062927) (lf 12819062927)) (node (lf 178126521466949) (lf 78068681179150) (lf 178126521466949) (lf 178126521466949)) (node (lf 139104396091565) (lf 5503500338) (lf 139104396091565) (lf 139104396091565)) (lf 3539321)) (node (node (lf 3959808045) (lf 4697890836) (lf 3959808045) (lf 3959808045)) (node (lf 130306960629901) (lf 882790193923571732) (lf 130306960629901) (lf 130306960629901)) (lf 1153058410315055288) (lf 1080953530968047640)))) (node (node (node (node (lf 13221601413) (lf 1144003926019784732) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580074636) (lf 1062939679260966945) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965263) (lf 1062940778772611092) (lf 7583965263) (lf 7583965263)) (lf 1153060608667254972)) (node (node (lf 43431850270727) (lf 963877534855512118) (lf 43431850270727) (lf 43431850270727)) (node (lf 65424633159703) (lf 74770146295816) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901717) (lf 6125057707475405668378) (lf 8120901717) (lf 8120901717)) (lf 3375389)) (node (node (lf 84628054252200188107194376) (lf 7822122127965194256400) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12684992669) (lf 6125012663782550487052) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 1107975676206039076) (lf 1827031) (lf 1827031)) (lf 3539279)) (node (node (lf 160532187676709) (lf 6715425585324827770924) (lf 160532187676709) (lf 160532187676709)) (node (lf 99135164195684672269221896) (lf 8707601871202370748430) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1657395039200477232) (lf 909834884653596740) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 774708755769425936))) (node (node (node (lf 40133852209159) (lf 878300894926897196) (lf 40133852209159) (lf 40133852209159)) (node (lf 855780697969049742) (lf 1157560355305472038) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027399313) (lf 129749620408340) (lf 14027399313) (lf 14027399313)) (lf 2105599)) (node (node (lf 26939175837705) (lf 927853684363739212) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825655833) (lf 738665109035188232) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 84667093368858) (lf 1794139) (lf 1794139)) (lf 3522857)) (node (node (lf 14698127515) (lf 7822347307946563190800) (lf 14698127515) (lf 14698127515)) (node (lf 17114325175) (lf 747674508655378444) (lf 17114325175) (lf 17114325175)) (node (lf 2105561) (lf 1107976775717503014) (lf 2105561) (lf 2105561)) (lf 3440993)) (node (node (lf 10846928735012546469894) (lf 8855337969871575646252) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8043708269824413548682) (lf 882783597793673230) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1675405039931916340) (lf 135247850012742) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 1080953530431176720))) (node (node (node (lf 900812294115631236) (lf 918829992434565166) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11879686313) (lf 129751030005830) (lf 11879686313) (lf 11879686313)) (node (lf 120960776315076) (lf 6125057705276382412822) (lf 120960776315076) (lf 120960776315076)) (lf 3514795)) (node (node (lf 936845489248256136) (lf 981901280086278228) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16711622825) (lf 1062924286098292744) (lf 16711622825) (lf 16711622825)) (node (lf 8389369947) (lf 8707773014585280905242) (lf 8389369947) (lf 8389369947)) (lf 3473719)) (node (node (lf 103914386186381) (lf 7822176175558769311768) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548465) (lf 9076680866765797359628) (lf 1548465) (lf 1548465)) (node (lf 16644964520) (lf 91267250405414) (lf 16644964520) (lf 16644964520)) (lf 3539313)) (node (node (lf 11879653543) (lf 76974471151628) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 1107963581578510350) (lf 114912724082829) (lf 114912724082829)) (lf 1144050661371822294) (lf 878304192119652376))) (node (node (node (lf 1207006484530167821) (lf 927840490224205876) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 64324987412517) (lf 8707493781512778776584) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 82471157121046) (lf 65426780905495) (lf 65426780905495)) (lf 3178773)) (node (node (lf 1252047977019793414) (lf 1135039058432458864) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 4094124077) (lf 6051171644292049518604) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 882795691481907236) (lf 14832738461) (lf 14832738461)) (lf 3293509)) (node (node (lf 14966841495) (lf 6862999526919656341528) (lf 14966841495) (lf 14966841495)) (node (lf 918844288368394372) (lf 78073110364174) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 138554573168812) (lf 111056177938482) (lf 138554573168812) (lf 138554573168812)) (lf 3391869)) (node (node (lf 19998916654) (lf 738672804677034006) (lf 19998916654) (lf 19998916654)) (node (lf 8707854109071898132620) (lf 84670180179988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980533467) (lf 1144003925751349272))))))
set_option maxRecDepth 524288 in
private def p27822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x195632a80008d930dac36440c9832203222d0c4290b413b8e28f8ee2811f023c7774e598a2a39621c0c02107013b261b68ec89d9b0c247664ebf83223afa769c4e11da53a3631e8e8c9cb70dac72d4e658962399271ac6411c690dfe1b5837e87830db41e0437d86d60df21c1c36b0705374e31e8dd286f70dac1bd43bd86da0ef21e2c36d078907160ca81c4877f0db41df43c386da0f0a30fc6410c3d071e0ca81c6838706540e145f78c8617da0d2c193034906860c981a08347064c0d141a9832606a2751c36b1d45050627a81408ddf075c1a986ef0d731dcc35c4ef984e21b5c0fe47718b2e10142c846f586a614bc3b886f48dd7112c22246e386a60bcc37186ea9def0d4c37b86f49c5f09c40ff86d79c5e1b5a752c065019a025274ece9d1d493bd63a986cb8f1a1b2a779c29504e1193e32780009d8b190431f8ec4814f02f40534deb802e3ada324c64900011dae320863f09aa1c2e2d886048ce31d443b540a9815200046f586708d2f047c1d0870b0d2d3bc6021824d00e619da777c31f02dd168631e82530b413bb629c831b02dd3bae13080dc9dd314742444ee7888209a406f4e59885e3962772c01702d1167e31e859e9dc704240c54ee1887e037276fc26104493b7618786149d47006c751410b82160b4c7634edb8a6214d41ff4ed98956146c21885429daf15542ab805e9dab0dc421183dc9da70634180813102b13b460c8807509d60572767c18d061601cc0ae4ecd8c7213942dc86169d9709fc1438c268cf30b34253852f0cf2046a764c069077d3b1e25781289d8b16c4303470b8dee1c2a761c0e909ce3aa2760c75d0cf71d1433d4ebf84aa10b40634eab89da3aac75c86169d7b151c00a465f831e0b34253865f02353aee276830f0c2e056475cc7870d4f1d143534695831a1a52350c49f031a0b340748695823e1a840ac465f8d2a197c3ba85ee9d2701ac749429380320a4a35dc75b0d753aa60c78ea89d6f038c7314e7186a6047437786918ee61a423bfc6ef06a519662f584ed061e1dbc32c877f0c251b863228e708cef063c08f80cb0d221dcc33b46618eee0a8433086e08dbb1e3436e4eb59c92056a759c7751d631d1434a4eaf80da0052756c6450c7e08ec2c74eab861e0572745c5b51d1519e634887730e7d197632e86789d53047c350815c9d4f11146fe826c834f064c0d34ea58c8a190c2a0853f075e1572751c3a906fd3a861bb8e9f9d06067274ec6450c8607942af467d8cc219f274dc6450c86076c2af4e9986e63a0c0cd46a18d421e0434747598cba1d62383c75b0e0d3a5e00b80148d7f198435f4e958c8a190c2ae4e9381c60052748c06900293a3e03780149d1b095421685a09d170c2430b4e89861e13b42f786170ede3a1e3c0877e9d0b0ddc38086b3033d3a0e35886ff8e721bfa740c6610d2d39fe32286410af939f6224872580021c943a8864e9cf7191431f858c9cf30a1c0cf4e778c7e14842a14147866e051c0c44e7589c2141c7394e65886e3992739ce4902b939c631f858e9cdf10c400a836b075d1cae033809488bb14bc395845c9cdb18dc26d8e6b8a5e38743c5873a82830c6c0a0816a9cd30c5419983688da70cec3694dd586c60d5c6ea4e6784ae0892732c379075d398e03380149cc312c423143bb86d610c428a8e5b1cae150c1dd84b10705397e14e829f1675397629b83689cb713bc27883829cb30eec20b46ed8dda0d4a72bc431082d39561dd83fe9ca70dac1c04e439c860d4a728c193032a07d2727c2991845393603380909c9716c42ef47718cc21d1a369c1c1055d1a2636986888cb7196c3b84e498a5e1a843c0873c9c6f38dc0aa472b8e7a1e0439547438cbe1d0c2974e478a66105a722c3531c3a390e375878b8f1a1e2a720c3bb09ad1dee3bd8688839306540e446998ed21a6271fc37908bd38f62d8854a9c770c641454e398632097c1b44e378d4e0d4c32f86f29c6b13f430f4e338c62163a718c33305f11a6e34d8e2f8ea21b12716c3b51bcf379c0fe4e2b86d60052714c4471c4f0edc712c6c30e45388e3b486708dc71e343714e218c52179a70fc6290b19189e31b85110c4d387631b86269c371e043504e198c7a167c70bc3530eb21d6c3784e158c7218f42b74e138a5e1ccc3c6873a8e5f1e34397471b8f1a1c6a393c4470ca71c9c2e086530ec91d2e3bc874a8d171d443454e1194b607fa707c22d03fd1b260328dfa8caf195c3644a5b8d8e194600086530ca129161dc8de703fd1c3e32186410c7e1c3c2d886050c0e177c2f084bf05ca11ac14a8a451bfe154452d4a458aa22912337c77b0cdd37b62628a639bda0ee2325c64b00011c3e2a8854f14c51b0e3b4870e8c9b1b0c0cd864d0d591ace32b86b29c1b0db400f83e50705382e35586c09c131be43904ddd800237740cf467f8ef219fa703c151026938161378dfd088d380e39c87269c031d443924dff889209c46fec7270e721b62369c77b0da537ee00f80149bf305440794df7853609c26fac6d10d571de43554df384fe09ba332c7790cc937c63a886d69bdf0edc6f6c0010e1e37ae3b4864a9bd337941b94de78d8e1c4e39c87129bcb1c3437cc7790df1378e03280cd017137860ce8ddf8002377635587790c8d376e0a8807e9bb3019400a4dd78ed21b0a6eac195047d374e21482530b3d) (q (ReplayFast.packedGroup 6 0x1c8c34c8f5c89831304793803b032a15346808d1d1e1e32942b98b2f07a63c74391844508a230222b9c36b003e3adc6318f5718111306793803b08ee340468e8f3308ee0dac0ca85d11e5232940718dfb165e0f4c78e86d504da0a0460441df8466077c0e2403b9e4e00ec362820b1e4a3bec1db84c104163bec1da84051e1a0a5478e86ad0336067c0e581c5045207ec360874b0ae215cc2cb8253083e0c242e9859f0b6a3dea792c3cd1e4e00ec362820b1e4a111478682951e5a114478d8d709e5b30dc7828c249e5711442224e25898a3892362c4770d8a082c78e86ad0df63bec0cf8f2b1ad209fc6cc46c5879a174423b8d69041611ce78d8c3280773c9c362803b08e5385600d805e93970a747b6447384163c74356819b1df6072c1da81c5038e1014114829503f61b043a585710b2e174c2f4855e807711cc23d846f08ee082c0d58f1d0daa1ab44e5819b1df6072c1db83b5038a1304114864b03f61b1c360866b0e9601fc03e8e15031a108404f803b006e198a4e5c47708f617447c681951f2a3bec1db46c59e4e159410583d313960f1c1e986c48dd71c9422246c58b8615340ca8ea304161bac36386c10d8a380c3558df10892066c0cf81cb038e0a547968f8d1d963c8c5764f2d86d63e42375c20b03f608a40e281c905a23cb407a82b30c62163c2ac86ea9e5b072414a819506d63cb435886af1c0637c42248f928dd70dec79286ea9397065423d8477078e17444e5822903f61b1c3628e031be23e347ca8f8f003e0e0c22584469f2b0dac2628f90939717240ca8f77078e3e5420283b30b2a164430085ab038a15642ab837f1396007c1114f958ba211ec23b8efb077213140ca836b1e5a1abc6f88f939f1a3e467c7801f1d6e32fc7b68cd89f1f2d347b68b669f1b31e47b68c909bd337a41da4f8b8cae07ea37ac2cd0de93e260e8819a9f0f006c7294ef59dea08ba7c2c02915513c9e2a78f269f070a6c7174f758cb61e3a38ec71d0e753c9e7ba8f270a9a33d2793cf27041615346a083cd1e3a1bec1bb8f81889a354a793c54d1e4d3d7e13e8c189e4f082c69a8d5304fe3c9c0cf8b3f003e1ac43568e031e3a3d7c2224f7f895a17da7bec27f18413dee3098e870ea93de613f8d489eeb11dc2e88cf51eea34d27bbc36b0a953dd61058f739e3630627b8c3cd06e63dbe78e86fa9e6f0f3479b8de507693db613f826c9ed71be40004f69845a07ea7b3ce8b0c493d96066805e9ec7008470187131ec313141db84471ebf0f1c22583829ebb0bc409b4f5b83b20682080c115004a04047acc68b0c9d3d5e14e8f169eab08341e98f089ea7008c3284f518ca21b641364f4f8caa1c541da4f4d839207140bb8f4b85a20aca7a1c2f51e853d2639d870707413d1e140826c9e8b10ec06f4f4385ee0da27a0c5f90a953cfe317858c9e7b1dbc74386129e771cf43684f3987e60e0a79bc3cd06e53cd605e807c9e6711dc23d8c629e630bc46804f2f879a113c1bb4f2d838a072c0cd4f2b879a0ddc22183b69c4b0ee471284489e530bc478785d11df13c9e10583d31e3a1ab40cf4f258e461c846eb86ab1ddd3c8e01286509e43380c3584dfb80ce37ea78fc23b03893c766eb86c30e7e07ec1da857104521dc278dc27d1e053c661068f089e2f11441408ea69e2b0a54786c1c9038e08a40e58f0c9e273c0c0cf82950d5a07246eb8f11845207ea787c4c508920bc43918dff1bae0a540ff822903913c3632681fa9e17113c739467183ba07122e9c5910b1a08a431081fb0ba619c43624f09804602f4325866700f93c1e35886c71ddd3c1613f8f0384da37d66fa819e9e03082c77fc3cd1df60ed277ec2f11df13bee38687150d563bc632b8eef83363b760fd8ed583963b0e11481c49c57019c00f8e2a9d770bc413781fd04e608040d44eab889a1112745c7430f213a2617281fe9ceb08bc36686469ce71114736ce0906ed38e62dc826e8d1309b434481009c6f0f4c1da478d8b2e15c23c0c4c505e20ee413886db0e29112626284488ef31c4c1dc4697894a1a5a3b9c18d1ce51da60c68e368ec7063473a4761865639b23adc42b1de1196631c86588cf3063c33c4751831a3aaa3a6c6391d111b4e16886d28e93128476146a189ce1a823a3c18d1d75197e31d865e8e8b138c76a47398c723b7239bc63b1d151bde16b8e388bdf18ec2f745ed8c7617b20adc18d02b505660c6815882ab06340aa4157831a055a0aec18d02b9189631b86248c4718dc31140c38322030a062c191018917ae31d85ea8c2318e430840cb8322032a063c191018d166e31e859a8b3318f42cc411f831e047a08cc18f0231046e0c7811a823b063c08e46138c72184a30bc6390c2d185631c86148b3b18f42ce46e78dee1b9a367c6f70d9d1aa637b86a88e131d1439b46e98e8a1c2232ac6e90ca91b6e37486da8d0f1ba4343466d8dd219b234ec7390d391a1639c86848cd71ce4335471d8eb61c7238cc75b0e311b363ad86cc8aa71dcc2a9472d8ee61cb2382c7730e091cd63c087348e2f1e0438b46e58f021b9201bc78d006d1cce3c687328e831d443b146838ea21a0a39fc7690e99199e3b486668e7b1de43b045538e92154a297c7470a5d1cee3a0852e8de71cfc29746f18e7a14ba331c73b0a5d0d4e37983528c8f1bc41a940378cc600da000c6470001) (ReplayFast.packedGroup 6 0x52c3034a0f819a0172387c15b0c833afc2a0c65d0d4914de1148ef286cf167c76080c886cb1c3c50d86450c7e150429b8e7b080a105c756858f04520d9432081930a8a286c1b08a3d0a9616c40518a3e86cb0d8451e86450c8615741cc855f03960d9c1b28a0f03ea082c1d48e99145528d614c826c94630d845184a1b8c8a18fc2c7836114d228d432286430abe3a6c0e08a1b200b082c7864e99879a3a62752c0171d493e2e26284469d6b196c3794e9d889a0dd274acdf104d9379e6f383b694df15345374a3194de082c51249dd8e7e15c24edc06907ca0f0229fc0190a7d1b860c6830b00f23ad2320c6410c7e181430384bf05ca291229fc1d903490d861b083991d290d8637082290c8a190c320836706c214fc2ae83a90afe15f410083f5043e3a6c4ed89dd146207ec0138a5a93b715444ed81fb0052296a73fc2870339292e3948f2a8a7f191432186410a8214fc2af855d03963a741d781ef1cfe15fc1e3820114963a6450785511431292e74e8a4b0aa228aa52ac6f90d8128d652a855114693b167c583b486b7191431f836706b608fc209858c8ed70d841ad8ec50ed60be2801c1951c793a8613f8ea0a003072c100819a9fff0b943034ffd840207ea7fdc6b103353fe608681868c9b19340fe4ff79d1a3b0475f47798ef21b1a7fac2090d56066a7f9c1d903890d2e0c8873b0de6197434880c90696047a7f8c02106fd3fbe18f82249fdb0d040c44feb80b20b740964fe7804e00c45564fe583b63ecc0e381a7059e0cec1594fdf834a069c1008273056d3e0e1788f828cdb19b438a4fd39d0e1bb27e8c295038d3f3e52d81fc9f8f076c0e34f9f82a201fc333864a9ee308a414a8e2e9edf0cdc17c4f558326152a78cc31904ae0da2051c0a300763c642a6803b1eba3ecc0e3823b1fce007400c8b6315d23d545e44f578c1a181c2798f9e9e33076c7ae4e33847238ca051c54d014529ee52d81fa8f1b11342e045d1853609b2051c54f0076028c7ab8fd30ba2007400c8f6f03b608ec0e382950f1a3efc5a68ad91e322eba3c6ca7b1f8e3f3c10681fb1ee21b041cc874b0f1a15827e7cb1116063f3c53e4fc796b22b9478c8bba9f7f0f4c1e68b4a94f70f4c1e68b0116ba2c3c53d828100463d427d7c3d3079a2cf22e8c03b0ba234d40ef81db1d363efa2e8c03b1fca00ec7d78d411f8e0edc2628cb31fa211ec2e88c6f1fbe07a40b88fe9868208fa7f3c1a7034a0b3c18c828c9fcb076c0e382951fbd3f4e7ab803b1f663f4c00e8f6f9f5e3dbc6a04fd380763ecc7ab80a31a8234d401d8fb31f5e3f4401d8fb31f5e17447178fdf05e207bc6598ad11fa63f1c5d383b70046110c7f1c0010df23e9a7f0c15f05193f7e0d381a504e6080413686d703f53d5e01d80211eae3f760ef81db1d363ecc7dfc1c7034e069411c82cf06320da27abc03b1f7e3d5a7edc4b502513f665d6839b15113f0e32d85ee9eaf00ec6598fc31eae2e9a709ce13098d3f5e01386549c87390c3124fd58d860eda7e2c59104d202e2051c22900763ecc2a7854d0076353c0518ba71f5e3f5465984c5076e1c3437c8fbf1f8a35027dfcfbf1a693f562a6854f1fa53dbe59f8c19041a3dbc7974fd38076353c7ab8d411f5e05c4637847b1fa33c2c60c4f5783260dac0108e931a6a3d5c6a94faf8076064c1e983cd167e350400e8d351f7e3ebc6594fcf80463f2a051c54f0a9a3f0c6a083cd1f8e0ed40518fcd98323f2e7b58f2e9f93053c03f4fc78e1a1be47e2cf2f18313f0e01d819306d6008469a8d531f7e32cc7d78fc31d6e3d5e6378f5718313f0e010809d167e08347848ad103de3a8c1d4805f034a3f0621d8eea9f5f0dac1e383d31d462cfc5688eb7183231bc23d8fae9f7f00847b1cf631f7b1b1c36c8eba9f77115c7d34f5788f63d5a7dcc44d18413ede39187291bae1b6c75d4fb5841a01f27d9c1db03893ec61e383829f173e2c38a4ef39de607227d7c29d02013eb61788e2e9f0f0ea47c34fab876e3ea638686f906ed3e9e1e683769f4b09c46fdcdf10c9d026e1788dfa812f026c00180969f47183430283170c3d3e8617882709f3f0c7430f4f9d85aa17da7cbcf9701253e3e14e827080773e3c01d8f9d0076153468c4f9d8a9a082c6db8d771f3709fc78942b783fa1b5c13742b5856e0d5c15a4f9985e237da7cbc31f04413e567b583769f2700ac32a4f9185362aaa7c7c03b1eb93e362b0855d05be17da7bdc1f30bed3d762a6854f1a9d3cc6008854a9e5b00ac3284f27803e0dfa362c0cf012113060f181c4807700ec3628f27098215347858c089e4b3dac1b944c1898200ec7924f29804a192a793c4c100760f34792c54d1a193c760f182a3038d1c46012864e8d8b1b1423b84c100763c9c7998f1d098a3cc41db87111be217441388d009e3b343478e820d1e4a3dbc1bb4f259e1e343278ecca501c6077c6868a19165e019c78e83b7097e110c7928ac103ca07140e3823905460da47a1815f02993c961bb87010caa05c40118b9a9e3b343438686f906ee3c3e2278c088d8b00ec2608477079a34322b9c39906f5130679384c10d8a00ec106854d032a34745978d011e1e15cc65246c59e4e00ec260820d06d6065423b8f33165e007c75b8d01194a131417886c5076e1c442e88dfb9be209c2362c4c5078e0e0c22584470ba7))) (q (q (ReplayFast.packedGroup 6 0x447604c843b01214356199829087bf0f7c86a4f4b83923d2c0e2511b83ca071a805c09320160252869d0cd21a5446618a816aa22f0bc4137511584da03e407851138a7614f423451118c5218120f0c1e1038d443e1a08594a21b0b4c09451038682062a5bfd10316fe09f45db510b8e020dda884c15f05213a560ce86af9d2a1aba883c21d042a0a42882c6b30db643d2881c27f050e2dda880c27f21e93cee79d85c0a1ff13141788e04a1fb18a42f050fb8d621b6487ad0f5033943e637e8e01209943de13f84450ca61c8435586f9033e15b41bb438b8dfe380c1c550f583963f4413650f383ca0182878c7290e020e2e222838b06e943be1cd8374a1db13bc27b83c2a1d719543948448a1d313141dc50e78b9216fa872c54f179d174613f85d0a1c71aac3688df2a1c313146f74a35806237ec233c27f14691196233853908c93f567d383cd1faa1bea86fc2f121bb37ec6f9507f841641fc84150db88d60a542f485e2a1b31b6425f86ff20320f0a86bc2290b2943561f48364a1a72df422b8bd8a1a316ac11f50cf87820f141e384bf202d4336226844f16fd426e25f909aa19700cc23c86eaa16b03cc73c814f04020262392c725088d1bd60c786f49ce3063c7384e178322385a832c19120c91b8627586e08d2f063c34b47618a161d82843c32721693ad60c78eb4a09310748435047a08e4122376c2fd0dd940f681e83c08eb712943ad46798c7619e23a8c30f0ea14176168905ca0e7064c8395007861a401a507c017141d1d1e31c8746a163129c858461389da184a10bc02f042d3c9e1698f269c4316c471050138b62404a39cc4ed0e71422619e908884330d1410c5009895a4022756c4411d5939a61708e689fd712e47f5408f89f6023a864c2dd0251431e21a80dca18b168c2af50c384660722860c2ad039142fe25185eca17b095c11f50bb85b20a3285cc01d0436069285bc2490b3d42d617e82bb0c8d42ce12c833b038208fa74bc36306be0a2236ece9701b91a3608e82a10dba1a32858c2cd0bd939c625382cd1ce142be33f80008ca709fc3298444a15b01a41e150ab8b461572854c6290c1917e62d1854b214617e42be507b8c5241ea853c5f91eed428e2d1858e9c2f09542168e172145429620983c4a14709542ce50a19d72056a37ac4a70de9427e03483eb078542761b68f54a1370f1c1e145418a82032a4dbc043136d42660f781a4a0cb0b248324f3d9e7a17ba832c04104a2419408f4eb58c760b342538eb50bd9425e32e8646a12b11dc7955091a12230442278d12a12713d48055091889a1144603508f8412066a846c18d032201ea845c13f09ea05b2844c10f0a3e061a843c4970a1a14ba842c3e30785420e10581fca1030ab4816507f9c16067a83ec32104ae087a83dc5b10c1941e61e1842f07890df600d837ca0ef193c3418df101e604c413750758e2a0ee2839c22310893ce600f8f38a0e3113c223438186d60e02837c2091bf2067c34186ae9bb3005c6ec495f9252010c4af506d85ca09ba6ffc47b1bfd41ae2279016a0d309f46facdf504dd419e0e58562a0cb1a443bf4613861e184a831c32906a5418616b82cf038d00fe34286ff0ca203c401f8374844f007410d81a88447088c1af8226a0bf00bc2038f4ea0bb0b3c0d3505b80c2016c255843f06c94166007826504b202e282bc25904ba157a248c255085a167a246c4910a66123282ac36d0a36105c29e8488a0a712ac2444e5786da395a10cc5250315085e016802315a1084e10c8213052108461088217052138262228e0906e91ade74386b6a0a3104c1e0504f85520722826c4790889412e3438700a093076c8228ee701b610fc2b05047803a076c82281a51dce08442b0843f01bd41160ec80191f66069c29f81c706760b3c1ad5043868a14940c4504183b60b540e3503f889a405a81ec02107060f0c7f884b10a2a13bc2188364a0770f3c1b94fed8a3e3fb281cc4ff02dd40de27d816ea06b06a416b81a4a06700640f581a4a06300640f581a6a05f00640ec9028a05b08ec0e4502b89ee0d92814c1a50632069a200c31103510ff6200853b07f93d6e00c8f5aa04f0e6c1b9502583ca0712811c33d021e147c0c550218a46407e2928594a03b115c1ba501b83b6158a80bd01706ed40661e38376a02f38242235015878e024a809c6290bbd40461e683b4a01f0cdc28c814b030d403603280cd002e3a94049900b863e05aa804c5dd1f393c662b48f188ddb0c9c15d86eca00f13b403c856d1e87056c75c86149e4f041c09445eb858e16d42f54f19849e1672779c3e307813b6625d82e102593ab613480e08bcb12ec25785e49d3712ac25c81109cd312ec0944a6f802e05ba530c3a70ac528c61fa8f26944b168c50c83430b1928662d185908ed70264049826101bd1bde2d185808c8b078c15281c686b70d6c78c464386b63d0a31fc35b1db10eee1ad83ba8a870d6c37b436986b639a21b2c35b0a850a461ad8368851f0a441ae828e86c3005c0918a0e86b70d9432286430c7e163c1ad855f1d3607041b0876b0a9a401450c476b86ca191431f858f06b6190c2af81c11d361dac5188f0d14490d861b2876b06c229bc5304e9f86ee1bfc3b24e999e42111a73dce9f06e929a61f28ea2947f08340fd4a3d870639841bf4a2b8a8e181250dc5470c0a) (ReplayFast.packedGroup 6 0x3c1a07bc6851c0603c422280f70ca14a0e65f80e318f103be0c6818f01dd4a0665280e318c549fe63780e3196549f664780e319ad08de1558237039103f60c780fca4f7354c7ee8d1c9d6b113c1408f171fe63d1c23a86d90da21a1437f873d01e603c41ba85bf09d6108c75a524d80620a649265137a4f6308a1c5c38b226d49ee7f28c12a4f315346185211a3764844394527781ea49d6621854f1fca30628f5d1eb0db149ce5fc80e317d141de227827d071e41da938c4bf213d49be226921124d549b61c79154a4d71c04394800b23d149a62a88c14a4cf3a1c30b52658502300a931c4130cad498611d8a18a4bf324492ed13b1aa5496e2a78d7ca4b3153c6214dff853a37fa92bc5a30ac215742c0857d039617a4100860f033616ec68e52558b4615f2929c54f0aa2310a928c54d1845050684f83eb04360504113524f8b461582926c27d1ea137f680c8582939711ec2268dfd1395492e23d829d24513a9e14e847b1d4d49261009247878e1bda922ce030a6d327e62f80e3193d490e302860b06720be2920c44f001600b490b91fa8caf113c1e083c5078e12fc32b4e6d8bfe160a32bce6d20e107e636d8657000a0bc4138826f052a09cc0e481a9045208040fc523f9976038c63a4fe5800a3f9291ec27d2209485601892149f4b194429b4f2980623e9229bc6d90d8e14da34ccf290d3204da81ad035223a0a3290ec27f243948ee0dc8270a473009c8aa523789f6118239fc73f033548d637f8f06a3130a6414e8d608d5f1abc8c45233805648a6914864e9dfb082c77e5219841645e417886c724323be2918c7670f1948be66280e3190148b626a847b07860f1c785522b9802038c5f852298d16040a830ccad01c631aa7c7c47b1bfa3e3a7f9c44f1fe540be9128c129fe70a0488a4e0f8d8e383a29fd02f1fe6076429f81c7034e095c19d9061052144ee14c803122750d6e830835aa44f0f641bb52258022004c71e513b8ca244ea854c4d52151488e64680e319a948861408d1c9fab13147ea521f84163da60168f68a43b113487f4fd183963f44138415388ae0a0413786d90da21a1437f803f0e7a37e407880f306ea0ddc2df8153094a108c166811d07b61c64349521b94b6383a90cc1bd0ca114de1788536a42f00b432a521585323d427d2c2991f4944ee36c8fa087df0fbc89d520b850e115c8254711822a482c3885213841607ea825c3cf209537968088de51f4d484635986db2201483e08a80f0a41b1c14351520b8d0603c2904c3c706e5481e3289182a40b135484f5203878e47fa8ced19d04e13c461008f10a4033ae439c51ff89aa0f0a8fec3eb21693bbe1058eeea3f71ca47ca909b20e13da63288f6893bb27741bb51f98642181a8fbc0cd012547d616186eea22b3c2c1bb87010d0e1b6c88a51f3867608fa8f3c0f523cd47c607880f9088947be2098b9aa3db002c8f5c6ff1c0647a61bb909b088d479e09780e4a3cb083c78451e389ae18328f0c451088d477e1e68e26a0eb101c8bd9074a3bb0cdc0c351b5889a46d28edc281225511262248391077147661058f151e351b5e36b8df28d971b2c11751d7a1623acc08e51d58cb642c287dce0321f5474e22790ca88b71cb422d4e27898a389c7c5c44d1f15412e8258df8a1af18a486b51d1889a0e3a1c3c7010e2a0f341da838706e5473e17891cd841a07f28e5c20920d30bc483451c9841237728e3c523030d47161f08fa2a3870a1c6c651c1841239e28dfc44f089a30ba8dec2ad1e1946ee226904ca3730f647ca51b7889e46d687891b3871e19528d0d1a10c2946c633f86d0871f0e541c78e08a35f016c7708060a35b113c2268c50a3573a043c451a984fa2c5a8d3cedd211d4696228904ca34709fc87d475f83ae1afc3af438b889a0e2a8d0c77d0e6613228cfc2292049467609b869d0db1466e25884b5141d4666178912aa32f0a0488b519584fe464e01791918ca243ea8c7c39921e546362a88cf6a31713541e2518984fa06728c3c03500522b4a8b3c02922cd14de29b81fe9e0f082c7834f698d8e3da28c2c02f006a2e928c1c27d21f546060178650a2ff11e40198e7ca1070bc46f986d7210545f60668090a2f700bc32a5179841645de17881fca2eb11347ca5173889e3e528b8c1e522c945be1788f7183ca071c7b881c4a2db0ab4802516b86021d228b4c485202544a60149128a2cf00cc55550f7889a43da39fc73f0ae1459615681c6a2c70a0407851618a9a2f1283bc65520ee1ca4223515f9e4239fa857c115004a0a1c22b90af01e145761cd901ca2b700cc23c90eaa2b30e6c22690f9a1f20dd28abc4571b9545562628724a2a719548785151872e195438150c9a192017a825d04b06ed453e8a0805aa29b115c7ca49dd93ba1bea8a5c25b052142d6002800b050e42d28a4c44d228f113c620514584023a928a1c4512195450609381290972017a89fc5310a72122a89ec091012a13fc0b5513b87ee0d927a2c0911e8a026289cc20b1bb944de36c8df2a23b0c6c18c911d06be0c6c18c80df012144d60198650a267078c0e15131898a38a239fc73f0d5937f66fe84449cf70e6c73d512f8aa22f220a0c141013144b62a88b9aa25737ec137512987363c92893c2ab04720722892c2f104163c3414a8ef8a2470bc483f51218686178288fc31705f1)) (q (ReplayFast.packedGroup 6 0x3346a9844d21ee194c7398f731aa2183c1e38ed70af93dce7f28e091ce61acc1cc83c70ac628be8008ea4945b00c45168e7c84f33e3c7b9865521ae113468e827580021aac3258dd70cce08248e4908f211a07ec0fe827504f209140d88329145e1bba86bc7291f6d3dce01880fb19ea08247b94f8f9f1e00c414c92289f1f092c7c78cb29fe7104c8c54f8f9f02480c7394f2586260be22e9c39924110ef62a68d248497092c925915b0ba60ef4865844f18910ef62e9824b1f1e492c01984790caa432c73e8703089a12fc57e839b077a3c922e9c5d30496456c01984791f1e44d432a90cb0d8e1c0c2268af105e20e6c1cb840521ae07fa1dec3c7072e10141de45d386da400c2e94f8fa2de174a67ec54d19f93ad6178826f0daa375c8bb4a2d897e42922e9c24b2196113c226913b18410ba67ee8aca8497092c23d829d24660ba494685d315d90ba617481e5145a174e22685d2945b3c7c5e6424b84960ba46df8a2d05e2194436c826f0502310a516c02515de07940e38c43052a3ad234cc40514310bb66ef8f8885d30ba4226824b05da174e1788f8e85db44ec6aa42e9849636fc2a78d528497092c7f982e905da06540d585b1098a152c004927b0ba63e2a174c4c505d10bb61258ff322de487457642e985e21a62125cff30496497422691df1f1645543908031004a1be467a8d5115a20ddc0f783cf21722cfa125c4c521f611347c5827f22aa1c847029215004a1aac39e82ed05d228b4517819d033e16fc165824b0ddd43ee6a980312292455286dc22d1f594366139907783de00640d34ff39fe641dc68b913b1a9a4114573802505e2192c6eb81ff04523eca85ac0091fb941de7f98db122763534178844d04fe37cc86f86d90da2009437f873d15ce0dd42df81e5250d41c6226827f0b7e111486d826ca05f17c48094dfd84da3c0c36c82010dfe37f27f9c62906da16c407a8e3d032600340ca925f089a03d492f8ff3227633d27f9c27f1fe60b943068607097e183c3934ff384fe381486c8df29fcb1ca438091e89f6f104c22384bf07893abe2f490c49923113c2268c4682a7065407bc36d1d5d039607b80e51f6e48940a980f701ca00142a8854d245648fc22790f1247a3f74830415381ca03dc0a992811fca49fc07280f703f1054e07b80e524e609f4227922502a6153c93f923d0e521d9c22285c90b7e32427dbd283244a15349174c919922038c66c4f2f8aa23aee00980110a9a38f491f41f9802600442a78e3d02a7324c0718cda81ef054c0fc80f71d76113c7ea91b71ae93aee0a981f901ee30a48ef8c2e82a73edc0a9453f88ee38220a9c1530a7e07e407b8c27089e47b40a98f071a01054e0a991b71d75054e0a98eba83f303dc8df80f71e5e07e493691b718513cbe7978ebb1fcb00147ee4f2f81ee309c22781f91a0235d42628fab20e20f1c1e78721169a19fc35590b51af53aee07b89cb1a6907e60fc91b71d7507e60fc8eba8283001400581409d773cbc75d853f81ee309c002800b0cae3f94209853f175e008c56c4ebb81ee309c00586571fca3aec69a4fe5889e002c32a91fa9e5f3cbc7dbc0f7237e46cc9354f2f81ee34046bc80f7184e113c9358d7b0d661a1c8e091fd16993aee0168413175d0e2e2a68d3e83f300440098e3d01ee49e20a9d26901ef00140a98fdd071600440098e3d01ee07e40a98197000a153c7db8d4d1f1649ea07bc1f902a603dc0028db3098a3edc838438ba36e03da0fcc0f7089e47b436c86c702a6001475d415381ee46dc0fc815301ee113c68b922121fd07e607b91b702a607e467a80f7089e47b429b41f982a603dc0058657248247ba0a9cfe5071603dc13e81f901ca3cbc13e82f12246054c6d84fe5a0ee03da797c4c521f641c21c5c0f720ee03dc13e81f9089e004c0088f2f0a9e0e2a797d0ff1a990e2e87f8e3d1b6507e607b827d089e47b436c911681ef03dc2a68f2f002600440028e3d189207e46098fb71f1631520fcc2f101ee0e2c0fc4f2f81ee153479780f7205e004c00880051c7a15447ee8c228c030f14300858c9e5f03dc2a681f905e211346f986db24d507e600980111c7a315207bc0f7181200140fc8c3b1f6e274e7c58c4083f303dc604800b13a630640fc8c411e171ca4380844d23d1274e912925881ef489462180f71876153c60c85371882380c7c540f781ee30649378c4081ef48946218f990db247b42268c4081cb03948e980f701ca489493c40f781ca474c07285510a9a489407a91371846484462a40e581ee309c0728d75089e48946be847b088a1c8437c8f2f1af2274c69a873d0d5603d47858375078e0e647f2925693a703dc4e5d22524b503de07b92251396113c002836f1fe6274c88a847b053a3c5c93d5115800a4a2a4e9c0f5091a355415a847b053a11944e94ff3a44a272c14c854f1d6a36fa07bd225139609f407b86d904da460c14e82991aa903de227827d01ed272e91289cb24ee3022072c0e5244a479c613800b197e48b46be40e5a22a49d400580f501ca13541e183c70026004471e8ff31e1611ec6df527581ea302400980111c7a49d288ad1150026004471e89caa22b03d4005844f04fa039490191149397310c4e58c40a49700cc925528f8a9a342a946c02524954a2e7ee8d1ea513153c6d95287873217a42b152858ca2) (ReplayFast.packedGroup 6 0x25b23d0c18f12ba1e844bb47cd811e0144040833d031e064481187fd06be0c5419191f30ce2037429a8189027604fc2c280190fc916164fe80dd1dc2431c21d83bf0b0a1f344b647fd8eee023c0288081067a063c3ec8167052204ec3f8801b003229bc81c84fb0a021fd48a582690b0a1f344b0896712ea27c44b847f5831e064486b47f18fbe1f5412d87e984b2016a3bbc08f00a202040c78191052a0d8c1ae82d505a21ddc8d7801b14de14ec27d80dd21ad1dde0b387d902e21dda3ecc13d02cd1dde8458777015e02c4055818f0fb21f963ef87d58faa261c00a47d9831e006c00c8a6f009a40e427d83bf0fb2278c3d08983130a0dc44c447d992de258c4b4897312ca259c4b583b30b6e0dc46cf47a1831e278c0fb897b12f20dc44be4777831e06444858905120e016c0cc8019141a27fc01880fc8da7062c298853514de037402d46719212241c0fb890c811f0144040833d063e06847ac833d0102014418f81a10ce2422c0c78191052209844898529069200640478a6f0446059c48785010aca04bc48a82af0c2a043c3be89110e66284a338c31f0522095c33841a186c6087c00c905c80a30cf41698107055e014418f829103ba095c5264051867a0b4c08381a10fb202043f482af035604ec369852b06a20d340c8803900a224ac3d08475009e3c9c7348927096a24e449885b70bde1afe0eb86bf0eed014619e82d3020e0abc0288323052207741198a4c80a302043f4833d05a6041c0d087d9055e3d6c3e6813b0da61f9402847e99dda3c9a028c33d05a6041c36e8191002a006c027805102163c9c5268533096a062c4fa80b7128224f4494893b23a624fa3f2c36d06d615fc2c184ff08720fea3ecc081067a041c3e8d1bf030d1f364f08a1f041227a23d6c0af14991b4e029810705a60cf4369914b14991b4e08382d3067a0d7c5268f27015e14f406e4081867a020416981070dba1b4c06680d52212060a36ec195055d1b4e04081a1020e0b4c00b833d03221b4c0c3818b027a057c6ec87ad0522450412f82590f4207dc3d246d381020da6083853322190686083833d02723c9c29981868103005c19e818f0322020406680650f2e016c3ca8015021a04e40c385230da6378a040c017067a063c1b480890102035404590d503420a440af83230306062408685190a461f7c76487cd0dba11d43e791f312fd1f360c787e50fea1f443fe87e90b0615b41d98a6683430da406a90d5010202248118017067a063c16782d10342262c09c87df230600543f887d10f9a1f643ea8199047e285450e82a5054611e47998c6aa30737544c3498b81aa005c19e818f0306043415191f30fbe1f5436e89878f9e25fe0fb87d28fab1f440fb87d48fbf1f743ef801486d3005c19e818f0322460c02d890705a242cc48481f7121a04f41b490430312099c2c9c5230b2525b60c7896f12d225b44b3896507660e14529495d831e07dc4c1895d12fe262c4c391d38332474a8f3c31f043d474e1c28a14a2970cec8a551c788760fea508c261043d27c62b389f093e727cc508828114411ade0cc89e103aa1adc30a4a138a52149c22184c693c7278c1048a1293c3082c10689e094770ecc529446186fe11824f8ca3b045a27c2775c0891dd546fe2988168a317462c06e46dd819a035436e518b84b6164a8adc33d027e146427a81871dca456a8c1c05b05a23d6286bc9f5121d1b7619e81830312043429a86dc9f870b448624a519f861e0a526c1c5055d27f622090d693f3041400a49f593ea29344fc845714d527d64fe89f508a229424fec44d089e27f2340c6670d01456e0868014a28f00b43284f59863e0a4412f8f589fdf097c7f7513789f6118a88bd0430b29435609e83151c613d66130805a81fb3d6407e4f99859e43526fdcdfb1f31413e11c904e9ab33ccc23c8d1e968335646a183d91681445616d85e09f733ee46a28d4908a2305a7dcd1151f72307288ac457089e357a87dd1c701711e4e3678792a1af09a406e50a988721572815c44f1095400609181251fe7158c7dbc55d04ce39427c7c33d056138262268e089ee70b6c2b14f6590f621fc1c288849ebf394c1bf84a9205518ce31985e09c47064c147487387ca0dfa329c86d107615a44394475832a0052053ce23014d11c61048f6881f7154414c824b00620ec407d844d0caa193c7ca87290e021a2c1e38447088a0dd407e84bf09ba11d42388423078613240378733140a198a07dc0fb0532092c01892150ca209cc35a8653179a104c75e8cd88ca708b47b481bf0402072c0d142798826433a07dc55101f6092c2a78d1f0b62194a07dc0fb000609e207dc1ab0aa203ea70bc63d1c2d3c8e1b68e3c8ea318e43a84f0f80de47fa75ec06f231539ce00b8f64946b113465540fb849603ec0728ca500de0db475e8652945b01bc7f940fb81f6074414c80251e463ca435886b51f1207dc0df42758a9e2da207dc24b01f601bc0348cb3049632941258275164503ee07d8cf501f60db407280150a8e092c329cca51e52153c17290a91a3d03ee07d8279174e00ac32a8f811fc909e60188a350caa451c7f24275806209d207dc27901f6414478783c706ee1bf47008fb681f7194c7c08fe50db628b407d8654945b3d7c1364653946a485413e8c4084f309e43298a2d19e9194e5168b3f15a2)))) (q (q (q (ReplayFast.packedGroup 6 0x32612a80c888fb124c0c7863b059a17a408f8eb10d221dd43798507137a42fc23e86968bd318ec2f4846b092614cc29e80390f3601c43b987630a1a1e8c4e180b101bd1e6e0c7803901c21e6c3d087a309c2141c3d6863b0de2386c3e480e71346010c49547c98cf203d40ac812f030d1eb64e0804312711e8e4de804312691e863d089bf085a24ba3d0c043085224da3cdc9bb008624ca3cbc35f06c60a323c1c7010d661bec6eb8209234d1df6104819e8ef31404191816a8eef1cd455f8ac905022a6a39ac73515c20a1c54f473584fe09f4551470b84123cd236ec4a909111b4e36987df0cbe22ca369c6d30faa07dc32f88548da71f4c32f88708d9f10c421e8e1e8d7f11347144105a23643cc08282d31fb51ade03690a48d5f00840d28ff10af21582338c0171cc519a600d80f68cc3101c1da45eb86d638f22c9c3e30af916163d481ad0f4515ce2d1857e8a5b006484c452b84123c22294c5ff24a9149e1e78f94877f10141148a44871b08047e743698caa3c2a053c0a70c950d462258572869b08240fd434980da41421a3c27d0d5d0c561f1837e85db07446f04293889a39ea118c20904fa20f20ecc3cf229907062d88f54835f0f1c6f341a18ef207ea0b3c1f50ac1052600380090a95051e73c84571d060dda0a1c02705d904ee2d891108273011c487410d8cc217b2085c4f708c503f61e78faa81df19fc90740d1896e3e7205ac26501c102ce25484f906c9023e19e81110309020e288863704aa391202cc111030d01461b68e8e80930ecc26e80378de21cd42644003806e0b4c19e8107055e00dc083833d00a20b4c00180530f59000e01b810705a606440c6834d06a214ac00181ab067a0acc2e180492282000c01b810705a606440c6834d06a214ac0d5833d0566170c02486dd00a2020c04780151fb6247c14a80590382246c05c8523030e051408589231242110c52b8a03071a03f2047c1ab006e041c19e8051013a0b4c001852d06a20d1c293818d032202cc05a806b01562464526891d2112248402c891b070a102c11786cf0e3d012601c804f009239a448b89250d7e17b2041c79b00a602bc0e24081870a102a028c037067a041c1b4818a806f000c0c7818d0322240c19e80372046254c040818b043214d428c852312aa25440418051128a02344a78ec907662804529847914c901460c78003031a00dc19e8081030608640c585350a46020c0338191120603544ad8351069a0d1c2938051128e08fc0d586250f1e1ae4859803903ae250a028c051031e06343e387c903ee252c0a18014810706340c78191120627f48c54081800600dc0c6818f2046254c028833d0f8e064448187c9021a0054040894504c2020c06e90c71dc214d421d8951129a06244a7838500de052452983b312a902060c7818d00061f1c3e4810d006e014400a81911206020421f808f13fa037412d894703ee252c0a385250b25023e0c6818f0322000c481808100ae1f1c3e4810d006e014400a833d052a37ac04280690312253c28c852312aa25441d989ef140e023c7d68a46811f08a411681c5146502060c7818d00061f1c3e4810d006e408c4a98051002a0644481894d00c20994859894703ee252c0a385350a32148c06e895512a2021403483851476253a028c18d031e06444818017009601344fe8560806f06340c780030f8e064448187c90072027406680af016202ac4a3895100a203d4086810f002a254c00c804b009a250c4a6838513ce27dc50a8209128a423450882230cd2199c19083190aca1a0c3258959129203bc0d780370efa3b32028c18d031e000c0c88903015e251c028894503ee252c19e80d101020a4418b900f01561f1c3e482b3149a012c00a8143030e14943854081831a063c0018191120602bc4a38051128a07dc4a580ab0f8e1f241ae82cf05a225244a181991c62050c00a801913e501460c6818f0322000c48180cd00a20d740d04051831a063c001833d0322240c0688291063225241908959015e0334295852906920d1c29382af056629342e181d90446159430a877d0f061e2c32d8e1d0bd6256c2ed895680070cf40408003021a04e43e84003867a0204001831b059e0a4404780d102ce04ec8a5826121aa01440c782930fc9059e0c4853102d9023e04780510636063c0c890d5067a0b3c14887e91eb219c2047c31b059e0a4a001c051010214a41a8834d0692063c0c88039011e1ddc0d58f5b02ce0c8c2c282310b0a000c0b3831506ba0cf40578a4d021e05c41df45858006059c18a8777011e01440c78191038219c4055804b0fc9000e0b38323062a0d7c04787771eb606540d5805101020cf40c78191000642cc33880dd009614d43f2813b0311000e8118051010214a41a8834d0692063c0c88039235e000c004915b0b0a08c64858907120a1adc48a4167811e1ddc0288081067a063c3ec8167027608c4369829103ba1fc400d8a6f09f61fd4134804d0ac11b4e19e836305a20a8c36942318102059c3bb833d02e208c41688f1e84630a440ee823114991dde040833d0eee1f343cb816702e20aba3cbc7cd0eee023c028833d031e064418a82af021e05c41df87970f2a19c4059801500363b9427d87f4877f023c0288081031e02bc05880ab0fca001c004801b0032012c772804d09f613fc3d0915b077e) (ReplayFast.packedGroup 6 0x13dc2778583120a1c7e2a383130c0a0ce438f49058e6e073c48487518e6e073c3fe81b312421d44482925509e21fd23a8ce231102223429c853100e20fbc2be89170aae1d42490ce230ffa220439b81cf111a06cc2bf883d1242155c10487518fae222c07485b30ea124160c9825f1209248671187fd03663fac43d853905ba04b402987a7085600e44408737039e223418784d90afe20f42ab82090406222c06585b324ce19d248fc193120b0c4c10f47fd8e6e073c0d987fd120a1f2248bc2dd000e003404c809304be014c72849058a7214c42a381931209223e2bc82228ffb168c3e447378366388c26c8807111e1ff440e85570ab2206c40584a30e6d2436075811e8e6f0b1c39b85b514a1223e0d985390a62151c0c987fd111e24162be857f09e20fbc12f890f043d223e71187c9100d1ff671187fc8367388c0d981cf0ffb1ff440345778642064c2bb842584c608820e7c00709f213f41c18e230a8e13cc29c87fd1102221c0e783630c3210942fe888f10a203a43eb81291e4e042443b88850bce173c2218dcc90a330d48d68c4a884b13cc711888709f2220400384fd0706004400684248ffb18643e4c7c904fa470a3e4cc2d04fe31420e7c00709f213f41c18e23002200342798881110e073c212c14d10f204c430c8ceb199a115c5fe41cf9c4613e4440800709fa00340c983170c32088404c883d04122c545b7845116d506ce7118905036613bc212888d100e208c187818d039a073c711888d0c7213642a386050c2a1e143c487591dee08ac42d85890b36222238fc2f9025e2432212c917036613bc27b800d21da241426c87c9039a073c0cc87fd0b06215c401884510a2063451583090c72136421288530b12161c41d8849045a08ac284841b07663bdc38f8408884b0c24212859b1c321d541158e871076185c2c5827f10920ecc6c047fd800e00340c983130f46024c130925504411f262a3883910020c243e487fd12360c4c302861506721e1c17c86a7025e056a48dc007001a160c04c8b528ffb01c410487fd1041245e0d9890989de1fd62a3860a8f9309f413f87f48ec7106c1d984088367241471184d91212245c0d988e9102220bc440819904fe212c61687630f92237427892548ec70c3c1898919025e1d8a48cce3105f2226419a81ad10c506ce48b8909036630b42418731984a11346154483800e0fc41c141b3922e242471189050a72136413f888d100e208c18785b3039e074444581b310ee40247ce85db110a170c44784950a1e246413f90df22763c0c01a82090906057435487309233388c29c84d90d2a246a0d9c1cf039a06341878639052e06cc1a986a721be056248bc9091c462414143888d100e208c44085b301d2114422b888b0fae3b647c38d6d1b42245c0da8f1a922f14e429882010412160c1f78b5a921324147118909122e208c40080ed105d245e71181cd039e245c48c891d911a03b44744919831a388c29c84d90c720c3c30b87850f121d6477b891904fa0a5c440887701d2246e79387d6923336342d1859b111203b4470491783a2388c403881104fa1cd47c389159ae2244e2278d8892132414483c55118811fd60c9883910021fd43a8812f05e201c4104882710420c4c17c8359043d24167118905120e0a1c4468807122a112c2778913110e04bc8378131121221e248ace23032a22042d980e911161f5c76c8f871f71244e711854709ee13bc489860b09ee388c40383130f4601c448689089227001c0ca800d0132160c41e891184122d12486ce2310fa223418784d905ea401c39c883d0f0e1e8c353807102b5241e4828195120e243427b84ef122209f469e49119c4613642a3888d100e0c3c30b87870d4e056c0388209107a1e8c487c3130c15243671181951ac634f413e888112160fc47dc490b800e06541c18fb8920f24147118195025e241c13e82f1100e21e40a8890911022d1c79c8fb89213151c0038195001a13dc277860506720be418980990b062d12483c1951a7924162a3819312062414483822312161e8c189890909de182a484ce23000e06541c189089217388c0ca84f707e224267dc8c1504fe2202483ce23032a241c104883d10ae09fc2dc8d3b109613dc2c14907832a2c2a482c071032a305471184d904fe2234403830f2402057236bc6d703f9240e0ca8c208ffb0c4c3d147f590721d1c40047f18b4e16423f4c007001a45f23ecc15b0fab3ae430947d18326082c59683cd16611f362d98f3c8f9323a445592011da51eb6039807510891e8e0c987a30445116e2838443092a116c37947a38afa098c10f47a18a12106c024479b898a1d8e90081588d2f064c74b45e9832a2fbc6108299185d11f606f80b1015e2672124c24920c50d3e24985330a7a063c235834f01ce03a44d689a11352268c4d78507026212cc31e852f0de626c43548e810cb61c14166815b217e01c43cd811d08fe0e821a7c4930a7a11f41a780390bd227243d1863d01be038403887730a1a02c44e145e98072124c29e818f0a0e17a43b1852f00e21aa40708ed3136e24b22f4c63d139a12cc4e2844313f50d3e249818f0bd2141c34b852f0c7a0d3c4dc81310d291a5e3548e811da6047c16289a08bd3124c299818f135a26f44e482c50c7a1a5408f812f0d263a0432e90490312270c04e80b1126a)) (q (ReplayFast.packedGroup 6 0xfc479c83df050623a42da88e509e223042d988ab099e132c3988d051a06328438f857d22aa155c0db882e8e630a041788bf28e3f064c6818d07079a33fa2d9c007001a0fc40b284f10132109c0c981351e720f7c14188e90b6a239418981cd0afa155c41784cf1231109e1418135032a064c9328cf087e3001c09a819307e213c472d83df24aa16ca1f8c165050604d426c81930a060f1c213871f11d2204418485b30aca0f9c1f88731181a1e6c6054731850604d40ca8193050233c467f8f95006a34022d9c5b3050604d40c9822310961c1410682811a0d1c7e1418135032616e41ef881d07e203b4111870510ad109e47d85b911b905961418135000e064c27f838302ca33fc6898281180d059600384ff070604d40c9842707be23041e781650c2716cc59b416589ea151c0b28161248516ce141813503262c241408b2a884f003427a84ff07860a0c09a819307e7340c691828118150a0e14181351c46001c0c984fd09f20e0c1ef8880850704d4711800703260a0c44083f309fe0e0c1ef43f39c460a0c4408135000e064c21382831c46001c4038881111a04d40c988870a060f7c1f883f31ca6088c41e870501d21f5c09a8e230a7206540c98f270c2621dc15c82e1111616cc24f865919f60a6c6844705981e08345844613826a388c29c8193025204b40848055110a1e9c22180731665109e72d83dfa1223444694845718190a0e27787f51c4613ec40384f709de223414185650e3e160a141ce2309f6201c27b887d026a001c0068193039a20f404c856d00f22cd20e6c007001a064c1118313039904d67118547000e00340c981350aca0f7c213820b107a088c14184ef09ee13ec3984283832604d42b283df1c46109c105883d044601c444684d9032a220479c828310fa13c427f808d1f72201c3d3830f0fea0c4c110835904ae098c17c885b111204bc116870e8507064c09a856507be388c213820b107a088c4408071111a0a0c26c83c70ace2224131822105f60c7c189880710f20bc40ad86a30d4e1c143c386130b66222c2ab8555104621ec1b8849d08460e8c0e8890a884f0f7c09a85651c46001c006819309fa13cc27c81b310fa0f0c1c18223107a083c3e843df850609f413f890304fa09fc4834283826a159400681930506109c1ef84fd09e613e428081b30786088c614820b0e2d109e14181350aca388c0c9842709ee2204105883d04460fa41f98d6b1852115c6c14427826a15947118193084e06cc111820b1079109e711887d050604d42b28007001a064c44685670ada222441e8263044608841ae831f0626201c04987f509de396c44084270e6e30a2213c193026a1594711883d044614e40ca80e90fae04b4066805510f60dc46998f6917590a0e14181350aca388c0c9820b107a109c1e384f109fa1fd417283131c5a0884202825704c61642213c1930aca088c711800710fa06cc1e6888d0ace2224131822106261fd42778e5b110230946b884511ad90a0e09a8283084e1d145aa8751850e2c323a2c565041e0f4c8394427850604d42b28547000e00340c981b3084e13bc27d80990e63024c130890f044106ce003800d0326140404c8093064206ca213c283000e0e0c09a8427050e35c41e6891311810a0e09a856509b206540c983c709fa13fc27b842705060a1c6c48d3d04163da438b822300e202341f98d71089e3f544ee87b50e1e204238bc84b01da200a1efc427050e04d42b285390a62064c38b84f71b12360c10583e107be35c4111902a8e2f109c38b82870e6e360a38bc427050e04d42b28007001a360c5aa820b21da41cc1c183d91ae1109e38b81350aca064c617820b0e6216e442582231e72309439b8c29084e0f3427888c08e6f14e4298800d07be132c1e14731985e15940c988e910ae088c79c8730884f151c612820b084d1c5e27784f7001a43b422581350a8e06540c9820b182a30a430582e503fa1b1c36086ff0d563e243bb8fa71d463092213c60b05ca07f452a8fa6839b024c0d9c261044104d671184d9000e00340c981b3029e13ec27f84f50a020e0c1e187370afa160c131820123ce01c40448161026a220444381cd084e1c5c2278c47098a2ffa38bcd9f098a333a213cd891d6a339a0e6c1b309fe388c26c814f09f613d428087370b0608040c9857d04c6479c038808902c204d443e87a7084e001c1c1819511023ee444685b31116155c41181cd03a2032c33a87170e8a155443d4135801a0f0c0038383026a0a1c13f8c2b184a30a45fa84c5089a237209ac00d07861d443fe81351b1209f46264135898a04d23fecbff04fa330a3a8cc4704fa360a09ac8fb11ba231c3de83090c2e109c3c2871907ba113c6178bff22ee0bc4363869d02691cde3e481b309fe13ec00383831c4622040e7c1cf10a246b48ab41cf9b42369c2288c348367388c003800d032606cc39b81cf0ffa1d4448288811236097c11182211e720d741898e510fea13c443e8093122e015c3eb887b01d20dc461a491b9c461ff448288810e6e073c3a8888d036620f4104891b1b962dbc628844f1e72369a48dc881000e16cc445855b1ca6214422b84511b4124163a88737039e388c3fe888d061e06cc0e584d9000e003427b84ef0fea0b9438f883d0132082448d8b6f240205748718e7e8ea31ff439b81cf0ea2) (ReplayFast.packedGroup 6 0x147443b885d01422a54542827f151114760c987770f4506b644b81ad10c1133626687da84570d9c1e8813505c217d41b287df04561e5402287e10aaa3cfa115c367026a17d41b287df04560f4416a82e10e2e17cc2aa851d00821ea4008819302221ee407c87f50b9e14943e2479b8a4a1e6a417c2fd061222d23efc36306ce00e406f835d06ae14942a3879b82f2146417c860c845700e41b383d105b60b841b187d70456011c3d3887b01be1e6c2aa88888f37165c2d9c0af0b210d9e1e882db05c20d9c2d987d70456011c3d3843f10f50d9e16f883505c20b6c16f879b105e0b5443b841907a210fc21e87a7111209441b387a38f4e21fc0ca800d10b602e40d680a1150d0d9e6ea809d06cd1e6e003805b087e01822d9c3d105be0b54170835d06ae16cc43c8399087e10dc21e858d0be60e940da81950f3609ac69f854d1a691e6e00683c1032a1f7c020879b0f561ec43d182f9029634dc1d987bc8fbf00341e08011000e06543f387df0fc60be40a585fd027a22dc3f947a38c4200341e08007032a1e6c3d587b10f460be42fe813d116f0ecc2be8093168121e616f88358b5215822d9c7db0b66010421f87a8905f064c3bb482791463fdc3d447378b521642281c737159910262d4858c87a30b7c16d82d505c2208c2f984090a060f4443c451d8a3a1632281c40905be1f64417440988120b6c16f8823000e0b5417084ad096e018428147d9886210cc2b045038f9600440c981110a062a9c555827f155d10262f982df05c21f2c43c87d90bea0b6c41182d507a30f4429a87cb031e20941ae83570b52164424788351f1a375431e843f02e21e7417c82550922209c3ac908687a320b420c87cb031e20cc286849b0b52164441a8f8d1baa18f421f8437013a1e74415825509221d4c3ae871b0cf61d0c20483d1018d21e616d82df10460b843e582d5104a00440ca81930be621e408888330a061fd426c88b18536221e63c847718f921e62fa81350a3e0d92417c135102f148c1b247f5990231ac13f8c9c8fb310d4218879d008620a23dac29d05322b523d1c7a90f8a1ef413586030f551e6e45b843f0f651e2602287e08e8b2284443826b11611c7e0c9874505361c7c5654745832a064c39bcabd04fa2a72398c55115811c7e13e829b15491c5e02080470f5d185e25084a51171132e411887b100e220402384ca8c270a6414d8bf08b67209402388928adf147c2444503904a03e44194501901620541c2880e89df03ac073881087e7146c1f944d998de31d423b8c70899b1f2c0d687d289971f5c8b588788907064c144442784163b12212c20b0add0fce28e859487d3407c2a88bcf045a35f41f48c93053214646be85471c5e0b941f8c62f0c190fa60ca852502fe43442c643e78bf615f219cc5fb0b190c4e0ca828398ea1544649427b841229ea115c043008221ec2ad8822840b10bc04a41cd81da03ac3e341b3886e42a20b2c25f1ca1023e0478188826b08140b284f909ee06cc0e68583050604d40c9822b04ef341c6968281181d08ae0d981cd001a059487684f7050604d40c9820d108a0f4c1f94205800e00340b284f709f606cc0e68099026a064c30941cd82ca13ec27c84f709de0a0c26c8547039a0c4c2b2857d0f461814038833905f204bc10285870456203c40e880d0766142418491a0845708140b284f909ee0a0c26c830702b61a9435387190f0e1ce446688d70766106c1ed420582ca13ec27c84ef0506136447d881706123d0a0d9c16509f224220b2c135000e064c0b284fd07060f7c102884b0c3206cc111420582ca13f40c98135000e0e0c28083df11822044006820100f202643094165850604d40c98165040a304411582770e2e0f7c79c8483044509de1158205026a064c13b8d2d09060f7a13bc193026a0814115820d166e3ce41ef422b850604d40c982051a120594608827b09b223a44088277045634b4106856d166e230427883e911ba34a469184c50fb108ae13b82010456064c0b28135040a2044684819519f614ec2c184f107ee0f9c46e8d29166e348c3fa84c500e60b9465587b51e5209a406e817118d109de11582830326059409a82051822204407387eb11d2342413d819519f6136442582771a5a185c24185790f0e344c28188c10d4e0fc459b8151079e32ac2668d2287e32044038821d122e056c417812f05e224644554277909608ac2cb82830326001c0b28135040a304440880e70fd6065467d8539001a159411184251ed23ce41ae8ba11a2604b44ee80cd202908ae141819302ca04d41028c11102223a4684827b032a33ec26c88e10456212c13b85650ace088c7b488c100e23ce41f4808d1a2634a469187b51faa1c3a13bc135040a23a4470822b1096064c6848c11050609dc13d8a231442065467d84d91a5a185c2be878909e20fdc3fa82e5123e3be412082971ded08ae0c982010ad215fc69642058506064c09a81650a8e0fc479c83df11d20c2426c881100e216cc097815b0d4e1e1c26585030fea0fdc21385b511ca063431c860505ea185438f88e10aae20bc1618425109608141a985890456218a212c19308491c7e03881930ad2212c04682210f6a095c387822d10c516ce09a828309960fc43fa81930a8e3ce41ef88e90b6a239429c860506720be41ae813b0bed132e2138193026a))) (q (q (ReplayFast.packedGroup 6 0x1db43b7878b1c36189c769815d134e26b4038850286f30124124836502560c8418e811f136201344d18323131e0bec1e383790a22143c4d389ab016612bc4d489630f8a0dc41d7899f0b8e0dec61c43afa0464224058812f1256010c350437986420c7402689a3084601241248365062e2684195811f1362128c0608323131e063417d852f0cc61aa43c58e1d0b8a171c4d5899f016612bc3e28159025e42221a9c423031a04c43d0850b0fb2269c29786a902b601d4058892a84930c8418b831d13420cac02689a3023e26c425180c10646263c0c684fd09e626944d684230a163d9a095c321063a01344d1811f1362128c0248323131e063418b89a10b8609241b284fd09f213cc0954249823e170c1908317063a268419586211362392c31184af0f1e47544b1411f86420c7441e883f0a960c8418e883f107a01247a089b50aae265c060804d13460c8c4c7818d062e268408f85c30be217541b289ab09fa13e42798497025726944d489ad08461d8208fc321062e0c744d0832b0646263c0c6835d05f63dfc2fb86b91356124c25989630f8a143c4d48047059241943a4811f125601c43488ead0fbe1bca060c31d064220f441f86371e8226d2024c321063a01344d18323131e0c5c4d08249134a04ac0248637018104ae299853106420c741ae849d0946125c25289a9136226ac4b185f7090e04ac751845e8093108c1d78505031a146429189ad0092269a124c31d06420c5c4d08323131e01344d182fb078e09241d78505031a1494291851f136a269c4d586370656107482484970e861b9c354879105e6056c2ff826d00fa19943684249863a0c84191898f0a0a01344d1818d06ba10ac124835312c6129429285230a3e26d44d389ab0c6e0e147a4435386460c8418e898f062e268402689a30856063429985050a4a147c79389b51356267c31b832b092e3a2c2ff42498a66015601c8043025a258a026c31d0642187402a8365009a030629289b4809b187402a83650a320bec18e8321062e2684191898f0c3a0134495805506ca0ebc060815b00ea26940388505135a092426483b10c363b6a124c321062e0c744d0832b0e121e4431240c186ca1a7c399878b0d5226844c783af0a0a063428f89ab0a32149429189ad136a269c31b832b1c3a1084263846f0a5d015618e8321009a24ac30e8323131e0c5c4d082fb06aa14cc24984b7097221e44d88963059a030404e80551d52047c03880750d26269432e80c9135e15d41d384028183015c0ac86a30d22046c07a818a80af04bc3f24055863a0c8425c8963096e26c4166863b095626ac191898f10f2124c299818d062e268417d8355013a015405f80c100ae0564769812f135a061c07a86790a1e216a02bc6a71c360d4c37883290a1a266c05b89a680ab12e44b18041132e21e40ae86a50cba3afc2ac89ae809b0c8c190831d131e063418b89a105f60d7c1aa805512c601342998493096e21e44d8863b059a015c01c80e101be01c40ae86a7015e266c194824906a626bc1228559132d015e166863b0d2a3aa409780710fca0384057818700ae266c07a899706520914738404d863a0c8402a89630c3a0c8c4c7831705f60d7c1b2804d01c200e402b8997059211641bc87c488b326844c783af0d2a126c28f89aa875f04c443f437986be0134070861d08d20de4751404d8c3a0d9418e832100aa258c191898f05f601c41d78039009a015c066899705921d244d4845900ce38fc04c445986420c7417d8323131e0c5c4d083550fca056c35186910a3e060c4d580f5093604721d7c31d064201541af80df08b220f436483ae88b318741b2806500e20c7419089630646263c17d8005013239944d487c509420574351872d0a3e26ac1d7836f08b2110c43fc519135901561ae84b900aa04b243cc4b109721f12430c41307fd107e190831d0646263c41e883f09c2107c4d6485b8bf626d241ac53d0a76118a3f2c131135a14640c447df86420c7420c8423085226944d784fd0aea3e1c20147d988461bc470d815b00e201d406e892a8f8b1f144b180e913511f1607680e712d51e6e2db837101da30da3c4c33703151d5e29281868e2f005c0328ea5063e024a35cc4bb05c217da2ffc5cf1c39020628680808beb063c25387428bdf17647bf40c9885a03222c2c5551a3608345974555841608245b2451d858a2432281c42f1ca90b1e16385ee883f17fc2a543d18b4616321b3cef3210a0eec18a42d587ca40f2129c435016906b60d68523035a04d416f85f50fb20d92115c7170f121e520ebc29d1c9d06b61158367026a001c0c982df05b60b5417085f50be60d943cd81ad04a6155403081d70eee21da129c3670bea1f120ebc51d1f222ac20d6c22b07a2001c0ca819305be0b6c16a82e1057206b443b88970a0601842aa88a304a6107c0eb86b90eae167a0d6c1ad06ce04d42fa83650be608ac00382df05c20d8c2c280610aaa1f1609a8f3f06c91e8e0088007001a1f923cdc0110a3e04422c2c19501be2b343da8584835b0d9c09a85f506ca17cc11583d1000e06540c982df05b60b54170805b035a2b3428188770f461ed46ea858582fa2aa20d6c367026a17d41b2854706ba0d5c3cd81ac8a3b06543da829f15c506b61e882d51baa161416a83d11baa06b417082df000e016c115819305b6) (ReplayFast.packedGroup 6 0xc144e84675861a0c244d4466388ee2fb209cc13923563b3232dc307058a1a52272c5b901da1d1a271c4e30cb6139427389928cb7138c4c884ed13a9138e27184e909d62652320c2f50c0d18de1b680b1082d188e0578fec89fb13f4311462584fa0a1c63f428b863a0a2a311c57507f1184e0038e53032a064c02384691171147607380e9110112863098be48273128428e40558846138c02a40458c6e390a020c041027224f2020c04500822632310cc2b185e1134612461d981a313413f8c2a8c132cdc8d48b5485170b6c14545ff8faa04a22f6c4ab095a42aa2eac5350a7a122a163c24d058d168604990930129167e079814f20da05322a0c60f1c0237c42d886290276181c25f82e51c72111a206c40d078114c629180b7220514be0108fdc8a3701a41f283c28a1f01a416a40ff831e00cc23c86490ef603fa285d0290449141670f859504ba47ca264cab7079a2ae2224c4c50e26380c22444c78a9a2bca04bc0970b061cac3bc449d9dce037c21d858089370194362449586da3a420f4c1e9034912065e08bc501462ef223ec53d1c8d02160f28084872f0e5c22183b888df09f448a42f385fa09ac37686e505e511a67dc81d107bd117625c84b50a7a14e472983fa86230c447cc4459896e17da214c51b1ebd107e2e685be820b064c85a854a81930f941a440ad84da46c49074085838a0dac1d4801b1f0e3a8c082805f087611d405680850191100e1e78de8875f0fd475143a386aa0d7c11f439f84fe0824781438180c23f6c1c0437d87c60d221bdc78902990de61e38f0e86a7346413f8db6869f1354787862923890d2e1a2875686731de40b584f50c110cae13382d105210b1e76780730a810ace7aa821e84ab18a42c74081883a0202129c5b7058d0926058821883af1684022875e82bb38743c9822e825b142c19785c7025738747ba85ec825313b4187815a823f03a427381568193096c06e40c18c26075c5f140bb8afa41f42c040b58856129402182c501ce19da059c4911d820322055c5610aba096402bc2df0521015624e837108b9014e1d38e5280930c8418e832306ba263c0c68049083214f405989a909ce047c02a892b088210fc21a843b135e268c4d389a50c7a0dc402987c5025204b40ae80390e761c1c1d1405386420c740248055125602cc4d4843b088226bc31e843506aa0bec1ae831713420c8c4c7811f09ce14d420c853b031a014c29786a902b23b4c0978057135a02ac1e084d680a70c8418e804900aa24ac21a805280ab0d5417d8323063a0c8418b89a1009202cc060898f1352139c20c80b500ae0564352875900aa26bc12a859e80ab0bec1918321063a02cc18b804901820d544d0835d00aa10cc02940b586aa0bec1ae8323063a0c8418b89a1009202cc0608055131e027405a8053934e14442848053136902d62178433134a26bc03a86411da101564c7811f1352139c29e80b5025a258c02a863d13b226bc021843d1345015629e8419031a1dcc29780750d5226940ac843700ae268c04e8055069502d64c789a909ce10640c68039017626bc31e873b0a5e197435480c9016a056205dc0bb1352263c21e843913460df44d2809706e201d458740c181760d5417d835d1342263c08f89a909ce14f420c818d0f8a04a40968039025626bc21e84330872268c1be89a7134a025c1b8815d00ea2794060852e82571f141ae853d025a00e409480f506aa0bec4d0811f1352139c20c818d0c7a04ac03a89a5086e10bc4d189a702ba198c39d872f0e0e04244d58385073e113c240415d8a1a04244d5412b84aa18f44d484e70a6a106429d818d0182032c29786751c36056c097813100ae26b408489ab09ae143420689a6823f26a4250849512c604ac4d540c18d5219f40ad80c5016b027402b40b3906a012620f804880a717ec4d6404d8be20d92024c31d0642013402480c1023e014c27983650926268c4d784290646263c0c68317134217ec4da832b0aba12b44d5850f1ecd014e0298321063a26b40598321063a01344d1811f135e10a402480c10646263c18b89a106ba0bec1af836509fa13e44d289a906e212741a989b50b16266c85b875d0d4e1ba476983a30f8a00e409640b386420c5c18e832300a61014026811f05f60d7c1aa80b3016a12ec2ae40b5935226844c789ad0262268c4d7842912c61f141a78ed313561a9425687591362124485b86a1125600e423e40b386420c7402689a3023e26bc21480490646263c18b82fb06be0d5405980b480a70c8418e804d1346047c4d7842900920304191898f062e268417d835f06aa269c19c89ad00a613e40598365016b26ac25a834f12c5014e4d4849d0852063409885090e8614bc3ae86a91ba61244769815b132e24ac3e2807100a602d2095c1091d8d047e190831d023e26d4190831d107a20fc7a0411f86420c7408f89b100920c5c4d0832b04920d9409580b3096a26ac4b1850f0b8a38747ba90b082570d7c190831d06f22694024824906ca04ac18b89a1065601344d1811f1362128c0608323131e063441e883f06ba0d540ae89ab097a143c2e28e6b1c3a1074215878f134e24ac32d85ed05820b2c4cf899700a6094c06f82b300ca021c4fc415d86420c742ba831713420c8c4c7835d05f60d5425789630f8a05742e3899f021e0aca0aec32b2162)) (q (ReplayFast.packedGroup 6 0x16ce1b181f301c11346003801105ae0b440888547035a178c0e5819306ba0d8c110835703660654006809109a2148c0c585c500ee16cc29a8b5716722d2458e8b1905320d1a2e2c13510c11346006800703260d741b1822101220d5c0d981350b8a0ffc1e28ebd09a2061a2e2c00d000e064c1ae8363044202442a381ad0bc6065403b85b30a6a2d242a88b688b67064c1a5812f0f4215ae3c984098d8a18243a88b2a836715ac21981b3081116761ae83570a8e181c302814b05f115ae0d9856a870b0e143f343dd8ada1de203bc07707ba21122ccc19308ed15b62a3813f027a18322b5c1950b1e16342078341086208fc12c85608a6b14d439588f08acf09f47b245358b8a23d42e3889c836718a40d9450d859a1ba21c2c1930fde1f841c287ce89bf0044003800d0da5127e401883d01ce1f3a1eec07707ba200a1f3c20b166501de03b807307cd01de3cc8077101911de382820904162c5222fc7a904d61eaa1edc547027e0f6a1f3c7b107bb1eb403c879e87671e7c02187ce861b0554094891c849f064c4198821105a0e1441441b38b520d143bd81ad06c606540d9809d07cd06ce3bd81ad061a23f4127835d06c615242a381930366215411082b30aca01c47fb41b38ef606b418688fd049e0ecc0d988ca876701dc2b58ff6861b1dec12783b30eba19ec186845f013a127c3c4840f078e1d640c881ad0e0e0d142d9835d06c614f420c8007001a11dc26f8071012a3afc10088d507ba143438e44df878e064409a81930176087c30f879109d21cec286884911aa01dc75f449f86ba0d8c0c988ed1d7e01c403b821f109d11de09a8499093e118c46c445f868a1dec0d68363032a0f9e11f859108621572186c3b30eba093c0c8877b035a1c1c1ae83630a7a106409a8193061a0f9c42288c5044212642be85fb118e141c3a184db08c623021f3c1ad03650c363aa8e87068a16cc3bd81ad06ba06cc18643db827a182a186c201026a001c00688c9012a160430f88cd0ad20c3439c8615101a137c84588c68767093c1d9849111d90ece127877b09320ecc24881ad036623221d9c24f0ef606b438383450b660d741b18419026a001c0ca800d078e0ecc1f38201049a01dc1ed80950b021e1430f865d0ada031c7468b45013a08b411f886c87cf0f1c1ae8363026a064c1ee8e8d0ace1594110861f10ad0f761ae83630326214c47c83e704410f6e1e38135000e00340c9820100ee02542c0861f0ada3a3459a88ff040e13a430a43b3878e064420c8135000e00340c984bf0a0e137483c873b0e320ecc1008077012a16042c2861f08ee15b41b783dc876704d40c983b30aca088430f88530ace215a1d9c4dd0a7a106409a85490a8e3a3442982b300e20f741ed836f0766117c46a88e108620dc445d424f8ef60d1429a85b306ba0d8c29e84190a92151c0c987b90f7e093c3cf8221056615941f7857d0f6217ec3de850709ba16743ae85988b3b06b43e08707083217d43ca82dd0ead093e0d687c10f7e0d7420c81350402093c3e287c30c3e15942c0859d085e10dc3a985910f661ebc38d8dd5013a02023e2c1930ad20c3478c87551d0e18442da828f0f4d16ce22085b288ef01dc3e88476870b0e142c2431381f20c4a3c7c03b158d1cde2d4855f0aba096421887368ef716a429e85f71f1a157c3bd843104b216422d9c4350b661e3a3d0c011001a17f42fd814c8f2316040c988ff0f8623343c888568f27223443e883d200e201a179c32705e51e4603b856b0b0a11de5b8847716d51e3e0ca84350ee616423b1c297212d1c763b184dd0e391e26207800d017211042c840d3881e003411a80d301711dee2d481950326157c2ae83ab03e91dce12d823e8cc706542a784d88887151c25d85e3032a136400384b51ca6064c2218c8118d6326c64586631c46113c13e88808887001c25a8e53006215446dc8d9b1afa03ec14c8db3112622641b884431bdd136626c87731aaa11e46b0477388f611fc6a7476f85360a7c4434313832a136445883128edb31fc14d8c9c8c57326c14d8c7c8c4b001c0c984b300a6198c14786791102189433e404d826a151c315804d0bc51d8625c90008ebf18a415847578ac610f42af47498aee157a3a3c62517c91cce399827d04fe3102399d22118111cbe0c9861d0d22064c396c27d0c390fb61f6837e8b8b17142e688a88e5724042e788a48e1315dc2c7456d8ad615b447f427783261f2413b47078c7a18ec47e47038a320cdc0a581888a2f182c28b860688b7136c22d46f38a7214f41fd46f188f60a7c44e46ed89e2145472046e9a162129c759811a872f3cec13742ab8caa1c0c38a839721e10a9615582a505211b9e57f820d173d1b96178827f1e7637ca18ac3e3062a12c41c146c58c120a0413f8b088d533a6473c46a79d463e1c1d4852d20ee07bc046806380c60b647ed46a598de064c352854d1c7a31d20a0c069003a064c0a080148d4b31cc1b58c6d18e246d463746659c6e0f4c05e870d0cca3ed2351c065019a43ea350d15d1d0639fa34ac1ef07521aba349c0290ca1083e10783d31e691a4669482811a09198e5f4866317e119e633c8bef1912113c64c46798cf22fb422b8c848cfb31a4630828117c119e6228844d17cd19de058818a86070c0c4d982ff139d0c0e18683090606268233ac675138e) (ReplayFast.packedGroup 6 0x6440c7404d8ada093c1ed813d027e01140d98135024a0d940c980df02e2098425e828b0099098625980f98b0e1572026c1b3026a04941b284bd02de01c42c38195068a014c15780b1013a0a4412081b3026a04941b2804d0c3e159441380f91fee090c0c7c18f0f2903e647687f701f21892121c63d0b363fdc3ac87a7210e1eaa06fc0530022086483d827702210116029846902ee0114040c519052101161af805308d206cc09a812506ca011425b84bb0486064c75e817701be093c3d082610446283c7288007001a12cc72983f9012602bc0388e3b05f606540b882af013a04bc02683f105921474186869f0e36020444e88f311b222142dc85e881030eb444b808111250b2640a83ad1011098600384b70966394c25d800d220e1bcc2be855700c203842c480b88487090c127c32307b5090e17a80df03261e84147832481bf001c0d98135024a0d9402284b70966394c25d846902ee3af40c9856d14360a2c06f835f06420c5c30d83f90486155c2c64243800e003404c83850326018412780e10592184c03b87770995037e00381b3026a04941b284b70966394c029829101be126c37982430b5e1602121c1350c3d037e006826104ae02e2022c05301be01142c6812b8a8e15dc13186430c0d01160ca846902ee014c0b882af01be14d40d98135024a0d94249804511e2227447a88d105820cbc288812a808b11a406f805302ee011428c85470c860a4403cc61b0c0d011606f856d032a11a40bb805302e20abc75e812f036604d40928365000e01141fc83ff09361fa47288a60808b06542a385e309b214d42498007001a026429284ef00ee02bc0228855103601e44654045800e003404c819509b213bc249863b0582011442488031076211442c8511031a0cb420d84eb1cd501160c98585008a140425c83130f8d01160c6830b00f222fc42f88cf0a220cb412180448a4b229444b88a91012210444a863b0a22106c37040df83260a3c06f45058ede13be58e829916ad11fe43888b303ee215206fc47f024a06cc09a836501be12e42ae40df88d204940bb819500a605c4157850507b606cc09a836501be07362a385e3039911fe029846902ee04942a3819502e20abc2f1850507b614643218291064a06cc09a83650326162423f82231bc605942b18127096207360e684ee88ff162450c41cd88fe073228cc00d046a3f12282c1350f420c8c148861f046a1fc2234c1b3026a04941b284690432141408383e88a0b11a410c834500a600440ca875f022111a62a3819508d214142f344e589a214743eb4469836604d4092836500a609dc1f4910f03150fa600881111d3612ec8004277832a3e3a092c0530366151c0ca800d0a66148c28c852504ee0f143028337062e0be409e8e5d02f205d415785e7024a17dc29a41258b1a04d4003800d04d215dc048812500ee15d41ff4125832a0fa45a44053836604d40ca835706c6014c092846909721392234c053035a0b742b1412580a60d741ab81b3026a3dbc13b8365024a061a029c46906ba0d5c0088f6f04ee01640d68fc300a5145e0ca8fb91156212c0fb886289cb16cc1b24469835a11a4862805289431f5c3f587c709ca1fea234c053035a04d400382d105ae11a42ce856d0a6a03ac730846506fe15d42ae40eb802204442a385e3039a03ac3fc87d70fd61f6c2db84d10bd103ae25088a510ee22642db80eb18a912860ca819301f231d425087f50a3a201a0e6c011022223c444e88d9110a16dc0e685e888d3004416881110a8e06b42f182d7036604d4292836508d212c4277847f11e2227446c88850b6e03ac2f4447f8626229443b88990b6e03ac6208bef08fe3152277c0110222151c2f181950fde1fe43eb87eb0fb613642db85cd1b7e373c23c876c88d306b48558052875b065426c81930ede03e46498c6b1902159c250405380a60d7409a83ad0c3e0f6a1f8c7ef099a13621d6c35d026a05aa06fc4b10ab9014e1ae813500a6187c2ce405381be014c2c381ad0abd0b8e3fb87cf0ad21fea13bc5470a320fc206fc35d01be3dbc17182cf00a6064c1b18221035a0ae40d981350a8e187c28b83650926158c1d683a7096209dc181c88b100e2234181888109ce1f3213bc35d026a187c0c983630442065413b882f0eee13b423483df04162082276c1ad0572204447488e509da16d479e44d1839a13bc3f540df835a404c0d98135035a0b8c26883651d7a04bc00382cf00a6064c1ae836304420d5c0ca800d056a05c411f85950f42158c1d683a701be3d141fc80770ad513462a381950a4a05d42ef82b485c7014c0c981ad051e0b8a029c35700220b4408884d100a6148c33b405386ba0d8c1ab8547032a014c28c85250c1a0be42d9c179047e4082029c00703260d741b18221001a06cc00882d709a216cc04c83c705a204442a381ad0bc6072c1ab813506ca01642498ebd07f2014c1d3844b0aba38d42cb85c70cf609dc2e2854d0e6517161688609032a1d1c2e280a31a6d171614f85c48c1306540c9867d0c1233c43788d048c13064c33e81950e5e18243788c028cf7065444288770ede1362304c19503261a4433e82810de233ea2e3c1930b8e347c69590cb18d5171e2e382770beb082c39f45c7907a3d941058dbc8b8b0b5c16881ad0572229442088771012229c2da820b0e99))))) (q (q (q (ReplayFast.packedGroup 6 0x52c3f9812d0ffe1e8407c85b50ff50a260ca819300861e643d380e704ee09845858209180509de0c98b0d04123012130c29905361432124c7db0f52202443b80e70eb507361218231094618ec0c781cd0f2a1f1c21580ca848706540c98abd041229da118c193157e082453c41cd85320a6c8eb4191800e01740ca819310822154421849f107a1f3c1d98a9b153a2a7c13f82990cbd01d6003805d031e064c41b882510521f2c3ce88010c760b34021842b0196208403a822281970654185824d00e6032c53b876314f101d62b285770af220e441584e9061e1ce403a90a082df037c833412b83261f0440d807500e6232c4478854824b157406fc045026a18fc28f84ab06ca10f42c880450a3e04d4255836501be04940b881730322065439b823e824b04ac0e680450a3e04d42558365087a0644006863f086e151c0c981251ede182c3069043017202ec30f41258a3e04d4255836506be0d740928e510ead05a609a8169049e05ba095c1cd1c46011406f8109026a147c2558365086e10f409585fb0afa08c409f81688463064c111800d026a18fc1e0800700ee39841c1810f0b322c4c5878b15079a21120e6c045001a04d428f84ab06ca10dc21e8007012607342be83dd000e0034022851f026a12ac1b28437012a073421e857d0aca01c40c8870701be04240c784190c7e0d142fd82310312027412182611fee23f43fb88d504922322130c18f0f821e543d987b10493129c284871c84871ef47fb88f884630d140ca8171217a16420e6c007001a011428f813509560d9421b809501260c7c21e863f0326088412b8590836706b42f78044832306b402285ef0257011428f813509560d9421e863f0b19049625583ab06c9043e26884e5100d037e022851f0956037c24740f98ff617fc3e340df808a147c09a80de80b3011428f8135032a043c15a805901bf12ac367836480b301140878195056a0cf415782d10bba158a029c135000e444c1f6861e808b04d40ca81b300a604941b280590976011419e85f1056101160228125026a151c008808f02220d2c8ee80f90826478a02cc053202609dc02281b3026a04941b2801103260a3c06f84b909623a6c02c834b23ba0d5419c81cc81bf014c8098277008a06cc09a812506ca037c1f480f98696443c0c340df808a049409a854701be03e4303860b2086104c26b40f980a6404c13b8045036604d4092836500220cdc8ee900100b1037e022877901be0cdc88f40df80a6404c13b81b3026a04941b280f9097a400406f40f9808a06cc09a812506ca151c0088007096a1194088837f06961bb430640eb8e6635ec7658d008183239440d87c110aa139c767404d8072011c02188230f4e09947284045808a15b41a28053009a0c7c148825f07b615dc0d98135024a0d9406084b70ac10306022856d068a014c026831f0522097c3a483da808b01340d98135024a0d9402980110326030402284b7096238ec07c901304ee044407582190a6903e60d98135024a0d9402284b1096e014c0268193018238ec0b880f881db05942b140458182013402281b3026a0494029854700220654076817302e2044485e841705623c3c26a862904aa15e47d140ed809a014c0608007008a08c4058805d02ca15842c3812a818306cc09a812506ca12e425d819101d901360d98135024a0d9402680c1032312ec3b040c18022049402681b302e604d41b28053032a044481782b0809b01340d98135024a0d940c980c1097212dc258828f01f30654029823102ee0abc0e640c1832a014c026823102ee0abc7108243001a001c0268045046202c404881b3026a04941b280530022064c13b80f90966394c124814d05ea0a240608077145a1bca060c00700ba0034048819503220984074867b09a203045864249800e06cc09a812506ca01140268231016203e42598e5300a609dc121805d001a02440ca84d507f601dc0c882610492397c074c8091082224c44c87a9085603a42738043058d09262a68b1a8463011409281b30022003420b84d506f503e607c8a1b00a609dc29a8243036604d40928365097a112c0268045000e00340c9809100ba0924144826105920a2c6358c8104622fc2145c28b053d0b263e387cf00e61e5214fc19515aa1544577428b822a313c8658c4284c3064458e8a81022a2c62124c1350022001c00682f50c360534232850306fd03e607c8044848701340d98135024a0d9425d80ed81be014c2a381951c9618b415785e281bf06cc09a812506ca12d425d8e2300a609dc13088f1113a205446c888501da16dc2f4404d808a06cc09a812506ca014c2a38007032a15b409e83db049e0d141488241009a12ec25c84b50906394c30f856501be0abc0c582490bc6027405b8a2d0b0e160422e80710a2e0a2c14f8443113a236447689f504850a7e0c9867b0c120a7c378861d050e11bc44c428b8a8e06cc09a812506ca12ec0ca834500a60abc2f18007097212d4729867911b20986331844281bf05c420b920502dd01362b6813d027e037c0d98135024a0d9402684b1096e15b41a28053049e0a44120813d027e01142a3819502e202c405b82af0bc6161c23f87070f460984189884f115e07dc4334261913a2104448885d114622843d4889905fe0ca428384db085a1bd20c8c1950fde1f6c28284d8831f) (q (ReplayFast.packedGroup 6 0x10c1a280770b21020e021804d0a8e183419b80770b29020606e80db04ca416a03bc1950ee5014e02680450a3e151c0c49043066e1832026c045009a014c25784ab141e01dc25681350ac63edc1ae85ed0c3d01de022804d095a12bc2558053141e3fcc0c98045009a12a4256828f010212bc255851f00ee0d14003853d1ebe124c02180af026a0d7415c808301ea05c40b582f9021e0c0c41784ed07be188413f84de8107011403b862909190206022804d0086014c0678193010217b41104081808a013425784ad00a612ac507835d1fe5014e022804d0326014c2f6822280a7011402684a9095a020428f80770956001c29e8f5f095e010c0588135001a064c029828f02d2043c1928603078a471c2c1847720e6210c425885510061e6c41e4053808a013425484ad0102147c25580070a7a3d7c257849300b206540418e2300a603043e7884110ae212c42a8803107a0afc2da8fb905361962060c045009a12a428f800700ee0d1404084af0106388c0878043026a064c23b857f04d23ab414880b583e6416a03ac0751079020e09a83db02d9014e71180528103011428f804d00ee0d1402180b10956001c29e8f5f095e12a404180b501820204191831d00a7043c02940c183260c8450840b58106010c0588077068a02d418e8080816b010c058800d00ee17ec1e285fd008a147c02684ab000e14f47af84af095a12a4057805902d21d1408787a1069603d424285910aee145c05a829b114a1f6c43b88990b6e197a041c043008a0134255851f000e14f47af81350162003403b85fb078a17f425784a9092602bc02c819306c60d740708a110072416c16b81690a2e043c3d0805306961d1407a84850f4604643478e1b01060a6c05acc0118921314627408390123b4c4484077808602c4057859480eb1f3c42b81391095014e13b86211095013602180af008a147c09a878906c9011e008800d0522190c127814c80870164022851f0a8e010c08484af008e43f42474047808a010c0848e688087010c06f80450a3e04d40238323009a15b4039861f00a617b41b24073895a17642b740538b5a1572026c0430ef2011e02180df07b6001c02e8045026a151c0ca819302d644641af835d0099010e06f800700ba011428f8135001a064c02180930122011c1318579087208841b2835d095a03b2023c04704be1582021c193051e010a023c007008d010e0218073000e037c023c05d032a064c2ae81ad02cd010e00380df008a147c09a804309520d9421c84608087011c029820100b2037c07482bf000e043c13b807300ba04d42a381950326010c1aa8357066e0d140fa86070c3e15d403b86c50995010e0878053008a147c09a804306ca16942cc40438086011428f818701ea014c100804700b2037c07484ad20ce043c15f861702361a3c70d82010182001c13b8e5300ba06540c982610cbe2a746018c19182e307413f829280e7010c06f80450a3e04d40068359031201cc133825d017210cc1b284ad0ac501ce02180450a3e0d640c480df026a157425680d306c9014e06f807300a6097c131856080e7011c06f800700ba016442088430f3e0ecc2528e23100606540c9849f107a2a7454f8a9b13b20c1c14b826b20ca1932029c0df000e017402285490a8e06540c982230566247c1ae861b009b07d430385ef0ac5011e02180df000e01740c78059008a147c2a48547032a064c3ed87e10f2a1f1c02387cf0446159402687d705760c1c02982b3123e0d7430d87dd03ea1fec19387cb0c721ce41288fd280a7090412f825704c61f2c26681d70fed01360c983190d2e087a023c7e10f2a10ac3e3800700ba063c039804d00a61f2c11582bd008d014e0ca819305ae1a5c0fa404d8f2a1f1c039824d04021f84215800700ba063c3eb812504561f2c0268e5106ae0d740d681891ede1fe404e87dd0c76031c32e9086809b0d7c12c8f6f0f45010e06f800700ba0164022851f026a06540c9812f00ea06b425683651c46010c3ed87950f8e1f5c15d8307009a08041268073024a08ac3e5855703ea09643fb835f0fa618f419687691c2e043c02982e2809b037c03a8e230099010e06f80751c46011402c8043009b06cc50d81ad000e0174026857702ca1582026c00700ba064c421883d07661dda021c51f026a12b41b28419035a001c02e818f008621ec43b88070f4e013415f8073008f275c0654043835a04bc003805d008e010c40580730f5d010e28f8135095a0d941008077085e10e418282c50832063c12484a5016a010c039823104861c7c4078819052e0a6c2ec8083103d02d6182812f0f321efc3d980e70c7a09dc22f814b0f7a13842848e4902b1011e18282c5000e01740ca819301f20924092804700861e743cc81f501ce090405a4125832608c453a827d14e503e618282c5032a224c40587af01ce093405ac9df04ee2c2c14b876880eb04bc06f800700ba01642a48547032a04940b780751f6e099c1ae82d70566064405a88bd0fc2224c40587af10f601cc073827704c22c2a05ac05901be04bc092816f00ea001c02e8fb705ae151c2a4826706ba0acc0c880f90ff21f0440d812b1116093405a40f980b2037c003805d025e04940b780751f6e0ae416b85470a92099c1ae82b3032209240c7863b09460734144879505921f5c12682f30fba) (ReplayFast.packedGroup 6 0xe0415e8cb087030be41c08cb9089a08ac659438185f232da1bdc02705d90dc6104814280c30ea4030430984fe113470242f986120be2003c00709290d9e00390a686b7001c4fc4359800e19c21aac0070cd10146003805081ef001c07b434f800e3c8a19cc0070bf10cde0038dd88663001c6f54327800e38aa192c0071d250c7e0038eb68627001c737430d800e1b2200ac00700290c2e003854a80b31bfc02c43098aa232fc66c827f036a0c1e0db81bd1d2906d66f081b51ea10c1665f907119b10c0e5178e7285ff0f3402c86ff0e263e9c1b99011076e114c22a841d0a12384a17dc20b045a484c7058f8885f315446524269805e09a2179c27d17f10b8e9278f7b21550b360038f768593072c100924f0ba61bda163c3cd0cc10b162a68ca48583154466a42bf8a9a3352159c2b319b6154465d42b38a9e153465942939fda0442145c2bf05660a4c66e8cc905163384669904503b62adc8b2915918b50ace15982bf85160af600385ea81df03bc39042b3994e0a4c664828b057a337c67082bf18b60ab415942bf99a6337423c90f719810af614982bd0396338466981e5156e1a845fd42bd852633748b28c5b19c2113466990f90732493a159d00505250a2e1458ce2853f072c14b40d1a49e03448624297a49e431406881c680c3006c030812302150a4e1498cb483670e6c0d942938aa2334a145c54d19a5061600381848513432402e41dd81aa077402d40478a26011a143c27d225509de5c9840719c509d62a88d0082630f4c106819b0d621934335871300fe04c41db4269880e454203dc0bd00f5099610d86f682eb05d41b242638c1e15f2070c4311ced021e00f806906cd012e132843b010e012c07042258f2e0c6411240ad85020a64056426184c22dac1048d2684c308341f340498092187a12dc06d0819096622882810e4d094e2a78bda84a30d6c85e424f9fea1b02126c27d239107ce2f981f32189059e6ef8166849308243598ef08487033438b424180da08c61f18315210a0e0c72d8462845747448a941298e723ae4094410b9ca6042c1bf405784be015a10fc019034907d6131858e83af075c2a8827483af2d242a68b3e839b183c3c641b3889a14fa0d7c5a70b1d06b614d90da832b00b401a8b02820711e40814193800e38f20c8c5bf064e0436160810c831f16fc2dd83090c290626155837121e1061e1c483b4830b005c24a416f889e131480b416d8a3e04240c3408d811a3f020b5c4ab091505a610081ae82cf09ec76a908e82cb186c2bf415d8016383403a89db21da12c4208836482b340840c241579cfe3c847954155895e283a0a0c023232104e61f28f0e826b457c8f0412d81c6331a095c4c523c104962288287041639e405786b10d5a1a146eb80f3026207f2029c29900a5047e172811b897e41ea08cc02b1ea1043e1058f0481f300ac32a864f1ea21ca434191f081db0f1c89840e98b56157a06fc00b0221037619e8ff881b7095c12d913c81b30cc40ae40d380360e02067c5b1069d032e15f868c818f039c32d40c181ea3562057c4510d51022e1b681408107148c31b4081887213f203bc0131e6101d600f887280e7088c12f8f9680b3082c35886c70336067c0fe81fb0586091413f828506521b8a029c29d1a9501362f385e1227e175428f8047895a0d92022c54d1a95010e373820904162c12008c2f11c2100362198594800f011c0218007026a011428f804d001a020429e89fd1c3e1222006c047009a004402180450a3e04d4003800d00ea0d9421d8059013204fc0294059808e010c022804d00a6010c022851f026a01d41b280d9002201642a3848b091205cc03985fb064217840d6829080e7011403a851f008604d41b2843f0882286c039855c80eb01c4008804d00b2011428f81350a8e001c006853d092612a425684af0956394c041812f027e022c07a817300ea02643b5803920b6150c08780770f42138c05781190fc61fe43e387d70fd61e6c3f040af8d1e3ac470d877502ae201c40d8253102101de021804d00ee011c2ca40758a8e011402c804d095a022c0388043011a01d2045c48d0432178203ac011010604fc02284af0952064c00384ab1ca6011c75e81350a7a0fe4147810f0aca04bc2568493009a010c07a808b1dce13f401c84a102321a3c7438e1b00e9022e021804d010605cc03b80470b21020e0228047009a010c029c623222d011e02680110e06010c022851f026a151c003800d086a020402386230312410c1aa860702d61bb43848098808f04d4022851f0086013421a83650022135423e4011809a010c022851f026a011c21a863f06ca12b402980111dce1572029c007026a011428f8043009a011c21a808106ca022c856847c8023001c09a80450a3e010c0268047086a020406a808300a60044006814d062e105c1e1909f1c69020e0038135008a147c021804d008e10d404083650952014c2a384af092618fc2148195001a286c30583db0b16190c711810f082e161c1e1909f011a020c7dc88510ca608b45be90cd16f1020e33a84ed110102061b284af010101d671184a1021e01d4041867502aa2042041c19307be047c1038807103a206c2db8610808f01340418043068a011477180530a3e04d400380af1dce09a482d81f3008d02c6310845108ae35b2057c083009a))) (q (q (ReplayFast.packedGroup 6 0x49247b4412b805a35d486f8db0800300040958195057a094a0cac12b000200b46bb86510db236dc1a984671bc20dec64681cb00c22ba2095c12b00020dac0c990e481db112c076412b800202a41b58195005a193c70091470db20dac0c9915508963e1c18b812b184e174413f837b15dd06568a386d9032636cc6ba85d11b6100060008d9500022eec00080a9005a193c7008d931b3204ac6194057a49e015c855416f85da0e82000c0a9000200b40ca8bc717922dec1e7816e800302a4000867f048209e417d8b631b5a482c6db42fb898a113c5b08df905e709f46ba42799876131461e42418c9e38041208279058309f40da42799876274c61e4241848200b40ca8bc717922dec1e7906a848335d45a68d77184e0f3c8b941ad869e34aa054c0a9035a07462a88d18835b06b451681d0835b06b405482c083a302a489780a9035a074416092050aa2487c6da41d1815244bc054836d08e2153c0c98b6c81f715446bb40a98aa20bcc2a88241145a02a41208f0f07ca48140e880fb1b2e35a4641820b053211ca07dd205081a03ec5c2921f191d0746054824106da0cc478783e5078e48140e88bbb15ca0bec6cb41d1877607442068279089a3a821ddca8d243e2baa120c0a907ba090203ac01f077601d21eec0c906fd09062a88241198e02a41ee80690482104c1fd8cd887bb0904054855100d2104466340a98aa202a4179c54f07e102a6054855104820bcc2a782bd19b50bce17980a9945a02a2179c5510152090466383e719b1050e03692628153154405483dd04820bcc78783e3028616147b48b0282873c3c1f1806f06da16140a1841908e22e1414c8f05179910660718014828711c40a18a8c87bb02a41ee8f0f07c616141e243dd848232fa054c24107ba331c75e840501522eea1eec3dd08323af47878405078e02a4581820901522dec227827d1d0902a6016822d0151106612082f385e6106a1eec24108320f7220dcb23171e00b48e4441980de32fa1eecd69184e113c1ee8bae882310440168b8e882319547858fe5089e2ffa1eed2171fc909061ee8411019209021eec551083109062a883dd082206b420c82411582009c6fd82bd1a3d090600d82410b0a1ccc75a441987ba0bc4208806d035a1064075826e88333434604844f23d510462a883dd035a2e6c8a382f11c1d0fc61b683e98326347a1eec551035a3402182c54d1ae50b160c98d7284b70db41f180ba835b15440d6415d87ca096c0ae42bf84fe0dea14bc027151906b61a781ac84f336ec10583e8835b06b414b83f107ba0c1413c8411058a09fc534837b057d10460648d6884f30c140348278860b0c1420682c506ff007c1f289db215a0eec1bf440d9af2082c1e2430580d2039478583050ca90fee22690ce860b009c18243f186da0fb6185909f07d614a20d6c34f03590fa67b48bcc835b0a5c0d6858507ba0fa4782829b188604946de43e99af2049461343e780da09e6226827887bb36fc6bd8dbb05363bf21e2cf69175d06b61b6830b035a0f0603685a3082618020d6c36d052e02ec1e383e307822eec6cd81ad1ad10f0692d83c1089a0f1488540bb8b4602ec19c43c58db6485c2e88bce878336fc0d68bcc871311446cc4381804e2b9218bc54f1b7d0c16016818515190b1690c8d96857f486457542b3a4322f2a14bc34f0a9e36e213bc54d189d005600d8014845709fc3fe41e384560af40f1422b83c60acc1458277195a336c662822b19da082c677827f010a2aec0148ddc845733bc13f822b005247246ee8b2704020fd437b427787020b140428277052e09fc15f854d18b20a747a8802515690afe78e854d03be168c1e042978a9a336213bc54d197d08ae0428aba83c708ac6638cbd1946078c1598277199a082c8de8c570066377413f8cce84ef078c14b82b2845708ac13b81e3057e0acc14b8305062e0e24328865521e211347838cea862f0a2c14b86290b62459415690c103ca178411485571c3e10141e28ab90992109a182c5b1046e18a4816908104763c7c12a85950aae0cac20a9013227e135c302831720f50a5e31485b12146168c89382330c8a0a4430d86071e4a15fa115c2bf146a09dc1158caa84ef32940f182b3051609dc65f8cd7079a082c7838f0d0e260a541db811f1df10a4e172907a84ef0acc15f8ca503c632fc2d8827718b20a4c5c7802b1f26194439487670db20c12149d02d1e3e0a540e582f31d2909de15982bf194a078c07282ad21823c3410082091646420414986291c42179424383ef0ded078e15f81e3052e09dc2a68cd084ef0acc14582770a9a33b41e69129157607947838f1f23022e4a13bc54d051609dc1e28abb03ca3c7c9278b9307320f6e01782aa878b00a417cc39b05550a5e17c81e3994a336c159828b0076335c2d181df0782078c14b43c19c6632fc148861b0afe08048838f0d16460a541cf8cd8828309fc0a043b38dee3c4419c42bf85660afc6658ca9051633541e08ce50b62191431483b32146449c0ef8c5d04520a440198e110c363ffa1e0ca0b14120bfc67343b38c5216c48b282ad1e1a38842f082010416082424384850aae339459283ef0b010eb613f9190871300cc0178b80870300ec1c04277880a498413b43858046437208cc29d02310e062a68cd6857f0afc67442f98a9a32b2159c2b305f2) (ReplayFast.packedGroup 6 0x120e68b8473868e30ea230cc3f0076310a036c04b00da1184239447f847606c2239c43d03c511862308079887e16c411b823b205a3c7c12a86290982169c195864300f1078617a8643054a0782036c461009608ec03681b103c640b414a823b05e211c613886d90d264094263406d9e3e40b411d846100da16c411b82550c520cac04dc61b0c8101b604d804b205a3c7c0e58295068e01b2237c54d1b91118604d804b047640b478f8295039611bc84090251d2a11843e4446f887e078c21e843f03c640b414a84699dfa15346e34467a1d60e461c88dec88c33c1c8ec8651226a00a454c445f879a44a204dc04b05d2026a206c24f07790ba681682950476428c50c8629080a07240f187810779026e81682950476012c81284610136420420683df1ea2432c33e409b809608ec812845f05d200a48168295087e193c04d81e288bf08ec812902d052a002422f446184764094816829506d6117e0c981c908be078a174cac30f1e0ba222fc2f104e21b64328824f00522b0a22ec0eb229244147f2445584fe441478544538c8a0a42204c00504de381436c844b0e2610220a2c0e303c5037611d902d0d6e051481080dc88871a4c29b44418a9a362a21fc23b039305c40e4833d1e9510f62248536887715346e2442d819a005c8a741c5819a005c02d406d8a9a3122025c15300da104c11d83490172012c0e242c185823192215cd1f0076346a214c06f1e163472213c4d500de3c3c84283e50b09029e01180a6884715345d1441f9bae3a2220ec2f1098a291220dca5b239910662a68d2a8823296c51f440d805200cc5534231800a002c1184007803e001a204cfb1076d0f761e3852a87a7008c0b343cb80463d4c7a886eb0eca107a1ddc45121ce3caa13dc209077506d6011820904f63c2411481b482d315fc0b4857c87773c541cf4293852638ba1bdc20903f90dc6267907a8673019427884f523ed0c1e8c4862b18e1058e0b1814c843f0c1c13e833883cf079c10f4339850233ea183cf7d18050c0e8b781e285e7069c7f781a8858331ac01d8c66814338dc1e98a3f01423ed215fc27d023102c61b780b081b70d7c06d41dd802e0772041c435010500060cb800084f3082436b424f898a0bc48ce416f8d9a1b7a00ac06b002900062a88001015205bc0f180e3049e004c39992150a9e00420b7c00102de093c13c82bf000a0904013841101da2bb215fc0e50831093e2a889cb000105be00080a90a9e154400983ba81631884058891281e308241e78e848023064c649400182de03c42a880110002093c1b882bf06f609f41938b16849f01ac00a836b0a9e0f12103c54d15c505be078855100020044035801502dd06c631490a281e3154407881b0836b0f1c19c41b182de06c4550873306f505be56c80eb06f5056e1f9848a81e315440788c3d036235da078c15b02de03c40da8733060d06d639981b481e335a40008c27002204bc0788031036f05c463c40f1889e000432886551f2a03c43588701078e0dd41cc8303081106c60db82c082df093c32886b10361056e0008011015215440ad8c3b1aea09f46d68d93187605bc0db8d7482df113c6ee8f9504020f1c7528b6082b7056c0b8803118f606dc5f5415ba3920bcc61d40f18caa193c6ee8f950e021a0c10383cb07920dd407880f3094a056c906816e877f3f240a640118aa20042164c6550e0237741648de08023004405481e31aee09e62088db680230f7405481e3077e09e4208855101da00440138aec80230bc432880110db248ea13cc3bf07ba02a40f1855106d602a46d883bb21be420c14d80271b5e0e7c13c43bf8aa210341ee80a903c60efc20ccd990823437c13f8306877f486417884c50612153c6dd8dbf0b46387c1df8254881b15440548d930152078c1ee921905e236bc2d18db1089a37cc37286d90c1e1bfc80c857c87bb154405481e300020f741fdc36b0326496a1eecd751ad213141fd9017079e0f7491c8ad887bb13141ee8b4c87f7113c31043dd984e113c80b83c707b90fc611a829087cf10141e38a191e221bda1eec065002e033419b900d0b42024c27d88de837f28c41fa81be878b064c57743bb832636ca135c193179d06fe1d2876a8003154400081bf04d62dec0dbc1bd036e0d1a135cb7f036906c613d81b1211d093e0dd81b7049e0d3201bc6ff1c060ddc1ba8445088e141c26e8497084600da0dfc001045a00b48a38f691c221ad40da819904d606fa1d7c19315c50c4e1b58418834316c431491f9056500062a880010819015e1e69174800315446bb80a90002078c18985a30356496c2d8830b059a095470f8d6904520e8c2028d7b089a0e841e386f70402015c0d082f702350e867d483b4802b0dac00a43138aa20c4a02bd0bd00ae428c50c862f1cad0c5e1cc80aa862702a46ba400d8c52003412a42fb879e442a176c2cd0b623202076cea301da3e1a159c6290b6241ec30384f30c3d09e65b083af15cd00062a8800084a715346c24195898a41d2000c19500022f220cac001005a08b40088d76825711f41894001800204ac5e5820b05660f12000c12b000202a45e381951776007c1fa83af07062a342259238832b2f1c2628baf05e20c245e6412b82560652120d15508960e0c1e390e0832b00b420682f1243504ae054812b098a00b432a8715076e)) (q (ReplayFast.packedGroup 6 0x3c4c2c2814114fa446c88282950ece07346fe4157841204b63998f12809f001c0278b67010a04660a08a7c809f0dac104808503263e6c01bcdb11b7e2bb401d81b51b75001e0038b9b006e08541188bcb23b22dea01bcbcd006e2c0c0348bc9009e11545dd404f810e0f945e58f0f224a2e3a01bc27f0412067c358866b0dae0b941788b8f09aa3c3c03783c7077d001e00380371a320394686807502ad00de1b6800720060014005803700ea013c6ca83531b6e36e40a08119220a2ba461e8c8d0e02446c80e835b231d013e0728d9904fe050457281e52236409414a822904da1b546eb921301a2365a01bc36d000e400c01b812d009e446c6db8b63052a0e7a096c0e51b322d646cd827f041204646fa8c8305e204b201bc08502c5001e01b8d1d031e01a40c28d191582008c00383691a19001e003818f9a322cbc0ab8d0d1a3a063c560911b052a45bc65284290db61ccc136418f889a285450b836d0046194432a91b91f2a1b643b287290e0210a41eb83d51d56111c74e8ca50326141c1ce82f11a3e1d0c13885cd0f0e063a0abcb2f010a2b040e381571949071e597802305e2106c12d8d1a82af3c3c21382fe806f00dc0ab911b052a06146db839f16c5055e0278db706a62ba401190df19aa481411b8db4809f0d4c5748b630046472201bc279010a00dc88d829506da07940c282c11dfa0e7c5b2819301a100de190827f030a441401b8b5905d22c8a01bc32104fe0ec4104839f2392067c14a802b0d6219ac846804f00de331c502844d006d013e0e381cb06da11d422e804f1866320c088846b02ad0c866cc8cd900de1172160c2f1030a2d9c10487331be909e60b182790646008c32a832100d20cac13f8f0b1bba331c10582c0865701a46cc91491fc90c86191814106410c8e55a806f06450c865768cd916ce0f7478742ff878e3c2213cc36d05e20bfc13c83210046437c1f68dba84f30bc413c80231ea6437c35886d916ce3f44847416386fe096c2aa832b1f3633641bc816286570bc417f86d71b7509e6576827914f90c8e576845515c90c865768aeb15ca49c418442ffa10645e45768f530d8d0bee1f18f0e85d301bc78542c1a40a365a13bc28108a23d1c79591630e220a542358113022231aa03ac00b13b60f9403a83c2842b2f240728bba82c72d9c57691e51b75043e0a08ae6814f08a405340dd80560094546404b81ba012a060c4cf0c86058a004c009002603040878d7703261102087c0c1205a3c7c14a81cb042a043c68c42158012030413b80130326085213bc013026b064c20c40c18012004c78f80dd0326072c06082771a0235d46bd8d7d0582131409a8c2685834a0c613847b02ad09de78f81cb0026064c9478277058213142a68d91026a30c2160c013032603741294277802603740c9823b0582078a060c00904ee3c7c0e5902d052a004c0c980dd01820ba40f1824f08e50ba606e8013032640b414a80c11e3e072c17d84610905030668b8d1d049e4a0460480c11e2d09de0098193205a0a5406e823b04ee0ba417d81e305e210f423842fb8026064c11d80e31e96168c71942e9a05a0a54009819301ba0ba40f1843d08d10ba6009819304760b060718f4c84ef004c0c9902d052a0374174840d03c6038c16084790a9a34c478b8c128493039400980e31866320c13e90031b360e2475341018e26380c080421d843a30fc11bc20b1e2508768ec9207004a2baa0e4d27d23b249ca080c0051ec10026025800904763c7c0e581011a0a35dc6bf8441057a11fc6b6821d1b0d0406004810103923c7c0e5902d052a043e1a98e9482030724816829504763c7c004804b046e420412a8629057a1654202810f08fe40942ab901308d609247808c9715ea04046254249990a01e46d0410f847618a48168295214637040878dc2846f07240048214843b082c78083cd0ee21cfa10acf1f039640b414a834704ed072611d80090096346469084190c520af468890a3204a349c22f8ac48363420c17f419d8402085410e82a51e1904c612482fa80f344d4783406d84163c1c7869135055a3252004c04b001201b411d813108fe01e46ba8d7b033a35a421f81e31f161c8c361869921d106766ba823b087e06740f14079836208ec03c843f03c628642028e25072a37b203ccd6b1b0a360c0d98078836310fc0f1823b04a606768518a190b460d9c202857f21d2080477d4131847601b40048d010a9a06c4685406d8012012c11d8f1f039606740368d011af2028c1058d7d026209546b48597079a1cfa036c19d047608dc0e48d8d00da46d46b7406d857a01b20e4cf1f0396028c0988321210207948b3928482633c7c0e5823b061a0af45ab81310392078a11bcd07046e34242d886290b2a0b342028cff089a3792190c0a3041635cc0cd86b3070d08de68380a31a1506766ba8d811a06082c78f81cb0476066c358869300f3409456d406d8a9a363a004c04b00da002403c81e3047640b414a819d0d321e020cecf1f039640b414a81e31a2e0bc413886d10d5636c413f819c80f301e4004c06d009600240f1902d052a093c68b8efd1b5d0026036804b00d608ec8168f1f098212142d8823704aa18a4133832b0c860b3480185a906e2181c00483f906460c8418e809901d6161441f44859e3e072c8168295090610ac230c34708c1) (ReplayFast.packedGroup 6 0x6cc70487010dfa11b436d87411be606447b640498086021c0018f0f078e01240b29205026209fc0178ddd041615340e78f951b510596037827f005e0db48e490030a9a2d7c1b48b6c82630db48014049810e3c3c1e380430006012409892051b4e44a457d4131826214ac8948b5c82630db42a6900315f90126001808700863c3c1e3820b005e19546ee870104fa30dc8138734808705940018087026200a403784d51e1e42141f083e50086067c13f86d723920124172860b0a9a16c4583419f869e15345ef41658006021c09880290ca21ac403784d51e1e153484283c707ca14ac0b2827f033e082c0678b7082cb3c3c1f2806f09aa42140678b72826301bc26a8f0f210a0f940988a9500863e6a098c02f00de13548428f0f07ca1534098827f239237741058a7e826301bc26a9085019e2bf2043c165010e2acc5c58003005e19543808cc3026232f48ae8bf48263000c5c5802f03c60dfc0b38b20820704c45a5408782ca000c043810317622a2401484671765063e203839b1e6d040e0b2818f010e000c8bd87290e2a1c040e4819b0206077420381cd20ea0ed425f83c70b4604b637b812d20f507766c18d7f02d235aa0c7c08702ca063c00141bf9afe00ec15e8d8a831f4604363836b037e066c081818f07ea0eca0c7c19b02060dac05d83c70a562d3c0ca8b50820736040ca8d86810f0594001808702062a245db8bb31fb22eb401481b4820705940438003020635b40c78adc82070db48bd87010206064c2a68d7302d236420e9c39b0369066e017928482072b848da8ad6810f059400181ab020627b44f58a89176e00a434986b10d8e066c0438bb48337082c89c81fd03f6066c161828505de091473a410382ca040c56e8003057a0772081c00303a6040c1078087810e096a107c36d0a9a070e0c98d8e820700bc327868b0ca21b1c358820b2426066c11481cb03ba170c86081c3052a040c17641dd8a9a0dfc1e98b5683a7000c1b6854d20062b8a0e6c407005e0c141cd82ab0881072656d8ae115ba3e2c56b41c7880e43a20dfc54d075d06d67b58e9c831f063c8bd8700831f02c48774165800605940c781e30a9a0d3c5c9418f82ca000c0c78fa500522a4421e8a8e833b15345ed418f82ca000c178818f033a00a454a8a9121061b5c1848a93041212fc84f8a70833b063c86f8655152a1c0486990ee831f110c1788a8b152a420c36b8a930412021c5384169889a43ba0b2c00302ca08ac8c94165a30214da0b1caf70736368a0abc693234505060148a82820700bc08140bd80460296324866f017a0292098c3eb0ded046671b866d041d043e0ce86f6800f19b479a4003800634040018d7700062ebc0038d69023235d40878b4d026235e40a0911b0b46077c068819d02ca0a920a0cd6915b235ec0a08c79215e309a0a0c5a31c663c740ef8291220e0592098ca4114860f346bd844d1c4e01641bb410f823235d40878130823335dc6bd80e502322d34034818515b204de0118368823335ec226836d023235e418585b101a22b647a986b1053e423a08cc3d90f060dda087c44d1af5001e0018baf010a2b6401180071aea043c6bc8d7702322d3400f81b1048232fa08cc36b010a06d456c410f9aea0dac01d804f832635f2003c003010a2b645d7837f07a62d32001c0031a32000c0038b9b009e329408781191a1a168c71981370b6218a412a809b027708cc22941378b4634742268d1f01a22b040118f530dd63e543b285c9078e098c2dd40d183ca034488d411986d6400c68f8b9b010a2b040118f530c9e1d947008d1d18121ccc1dd410f8006001c68e8d171a3610ac15e8d0d089a0f3435f84bf027641ec30782e50e660e5a027cd1d1a2e0bc4262804f021e34349228f8a821f0dac8018d1f1bfe318c82785a31e3a077c148861b02d1013e68e8d171a3610ac8ef8037857a3432001c0031792000c5e6827f04f62c0c789820104162f2c2d186f70afe0f1c1fa860f17761e342268e9e8007001c0018037009e0c0c0979223187a0afc9128db8809f00dc8b781e3010a092201bc0371b6e05045744037821e004c02781e304921ccc09b81b1200600dc13d8118806f00dc5b34137843a0722027c0e505e214dc080818e8007000c02780071b5a058c0f18067026e021400b81e5223611d40ab8545037e071a09bc04f000e000c6d6816303c604dc0d8835315d2365401182c8826f04dc57581411b75058e1788f7105e236dc1c28ae8826f00ec0b1412d9c663c92001c04f000e04dc01c808503ca446c8128295000608a47d68f7103c60bac17383590a8a06fc09681c781a218a404d82a4825b06ac0968d971b76297c226827f1e0a441474a82030ece1bbc16585be837f409482b81dd0d7245c47344137809e04dc193812d037e168c0e3827f1e2608042bf860f039a008c882923115c907363288de10eca072c75785bc838f366457680230e660b220dfc1ab1b2e36ec5758a5f14ba113413f802321ba0f2c7898de105d60b9c2a9820303a61dfa0d8c01f00ce28c41fa81bf074e44dc1c14137800e043c09b81e2831f2b941c28d98821f043c6d8416384163c1c7868f531e5a2bbc1568aac825b082c0964137898a0bc429b869d026d013e0278b63009e09ec6db415794b2295c6ca8db7036236d2027c04f02ae2d9c5ac827f089a)))) (q (q (q (ReplayFast.packedGroup 6 0x7c0218d21080e344401786550e2a0b1c69385a30a9a417c5318d2b078e12fc09640498092000c003801f008601b40f18077223640940ef823900b245c415280a109a6062a036c0490006001c00f80430496016403b917100da319203bc02f00da2b0c0e98d2280b301b41de40498006001c00f80430091015631485b10b46428c04d8e33027501266878407005e194432a86c70db21c542a68d15038e078c53184bf014241ec17282f703fe09c41148295218604c2021c043009215340d64049809201bc1a7802f0a9a0da46984049809246d46554049805e460436c834f0092446c14a8fa08093153456581d31a61010e2a6834f1a29007e04280070006007c1b58134803f010c1bf8003000e007c2a6836b005e0af46928407032a19547a781e30e520f1c18f804918d5010e001802f0086192c3618007080e15341da83c700b20af402a8b390cca2b2a02cc36b0175015600382bd1a5d010e00180070086153415e8d248087001c001802f2302192c36c866700862b146948b33181a465c6548f0f05f60f1c1308f348087000c0039181008614dc5f982fb0a9a033c6094043a3021b6401781ab0a6e193c7008683008642542288f47234a0a047959163052a09bc235846d05d63884065906104ed010e65582fb0a9a033c698403b8412051a003c055000e010c01d800300b2446c0ef819d0c5216c48b882a5170e026c03c8bd680b3077c02c86290b6245c40f0860d097e46d48bf8b8880b315348da8bde80ab010c01d800300aa01645d940558006001c01d8043060601548b78b9080ab0db48da854d03262f7a021c03b0086001c0018bad00ee01540438bc1015601e45c1405586da13545bc80d100aa2f02068c27d20fe0b942a6907b178902ae5e0916d090101de5c68bbf224a2f0421e82f1177a2f0c36b820104122c040c2909f07d639b403b40a185ea41ea01dc0070076021e88d81e5218a409406891650bb614c41e8406d880e00bc32a818920bd015618581e5223603442eb90c4807700ec0218007000601b402a8d6d1b0e35fc10584071dfd01560368055005e195438a928501423602036c02f00da4a146c3406d80aa03940c2802f0336059c5a940559ade082c8c086c7233e07ea01dc0030086001c01d805500da00bc8c086550d621b6438a91010cc2021c1e68dca810f3c1c6d0406d9b8201b421d4055805e1954903871500aa021c050c40703121982043d28518890156017854d23021b6435891010caa1c54394874f0d8e481c04384070cc2298c2618f07014236a402a81e522ca321a043cd9d233e484a01dc0030076460435886d90e5a43d201dc043000e000c01d836d005e481c8c086b10d8e1b648808167186e03947778359162900ee001800700864604363802f240e021c0728185007611dc76e40878a6e2fda021c085000d00ee0179207230211dc7fd4007800e010c0018bb300762eb402cd1b716ed00ee021800706d6000c2a681931771001e001803b080e0164021800701fe0e6c6f48403078e15340438b51021e362a043c0030086001c01d80ff080e0e6c1ed4007807601640038043010e000c1d8854d1ae618a42d892250136168c18583d12146052471980ab001e04aa01dc003010e010c00380590232040c01d8d7f1b0606cc8ac8d8518f645940e586a1185100ee0018087008601641b6839b1e1e48141e383730df6199c2a681930075040e6b58d6d00de15346b9815718ee46f410082090205055e8bf84bf213e0f0c1ee8b4a80b3001c001804300b2101c017815702ca35bc17c8d8682cb00bc0c78d6d0a9a35cc10591bd18ee45fc0b1c11f1f9d055e56b8adf15ba0f34330870d0df23e9c2268ae080b3000c0438043000e0464097800302ae360c5238a491b0201640ee415780060db478783c702ae0e6c2a681c3246a0dca0abc36d0a9a0b1208ccad701ff2b748db8a9e80771c2c5ab400786d600ec801800301fe010c04382070a9a06c405d8b57078e08240038660807703fc1d88043007606fc6c3403b8086000c07f840706d6021c01d82bd0a9a363c6c8811916ae007c18f82ed228630c201dcadf00760af457140ff8086021c00180ff06d6400c17d825282630a94899829081ff010c043800301fe15341b590031b0a3c3c1bf83c70a562d5a07fcadb019e081a02ac47901fe413402a8268814318f431c8425149d012623c904d06a209a2021c003010e010c02480a10262058c0ab8a9082c7028409891b502ae09fc545827b1e2629c410581b1152504c654a8bd9005219542a68bdf0b6218a41668bc3070e0e6c5ee82ab080a0f42050c1ab151e2f4c5e88165177a0dac2a6819317a901260248003014200bc20383ad14c6195438a83b50e0246042a68131079a0f240c48dcb02c629b453582c904d20dd413e845a8263298c25f86c71b5641ec31482e503fe3f3c114820b2146369a050c003008601248c086d90d62440401786550e02367c6e18af1192243ba024c003232a000c8c08043010e01242a68f07036205a2024c36b0092101c01786550e2a0ed41e3864b0cce4604363836b0a9a02ec09880a102d30af46e84131857a2dca024c19308dd010e02180870006012478783c700de05a4098819f22522a420cfc44d23663c2a098c13122c105a678783c7152a44a45e14165873609fc0b4844d22b2) (ReplayFast.packedGroup 6 0x2e945d391b716e905960b28baa833f0a74344418b803a3f720b3c16700522f2c51f8b0282cf2a4c51f8a70828301dc0a08b8482cb15345d3408b8022022a0aec193184504ee014919882370a8c08d413185b20b740d340418082257c4cc40a9802202a2095c465091a3ee426c88da81cf0a3c0048017038a016c00f8eeb00023ee444187ed1026087c0738c14823f238c05987b6820b04142d8810e82370aa4109410f83b64314820810e82033e1c1d490ab09660b8a05cc06b017103fe0ed86af218a410422c40d3802237dc6ff86d902024a0200acad5247e005205ec033005e2ea41928c70817700440008d0c814b00bc0158c6e80e701cc04a40a1a3022ea2046c0451a81022e000801e80c7000403140878022078a032c0110109018e008827480af0cec890404f83de41dc1d48f730141010e14080e508ae0ddc81f8701097e1a1c36d859e805b0ea40f7852d1d46023470a4011802200b484e85510a9e022c1b681ab0382075c0a483c1078a09ac043822d014900b6008804f00221544021854f005a01a41a78db91b7e195c7858413242e2f3a021c0110086013e1a79252808715442a78011005a0db4287813a805b004401681490aa2153c1b681ab038e0d3c1e281d71b7e009c14081cc805b00440168043016201a42a88d77219e3f942099217175d010e2a8850f1ad100b62a88c27002215440a48b4d1aee35ec6bc8ad9041a010c7b484bf0d6e2eba008c0bd0022013c0168551023600740608d751b6230ec6c9845700ae36b2016c04f002200b405e4057825a047c392402d8aa200b42a7801d00ae43640f7852d20ee42e48148201051a0adc16d82e50abe165c06980bb037e36e41e6914913b9015e01685510a9e00740438057044e42e410d82730f2e07b424e828d06364474726800f23320592016c551175e35a4098802d01623e5410d9246809f004405e836b0aa2153c00e804f02ce019c032831300c501961b5826b003a3da410090350351004605e801100ca11942a880c11aea36c461d8d931b5a03fc22b8281025646641458629032616c4441879702ba41ec30384bf0c1e09620aec5b1062244543214065802202f403282272172086c16b828d063a15ca032c06500ae03fe00e81ef20ee40a485d81c480af154407f81b3188230fc61e8057186503fe00e85510a9e057400e818b037a06ec07f8e2f05ca034a0c5c01d0aa2153c09682e501a602ec7e58db882bb366c0d281c901a501960328551003a04c411390b904360b5c146831b02ae02641e38d7b184e35a40cf8ad8826315442a7801d184e35dc6be8d691af204c47e586fb0376107c0694011817a0dac008819324a500460ae836b0aa2153c00e818b05020044192816683170dac0c98dbe80234854008415d8aa20fea0abc06522f904c66bc8d7b1f7635a205ec0bd029215446ba8551018236c461d8dad15ce04ac0ab40bd8a9e154409881490aa2062c05e815d036630cc0e78c3c82bb15440ae83cf037236dc576802722e506e61e7828108ae45348258027035a021c0b88ab482bb15440df8d9915ca06946ca815785023f5c32784510ece055a05ec18b0aa2153c1b5802103820f146218dbf004e059c14092151ea205740dc80bc831715440d58b671622075c53e82810b620b345b180271fae2d6432787670a82062a098c04f169a0dac0a48d6902622b620e7d1490a4d073620881b91ea10726172812c838f064c05d4103803a040a07fc027006a03fc57741c38a7a0e9408541bf8a9e15446cd41b3806a009c55041ad806a3f9a0d2c0350701068603280cd02ee44f20cfc027229903be22880ef2349067601082f3063640dc81c838283370cd40c7c2910422079a0c5c4570b81062600c81ef0a1614b20b4c69502d1018e0f7852d20ee0ea47518f87011a018a0b4c01903de14b41d490291dbe017a0b3c36b02ca064c6d98f631b7105960c98cda82bb0dac2a78011064a09aa0abc5410b81052600c81ef0a5a41dc8148225051a0b6c86240df81be05320a3c3e3062a0e0c23186190b46164a09dc1931b35037650c8a2501ba0d8c11f4135847a0fc2098cc27004e0f3c8b98d76825b44ac139838d035104ae01a802715cd046e0168bc682330f9c1dc410fa49e116486241038422069207fc02715ce028c57540dd842607a411f40d38c5216c47ab81a103510346000836b03260212050c0610141033e1fa82648197286429090a2810f00b404340c18aa24a2205dc54f0aa236f2055c29918d502860f783a901a5021e01a829680c307bc03040858356153c0038d1e80f30d7406040778066037203ac15d00e901b600b833880b3002467b4003a08e000a004c009000501560b98290803f000c00f912d1729007e00f8d19003e000c67a801f1a3a08b40168c09242e38442a7872905ca347c08d91e0809316a41ff40439fae1ca48f0401f800646342a88003003e000c15e8006803f33cc8da8cfa800f154467e4003800e007c682804319fe2e5c0018049005e1954394854d1a1645c463091bb1a1101266828abf073600bc32a87011d3a3422021c003000e007c2a682bd1a15007e003801f173a001c00f8043000646d45d04043800e007c5cc836b003e000c00381930845007e0018007003e010c0248d21080e344401780590a9a34ac02a8d27079a3d3a02cc003000e)) (q (ReplayFast.packedGroup 6 0x3e1b6804d006a003c10c834101261652007c035047a033401a833d013a0134018800d0022003c26c848d00e200e404b8868801f00d4026800f008e05dc0e44047801e08f401a400f806a01342a28055001e0d0c02b833b0bce175489f80470c190156006801100620dac0b58fb906da0dac018800d00220134352802b006a14b410d80551a8a355c7f18d5c80ab0db41b5805d00aa350202ec02b06da01746a68fcd1aa101761b6805588f2236c2ea86350b2a0fcc20b4035801a0044018836b0422063c01a8055074611947dc8865115a07dc426404d801a01340bd817302fe0d041a280730b29015600680170422063c0d981a8809b07bc0814035801a005c1088401031d003e00680310746066a006c031006a003404e804d0c52003a006c00f001a00c40b2862900aa00d406680170b1a017c083805c80bf00d42c680cd001e151400b8ed70bc1015601a8de3047a003c018854502aa0732007c035001a00c40388039001e02740668de300aa123415a84d911a6227c3dd8421018a19cc3c5871b00be23dc2c480b311dd017e288832f0c4e15342054055806a003c6f1823d046a0dac2a2836d02f205f409181210522090c02a858d010210e41b2806d0c09015600780351bc6033404e800d006200e42c48054801f023c01a800f002e01e406a81f10b5603a402f8591096e0eac06d8257012205840ba4079810600d401880790b220d0c11f4079811e020c2c485a9012a048c09083450026003c1489021208601e41b240958b4616a40418589011e0034018801306d6003c1b68039068a4084821812f012a02ac08882911dd21b7403c815f09260fe47dc828f1186220c3f6881309d6031a04ac083011e0d1400f803105620b3c81180b90169017602e855900b5023e10c8083806200d4026c5950b1a09747f44035816e0134041800d006200e404e80cd006a161c02ac36b02d63ee408f4035806a013404780550246103c20a836500da122405b80cd02f6070404e800d00620dac0b58fb90182219446d87b711d6226c28382470b9e0362047c035009a02dc2a2808f02f618a42c7809502da42240e285570bc102560668545002e163c76b85de811f013405b8083a04201ce007836d002e105c29d8435085e402a01ac03506da013405b803100e6072423e808302b63882041c36d055e0cfc199858f0866105c28a907a80e7013405b800d006201c401c848d056a13644348159013a033404b4035809a02dc1ab80350d46060a01ac04d024200d402ac523002605e482a808e809b020c02a800d00621514038803900e602740b88177012a0abc0268097891a13643dd889f048e030c19686cb0ce50256018815501ad01ce05b80730c620db4049c58f08660422039c36d08fa02dc007801700e60d8c1ae80950442025c049816101ce038485140e780be0b7402e4097885e0fdc2bc8e770b1d02561b6847d001e024404a8161085e396473b80e70b1d01ce1b6847d016e003c00b8073220e025c04883ef02be14840d7829080e702dc1b680730213408420b4073801e005c217843100e6017a02ac0b70026003c1b680170212020c094814d2042057c095847d082e395c217805f00ba0a2404a82dd04be0152095c0130212003c094814d02c202dc810800d00620dac2078365233604aa094c083025e02dc1b5800f06da005c038813d081e01b409f88050122024c1fc85650af604a443a413d810602dc006803106d6003c1b6801708fa3964049923702573ee44324109816e005c097800f06da01c40419021029604f43d2809310d6201421784e1082e0274073858f10de17f4387830f10e9039e1b5854506da161c0408604816f00c400b800f06da0d0404180b70a4642f4102841681af0dac09540c186d63ee423288de816b0dac232801700b6035c006803106d63ee407388831062066442640ab8242004c00b81110ade147c29c80b4806b151415385f321f90036031800d011605c4055400d806a022c055800d06c212dc8b4400d806a030414a836d03c6022c00b82f11df238bc10082291d4a055c6f1800d09fe205a060c035011602ac7108109038a283c2a286290ab6178201ac08b015603040b8836d03c600040c08d191a5600d46fd41818aa2093c14d8d1e82f300c400981c5141e05f4829811101723e3a060c36d018105ae1b584648173004c09082d1022102ae05580b9011605562a281790372178c319848b02d605520bcc2df05c2071205cc54f0aa2000468f40ab838e0db404580010172078c0bc86a30452018c1788e2f1f0602aa0bcc0b9011615141b681810c624774306806d09ad02e60458177011600040bc80cd002e441c0d080b904ae088412181a70a7a10dc14441a18116033400b81a10a7a10c414441a1811600040bc91070342069e009836b001e0db41af824300f20fe20d0c08b000205e40d3829082f3033404e836b06da005c0388ea502ae13fc0af842d03420a4482c826702f2103c1b283f9233615941ef87b71fee238a0e3c0310a8a071c000801f02ee0736157804d8c5201320e3c1c7011607262a286a3067a0d2c02641c7811600c42a28629047a0abc02641c1820e1a8a0dcc2d305a207120d9c31b02ad06ae8db8c1a834f097c21641a59eba3582018d045001100ae015803102c9067e23d819e82cb05942d882cd1752) (ReplayFast.packedGroup 6 0xcb4117816f054100d60428551009e00e4023804f006a0014120802901da2b3201cc055009e03940428551001601d46998c1700720bc4143827d1a8e00a48c28eb507d645145674055801602142a880e5009e01546998c1723962cf202ac551009e08c402a805b1a7641a460f405b809e154402d8c15024a015a02dc1970aa2013c02d400b810a1544072804f0112002c64f8cf11806007c67982f101920df435b8b2919f212fc8e7869b1c0d002e042800b009e3cba005c0610aa20394027800500163ef4045809105aa026c10081a904e614b409d8ace812300147de808b0122013c04b820101373ad404cc28100ad025e0278005035209cc296813b14ed02460028fbd0d3a0bc40a881328117013c0058c1705aa1a4c0b48a9c80c315440278077006a08c469d80e3195e305400582d5167640f410683c71f3e00a40308acc8113021404480850116013c2a8808f8026024a045c0850aa2013c023804f0aa23aec00284491f7902262a8804f008e039464f8cf119e60bc4262821f08110216072808b0176022c0448085009e020c00880011a2e131400882f10026034c1f4408b8112013c04180e5010a0bc40028d4d1a8230642628f63081209f467a4089809e020c072808505e20014005808900223ef46a08c190cd61a741188d5101162cfc1068e072136376a045c0e50022350400582d48113013c04180e5010a0bc40548cf51a82023c118907f1aa10216027807701c607e4659407d997e44c46ba4077809e01dc03e854f18dd01f6027854d00ef4894141406d8a5e0022019c0330281013e0028fdd001101166798d4702ca101c8c2854d1a96082c0b18a62807f38941c98e7c807334cc1058f791d6900ce04e802f00ee008c556402b8a9a064c6b04015802a00fc027802b00da00e4019836d0326015c8da804480db00e400a804f007e34cc01591b51a7900ae01f80390055013e036804f007e041469c406d809e041401f806c809f00fc004804f00db00cc1b6805f83260692027c0091a7200fe008800103a200fc00080110e62022c0008011010a168c2d8862904aa07cc04d8134807f00fc00a800100221544686403f804e022c00080110aa202142d885a30c52347412a809b036a08f418b402b805634d201acd3901ca34ca019c047009e017c01f806d00f2015c60e807d0066461c01a8c7080fb476c2a682e520f63582036c03f002a12fc7dc846500da0e3c392406d80ae30741408fab0a9a0f1c6b086f70b620c2c10d828f1105017e023801500be12fc7dc8d45088e1c8c6eb86c302320eda02fc015009e00fc02f8c6d006601b202fc015007e00d4567802900d9013e01f801500be013c0368033230a05c4636406d802a305c02b8281007e1954327912b1ea21ca434182e5052a3ee46a2916301e61114089814f08d601b48658c6c80db038c06f404f802a013c01f8079008e3ee460e8057079e07641c983a080bf00540278047097e3ee407e80151f7212fc01f8d450e4a111c39186c307260ee2027cb43007e005459e91b7161500fe0158039820a0022015c039005633d201ccd4f002a350401c8047240a3c3c59f83c704123e04742827f00ad00e602b80151a8203940cb827f089a03c459f8c19051e11940358883078e00e4568803f0d8e0eca01ccc19006a003c637806d02c9005601c8015009e002469a807d0072013c004805f002a0af413f8d551a9e04045688c1908a23a9c1e58c6f02e2059203ec039002a013c0048cf480730af4000804f002a153c68f40158aa2013c0048057009e002415e8089009e002415e838b00fa013c00482bd002a05942a6809102023d4c0d886b100722d2200ac07d04fe013c00482bd002a153404880ef184502460808ad4802b04bc048854d00290246014854d04fe48fc18691c9169101f60278009057a33c400f80590202017c10f8c03157a03bc0b88c5e809f025c1e3806700220bec023802106d6017c03e804f0326026404f832509b202442a686551496308a04fd05f02c9026669c80bd183a0a047a883071e9e0c942038164812f00841c18a3d09f2495203ec011005700ac6a7406786d6400c07f402b9832025c6a0802b078e3c3c023807d167e019c00e90b90436089c16b8fe10131025e02b8c191a6a0a04228836b00420bec0678b3f032635547538c6f009e070c1928ad102ca037420b8405014e032a03ec3cf00d500ae035802b00de025c02b406b889e015c1bb86fb0e02199c36186b300fa05940358097808634d203ec3b5229a027c10b80a5006a2cfc03e8201238214b467a409580f23072049c54d032634fa048c1ad00663e12047cc1904fa34d2044c54d1ac1020e0318d34810309bc0c8826c80f346d402b407383263552036c27d01f211446a940579aa6357c02b805f9aa60dac2a681931acd0176122832905fa47d202bc0571a91016e10f912280af46dc610405584162442023cd4d008e355a026c1ef1fbd011e2a68d5b057a06ac6a1403984fe1df201ac00d066100ae0d58d4c802f08344ee83770df6199c6eb8fb51e6a07ec8e680bf09220ca477a400f866e003600b803906d600c400681970022003c1ab82b903d604c48199031038a016c100808908ca3ee416782db04a2204c432889b0fda20c4473818d065a091431d84a703aa1af435d8eb10c8e0474180802b1f9d))) (q (q (ReplayFast.packedGroup 6 0x375c003802302cd003e000800903b63c7c8228005052a00340198201023607ec36386c10cd61bfc3a5800700462eec581803d1795001e003800515d22bac5728a7d089e489a006cf510ca209cc3638ffd0345002e0008fb30011001e00280010012001c0398b7a800f0014003800b1865001e000800d000e001461d800f187e00547d28bf8801f00140068c3d22923f8a005c06d0001001e0008009000a012c5bd800d0ca2002c61980210a1e04b47de82e517f2019c003400d8012001401190451541002e0028c41187a00041b4865100de14dc5fc400180020014005801100ca00dc0058011000a302400f805b001a050c68b400d800a016c00580111812113c00f83b1001a2cbc0078ac1004e45540438d1d015a05c4631400d800a016c00580111812113c038806480030004005c00b000a30646a78d41001a32cc00a8d5100d6011c0378f0f078e010c02b400d800a306404c800505e230646a7800b1a82113c87f826f008e1b6436d86851fca37e40348b3e8017001402b8c191a9e0a04228800b008e003425f80131966465c36c86851bf2146c59f4013801a12fc0058047000a353c02b8c1908a20a0403790851aa204e47878b3f078e083415b82e50072053c03f868101e500360058047000a353c02b8c1908a20a048f082591c0a1c84394860f05ca0bc439e86db196616fc7a384d50b96182c2d88d548017001402b8c190502353c22890ff196600546a880a3057a3552002c00b0aa2003400280290a9a015c0098fb9002e0a048ed86510c9e3d4438882eb0eca1a0c2df9163022e043200bc0130016154400d40138aa2002c1b5805f06d615440058057001a0014014854d0ca2195436c87650e520574140845122863cac2368080801b00341b5800b0aa2024a006c00b0aa2305400585511a72002c8db80628017002404480090a5e002c004810f000a15342a8800d0026315461c8b1918a6113400b40138aa21534002800903b6043c0068029236e36a45af8ec3082100366e78c4f1b4a2db46e68457002d002e0c58008800f1354037819d0071001603b8551000e001454e8ad3236e0af45674005800e00140068192800b154403b8013183a00140b2802f1686002c6a2802d00b2093469c400b86de154403b8013168628e451b800502ca00bc050865500761c0400f800b07323ee41ba401380ee00642a88077000e0014009802b008e00fc65886290b6200540228f55001a013a015c55100ee00140098a29144e05948c0802b167a052401d8cf280270af400340058aa2004c03b80050037025460b40198aa201e2009c077000e15440248013057a3512009c0770aa2001c0248a39146e006c00c8047002600ec01a805880771b1c358908f0efa0dec02e834c803301541a48019078e016401d80568093006c2a891b7000a012402a86b7003212fc6798057041202ba024c551000a006c0248019009901262a88060800b003c002401b801e15445858b43236e2cf4002cea307523e1c00d800509ee42ac024855c800f01dc2a6855115aa15342a88c23034a46dc03a8ea307520f1c00d8563215615740e581ef1aca165c2fa80068037006c7c383a90966042a03bc54d0aa201dc0049045010a076c0458aa51e3e2a5c57e802f22f6114414091db0e521d9c86585bf1ea20bac79584990219022e0048089a16a064a042c009208a42d40c98af880ef00248228a9f15ba46dc0368ad680e303f429384bf037a06ec149406199e608240388047007e32c40238193002a0ff46a382231f5e211a026c0711a6601d40308cb1009a2b3c0148655025a1c54172834f002a41ec0238d47097e3ebc1db404d83de013481482e5002a0aca03ac1bf0119005e1ec8016807b08341ec83731f6a15c401e80b280c7018c699407384763eca01fc4c5007e0e541c8406b889e0f347ea806b19650016002835480a300140284055800a03da029c00502a5003e002800e807300140a64035807200d2027d0770a5a0c640c48e6703e900e6002800f029100d60b28407013e0f3c1e68629032600345a18b45002a428c59d8b1f04521072015c0050309004e1e786ff0e2619440c3903a801707bc92785610b560622002c01300aa013c01c802b001603d402b922509b2001401a82811e2e03bc3da4035a44a0014027805524a100160058055009e004c0028ad118320454012802b007203d415a84d91aaa123414e819f130203ac0988126802700ac00580531f0e112c865803500a63e1c2258055009e00e4015800b002633d402b827f1d4e01ca01ac053001603d401a405380aa013c01580e50016004c0c9805308f6352a029c02b01ca013c02a8c170072002c009819300a63c5c02b40619f7a0bc43498fdf03de2b3a02ac55100220154000802b01ca343202ac01101a100e6031804f011e020a01ac6a702d100ae0158035007200ac61e4035806a015202dcd190022353a01ac04f006a353a02ac04f183a0044606402b8aa2013c0154035806a00e601c8197001203ec69c403980aa065c004803880ab4934005c0550022002c0e8800100ab013c00580399a9e00ae009802a806b00440e8400b810a013c03b80e30aa2002c0cb8035007215341a78cba8073051403b4035801602142a8804f0072011c01a84490d8e45dc10182f103fe15440ca84490db2093c137854d0576) (ReplayFast.packedGroup 3 0xe006800b0042000c0008051197d002e0018001197e01bc00b8013000235ec56c8d69009604dc5d740078002309a001c00b000e0dbc0098011000211940588d771a6a2b6400c8baf004606d41cc81db0006406c76c804080330044000804b1a69002e0008d7a800f00640058013002e001c0008ad91af2309c5d780230c96143c3338b4d041a054403d40178022005a00cc0190042051a00cc011020a350200bc0011a69004e018800f8002020a006c0011aed002e0008d68800f00240108052800300040048089000200240ed8f1f208a002c114852f1fba3f1c00e8295001a003c0d18273021e09b436c86d50dfe)) (q (ReplayFast.packedGroup 2 0x4004800e8003002c00180011699000e00780010a5e000c6ba8d69079e000c6ba8d77000e005465f8e271af5001e006800b0026005c0008d691f7e002c5a6820d002234d46bb8003000e41142278fcb15b201f47848025036e2eba00bc003000235d2009c001002214bc69a400d800235e2005c18b001d) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27822 : (runProg 6 (evenMask 217) (s27822,get4 s27822 0) p27822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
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
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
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
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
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
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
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
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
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
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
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
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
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
  have u15 := (R u79 Z724 79)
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
  have u80 := (R u112 (R u96 (R u79 Z813 79) 96) 112)
  have good : Claims4 f s27822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z4126,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1095,Z6261,Z1095,Z1095⟩,⟨Z1975,(R Z7200 u74 74),Z1975,Z1975⟩,(R u125 Z3143 125)⟩,⟨⟨Z275,Z4442,Z275,Z275⟩,⟨Z1317,Z6729,Z1317,Z1317⟩,⟨Z2211,(R Z7351 u89 89),Z2211,Z2211⟩,Z3415⟩,⟨⟨(R Z536 u9 9),Z4726,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1522 32),Z6891,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2390 112),(R (R Z7513 u89 89) u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3641⟩,⟨⟨(R u79 Z770 79),Z4996,(R u79 Z770 79),(R u79 Z770 79)⟩,⟨(R Z1762 u114 114),Z7053,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7707 u89 89),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4254,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u85 85),(R Z6389 u122 122),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u48 Z2039 48),(R (R Z7224 u74 74) u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3211⟩,⟨⟨Z310,Z4494,Z310,Z310⟩,⟨Z1385,(R (R Z6755 u74 74) u99 99),Z1385,Z1385⟩,⟨(R u48 Z2255 48),(R Z7400 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3452⟩,⟨⟨Z599,Z4762,Z599,Z599⟩,⟨(R u96 Z1560 96),(R Z6935 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2435 112),(R Z7539 u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3697⟩,⟨⟨Z930,Z5432,Z930,Z930⟩,⟨(R Z1843 u52 52),(R Z7092 u122 122),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2866 u52 52),(R Z7749 u105 105),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3992⟩⟩,⟨⟨⟨Z158,Z4322,Z158,Z158⟩,⟨Z1201,(R (R Z6497 u89 89) u99 99),Z1201,Z1201⟩,⟨(R u112 Z2076 112),(R (R (R Z7262 u74 74) u99 99) u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z366,Z4594,Z366,Z366⟩,⟨(R u32 Z1420 32),(R Z6797 u99 99),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2300,(R Z7436 u89 89),Z2300,Z2300⟩,Z3517⟩,⟨⟨Z651,Z4883,Z651,Z651⟩,⟨(R u96 (R u79 Z1606 79) 96),Z6963,(R u96 (R u79 Z1606 79) 96),(R u96 (R u79 Z1606 79) 96)⟩,⟨(R u112 Z2484 112),(R Z7588 u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3761⟩,⟨⟨Z967,Z5470,Z967,Z967⟩,⟨(R Z1920 u117 117),Z7132,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7798 u105 105),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4038⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4390,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1241 96),(R Z6584 u99 99),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z7309 u89 89),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3339⟩,⟨⟨(R Z405 u80 80),Z4658,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u96 Z1458 96),(R (R Z6836 u89 89) u122 122),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2352 48),(R Z7465 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3579⟩,⟨⟨Z706,Z4952,Z706,Z706⟩,⟨(R u96 Z1651 96),(R Z7001 u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7616 u105 105),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3842⟩,⟨⟨Z1023,Z6045,Z1023,Z1023⟩,⟨Z1955,(R Z7174 u74 74),Z1955,Z1955⟩,(R Z3047 u115 115),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4142,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1101 21),(R Z6321 u105 105),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2001 u55 55),(R (R Z7206 u74 74) u99 99),(R Z2001 u55 55),(R Z2001 u55 55)⟩,(R u125 (R Z3155 u117 117) 125)⟩,⟨⟨Z287,Z4454,Z287,Z287⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6737 u89 89),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2236 u99 99) u105 105),(R Z7359 u122 122),(R (R Z2236 u99 99) u105 105),(R (R Z2236 u99 99) u105 105)⟩,Z3424⟩,⟨⟨(R u79 Z545 79),Z4737,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u32 Z1532 32),(R Z6903 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2403 48),(R (R Z7519 u89 89) u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3658⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z5005,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,⟨Z1772,(R Z7065 u122 122),Z1772,Z1772⟩,⟨(R u119 Z2822 119),(R (R (R Z7715 u89 89) u105 105) u122 122),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4274,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z6411,Z1148,Z1148⟩,⟨(R u48 Z2047 48),(R (R Z7240 u74 74) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u125 (R u119 Z3248 119) 125)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4510,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,⟨Z1403,Z6766,Z1403,Z1403⟩,⟨(R u112 Z2269 112),(R Z7404 u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3458⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z4792,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R u32 Z1574 32),Z6946,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2464 48),(R (R Z7549 u105 105) u122 122),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3706⟩,⟨⟨(R Z934 u114 114),Z5436,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R u116 Z1860 116),(R Z7100 u105 105),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7761,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩,Z4002⟩⟩,⟨⟨⟨Z178,Z4338,Z178,Z178⟩,⟨(R u32 Z1210 32),(R Z6503 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7270 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3319⟩,⟨⟨Z378,Z4606,Z378,Z378⟩,⟨(R u32 Z1430 32),(R Z6803 u122 122),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2319 u61 61),Z7445,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3525⟩,⟨⟨(R u79 Z659 79),Z4908,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1634 32),Z6969,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2520 113),(R Z7594 u122 122),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3787⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5499,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1925,(R (R Z7138 u99 99) u105 105),Z1925,Z1925⟩,⟨(R u51 Z3007 51),(R Z7815 u122 122),(R u51 Z3007 51),(R u51 Z3007 51)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4400,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1247 96),Z6612,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z7317 u122 122),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,Z3376⟩,⟨⟨Z472,Z4666,Z472,Z472⟩,⟨Z1472,(R (R Z6849 u99 99) u105 105),Z1472,Z1472⟩,⟨(R u48 Z2362 48),(R Z7472 u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3613⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4958,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u96 (R Z1658 u80 80) 96),(R Z7007 u99 99),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨Z2749,(R (R Z7688 u89 89) u99 99),Z2749,Z2749⟩,Z3854⟩,⟨⟨(R u116 Z1028 116),Z6081,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1959,(R (R Z7179 u74 74) u99 99),Z1959,Z1959⟩,Z3052,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4162,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1133,(R Z6357 u89 89),Z1133,Z1133⟩,⟨Z2018,(R (R Z7212 u74 74) u122 122),Z2018,Z2018⟩,(R Z3180 u61 61)⟩,⟨⟨Z294,Z4470,Z294,Z294⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),(R Z6741 u105 105),(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R (R Z2241 u99 99) u105 105),(R (R Z7367 u99 99) u122 122),(R (R Z2241 u99 99) u105 105),(R (R Z2241 u99 99) u105 105)⟩,Z3434⟩,⟨⟨(R Z562 u67 67),Z4745,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1546 96),(R (R Z6908 u74 74) u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2409 48),(R Z7524 u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3666⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5158,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u51 Z1782 51),(R Z7075 u105 105),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R (R Z7730 u89 89) u122 122),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4288,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1180,(R Z6416 u99 99),Z1180,Z1180⟩,⟨(R u112 Z2061 112),(R (R Z7246 u74 74) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u125 (R u119 Z3252 119) 125)⟩,⟨⟨(R u79 Z335 79),Z4534,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1408 u89 89),Z6777,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2279 112),Z7413,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3495⟩,⟨⟨Z628,Z4806,Z628,Z628⟩,⟨(R u32 Z1581 32),Z6951,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2472 112),(R Z7564 u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3724⟩,⟨⟨(R u51 Z943 51),Z5440,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1871,(R Z7120 u89 89),Z1871,Z1871⟩,⟨(R u125 (R u113 Z2930 113) 125),(R (R Z7773 u99 99) u122 122),(R u125 (R u113 Z2930 113) 125),(R u125 (R u113 Z2930 113) 125)⟩,Z4014⟩⟩,⟨⟨⟨Z182,Z4350,Z182,Z182⟩,⟨(R u32 Z1218 32),(R Z6557 u122 122),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2146,(R (R Z7284 u74 74) u122 122),Z2146,Z2146⟩,Z3325⟩,⟨⟨Z385,Z4626,Z385,Z385⟩,⟨(R u96 Z1444 96),(R Z6809 u99 99),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u125 Z2335 125),Z7451,(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3553⟩,⟨⟨Z676,Z4913,Z676,Z676⟩,⟨(R u32 Z1639 32),(R (R Z6985 u89 89) u105 105),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7600 u99 99),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3823⟩,⟨⟨Z992,Z5636,Z992,Z992⟩,⟨Z1933,(R Z7145 u105 105),Z1933,Z1933⟩,⟨(R u51 Z3019 51),(R Z7846 u122 122),(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z4064⟩⟩,⟨⟨⟨Z247,Z4410,Z247,Z247⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6713,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2193,(R Z7325 u105 105),Z2193,Z2193⟩,Z3385⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4682,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u21 Z1483 21),(R Z6860 u122 122),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2376 112),(R Z7490 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3617⟩,⟨⟨(R u79 Z761 79),Z4962,(R u79 Z761 79),(R u79 Z761 79)⟩,⟨Z1723,Z7029,Z1723,Z1723⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7694 u89 89) u122 122),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3860⟩,⟨⟨(R u116 Z1034 116),Z6149,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1967,(R Z7186 u74 74),Z1967,Z1967⟩,(R u116 Z3086 116),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4174,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1139,(R Z6368 u99 99),Z1139,Z1139⟩,⟨Z2030,(R (R Z7218 u74 74) u99 99),Z2030,Z2030⟩,(R u125 Z3192 125)⟩,⟨⟨Z298,Z4486,Z298,Z298⟩,⟨Z1374,(R Z6748 u74 74),Z1374,Z1374⟩,⟨(R u48 Z2248 48),(R (R Z7380 u105 105) u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3445⟩,⟨⟨Z587,Z4754,Z587,Z587⟩,⟨(R u96 Z1556 96),(R Z6915 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 (R u79 Z2431 79) 112),(R (R Z7532 u99 99) u105 105),(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,Z3675⟩,⟨⟨Z894,Z5375,Z894,Z894⟩,⟨Z1818,Z7085,Z1818,Z1818⟩,⟨(R (R Z2861 u52 52) u55 55),(R (R Z7738 u99 99) u122 122),(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩,Z3978⟩⟩,⟨⟨⟨Z141,Z4306,Z141,Z141⟩,⟨(R u119 Z1192 119),(R Z6423 u105 105),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2070 112),(R Z7255 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z349 u67 67),Z4562,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1413,Z6788,Z1413,Z1413⟩,⟨(R u112 Z2286 112),(R Z7420 u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3510⟩,⟨⟨(R u79 Z645 79),Z4810,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 Z1602 96),Z6957,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2477 112),(R (R Z7581 u89 89) u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3756⟩,⟨⟨(R u51 Z954 51),Z5460,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7126 u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2965,(R (R Z7780 u99 99) u105 105),Z2965,Z2965⟩,Z4026⟩⟩,⟨⟨⟨Z187,Z4366,Z187,Z187⟩,⟨(R u96 Z1232 96),(R (R Z6575 u99 99) u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2158,(R Z7298 u99 99),Z2158,Z2158⟩,Z3331⟩,⟨⟨Z395,Z4650,Z395,Z395⟩,⟨(R u96 Z1451 96),(R (R Z6830 u89 89) u99 99),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2348,(R (R Z7458 u99 99) u122 122),Z2348,Z2348⟩,Z3560⟩,⟨⟨Z694,Z4919,Z694,Z694⟩,⟨(R u96 Z1645 96),(R Z6992 u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 Z2673 116),Z7607,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3829⟩,⟨⟨Z1018,(R Z5963 u74 74),Z1018,Z1018⟩,⟨Z1943,(R (R Z7155 u105 105) u122 122),Z1943,Z1943⟩,Z3031,Z4072⟩⟩,⟨⟨⟨Z267,Z4426,Z267,Z267⟩,⟨Z1312,(R Z6720 u89 89),Z1312,Z1312⟩,⟨Z2204,(R (R Z7344 u89 89) u99 99),Z2204,Z2204⟩,Z3395⟩,⟨⟨Z522,Z4694,Z522,Z522⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6867 u105 105),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2386 112),Z7496,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3632⟩,⟨⟨(R u79 Z765 79),Z4969,(R u79 Z765 79),(R u79 Z765 79)⟩,⟨Z1749,(R Z7043 u74 74),Z1749,Z1749⟩,⟨Z2776,(R (R Z7700 u89 89) u99 99),Z2776,Z2776⟩,Z3866⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R (R Z6205 u74 74) u105 105),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1971,(R (R Z7193 u74 74) u99 99),Z1971,Z1971⟩,(R u125 Z3132 125),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4130,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1096 21),(R Z6265 u105 105),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1976,(R Z7202 u74 74),Z1976,Z1976⟩,(R u125 Z3147 125)⟩,⟨⟨Z276,Z4444,Z276,Z276⟩,⟨Z1324,Z6732,Z1324,Z1324⟩,⟨Z2214,(R Z7353 u99 99),Z2214,Z2214⟩,Z3417⟩,⟨⟨(R (R Z538 u9 9) u15 15),Z4733,(R (R Z538 u9 9) u15 15),(R (R Z538 u9 9) u15 15)⟩,⟨(R u32 Z1523 32),(R Z6892 u99 99),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2399,(R Z7514 u89 89),Z2399,Z2399⟩,Z3651⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z5002,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,⟨(R Z1763 u114 114),Z7058,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7709 u89 89) u122 122),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4262,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1144 u85 85),(R Z6391 u122 122),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u48 Z2041 48),(R Z7225 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z3233 u55 55) u61 61)⟩,⟨⟨Z319,Z4498,Z319,Z319⟩,⟨Z1394,(R (R Z6761 u74 74) u122 122),Z1394,Z1394⟩,⟨(R u48 Z2259 48),Z7401,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3454⟩,⟨⟨Z600,Z4763,Z600,Z600⟩,⟨(R u96 Z1561 96),(R Z6937 u99 99),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 (R u79 Z2436 79) 112),(R Z7543 u122 122),(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,Z3701⟩,⟨⟨(R Z931 u114 114),Z5433,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R Z1844 u52 52),Z7093,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u119 (R u116 Z2867 116) 119),(R (R Z7751 u105 105) u122 122),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩,Z3994⟩⟩,⟨⟨⟨Z159,Z4330,Z159,Z159⟩,⟨(R u32 Z1203 32),(R (R Z6499 u89 89) u99 99),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2084,(R (R Z7263 u74 74) u99 99),Z2084,Z2084⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z374,Z4596,Z374,Z374⟩,⟨(R u32 Z1424 32),Z6798,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2306,(R (R Z7441 u89 89) u122 122),Z2306,Z2306⟩,Z3521⟩,⟨⟨(R u79 Z656 79),Z4905,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 Z1607 96),(R Z6964 u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 (R Z2487 u80 80) 112),Z7589,(R u112 (R Z2487 u80 80) 112),(R u112 (R Z2487 u80 80) 112)⟩,Z3762⟩,⟨⟨(R Z984 u115 115),Z5483,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R Z1922 u117 117),(R Z7134 u122 122),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2999,(R (R Z7800 u105 105) u122 122),Z2999,Z2999⟩,Z4042⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4394,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1242 96),(R Z6596 u99 99),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),(R Z7311 u99 99),(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,Z3340⟩,⟨⟨(R u65 Z443 65),Z4660,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1463,(R Z6837 u89 89),Z1463,Z1463⟩,⟨(R u48 Z2359 48),Z7466,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3589⟩,⟨⟨Z707,Z4953,Z707,Z707⟩,⟨(R u96 Z1652 96),(R (R Z7002 u99 99) u105 105),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7624 u122 122),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3847⟩,⟨⟨(R u116 Z1024 116),Z6061,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1956,(R Z7175 u74 74),Z1956,Z1956⟩,(R Z3049 u115 115),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4150,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1102 21),(R Z6323 u105 105),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2002 u55 55),(R Z7207 u74 74),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R u125 (R Z3156 u117 117) 125)⟩,⟨⟨Z288,Z4458,Z288,Z288⟩,⟨(R (R Z1355 u89 89) u122 122),Z6738,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R (R Z2237 u99 99) u105 105),Z7360,(R (R Z2237 u99 99) u105 105),(R (R Z2237 u99 99) u105 105)⟩,Z3427⟩,⟨⟨Z548,Z4738,Z548,Z548⟩,⟨(R u32 Z1533 32),(R Z6904 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2404 48),(R Z7520 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3660⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z5006,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,⟨(R u51 Z1773 51),(R Z7071 u89 89),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u119 Z2833 119),(R (R Z7716 u89 89) u105 105),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4278,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1159 21),Z6412,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2048 48),(R (R (R Z7241 u74 74) u89 89) u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u125 Z3249 125)⟩,⟨⟨(R u79 Z328 79),Z4526,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1404,(R Z6768 u89 89),Z1404,Z1404⟩,⟨(R u112 Z2273 112),(R Z7408 u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3488⟩,⟨⟨(R Z616 u80 80),Z4800,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u32 Z1576 32),(R Z6948 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2467 48),(R Z7550 u105 105),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3708⟩,⟨⟨Z936,Z5437,Z936,Z936⟩,⟨(R u116 Z1863 116),Z7105,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7766 u122 122),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩,Z4006⟩⟩,⟨⟨⟨Z179,Z4342,Z179,Z179⟩,⟨(R u32 Z1212 32),(R Z6536 u99 99),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2136,(R (R Z7273 u74 74) u105 105),Z2136,Z2136⟩,Z3321⟩,⟨⟨Z379,Z4610,Z379,Z379⟩,⟨(R u32 Z1431 32),Z6804,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u125 Z2329 125),(R Z7446 u105 105),(R u125 Z2329 125),(R u125 Z2329 125)⟩,Z3536⟩,⟨⟨(R u79 Z660 79),Z4910,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1636 32),(R Z6982 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),Z7595,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,Z3810⟩,⟨⟨Z989,Z5500,Z989,Z989⟩,⟨Z1929,(R Z7140 u99 99),Z1929,Z1929⟩,⟨(R u51 Z3008 51),(R (R Z7824 u105 105) u122 122),(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4404,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1255,(R (R Z6641 u105 105) u122 122),Z1255,Z1255⟩,⟨Z2189,Z7318,Z2189,Z2189⟩,Z3378⟩,⟨⟨Z475,Z4672,Z475,Z475⟩,⟨(R u21 Z1477 21),(R Z6851 u99 99),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2363 48),(R Z7480 u122 122),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3614⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4959,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7017 u105 105),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2750,(R Z7689 u89 89),Z2750,Z2750⟩,Z3855⟩,⟨⟨Z1029,(R Z6125 u89 89),Z1029,Z1029⟩,⟨Z1960,(R Z7180 u74 74),Z1960,Z1960⟩,Z3075,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4164,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1134,Z6361,Z1134,Z1134⟩,⟨(R u119 Z2019 119),(R Z7213 u74 74),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R Z3181 u61 61)⟩,⟨⟨Z295,Z4474,Z295,Z295⟩,⟨(R (R Z1359 u74 74) u122 122),Z6743,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2242,(R Z7368 u99 99),Z2242,Z2242⟩,Z3436⟩,⟨⟨Z565,Z4746,Z565,Z565⟩,⟨(R u96 Z1547 96),(R Z6909 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2428 112),(R Z7528 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3668⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5163,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u51 Z1784 51),Z7080,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7733 u99 99),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4290,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u119 Z1181 119),Z6417,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u112 Z2064 112),(R (R Z7248 u74 74) u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u119 Z3254 119)⟩,⟨⟨(R u79 Z340 79),Z4542,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1409 u89 89),(R Z6782 u89 89),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2280 112),(R Z7414 u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3496⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u15 15),Z4807,(R (R (R Z639 u5 5) u9 9) u15 15),(R (R (R Z639 u5 5) u9 9) u15 15)⟩,⟨(R u96 Z1599 96),(R Z6952 u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2473 112),(R Z7578 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3733⟩,⟨⟨Z944,Z5441,Z944,Z944⟩,⟨Z1873,(R (R Z7121 u89 89) u105 105),Z1873,Z1873⟩,⟨Z2958,(R Z7774 u99 99),Z2958,Z2958⟩,Z4018⟩⟩,⟨⟨⟨Z184,Z4354,Z184,Z184⟩,⟨(R u32 Z1219 32),(R Z6569 u99 99),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2150,(R Z7285 u74 74),Z2150,Z2150⟩,Z3326⟩,⟨⟨Z389,Z4628,Z389,Z389⟩,⟨(R u96 Z1445 96),(R Z6811 u105 105),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u125 Z2337 125),(R Z7453 u99 99),(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3555⟩,⟨⟨Z678,Z4915,Z678,Z678⟩,⟨(R u32 Z1642 32),(R Z6987 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R Z7602 u99 99) u122 122),(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩,Z3826⟩,⟨⟨Z1003,Z5687,Z1003,Z1003⟩,⟨Z1934,(R Z7149 u122 122),Z1934,Z1934⟩,(R Z3022 u57 57),Z4066⟩⟩,⟨⟨⟨Z261,Z4414,Z261,Z261⟩,⟨Z1307,(R Z6714 u74 74),Z1307,Z1307⟩,⟨Z2201,(R Z7329 u122 122),Z2201,Z2201⟩,Z3392⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4686,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1489 u61 61),Z6861,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u112 Z2377 112),Z7491,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3618⟩,⟨⟨(R u79 Z762 79),Z4963,(R u79 Z762 79),(R u79 Z762 79)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7034 u122 122),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7695 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3861⟩,⟨⟨(R u116 Z1035 116),(R Z6177 u74 74),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1968,(R Z7188 u74 74),Z1968,Z1968⟩,(R u116 Z3087 116),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4178,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,Z6372,Z1140,Z1140⟩,⟨(R u48 Z2032 48),(R Z7219 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u125 Z3193 125)⟩,⟨⟨Z299,Z4488,Z299,Z299⟩,⟨Z1375,(R Z6750 u74 74),Z1375,Z1375⟩,⟨(R u48 Z2249 48),(R Z7381 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3446⟩,⟨⟨Z588,Z4758,Z588,Z588⟩,⟨(R u96 Z1557 96),(R Z6923 u99 99),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2432 112),(R Z7534 u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3680⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5418,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1822,(R Z7086 u99 99),Z1822,Z1822⟩,⟨(R (R Z2862 u52 52) u55 55),(R Z7739 u99 99),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩,Z3980⟩⟩,⟨⟨⟨Z147,Z4314,Z147,Z147⟩,⟨(R u119 Z1193 119),Z6429,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2071 112),(R (R Z7257 u74 74) u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z353,Z4574,Z353,Z353⟩,⟨(R u32 Z1414 32),Z6791,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2287 112),Z7421,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3512⟩,⟨⟨(R u79 Z646 79),Z4831,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 Z1603 96),(R Z6960 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2478 112),(R Z7583 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3758⟩,⟨⟨(R u51 Z955 51),Z5467,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1899,(R Z7128 u99 99),Z1899,Z1899⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7788 u99 99) u122 122),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4028⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4370,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1235 96),(R (R Z6576 u99 99) u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2159,Z7299,Z2159,Z2159⟩,Z3333⟩,⟨⟨(R Z401 u80 80),Z4652,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u96 Z1452 96),(R Z6831 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2349 48),(R Z7459 u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3561⟩,⟨⟨Z695,Z4920,Z695,Z695⟩,⟨(R u96 Z1647 96),(R Z6994 u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 Z2674 116),Z7610,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3830⟩,⟨⟨(R u116 Z1019 116),Z5980,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1948,(R Z7156 u105 105),Z1948,Z1948⟩,Z3032,Z4074⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4430,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1313,Z6721,Z1313,Z1313⟩,⟨Z2205,(R Z7345 u89 89),Z2205,Z2205⟩,Z3397⟩,⟨⟨Z532,Z4702,Z532,Z532⟩,⟨Z1519,(R Z6875 u122 122),Z1519,Z1519⟩,⟨(R u112 Z2387 112),(R Z7498 u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3635⟩,⟨⟨(R u79 Z767 79),Z4970,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R Z1759 u114 114),(R (R Z7044 u74 74) u99 99),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2780,(R (R (R Z7702 u89 89) u99 99) u122 122),Z2780,Z2780⟩,Z3868⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R Z6207 u74 74) u105 105),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1972,(R Z7194 u74 74),Z1972,Z1972⟩,(R u125 Z3134 125),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4136,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1099 21),(R Z6315 u99 99),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1977,(R (R Z7204 u74 74) u89 89),Z1977,Z1977⟩,(R u125 (R Z3152 u117 117) 125)⟩,⟨⟨Z277,Z4446,Z277,Z277⟩,⟨Z1325,Z6734,Z1325,Z1325⟩,⟨Z2225,(R Z7355 u105 105),Z2225,Z2225⟩,Z3418⟩,⟨⟨Z541,Z4735,Z541,Z541⟩,⟨(R u32 Z1530 32),Z6896,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2401,(R (R Z7515 u89 89) u105 105),Z2401,Z2401⟩,Z3654⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z5003,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,⟨Z1770,(R Z7059 u99 99),Z1770,Z1770⟩,⟨(R Z2786 u114 114),(R Z7710 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4266,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1145 u85 85),Z6396,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2044 48),(R (R Z7238 u74 74) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z3235 u55 55) u61 61)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4502,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,⟨Z1395,(R Z6762 u74 74),Z1395,Z1395⟩,⟨(R u48 Z2260 48),(R Z7402 u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3455⟩,⟨⟨Z601,Z4765,Z601,Z601⟩,⟨Z1570,(R Z6939 u105 105),Z1570,Z1570⟩,⟨(R u112 (R u79 Z2437 79) 112),Z7544,(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3703⟩,⟨⟨(R Z932 u114 114),Z5434,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R u116 Z1856 116),Z7097,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u119 Z2869 119),(R Z7752 u105 105),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z3996⟩⟩,⟨⟨⟨Z160,Z4334,Z160,Z160⟩,⟨(R u32 Z1206 32),(R (R Z6500 u89 89) u99 99),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7267 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z375,Z4598,Z375,Z375⟩,⟨(R u32 Z1425 32),(R Z6799 u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2313,(R Z7442 u89 89),Z2313,Z2313⟩,Z3522⟩,⟨⟨(R u79 Z657 79),Z4906,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 (R u79 Z1608 79) 96),Z6966,(R u96 (R u79 Z1608 79) 96),(R u96 (R u79 Z1608 79) 96)⟩,⟨(R u113 Z2518 113),(R Z7590 u105 105),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3763⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5490,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1923 u117 117),Z7135,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3005,(R Z7801 u105 105),Z3005,Z3005⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4396,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1244 96),(R Z6601 u105 105),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2186 u74 74) u105 105) u122 122),Z7312,(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122)⟩,Z3372⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4662,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨Z1466,(R Z6839 u99 99),Z1466,Z1466⟩,⟨(R u48 Z2360 48),(R Z7469 u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3591⟩,⟨⟨Z717,Z4956,Z717,Z717⟩,⟨(R u96 Z1654 96),(R Z7004 u99 99),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2734,Z7625,Z2734,Z2734⟩,Z3848⟩,⟨⟨(R u116 Z1025 116),Z6063,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1957,(R (R Z7177 u74 74) u89 89),Z1957,Z1957⟩,(R Z3050 u115 115),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4154,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1105 21),Z6349,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2007,(R (R Z7208 u74 74) u105 105),Z2007,Z2007⟩,(R u125 (R Z3157 u117 117) 125)⟩,⟨⟨Z289,Z4462,Z289,Z289⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),(R Z6739 u99 99),(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R (R Z2239 u99 99) u105 105),(R (R Z7363 u99 99) u105 105),(R (R Z2239 u99 99) u105 105),(R (R Z2239 u99 99) u105 105)⟩,Z3432⟩,⟨⟨(R u79 Z550 79),Z4740,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1534 32),(R (R Z6906 u74 74) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2406 48),(R Z7522 u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3661⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5014,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1774,Z7072,Z1774,Z1774⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R Z7724 u89 89) u122 122),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4282,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1160 21),(R Z6413 u99 99),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2050 48),(R (R Z7243 u74 74) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u125 Z3250 125)⟩,⟨⟨Z329,Z4528,Z329,Z329⟩,⟨Z1406,(R Z6770 u99 99),Z1406,Z1406⟩,⟨(R u112 Z2274 112),Z7409,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3491⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z4802,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u32 Z1577 32),Z6949,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2469 48),(R Z7558 u122 122),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3710⟩,⟨⟨Z941,Z5438,Z941,Z941⟩,⟨(R u116 Z1864 116),(R Z7118 u89 89),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2878 116),(R (R Z7769 u99 99) u105 105),(R u116 Z2878 116),(R u116 Z2878 116)⟩,Z4008⟩⟩,⟨⟨⟨Z180,Z4344,Z180,Z180⟩,⟨(R u32 Z1215 32),(R Z6541 u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2144,(R (R (R Z7275 u74 74) u105 105) u122 122),Z2144,Z2144⟩,Z3322⟩,⟨⟨Z380,Z4614,Z380,Z380⟩,⟨(R u32 Z1432 32),(R Z6807 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2330,Z7448,Z2330,Z2330⟩,Z3540⟩,⟨⟨Z669,Z4911,Z669,Z669⟩,⟨(R u32 Z1637 32),(R (R Z6983 u89 89) u99 99),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7597 u99 99),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3813⟩,⟨⟨Z990,Z5503,Z990,Z990⟩,⟨Z1930,(R (R Z7142 u99 99) u122 122),Z1930,Z1930⟩,⟨Z3009,(R Z7825 u105 105),Z3009,Z3009⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4406,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6643 u105 105) u122 122),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2191,Z7322,Z2191,Z2191⟩,Z3380⟩,⟨⟨Z478,Z4678,Z478,Z478⟩,⟨Z1478,(R (R Z6853 u99 99) u122 122),Z1478,Z1478⟩,⟨(R u48 Z2364 48),Z7481,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3615⟩,⟨⟨(R Z721 u80 80),Z4960,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7020 u105 105),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2754,(R (R Z7690 u89 89) u105 105),Z2754,Z2754⟩,Z3858⟩,⟨⟨(R u116 Z1030 116),(R Z6127 u89 89),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1962,(R (R Z7181 u74 74) u105 105),Z1962,Z1962⟩,(R Z3077 u52 52),Z4096⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4166,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1137,(R Z6365 u99 99),Z1137,Z1137⟩,⟨(R u119 Z2023 119),(R (R Z7216 u74 74) u89 89),(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R Z3182 u61 61)⟩,⟨⟨Z296,Z4478,Z296,Z296⟩,⟨Z1360,(R Z6745 u122 122),Z1360,Z1360⟩,⟨(R u48 Z2243 48),(R Z7370 u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3437⟩,⟨⟨Z567,Z4749,Z567,Z567⟩,⟨(R u96 Z1548 96),(R Z6912 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2429 112),Z7529,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3670⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5176,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u51 Z1785 51),Z7082,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z7734 u99 99) u105 105),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4298,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u119 Z1184 119),Z6420,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u112 Z2065 112),(R Z7252 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u119 Z3255 119)⟩,⟨⟨(R u79 Z341 79),Z4546,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1410 u89 89),(R Z6784 u99 99),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2281 112),Z7415,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3505⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4808,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),Z6954,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2474 112),(R (R Z7579 u89 89) u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3735⟩,⟨⟨(R u51 Z945 51),Z5442,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7123 u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2959,(R (R Z7777 u99 99) u105 105),Z2959,Z2959⟩,Z4022⟩⟩,⟨⟨⟨Z185,Z4358,Z185,Z185⟩,⟨(R u32 Z1221 32),(R Z6572 u99 99),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2153,(R (R Z7290 u74 74) u122 122),Z2153,Z2153⟩,Z3327⟩,⟨⟨Z391,Z4634,Z391,Z391⟩,⟨(R u96 Z1446 96),Z6816,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u125 Z2341 125),(R (R Z7454 u99 99) u105 105),(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3557⟩,⟨⟨Z692,Z4916,Z692,Z692⟩,⟨(R u96 Z1643 96),(R (R Z6989 u89 89) u122 122),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 Z2671 116),(R Z7603 u99 99),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3827⟩,⟨⟨Z1010,Z5800,Z1010,Z1010⟩,⟨Z1937,Z7150,Z1937,Z1937⟩,Z3028,Z4068⟩⟩,⟨⟨⟨Z262,Z4416,Z262,Z262⟩,⟨Z1309,Z6717,Z1309,Z1309⟩,⟨Z2202,Z7330,Z2202,Z2202⟩,Z3393⟩,⟨⟨Z512,Z4690,Z512,Z512⟩,⟨(R u125 Z1502 125),(R Z6864 u105 105),(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u112 Z2378 112),(R Z7492 u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3619⟩,⟨⟨(R u79 Z763 79),Z4964,(R u79 Z763 79),(R u79 Z763 79)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7040 u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2774,(R (R Z7697 u89 89) u99 99),Z2774,Z2774⟩,Z3863⟩,⟨⟨Z1036,(R Z6193 u74 74),Z1036,Z1036⟩,⟨Z1969,(R (R Z7191 u74 74) u89 89),Z1969,Z1969⟩,(R u116 Z3098 116),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4182,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,(R Z6373 u105 105),Z1141,Z1141⟩,⟨(R u48 Z2035 48),(R (R Z7220 u74 74) u105 105),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u125 Z3194 125)⟩,⟨⟨Z300,Z4490,Z300,Z300⟩,⟨Z1376,(R Z6751 u74 74),Z1376,Z1376⟩,⟨(R u48 Z2253 48),(R Z7395 u122 122),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3447⟩,⟨⟨Z590,Z4760,Z590,Z590⟩,⟨(R u96 Z1558 96),Z6930,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2433 112),(R (R Z7536 u99 99) u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3684⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5423,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1833,(R Z7088 u105 105),Z1833,Z1833⟩,⟨(R Z2864 u55 55),Z7743,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3986⟩⟩,⟨⟨⟨Z148,Z4318,Z148,Z148⟩,⟨(R u119 Z1194 119),Z6432,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2073 112),(R (R (R Z7258 u74 74) u99 99) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z354,Z4578,Z354,Z354⟩,⟨(R u32 Z1418 32),Z6793,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2292,(R Z7434 u89 89),Z2292,Z2292⟩,Z3514⟩,⟨⟨(R u79 Z647 79),Z4861,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 (R u79 Z1604 79) 96),Z6961,(R u96 (R u79 Z1604 79) 96),(R u96 (R u79 Z1604 79) 96)⟩,⟨(R u112 Z2481 112),(R (R Z7585 u89 89) u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3759⟩,⟨⟨(R u51 Z956 51),Z5468,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R Z1918 u117 117),Z7129,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7789 u99 99),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4030⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4374,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1236 96),(R Z6581 u99 99),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2162,(R Z7300 u105 105),Z2162,Z2162⟩,Z3335⟩,⟨⟨(R Z403 u80 80),Z4654,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u96 Z1456 96),(R (R Z6832 u89 89) u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2350 48),(R Z7461 u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3572⟩,⟨⟨Z697,Z4941,Z697,Z697⟩,⟨(R u96 Z1648 96),(R Z6998 u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7613 u105 105),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3831⟩,⟨⟨Z1021,(R Z5996 u99 99),Z1021,Z1021⟩,⟨Z1950,(R Z7164 u122 122),Z1950,Z1950⟩,Z3035,Z4078⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4434,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1315,(R Z6722 u99 99),Z1315,Z1315⟩,⟨Z2206,(R (R Z7346 u89 89) u105 105),Z2206,Z2206⟩,Z3399⟩,⟨⟨(R (R Z533 u9 9) u15 15),Z4710,(R (R Z533 u9 9) u15 15),(R (R Z533 u9 9) u15 15)⟩,⟨(R u32 Z1520 32),(R Z6881 u122 122),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2388 112),Z7499,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3637⟩,⟨⟨(R u79 Z768 79),Z4972,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨Z1760,(R (R Z7046 u74 74) u105 105),Z1760,Z1760⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7703 u89 89) u99 99),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3873⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R Z6221 u74 74) u122 122),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1973,(R Z7197 u74 74),Z1973,Z1973⟩,(R u125 Z3135 125),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4138,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1100 21),Z6317,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1990,(R Z7205 u74 74),Z1990,Z1990⟩,(R u125 (R Z3153 u117 117) 125)⟩,⟨⟨Z286,Z4450,Z286,Z286⟩,⟨Z1327,Z6735,Z1327,Z1327⟩,⟨Z2234,Z7357,Z2234,Z2234⟩,Z3420⟩,⟨⟨(R u79 Z544 79),Z4736,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u32 Z1531 32),Z6899,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2402 48),(R Z7517 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3656⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z5004,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,⟨(R u51 Z1771 51),(R Z7061 u105 105),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u119 Z2821 119),(R (R Z7713 u89 89) u105 105),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4270,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1146 u85 85),Z6409,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u48 Z2045 48),(R (R (R Z7239 u74 74) u89 89) u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3236 u55 55)⟩,⟨⟨(R Z323 u5 5),Z4506,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1396,Z6765,Z1396,Z1396⟩,⟨(R u48 Z2261 48),Z7403,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3456⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4784,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u32 Z1573 32),Z6944,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2460 48),(R Z7547 u105 105),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3704⟩,⟨⟨(R Z933 u114 114),Z5435,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R u116 Z1858 116),(R Z7098 u99 99),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u119 Z2870 119),(R Z7760 u122 122),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z3998⟩⟩,⟨⟨⟨Z161,Z4336,Z161,Z161⟩,⟨(R u32 Z1209 32),(R Z6501 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7269 u74 74) u122 122),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3317⟩,⟨⟨Z377,Z4602,Z377,Z377⟩,⟨(R u32 Z1426 32),Z6801,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2318 u61 61),(R Z7444 u99 99),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3524⟩,⟨⟨(R u79 Z658 79),Z4907,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1630 32),(R Z6968 u122 122),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2519 113),Z7592,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3764⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5492,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1924,(R Z7137 u99 99),Z1924,Z1924⟩,⟨Z3006,Z7810,Z3006,Z3006⟩,Z4050⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4398,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1245 96),Z6609,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),Z7315,(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,Z3375⟩,⟨⟨Z471,Z4664,Z471,Z471⟩,⟨(R u21 Z1471 21),(R Z6848 u99 99),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2361 48),(R (R Z7471 u105 105) u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3596⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4957,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u96 Z1656 96),(R (R Z7006 u99 99) u122 122),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2748,(R Z7630 u122 122),Z2748,Z2748⟩,Z3849⟩,⟨⟨Z1027,(R Z6065 u99 99),Z1027,Z1027⟩,⟨Z1958,(R Z7178 u74 74),Z1958,Z1958⟩,(R Z3051 u115 115),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4158,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,Z6352,Z1114,Z1114⟩,⟨(R u119 Z2013 119),(R Z7210 u74 74),(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z3158⟩,⟨⟨Z290,Z4466,Z290,Z290⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z6740,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨(R Z2240 u99 99),(R Z7365 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3433⟩,⟨⟨(R u79 Z557 79),Z4744,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1535 32),(R Z6907 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2407 48),Z7523,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3665⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5089,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u51 Z1775 51),(R Z7073 u99 99),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7725 u89 89),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4286,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1173 u55 55),(R Z6415 u99 99),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2058 112),(R (R (R Z7245 u74 74) u89 89) u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u125 (R u119 Z3251 119) 125)⟩,⟨⟨(R u79 Z334 79),Z4530,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1407 u89 89),(R Z6776 u122 122),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2275 112),(R Z7412 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3493⟩,⟨⟨Z618,Z4803,Z618,Z618⟩,⟨(R u32 Z1579 32),(R Z6950 u99 99),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2471 48),Z7559,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3716⟩,⟨⟨Z942,Z5439,Z942,Z942⟩,⟨(R Z1866 u99 99),(R (R Z7119 u89 89) u99 99),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u116 Z2879 116),(R Z7771 u99 99),(R u116 Z2879 116),(R u116 Z2879 116)⟩,Z4010⟩⟩,⟨⟨⟨Z181,Z4346,Z181,Z181⟩,⟨(R u32 Z1216 32),Z6551,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2145,(R (R Z7276 u74 74) u105 105),Z2145,Z2145⟩,Z3323⟩,⟨⟨Z382,Z4618,Z382,Z382⟩,⟨(R u96 Z1440 96),Z6808,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u125 Z2331 125),(R Z7450 u122 122),(R u125 Z2331 125),(R u125 Z2331 125)⟩,Z3543⟩,⟨⟨Z671,Z4912,Z671,Z671⟩,⟨(R u32 Z1638 32),(R Z6984 u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7598 u99 99) u105 105),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3816⟩,⟨⟨Z991,Z5606,Z991,Z991⟩,⟨Z1931,(R Z7143 u99 99),Z1931,Z1931⟩,⟨Z3018,(R (R Z7830 u105 105) u122 122),Z3018,Z3018⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4408,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6684,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2192,(R Z7323 u99 99),Z2192,Z2192⟩,Z3384⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4680,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u21 Z1480 21),(R Z6854 u99 99),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2375 112),(R Z7486 u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3616⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4961,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1712,(R Z7028 u122 122),Z1712,Z1712⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7692 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3859⟩,⟨⟨(R u116 Z1031 116),Z6137,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1966,(R (R Z7185 u74 74) u122 122),Z1966,Z1966⟩,(R Z3078 u52 52),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4170,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1138,(R Z6367 u99 99),Z1138,Z1138⟩,⟨(R Z2025 u99 99),(R Z7217 u74 74),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z3184⟩,⟨⟨Z297,Z4482,Z297,Z297⟩,⟨Z1371,Z6746,Z1371,Z1371⟩,⟨(R u48 Z2247 48),(R Z7378 u105 105),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3439⟩,⟨⟨Z580,Z4752,Z580,Z580⟩,⟨(R u96 Z1549 96),(R (R Z6914 u74 74) u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2430 112),(R Z7531 u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3672⟩,⟨⟨Z883,Z5314,Z883,Z883⟩,⟨(R Z1787 u33 33),(R Z7084 u89 89),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2840,(R Z7736 u99 99),Z2840,Z2840⟩,Z3976⟩⟩,⟨⟨⟨Z113,Z4302,Z113,Z113⟩,⟨Z1191,(R Z6421 u105 105),Z1191,Z1191⟩,⟨(R u112 Z2067 112),(R (R Z7254 u74 74) u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u79 Z346 79),Z4558,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1412 u89 89),Z6785,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2285 112),(R Z7416 u105 105),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3509⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u15 15),Z4809,(R (R (R Z644 u5 5) u9 9) u15 15),(R (R (R Z644 u5 5) u9 9) u15 15)⟩,⟨(R u96 (R u79 Z1601 79) 96),(R Z6956 u122 122),(R u96 (R u79 Z1601 79) 96),(R u96 (R u79 Z1601 79) 96)⟩,⟨(R u112 Z2475 112),(R Z7580 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3739⟩,⟨⟨(R u51 Z946 51),Z5454,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7125 u89 89) u122 122),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2962,(R (R (R Z7779 u99 99) u105 105) u122 122),Z2962,Z2962⟩,Z4024⟩⟩,⟨⟨⟨Z186,Z4362,Z186,Z186⟩,⟨(R u96 Z1229 96),(R (R Z6573 u99 99) u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2156,Z7297,Z2156,Z2156⟩,Z3328⟩,⟨⟨Z392,Z4642,Z392,Z392⟩,⟨(R u96 Z1450 96),(R Z6829 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2343 u105 105),(R Z7456 u99 99),(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3559⟩,⟨⟨Z693,Z4918,Z693,Z693⟩,⟨(R u96 Z1644 96),(R Z6990 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 Z2672 116),(R Z7605 u105 105),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3828⟩,⟨⟨(R Z1014 u52 52),Z5955,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1942,(R Z7153 u105 105),Z1942,Z1942⟩,Z3029,Z4070⟩⟩,⟨⟨⟨Z263,Z4422,Z263,Z263⟩,⟨Z1310,Z6718,Z1310,Z1310⟩,⟨Z2203,(R Z7343 u89 89),Z2203,Z2203⟩,Z3394⟩,⟨⟨Z521,Z4692,Z521,Z521⟩,⟨(R u125 Z1508 125),(R (R Z6866 u105 105) u122 122),(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u112 Z2385 112),(R Z7494 u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3620⟩,⟨⟨(R u79 Z764 79),Z4968,(R u79 Z764 79),(R u79 Z764 79)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7042 u74 74) u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2775,(R (R (R Z7698 u89 89) u99 99) u105 105),Z2775,Z2775⟩,Z3864⟩,⟨⟨(R u21 Z1044 21),(R (R Z6197 u74 74) u99 99),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1970,(R Z7192 u74 74),Z1970,Z1970⟩,(R Z3101 u122 122),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4186,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1142 u85 85),Z6381,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2038 48),(R Z7222 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3210 u122 122)⟩,⟨⟨Z307,Z4492,Z307,Z307⟩,⟨Z1380,(R (R Z6753 u74 74) u89 89),Z1380,Z1380⟩,⟨(R u48 Z2254 48),Z7398,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3451⟩,⟨⟨Z591,Z4761,Z591,Z591⟩,⟨(R u96 Z1559 96),Z6933,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 (R u79 Z2434 79) 112),(R Z7537 u99 99),(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,Z3688⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5431,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1840,Z7090,Z1840,Z1840⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7745 u122 122),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z3990⟩⟩,⟨⟨⟨Z150,Z4320,Z150,Z150⟩,⟨(R Z1195 u85 85),Z6444,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2074 112),(R (R Z7260 u74 74) u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z365,Z4590,Z365,Z365⟩,⟨(R u32 Z1419 32),(R Z6795 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2295,(R (R Z7435 u89 89) u99 99),Z2295,Z2295⟩,Z3515⟩,⟨⟨(R u79 Z648 79),Z4876,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 Z1605 96),(R Z6962 u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2482 112),(R Z7586 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3760⟩,⟨⟨(R Z957 u17 17),Z5469,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1919,(R Z7130 u105 105),Z1919,Z1919⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7794 u99 99) u122 122),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4034⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4386,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1238 96),(R Z6583 u99 99),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2183 u105 105) u122 122),Z7307,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3337⟩,⟨⟨(R Z404 u80 80),Z4656,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u96 Z1457 96),(R Z6834 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2351 48),Z7463,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3577⟩,⟨⟨Z705,Z4945,Z705,Z705⟩,⟨(R u96 Z1649 96),Z6999,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7615 u105 105) u122 122),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3832⟩,⟨⟨(R u116 Z1022 116),(R Z6035 u74 74),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1954,(R Z7170 u122 122),Z1954,Z1954⟩,(R Z3046 u115 115),Z4080⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4438,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1316,Z6726,Z1316,Z1316⟩,⟨Z2209,(R (R Z7350 u89 89) u122 122),Z2209,Z2209⟩,Z3412⟩,⟨⟨(R (R Z534 u9 9) u15 15),Z4714,(R (R Z534 u9 9) u15 15),(R (R Z534 u9 9) u15 15)⟩,⟨(R u32 Z1521 32),Z6887,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2389 112),(R Z7512 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3639⟩,⟨⟨(R u79 Z769 79),Z4980,(R u79 Z769 79),(R u79 Z769 79)⟩,⟨(R Z1761 u114 114),(R (R Z7050 u74 74) u122 122),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7705 u89 89) u105 105),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3874⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z6237,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1974,(R (R Z7199 u74 74) u122 122),Z1974,Z1974⟩,(R u125 Z3137 125),Z4118⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27822 ok27822)
