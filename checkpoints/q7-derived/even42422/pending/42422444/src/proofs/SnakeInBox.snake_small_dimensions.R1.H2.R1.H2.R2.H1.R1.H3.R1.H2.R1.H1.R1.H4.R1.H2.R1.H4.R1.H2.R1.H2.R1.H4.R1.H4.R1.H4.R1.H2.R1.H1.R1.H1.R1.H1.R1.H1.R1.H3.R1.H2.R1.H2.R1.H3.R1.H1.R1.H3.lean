import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s29124 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 7822230214356251344912) (lf 2113546) (lf 2113546)) (node (lf 64324987412517) (lf 141296371859464) (lf 64324987412517) (lf 64324987412517)) (node (lf 7986667543) (lf 78067741655054) (lf 7986667543) (lf 7986667543)) (lf 68727732019293)) (node (node (lf 9961593105864873598986) (lf 8043492070646436053020) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8523341883) (lf 141303619682324) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 7248052244) (lf 14832803997) (lf 14832803997)) (lf 3277077)) (node (node (lf 48929945346069) (lf 6862999537914772619308) (lf 48929945346069) (lf 48929945346069)) (node (lf 179226167328839) (lf 141302814326888) (lf 179226167328839) (lf 179226167328839)) (node (lf 1621361844068098120) (lf 891795196839772182) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3211591)) (node (node (lf 1491112) (lf 9372080995515052818484) (lf 1491112) (lf 1491112)) (node (lf 61028197523471) (lf 9002893888271801679880) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664461525) (lf 137447141638194) (lf 139104664461525) (lf 139104664461525)) (lf 3408249))) (node (node (node (lf 92919001325701) (lf 7379400274593406222360) (lf 92919001325701) (lf 92919001325701)) (node (lf 16577405111) (lf 891789696731193356) (lf 16577405111) (lf 16577405111)) (node (lf 9076798002144061472918) (lf 891790796242845710) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 115457138711704186634616894)) (node (node (lf 44531361882121) (lf 9371909845535072895004) (lf 44531361882121) (lf 44531361882121)) (node (lf 1056831) (lf 1157559254720086038) (lf 1056831) (lf 1056831)) (node (lf 14967070927) (lf 107759522054164) (lf 14967070927) (lf 14967070927)) (lf 3490077)) (node (node (lf 12550660243) (lf 9371783753541599313964) (lf 12550660243) (lf 12550660243)) (node (lf 99135754527527676485861384) (lf 1157562559697469558) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925227) (lf 1044942872669356068) (lf 1925227) (lf 1925227)) (lf 3227987)) (node (node (lf 7181017099) (lf 9298122885732774887482) (lf 7181017099) (lf 7181017099)) (node (lf 7583965261) (lf 639588120282644492) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672215) (lf 1126007667170312260) (lf 140204444672215) (lf 140204444672215)) (lf 3383707))) (node (node (node (lf 15944059559947) (lf 8043492068447412797464) (lf 15944059559947) (lf 15944059559947)) (node (lf 12416622761) (lf 141296773922830) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 882783599538503694) (lf 14564384921) (lf 14564384921)) (lf 3187075)) (node (node (lf 46732801155093) (lf 7822203200455068467230) (lf 46732801155093) (lf 46732801155093)) (node (lf 2105533) (lf 137447141048353) (lf 2105533) (lf 2105533)) (node (lf 729121) (lf 134148204101652) (lf 729121) (lf 729121)) (lf 3457321)) (node (node (lf 14832607389) (lf 9371900847131911159852) (lf 14832607389) (lf 14832607389)) (node (lf 8560262142083443769540) (lf 74770146295816) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429788193594314407980) (lf 1126027458379579428) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3490145)) (node (node (lf 103365905588364) (lf 9372081009808703979598) (lf 103365905588364) (lf 103365905588364)) (node (lf 6107619413) (lf 9002686724887965515788) (lf 6107619413) (lf 6107619413)) (node (lf 113643749955257345633878072) (lf 1126027458379612264) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 9371630615761105649680))) (node (node (node (lf 112710479093893) (lf 7822257240352062128152) (lf 112710479093893) (lf 112710479093893)) (node (lf 8389107757) (lf 2416189460) (lf 8389107757) (lf 8389107757)) (node (lf 2056411) (lf 9076897040647423164430) (lf 2056411) (lf 2056411)) (lf 3383707)) (node (node (lf 118207768879251) (lf 8855401012569777553438) (lf 118207768879251) (lf 118207768879251)) (node (lf 112713432342661) (lf 107762944933956) (lf 112713432342661) (lf 112713432342661)) (node (lf 1712289) (lf 1107967979624366102) (lf 1712289) (lf 1712289)) (lf 3391803)) (node (node (lf 270365) (lf 9297996778346138517550) (lf 270365) (lf 270365)) (node (lf 59929625468997) (lf 1044909887320260616) (lf 59929625468997) (lf 59929625468997)) (node (lf 140753663295664) (lf 1107993268392067122) (lf 140753663295664) (lf 140753663295664)) (lf 3285391)) (node (node (lf 11879702673) (lf 10805583892) (lf 11879702673) (lf 11879702673)) (node (lf 1098999269854716100) (lf 1098955282677383180) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 13946297033705294348346) (lf 7822131135164449013776)))) (node (node (node (node (lf 13221568645) (lf 7527172381168909221904) (lf 13221568645) (lf 13221568645)) (node (lf 134153036562613) (lf 88520081440780) (lf 134153036562613) (lf 134153036562613)) (node (lf 103367511432038939215052822) (lf 1044913185855012878) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 114852675792889672121417788)) (node (node (lf 113811198828687) (lf 7379454319987958022172) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819325103) (lf 88520752660502) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 137447141048340) (lf 1826911) (lf 1826911)) (lf 3277079)) (node (node (lf 84628054252200188107194376) (lf 7822230229749414133804) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 14362935495) (lf 7382859809) (lf 14362935495) (lf 14362935495)) (node (lf 136905372803301) (lf 1107967979624955926) (lf 136905372803301) (lf 136905372803301)) (lf 3342663)) (node (node (lf 57727112224777) (lf 9371864823832450269238) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858267791) (lf 1044909887589253128) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150688575524852891828) (lf 1126034055449444402) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3506553))) (node (node (node (lf 110511187435657) (lf 8855139800492854706200) (lf 110511187435657) (lf 110511187435657)) (node (lf 1107989974287310998) (lf 76973061971980) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973401673) (lf 1098956382188896270) (lf 5973401673) (lf 5973401673)) (lf 1153061709118423230)) (node (node (lf 79724190736521) (lf 6420223629252828135454) (lf 79724190736521) (lf 79724190736521)) (node (lf 1056825) (lf 17247387684) (lf 1056825) (lf 1056825)) (node (lf 17114587351) (lf 1044943972181000212) (lf 17114587351) (lf 17114587351)) (lf 3440927)) (node (node (lf 119857371906194) (lf 9150485875051465343020) (lf 119857371906194) (lf 119857371906194)) (node (lf 110514274869385) (lf 630578721870413832) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255299691) (lf 1107993268392067108) (lf 8255299691) (lf 8255299691)) (lf 3391829)) (node (node (lf 1342130966965370924) (lf 9298276008120105762874) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7583965201) (lf 76968230027276) (lf 7583965201) (lf 7583965201)) (node (lf 140204310192311) (lf 9224471022924181962820) (lf 140204310192311) (lf 140204310192311)) (lf 3539327))) (node (node (node (lf 24740957921293) (lf 7822194189957278826520) (lf 24740957921293) (lf 24740957921293)) (node (lf 1531963) (lf 1157532865903755278) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 9224254820455253835790) (lf 16711885001) (lf 16711885001)) (lf 3252619)) (node (node (lf 1243039680132513813) (lf 7600869293167915466782) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1450145) (lf 141300398063666) (lf 1450145) (lf 1450145)) (node (lf 1827033) (lf 135247849963540) (lf 1827033) (lf 1827033)) (lf 3244331)) (node (node (lf 10551816850933027094542) (lf 9371909854331165917228) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 8560262142083443769480) (lf 74774038609928) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826572574799) (lf 137447141638180) (lf 69826572574799) (lf 69826572574799)) (lf 3195235)) (node (node (lf 7449468943) (lf 9372026969911710318676) (lf 7449468943) (lf 7449468943)) (node (lf 22683533398) (lf 891789696731217932) (lf 22683533398) (lf 22683533398)) (node (lf 136905641238745) (lf 135247849963628) (lf 136905641238745) (lf 136905641238745)) (lf 7822122127965194256400))) (node (node (node (lf 918828891648401540) (lf 8043744270026546003992) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12685107357) (lf 17247387668) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 882787994900283412) (lf 6241869853) (lf 6241869853)) (lf 3178765)) (node (node (lf 100615985488019) (lf 7379508369780556333096) (lf 100615985488019) (lf 100615985488019)) (node (lf 117111747289221) (lf 1098986069003108385) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 1044917583901769750) (lf 1990885) (lf 1990885)) (lf 3408193)) (node (node (lf 1319069) (lf 9298140893534214635566) (lf 1319069) (lf 1319069)) (node (lf 12249124504285802504204) (lf 1107960283042971656) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16846348531) (lf 108859033698354) (lf 16846348531) (lf 16846348531)) (lf 3482023)) (node (node (lf 11879653521) (lf 1157502079175065608) (lf 11879653521) (lf 11879653521)) (node (lf 134155184283844) (lf 882782500161093644) (lf 134155184283844) (lf 134155184283844)) (lf 140204713140443) (lf 7379454313390888255504)))) (node (node (node (node (lf 22541666230281) (lf 9371864802941729341456) (lf 22541666230281) (lf 22541666230281)) (node (lf 134153036562613) (lf 76968230133772) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804653068487) (lf 1107963581577723918) (lf 135804653068487) (lf 135804653068487)) (lf 1153060609606975708)) (node (node (lf 113261375897743) (lf 9371720694350722990108) (lf 113261375897743) (lf 113261375897743)) (node (lf 12819292319) (lf 882794047717539862) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 7248166932) (lf 6376087583) (lf 6376087583)) (lf 3424537)) (node (node (lf 972878685320454294) (lf 9150395803058917769260) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 48933166964805) (lf 141303753916524) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803241) (lf 108856349179940) (lf 136905372803241) (lf 136905372803241)) (lf 3490121)) (node (node (lf 11879653513) (lf 9371909859828724056118) (lf 11879653513) (lf 11879653513)) (node (lf 122609439662223) (lf 1125974681821478920) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827109511255) (lf 9002902928456405270596) (lf 69827109511255) (lf 69827109511255)) (lf 3244411))) (node (node (node (lf 900803498022609028) (lf 6420178589958019465240) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8120639541) (lf 88520082178060) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 1044913185855258638) (lf 8120901717) (lf 8120901717)) (lf 1056893)) (node (node (lf 97316510998665) (lf 7895963155152276619294) (lf 97316510998665) (lf 97316510998665)) (node (lf 1564861) (lf 108860308766756) (lf 1564861) (lf 1564861)) (node (lf 17114587295) (lf 1107994367903711252) (lf 17114587295) (lf 17114587295)) (lf 3178789)) (node (node (lf 1286173) (lf 9150503889449974857772) (lf 1286173) (lf 1286173)) (node (lf 119310502125705) (lf 639585916293333000) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792478797) (lf 108859033698340) (lf 68726792478797) (lf 68726792478797)) (lf 3391835)) (node (node (lf 1417261) (lf 9372026963314640552008) (lf 1417261) (lf 1417261)) (node (lf 14027448465) (lf 76973061865484) (lf 14027448465) (lf 14027448465)) (node (lf 1144050661371592886) (lf 9224416980828165046342) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 6346364587667236257808))) (node (node (node (lf 9887797121270329483274) (lf 7822203197156533583896) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16845873339) (lf 88520216379406) (lf 16845873339) (lf 16845873339)) (node (lf 1794139) (lf 1044913186124136462) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 47832447000599) (lf 9371765731446508404766) (lf 47832447000599) (lf 47832447000599)) (node (lf 1613893) (lf 17247862834) (lf 1613893) (lf 1613893)) (node (lf 1810649) (lf 1126035154961088532) (lf 1810649) (lf 1810649)) (lf 3162419)) (node (node (lf 86441664369572614550765582) (lf 9298239971626505338924) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 15772377293) (lf 1125974681820758024) (lf 15772377293) (lf 15772377293)) (node (lf 13503584177088541573198) (lf 1108019656671526948) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3342691)) (node (node (lf 3288719401) (lf 9372081014206750490710) (lf 3288719401) (lf 3288719401)) (node (lf 7852433477) (lf 1098955282677268492) (lf 7852433477) (lf 7852433477)) (node (lf 9445854496202495295672) (lf 1126035154961088622) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 9371648630159615164432))) (node (node (node (lf 17043571204107) (lf 9372062965723380514840) (lf 17043571204107) (lf 17043571204107)) (node (lf 16980091061) (lf 108862456250388) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 82470754238484) (lf 6241755165) (lf 6241755165)) (lf 3260687)) (node (node (lf 819742003801809042) (lf 9372026945722454507560) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1026932878649892996) (lf 1157562556342026308) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638241477) (lf 1107967979624480790) (lf 15638241477) (lf 15638241477)) (lf 3547567)) (node (node (lf 1315079681447624741) (lf 7822257255745224917044) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14832738501) (lf 1044909887320375304) (lf 14832738501) (lf 14832738501)) (node (lf 68727597867061) (lf 127550597431346) (lf 68727597867061) (lf 68727597867061)) (lf 3277173)) (node (node (lf 168228903354419) (lf 141296371138568) (lf 168228903354419) (lf 168228903354419)) (node (lf 7986683991) (lf 891789699415851020) (lf 7986683991) (lf 7986683991)) (lf 140204578660539) (lf 7822194185559232315408)))) (node (node (node (node (lf 1188989886728962057) (lf 5829873772398985314328) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 65425170161715) (lf 141296639819788) (lf 65425170161715) (lf 65425170161715)) (node (lf 1108007568621101254) (lf 7231799294908138962958) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 2089087)) (node (node (lf 44531361898509) (lf 9371765730346996776988) (lf 44531361898509) (lf 44531361898509)) (node (lf 17114325151) (lf 1157552657650221078) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 137447141163028) (lf 8523604047) (lf 8523604047)) (lf 3375389)) (node (node (lf 12550660253) (lf 7379535393577343860780) (lf 12550660253) (lf 12550660253)) (node (lf 57729796874309) (lf 137447611514990) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117024664621449384) (lf 134148203626532) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3539277)) (node (node (lf 15637749897) (lf 8855364999165921312826) (lf 15637749897) (lf 15637749897)) (node (lf 5436465225) (lf 639588115316588556) (lf 5436465225) (lf 5436465225)) (node (lf 1684415537923154006) (lf 9224416979728653418564) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3391869))) (node (node (node (lf 1006739467) (lf 7526983234382605828120) (lf 1006739467) (lf 1006739467)) (node (lf 12416639157) (lf 88520215658510) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 1107963581577969678) (lf 8120901657) (lf 8120901657)) (lf 2105597)) (node (node (lf 7674638256168252833928) (lf 8043555122140730982430) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 2105535) (lf 17247862820) (lf 2105535) (lf 2105535)) (node (lf 761937) (lf 1099005860212703252) (lf 761937) (lf 761937)) (lf 3309861)) (node (node (lf 10478164998020239958028) (lf 9371873825534146887724) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 119310502109321) (lf 9002650693891923230728) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930605) (lf 127550597431332) (lf 68727060930605) (lf 68727060930605)) (lf 3375457)) (node (node (lf 59926403915789) (lf 9298276018015710412876) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948553) (lf 675616912335618060) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955258445950943320) (lf 1107994367904038982) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 7379382255796850196496))) (node (node (node (lf 95118293082253) (lf 7896017195049270280216) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094124061) (lf 1098966829294845966) (lf 4094124061) (lf 4094124061)) (node (lf 16846135515) (lf 1107963581578444814) (lf 16846135515) (lf 16846135515)) (lf 3449251)) (node (node (lf 1252047979033067543) (lf 9297996769550045495326) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 178126521434181) (lf 141304022384690) (lf 178126521434181) (lf 178126521434181)) (node (lf 1777873) (lf 1044917583901655062) (lf 1777873) (lf 1777873)) (lf 3309875)) (node (node (lf 14966579343) (lf 9372080991117006307372) (lf 14966579343) (lf 14966579343)) (node (lf 15705161932) (lf 675614718144200712) (lf 15705161932) (lf 15705161932)) (node (lf 62129856946225) (lf 1044942872669356082) (lf 62129856946225) (lf 62129856946225)) (lf 3244397)) (node (node (lf 7583703081) (lf 9298276037806919712880) (lf 7583703081) (lf 7583703081)) (node (lf 64327135043605) (lf 891789696731332620) (lf 64327135043605) (lf 64327135043605)) (lf 68727732002875) (lf 6641539514444890226704))) (node (node (node (lf 25840603750411) (lf 6420178592157042720796) (lf 25840603750411) (lf 25840603750411)) (node (lf 9298010295745849426076) (lf 17247862804) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16980353243) (lf 3355738132) (lf 16980353243) (lf 16980353243)) (lf 3457297)) (node (node (lf 963870386419851410) (lf 8855220876281263800364) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 47834058006599) (lf 108859033698337) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 882787997585014806) (lf 66528037642313) (lf 66528037642313)) (lf 3260741)) (node (node (lf 160532187676709) (lf 9371864822732938641460) (lf 160532187676709) (lf 160532187676709)) (node (lf 990906280989720716) (lf 1107960283043086344) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1675405039931916340) (lf 1126027458379579442) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3252619)) (node (node (lf 31339638579237) (lf 882794046778015752) (lf 31339638579237) (lf 31339638579237)) (node (lf 7986733143) (lf 1125976880844734476) (lf 7986733143) (lf 7986733143)) (lf 9298289549712696230074) (lf 9150359758868735950864))))) (node (node (node (node (node (lf 1204357) (lf 7379517363785671557136) (lf 1204357) (lf 1204357)) (node (lf 64324987412501) (lf 1157559253780561928) (lf 64324987412501) (lf 64324987412501)) (node (lf 65427317907527) (lf 78068681179150) (lf 65427317907527) (lf 65427317907527)) (lf 68727732019261)) (node (node (lf 96217938927759) (lf 8855148809891132719132) (lf 96217938927759) (lf 96217938927759)) (node (lf 4228309023) (lf 141303753916436) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 7382269972) (lf 16980353229) (lf 16980353229)) (lf 3293461)) (node (node (lf 31337759301641) (lf 7379508371979579588652) (lf 31337759301641) (lf 31337759301641)) (node (lf 118211393167559) (lf 1157559260223012968) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361844068098088) (lf 9224263832052555104278) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3227975)) (node (node (lf 1491118) (lf 9297996782744185028662) (lf 1491118) (lf 1491118)) (node (lf 12322920488879407095878) (lf 8560181037701221892104) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 9298276040563618513108) (lf 134148204118066) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3424633))) (node (node (node (lf 110511187370117) (lf 7600761203478323494936) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819292311) (lf 891801246301208588) (lf 12819292311) (lf 12819292311)) (node (lf 1108007568553853078) (lf 1044913185855143950) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 115457138711704186097745982)) (node (node (lf 82209907429036952849072140) (lf 9372026939125384740892) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 499769) (lf 1107974029086474262) (lf 499769) (lf 499769)) (node (lf 17114587355) (lf 1098986069003108372) (lf 17114587355) (lf 17114587355)) (lf 3522845)) (node (node (lf 14698143891) (lf 7896107278036934131756) (lf 14698143891) (lf 14698143891)) (node (lf 114912455614661) (lf 5239505895649074839560) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 107759387836452) (lf 7449976939) (lf 7449976939)) (lf 3277139)) (node (node (lf 7181131823) (lf 8855419042361449857082) (lf 7181131823) (lf 7181131823)) (node (lf 5436448785) (lf 9002650696090946486284) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672183) (lf 1098986069003452484) (lf 140204444672183) (lf 140204444672183)) (lf 3408255))) (node (node (node (lf 42332338626571) (lf 8855148807692109463576) (lf 42332338626571) (lf 42332338626571)) (node (lf 12416524441) (lf 88520215904270) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 882783599672721422) (lf 14564368585) (lf 14564368585)) (lf 3195139)) (node (node (lf 46732801187861) (lf 6715425577628246376478) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515697) (lf 137449758998564) (lf 1515697) (lf 1515697)) (node (lf 663585) (lf 135247849947156) (lf 663585) (lf 663585)) (lf 3506473)) (node (node (lf 990895282853224588) (lf 8855401020266358947884) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 7969930299079227113608) (lf 882780298318872584) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429734148749316948012) (lf 7382859812) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3514795)) (node (node (lf 12617883788) (lf 9371909876321398472788) (lf 12617883788) (lf 12617883788)) (node (lf 185823505596500) (lf 9224047653772882788364) (lf 185823505596500) (lf 185823505596500)) (node (lf 136905775554793) (lf 1099005860212752488) (lf 136905775554793) (lf 136905775554793)) (lf 5829873768000938803216))) (node (node (node (lf 112711552966797) (lf 8855274908481676066840) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107741) (lf 10804822036) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 9224470993237368012814) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 100615985504407) (lf 9372026940224896368670) (lf 100615985504407) (lf 100615985504407)) (node (lf 117111478853765) (lf 141300398391364) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445732885817342951584) (lf 1125982378402283542) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522875)) (node (node (lf 270361) (lf 9371783754641110941742) (lf 270361) (lf 270361)) (node (lf 51132458639373) (lf 74774038741000) (lf 51132458639373) (lf 51132458639373)) (node (lf 1153054011328954544) (lf 1126007667169984562) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3342703)) (node (node (lf 16174686383) (lf 141302814277665) (lf 16174686383) (lf 16174686383)) (node (lf 120960776315076) (lf 1107962482066341900) (lf 120960776315076) (lf 120960776315076)) (lf 13946306040904549089338) (lf 7895918111459421437968)))) (node (node (node (node (lf 13221601413) (lf 7822320286348798918672) (lf 13221601413) (lf 13221601413)) (node (lf 134153036562613) (lf 141296639574028) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804250415303) (lf 78072573493262) (lf 135804250415303) (lf 135804250415303)) (lf 114852675792886373586534460)) (node (node (lf 95668115996815) (lf 6641602571436743295004) (lf 95668115996815) (lf 95668115996815)) (node (lf 12819325087) (lf 141297310793750) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 107756703334420) (lf 6376087639) (lf 6376087639)) (lf 3293463)) (node (node (lf 119307280507017) (lf 7896017206044386557996) (lf 119307280507017) (lf 119307280507017)) (node (lf 14362984647) (lf 10805428332) (lf 14362984647) (lf 14362984647)) (node (lf 136904835899561) (lf 1125982378402873366) (lf 136904835899561) (lf 136904835899561)) (lf 3375433)) (node (node (lf 10920724719606218129416) (lf 9371873831031705026614) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14966972615) (lf 1044909887723470856) (lf 14966972615) (lf 14966972615)) (node (lf 9298262528114529304756) (lf 8560181070686570725444) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3539321))) (node (node (node (lf 110512261177481) (lf 9371648634557661675544) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825655833) (lf 88520082161676) (lf 3825655833) (lf 3825655833)) (node (lf 8120901719) (lf 1125977980355772430) (lf 8120901719) (lf 8120901719)) (lf 1153061708849987774)) (node (node (lf 114908697059469) (lf 6862945487022662680606) (lf 114908697059469) (lf 114908697059469)) (node (lf 401441) (lf 107756703219745) (lf 401441) (lf 401441)) (node (lf 14967038111) (lf 108858899480596) (lf 14967038111) (lf 14967038111)) (lf 3473695)) (node (node (lf 119859250970780) (lf 9298059827641410191404) (lf 119859250970780) (lf 119859250970780)) (node (lf 128107132035271) (lf 9076428662987640897544) (lf 128107132035271) (lf 128107132035271)) (node (lf 909419) (lf 1126007667169984548) (lf 909419) (lf 909419)) (lf 3424597)) (node (node (lf 1342130966160048138) (lf 9372062984415078187066) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 14027448525) (lf 76969169551372) (lf 14027448525) (lf 14027448525)) (node (lf 1144050661371822294) (lf 9224480030123436720196) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 5756068777307456864272))) (node (node (node (lf 42333143965709) (lf 9371720692151699734552) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228341811) (lf 891790796242821134) (lf 4228341811) (lf 4228341811)) (node (lf 14564270233) (lf 891790798793261070) (lf 14564270233) (lf 14564270233)) (lf 3260675)) (node (node (lf 1237015) (lf 7896017198347805163550) (lf 1237015) (lf 1237015)) (node (lf 2105521) (lf 108862456250418) (lf 2105521) (lf 2105521)) (node (lf 1827025) (lf 137447141654548) (lf 1827025) (lf 1827025)) (lf 3260715)) (node (node (lf 10551960966121102950414) (lf 8855419034664868462636) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 8560262142083443753096) (lf 74774172827656) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826572574767) (lf 134148204118052) (lf 69826572574767) (lf 69826572574767)) (lf 3228003)) (node (node (lf 11879702671) (lf 9372081013107238862932) (lf 11879702671) (lf 11879702671)) (node (lf 1744981) (lf 1044912086343516172) (lf 1744981) (lf 1744981)) (node (lf 136905641238713) (lf 137447141654636) (lf 136905641238713) (lf 136905641238713)) (lf 7895909104260166680592))) (node (node (node (lf 918828892453732493) (lf 8855401009271242670104) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16980091067) (lf 107756703195156) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 891795194289242132) (lf 8389369941) (lf 8389369941)) (lf 3244301)) (node (node (lf 118208171532435) (lf 9371765736944066543656) (lf 118208171532435) (lf 118208171532435)) (node (lf 125907840311429) (lf 1157559257807093828) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990891) (lf 82470620250134) (lf 1990891) (lf 1990891)) (lf 3440961)) (node (node (lf 1319065) (lf 9298239972726016966702) (lf 1319065) (lf 1319065)) (node (lf 100344827939109294114897932) (lf 1125974681820889096) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 137455464251635) (lf 1098987168514752562) (lf 137455464251635) (lf 137455464251635)) (lf 3506545)) (node (node (lf 16174686377) (lf 725157614459142152) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269854716100) (lf 9002893890470824935436) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 139105067229403) (lf 6641602564839673528336)))) (node (node (node (node (lf 40133852274697) (lf 8043735258429244735504) (lf 40133852274697) (lf 40133852274697)) (node (lf 1499191) (lf 88520081571852) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1125977980355641358) (lf 122609976533143) (lf 122609976533143)) (lf 1153060609606975676)) (node (node (lf 1187857) (lf 7379481341585722294300) (lf 1187857) (lf 1187857)) (node (lf 17114325175) (lf 891795194289332246) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 7382384660) (lf 6376054863) (lf 6376054863)) (lf 3473689)) (node (node (lf 7969822190145161576584) (lf 9297969755648862617644) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 57729259987013) (lf 141304022384748) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789159081) (lf 127550328553508) (lf 132506789159081) (lf 132506789159081)) (lf 3539273)) (node (node (lf 15637815465) (lf 9372026953419035902006) (lf 15637815465) (lf 15637815465)) (node (lf 999913480378695822) (lf 1098953083654619144) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69827109511223) (lf 9076689904751377694788) (lf 69827109511223) (lf 69827109511223)) (lf 3277179))) (node (node (node (lf 900812294115631236) (lf 6641539518842936737816) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3825541145) (lf 1098966829160628236) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 78072573739022) (lf 5973385241) (lf 5973385241)) (lf 1056889)) (node (node (lf 114908697043081) (lf 6641602572536254922782) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564857) (lf 141300532297764) (lf 1564857) (lf 1564857)) (node (lf 778333) (lf 1126008766681628692) (lf 778333) (lf 778333)) (lf 3195173)) (node (node (lf 10478020867438799912972) (lf 9371864818334892130348) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 128106595147913) (lf 639585917232857096) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478765) (lf 1098987168514752548) (lf 68726792478765) (lf 68726792478765)) (lf 3490139)) (node (node (lf 3020201997) (lf 9372081006510169096264) (lf 3020201997) (lf 3020201997)) (node (lf 14027432137) (lf 76973196083212) (lf 14027432137) (lf 14027432137)) (node (lf 1144050111280234678) (lf 108859034009670) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 6420151563962208682000))) (node (node (node (lf 9887797121271134789642) (lf 6715425574329711493144) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16845889723) (lf 141296774512654) (lf 16845889723) (lf 16845889723)) (node (lf 8255152219) (lf 9224416950041839468558) (lf 8255152219) (lf 8255152219)) (lf 3326211)) (node (node (lf 47832447049751) (lf 7379535385880762466334) (lf 47832447049751) (lf 47832447049751)) (node (lf 46734412161093) (lf 17247879218) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810641) (lf 82466727821334) (lf 1810641) (lf 1810641)) (lf 3195187)) (node (node (lf 10671546511) (lf 9372026947921477763116) (lf 10671546511) (lf 10671546511)) (node (lf 15772377295) (lf 675614713312362504) (lf 15772377295) (lf 15772377295)) (node (lf 13503521126143666798638) (lf 1126034055449444388) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3178857)) (node (node (lf 7583703087) (lf 9298239996915272777818) (lf 7583703087) (lf 7583703087)) (node (lf 5704818709) (lf 1107962482066227212) (lf 5704818709) (lf 5704818709)) (lf 2056315) (lf 6198817656675055681552))) (node (node (node (lf 25839664226315) (lf 9372080980121890029592) (lf 25839664226315) (lf 25839664226315)) (node (lf 12684992669) (lf 141300532297748) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 1098960780235292692) (lf 8389369885) (lf 8389369885)) (lf 3375377)) (node (node (lf 963857191877664914) (lf 9372080988917983051816) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1026937276696404100) (lf 1157552660871446598) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16443547845) (lf 1125982378402398230) (lf 16443547845) (lf 16443547845)) (lf 3178821)) (node (node (lf 1315079681447624741) (lf 9150422829054728552500) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13758931085) (lf 74774038855688) (lf 13758931085) (lf 13758931085)) (node (lf 66528305913909) (lf 127550731649074) (lf 66528305913909) (lf 66528305913909)) (lf 3309941)) (node (node (lf 168229171789875) (lf 725162012505718792) (lf 168229171789875) (lf 168229171789875)) (node (lf 5973401623) (lf 9224263826554996965388) (lf 5973401623) (lf 5973401623)) (lf 9372081034555501134042) (lf 7895981161854204739600)))) (node (node (node (node (lf 84122371432581) (lf 6346382606463792283672) (lf 84122371432581) (lf 84122371432581)) (node (lf 65424633258007) (lf 882782497342234636) (lf 65424633258007) (lf 65424633258007)) (node (lf 999917878962077846) (lf 675618016679084046) (lf 999917878962077846) (lf 999917878962077846)) (lf 69827243729007)) (node (node (lf 26939175854089) (lf 9371783744745506291740) (lf 26939175854089) (lf 26939175854089)) (node (lf 516157) (lf 88520753250326) (lf 516157) (lf 516157)) (node (lf 6375989279) (lf 891820483057057812) (lf 6375989279) (lf 6375989279)) (lf 3391773)) (node (node (lf 14698143901) (lf 7896044227642150830124) (lf 14698143901) (lf 14698143901)) (node (lf 57729259970569) (lf 141304022384750) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992018976014504) (lf 135247849472036) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3457359)) (node (node (lf 1044936280432255112) (lf 9298086856935755857978) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 7583965263) (lf 639588116256112652) (lf 7583965263) (lf 7583965263)) (node (lf 1684412239320891446) (lf 107759522381892) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3416479))) (node (node (node (lf 106507) (lf 7600770210677578252312) (lf 106507) (lf 106507)) (node (lf 12416639145) (lf 141296773791758) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 1125977980355887118) (lf 14564384981) (lf 14564384981)) (lf 2105593)) (node (node (lf 1237139) (lf 6641611579735509680158) (lf 1237139) (lf 1237139)) (node (lf 1548473) (lf 17247879204) (lf 1548473) (lf 1548473)) (node (lf 1056861) (lf 1108013059601661972) (lf 1056861) (lf 1056861)) (lf 3326245)) (node (node (lf 85837127663781805736230924) (lf 8855392013067104190508) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 128106595131529) (lf 9224011622776840503304) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 127550731649060) (lf 62129722466349) (lf 62129722466349)) (lf 3408225)) (node (node (lf 103365905588364) (lf 9372081008709192351820) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027399313) (lf 675616913275142156) (lf 14027399313) (lf 14027399313)) (node (lf 113643749955258445950943288) (lf 1126008766681956422) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 7822104113566684741648))) (node (node (node (lf 112710479126669) (lf 7379517368183718068248) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094074909) (lf 1157559254183215118) (lf 4094074909) (lf 4094074909)) (node (lf 1810651) (lf 1125977980356362254) (lf 1810651) (lf 1810651)) (lf 3482023)) (node (node (lf 1252047979033116695) (lf 7896107270340352737310) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 178126521466949) (lf 891820483057057825) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105561) (lf 82470620135446) (lf 2105561) (lf 2105561)) (lf 3326259)) (node (node (lf 8191210140627843072142) (lf 7379508373079091216430) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15705260236) (lf 74770146426888) (lf 15705260236) (lf 15705260236)) (node (lf 111225898279995991730552880) (lf 107759387836466) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3342701)) (node (node (lf 7583703057) (lf 9372063014101892137072) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400518164) (lf 1044912086343630860) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 68727731871803) (lf 6862900443329807499280))) (node (node (node (lf 43432789794827) (lf 7379409283991684235292) (lf 43432789794827) (lf 43432789794827)) (node (lf 4228341815) (lf 17247879188) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 107756703219732) (lf 14832853149) (lf 14832853149)) (lf 3490065)) (node (node (lf 1253401) (lf 9297942734051098345516) (lf 1253401) (lf 1253401)) (node (lf 1468220762757857351) (lf 141300532625478) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66528037642281) (lf 9002893895968383074326) (lf 66528037642281) (lf 66528037642281)) (lf 3293509)) (node (node (lf 12282355881) (lf 9150666023434607001652) (lf 12282355881) (lf 12282355881)) (node (lf 1695823) (lf 1125974681821003784) (lf 1695823) (lf 1695823)) (node (lf 1675407238955171892) (lf 7382859826) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3277175)) (node (node (lf 64325255864371) (lf 1157532865501102088) (lf 64325255864371) (lf 64325255864371)) (node (lf 6376054807) (lf 1098955282677874700) (lf 6376054807) (lf 6376054807)) (lf 9372076526007534436538) (lf 9371720687753653223440))))) (node (node (node (node (node (lf 1196164) (lf 9371765723749927010320) (lf 1196164) (lf 1196164)) (node (lf 64324987297813) (lf 639588115115261964) (lf 64324987297813) (lf 64324987297813)) (node (lf 65427317907479) (lf 882783596853755918) (lf 65427317907479) (lf 65427317907479)) (lf 114852675792889672658419772)) (node (node (lf 113810124972175) (lf 9150296715071022415900) (lf 113810124972175) (lf 113810124972175)) (node (lf 8523341855) (lf 137449758998548) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 134148203511828) (lf 14832738461) (lf 14832738461)) (lf 3326229)) (node (node (lf 84628054252200188107210772) (lf 7527082324569524437036) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 117661570236615) (lf 1157560359734657128) (lf 117661570236615) (lf 117661570236615)) (node (lf 1621357445551554600) (lf 82470754942998) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3260743)) (node (node (lf 1384489) (lf 9371783759039157452854) (lf 1384489) (lf 1384489)) (node (lf 14027448519) (lf 891787500258377736) (lf 14027448519) (lf 14027448519)) (node (lf 9298276040563618513076) (lf 137447141654578) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3449251))) (node (node (node (lf 110512261111941) (lf 7895909108658213191704) (lf 110512261111941) (lf 110512261111941)) (node (lf 16577454263) (lf 1044923633632083980) (lf 16577454263) (lf 16577454263)) (node (lf 1777753) (lf 78072573624334) (lf 1777753) (lf 1777753)) (lf 115457138711701987074490430)) (node (node (lf 82209907429036952849072136) (lf 9372062967922403770396) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 499745) (lf 1157560354231730198) (lf 499745) (lf 499745)) (node (lf 14967070879) (lf 1107993268392067092) (lf 14967070879) (lf 14967070879)) (lf 3359007)) (node (node (lf 14698373279) (lf 8043681230626878980140) (lf 14698373279) (lf 14698373279)) (node (lf 119310502125765) (lf 5534653800828964536328) (lf 119310502125765) (lf 119310502125765)) (node (lf 8255283307) (lf 107759522054180) (lf 8255283307) (lf 8255283307)) (lf 3293523)) (node (node (lf 7181131787) (lf 9298239979323086733370) (lf 7181131787) (lf 7181131787)) (node (lf 7583965257) (lf 9224011624975863758860) (lf 7583965257) (lf 7583965257)) (node (lf 136905775308983) (lf 1126007667170328644) (lf 136905775308983) (lf 136905775308983)) (lf 3473791))) (node (node (node (lf 42333143932939) (lf 7379454317788934766616) (lf 42333143932939) (lf 42333143932939)) (node (lf 16711622825) (lf 882783596853862414) (lf 16711622825) (lf 16711622825)) (node (lf 16711885013) (lf 9002893891570336563214) (lf 16711885013) (lf 16711885013)) (lf 3219847)) (node (node (lf 1243039678521868309) (lf 6862999530218191224862) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1515681) (lf 141304022384676) (lf 1515681) (lf 1515681)) (node (lf 106390194915959185433296928) (lf 137447141638164) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522857)) (node (node (lf 1302559) (lf 9150548925446248644652) (lf 1302559) (lf 1302559)) (node (lf 8560226109437932765320) (lf 891787497707831304) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429788191944845393964) (lf 134148204101668) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3539297)) (node (node (lf 103365905588364) (lf 9150666041026793046100) (lf 103365905588364) (lf 103365905588364)) (node (lf 22683500628) (lf 76969169682444) (lf 22683500628) (lf 22683500628)) (node (lf 136905775554777) (lf 9224471042715391262824) (lf 136905775554777) (lf 136905775554777)) (lf 6198808649475800924176))) (node (node (node (lf 774704907479523460) (lf 7822320290746845429784) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12685107381) (lf 17247272980) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 82465788182548) (lf 6241869901) (lf 6241869901)) (lf 3211529)) (node (node (lf 118208171548823) (lf 9372080983420424912926) (lf 118208171548823) (lf 118208171548823)) (node (lf 125907571875973) (lf 107762944950340) (lf 125907571875973) (lf 125907571875973)) (node (lf 2900074) (lf 882787994900512790) (lf 2900074) (lf 2900074)) (lf 3350935)) (node (node (lf 270353) (lf 9298077843139431333934) (lf 270353) (lf 270353)) (node (lf 59928551661581) (lf 74774172958728) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 1044943972181000242) (lf 16577896691) (lf 16577896691)) (lf 3441009)) (node (node (lf 11879686313) (lf 17247862817) (lf 11879686313) (lf 11879686313)) (node (lf 134155184308437) (lf 1125976880844259340) (lf 134155184308437) (lf 134155184308437)) (lf 140204713140467) (lf 8043492064049366286352)))) (node (node (node (node (lf 107761535877253) (lf 7896107262643771342864) (lf 107761535877253) (lf 107761535877253)) (node (lf 16376070325) (lf 725162012774154252) (lf 16376070325) (lf 16376070325)) (node (lf 119311441649815) (lf 78072707710990) (lf 119311441649815) (lf 119311441649815)) (lf 139105067245757)) (node (node (lf 113260302041231) (lf 7822194192156302082076) (lf 113260302041231) (lf 113260302041231)) (node (lf 17114325179) (lf 88520752775190) (lf 17114325179) (lf 17114325179)) (node (lf 6376087631) (lf 108856349179924) (lf 6376087631) (lf 6376087631)) (lf 3326231)) (node (node (lf 828750302635278472) (lf 8043591158634331406380) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1646665) (lf 17247879276) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 1098960780236013590) (lf 128108474212521) (lf 128108474212521)) (lf 3424585)) (node (node (lf 10920940896786848227336) (lf 9371900852629469298742) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 13893165199) (lf 74774173548552) (lf 13893165199) (lf 13893165199)) (node (lf 9298276040562678857908) (lf 891820485607211076) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3187075))) (node (node (node (lf 110512261243017) (lf 6198817661073102192664) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639543) (lf 141296640294924) (lf 8120639543) (lf 8120639543)) (node (lf 5973401625) (lf 882783596854001678) (lf 5973401625) (lf 5973401625)) (lf 2105473)) (node (node (lf 97316511015049) (lf 7379454321087469649950) (lf 97316511015049) (lf 97316511015049)) (node (lf 1056817) (lf 108856349065249) (lf 1056817) (lf 1056817)) (node (lf 17114587343) (lf 108859033698324) (lf 17114587343) (lf 17114587343)) (lf 3490079)) (node (node (lf 119859250954386) (lf 7896125292435443646508) (lf 119859250954386) (lf 119859250954386)) (node (lf 114912455614601) (lf 639585915219591176) (lf 114912455614601) (lf 114912455614601)) (node (lf 1007723) (lf 1044943972181000228) (lf 1007723) (lf 1007723)) (lf 3424599)) (node (node (lf 1342130966965354506) (lf 9372080998813587701818) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 14027448521) (lf 882782497342128140) (lf 14027448521) (lf 14027448521)) (node (lf 1144050661371822262) (lf 1044943972583931974) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 5829855753602429288464))) (node (node (node (lf 42334217707533) (lf 7379481339386699038744) (lf 42334217707533) (lf 42334217707533)) (node (lf 8254873651) (lf 1044923633766301710) (lf 8254873651) (lf 8254873651)) (node (lf 16711884953) (lf 9002902898769591320590) (lf 16711884953) (lf 16711884953)) (lf 3285391)) (node (node (lf 30238650343447) (lf 7379517371482252951582) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105505) (lf 141300532297778) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 1108019656671526932) (lf 2105567) (lf 2105567)) (lf 3309867)) (node (node (lf 10551960982613844549654) (lf 9371927868729675431980) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 14698537165) (lf 1098953083653881864) (lf 14698537165) (lf 14698537165)) (node (lf 62129856700463) (lf 135247849963556) (lf 62129856700463) (lf 62129856700463)) (lf 3260771)) (node (node (lf 12819226767) (lf 9372026971011221946454) (lf 12819226767) (lf 12819226767)) (node (lf 5973385285) (lf 76973061996556) (lf 5973385285) (lf 5973385285)) (node (lf 9445854497302812229816) (lf 1126034055449444460) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 8043483056850111528976))) (node (node (node (lf 918828892453707908) (lf 9371909843336049639448) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12685058221) (lf 107762944606228) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 1044917583901540372) (lf 6241820701) (lf 6241820701)) (lf 3293453)) (node (node (lf 118209782145171) (lf 9371846801737359360040) (lf 118209782145171) (lf 118209782145171)) (node (lf 1026937276964864197) (lf 1157560357318737988) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16242262244) (lf 82470754467862) (lf 16242262244) (lf 16242262244)) (lf 3506497)) (node (node (lf 1319057) (lf 7896026217641687826484) (lf 1319057) (lf 1319057)) (node (lf 14027432133) (lf 882780298319118344) (lf 14027432133) (lf 14027432133)) (node (lf 2007157) (lf 1107994367903711282) (lf 2007157) (lf 2007157)) (lf 3539313)) (node (node (lf 16174686353) (lf 88519813005320) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 9224254819355742208012) (lf 1761367) (lf 1761367)) (lf 139105067163867) (lf 6862963493724590800912)))) (node (node (node (node (lf 40134926082057) (lf 9372026932528314974224) (lf 40134926082057) (lf 40134926082057)) (node (lf 65424767508503) (lf 141296639705100) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068439) (lf 675618011847245838) (lf 135804653068439) (lf 135804653068439)) (lf 1153060609606779068)) (node (node (lf 9346855575561) (lf 7379508363183486566428) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819226783) (lf 891801246972297238) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 134148203626516) (lf 8523604055) (lf 8523604055)) (lf 3490073)) (node (node (lf 972878685320454280) (lf 9371756731943835041836) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 40136939708425) (lf 141303619682414) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835670185) (lf 7248166948) (lf 136904835670185) (lf 136904835670185)) (lf 3391821)) (node (node (lf 12416524425) (lf 9372062982216054931510) (lf 12416524425) (lf 12416524425)) (node (lf 1712209) (lf 9224470989938833129480) (lf 1712209) (lf 1712209)) (node (lf 66528440148023) (lf 9224263857341322543172) (lf 66528440148023) (lf 66528440148023)) (lf 3342715))) (node (node (node (lf 900812294652502148) (lf 6862900447727854010392) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8120639529) (lf 1157559254048997388) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 78072707956750) (lf 8120901705) (lf 8120901705)) (lf 1056881)) (node (node (lf 7674638256168252850316) (lf 7822194193255813709854) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564849) (lf 141302814277668) (lf 1564849) (lf 1564849)) (node (lf 778329) (lf 127550597431316) (lf 778329) (lf 778329)) (lf 3227941)) (node (node (lf 10478164982626875768844) (lf 8043708252224643252268) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 128107132035269) (lf 639585921125171208) (lf 128107132035269) (lf 128107132035269)) (node (lf 59930564993069) (lf 1107994367903711268) (lf 59930564993069) (lf 59930564993069)) (lf 3539291)) (node (node (lf 7315234853) (lf 9150666036628746534988) (lf 7315234853) (lf 7315234853)) (node (lf 16174948557) (lf 1098955282677137420) (lf 16174948557) (lf 16174948557)) (node (lf 2039929) (lf 1107994367904022598) (lf 2039929) (lf 2039929)) (lf 6641512492847125954576))) (node (node (node (lf 86321394720901) (lf 7379508360984463310872) (lf 86321394720901) (lf 86321394720901)) (node (lf 137451705696443) (lf 88520216395790) (lf 137451705696443) (lf 137451705696443)) (node (lf 8255168603) (lf 78072708431886) (lf 8255168603) (lf 8255168603)) (lf 3350935)) (node (node (lf 1252030385236410391) (lf 7527109338470707314718) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1459212463857270853) (lf 141303619682354) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105565) (lf 882787994900398102) (lf 2105565) (lf 2105565)) (lf 3227955)) (node (node (lf 14966579351) (lf 9298276000423524368428) (lf 14966579351) (lf 14966579351)) (node (lf 128657491869900) (lf 675614714251886600) (lf 128657491869900) (lf 128657491869900)) (node (lf 13503584176538449985582) (lf 1126035154961088548) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3211625)) (node (node (lf 3288702993) (lf 9372026973210245202010) (lf 3288702993) (lf 3288702993)) (node (lf 7852433429) (lf 1125976880844144652) (lf 7852433429) (lf 7852433429)) (lf 69827377979483) (lf 6346391609265000529936))) (node (node (node (lf 25840603766799) (lf 6198817663272125448220) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091053) (lf 127554154201108) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 1107967979624251412) (lf 14832853205) (lf 14832853205)) (lf 3408145)) (node (node (lf 963870386017198226) (lf 6641611587432091074604) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1026937276964839556) (lf 108862456561734) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 134155989721284) (lf 7305793441184017317910) (lf 134155989721284) (lf 134155989721284)) (lf 3195205)) (node (node (lf 160531650773029) (lf 9297996781644673400884) (lf 160531650773029) (lf 160531650773029)) (node (lf 14832738445) (lf 74774173073416) (lf 14832738445) (lf 14832738445)) (node (lf 68727329169461) (lf 1099005860212703282) (lf 68727329169461) (lf 68727329169461)) (lf 3342709)) (node (node (lf 168229171806259) (lf 88519813136392) (lf 168229171806259) (lf 168229171806259)) (node (lf 65426915254295) (lf 76973196804108) (lf 65426915254295) (lf 65426915254295)) (lf 9372081034555501002938) (lf 8043555114444149587984)))) (node (node (node (node (lf 92918464454789) (lf 6420169582758764707864) (lf 92918464454789) (lf 92918464454789)) (node (lf 11437512784544570728470) (lf 882794047046451212) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1108007568621101206) (lf 78068681310222) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 69827243663455)) (node (node (lf 44531361898505) (lf 7527172387765978988572) (lf 44531361898505) (lf 44531361898505)) (node (lf 516153) (lf 141297311383574) (lf 516153) (lf 516153)) (node (lf 8523603999) (lf 1044942872669356052) (lf 8523603999) (lf 8523603999)) (lf 3440925)) (node (node (lf 12550643859) (lf 8855274919476792344620) (lf 12550643859) (lf 12550643859)) (node (lf 99135164195684672269221896) (lf 1157560360539963508) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1117020815994978472) (lf 137447141163044) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3162451)) (node (node (lf 3959808045) (lf 9371873833230728282170) (lf 3959808045) (lf 3959808045)) (node (lf 5436465169) (lf 7231763265011608305676) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537855774774) (lf 1098986069003436100) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3506557))) (node (node (node (lf 122891) (lf 7822131139562495524888) (lf 122891) (lf 122891)) (node (lf 12416639129) (lf 725162012908371982) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 7305793436785970806798) (lf 14564384969) (lf 14564384969)) (lf 2105585)) (node (node (lf 29139004497941) (lf 7379481342685233922078) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548465) (lf 141303619682340) (lf 1548465) (lf 1548465)) (node (lf 761889) (lf 1126027458379579412) (lf 761889) (lf 761889)) (lf 3408169)) (node (node (lf 12684861581) (lf 9150539918246993887276) (lf 12684861581) (lf 12684861581)) (node (lf 128107132035209) (lf 675614712372822024) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 1099005860212703268) (lf 68726792233005) (lf 68726792233005)) (lf 3440993)) (node (node (lf 12617908397) (lf 9298239990318203011150) (lf 12617908397) (lf 12617908397)) (node (lf 16174948497) (lf 8559964867118130970636) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955258445950812216) (lf 9224480031222948347974) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8043465042451602014224))) (node (node (node (lf 112711552868493) (lf 8855256894083166552088) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107765) (lf 88520752545812) (lf 8389107765) (lf 8389107765)) (node (lf 16846151899) (lf 1098956382189502478) (lf 16846151899) (lf 16846151899)) (lf 3514795)) (node (node (lf 87421443301523) (lf 8043735266125826129950) (lf 87421443301523) (lf 87421443301523)) (node (lf 117111747322053) (lf 891820489163980868) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777825) (lf 82470754353174) (lf 1777825) (lf 1777825)) (lf 3506487)) (node (node (lf 1318945) (lf 7822230230848925761582) (lf 1318945) (lf 1318945)) (node (lf 15705260238) (lf 882780298319003656) (lf 15705260238) (lf 15705260238)) (node (lf 111225898279994892218925104) (lf 107759522054194) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3211631)) (node (node (lf 11879702701) (lf 9372081028500401651824) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771141) (lf 76973062111244) (lf 134704738771141) (lf 134704738771141)) (lf 69827243499579) (lf 7379409277394614468624))) (node (node (node (lf 9961448981879765196810) (lf 7600770212876601507868) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 4228341807) (lf 134148203487252) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 108856349065236) (lf 14832804045) (lf 14832804045)) (lf 3522833)) (node (node (lf 13745439023113) (lf 9371729710346070769708) (lf 13745439023113) (lf 13745439023113)) (node (lf 179225630408775) (lf 1157562556476244038) (lf 179225630408775) (lf 179225630408775)) (node (lf 62129453998121) (lf 9076680872263355498518) (lf 62129453998121) (lf 62129453998121)) (lf 3342661)) (node (node (lf 12215238824) (lf 9298239976024551850036) (lf 12215238824) (lf 12215238824)) (node (lf 61028331806791) (lf 7305793433487435923464) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104664576213) (lf 134148204101682) (lf 139104664576213) (lf 139104664576213)) (lf 3309943)) (node (node (lf 33538661834789) (lf 891801246032773128) (lf 33538661834789) (lf 33538661834789)) (node (lf 7986667591) (lf 1125976880844750860) (lf 7986667591) (lf 7986667591)) (lf 2072701) (lf 7379481334988652527632))))) (node (node (node (node (node (lf 9463472261) (lf 9371783738148436525072) (lf 9463472261) (lf 9463472261)) (node (lf 12617973941) (lf 725157614727577612) (lf 12617973941) (lf 12617973941)) (node (lf 65426780905495) (lf 891790796242714638) (lf 65426780905495) (lf 65426780905495)) (lf 114852675792889672658288700)) (node (node (lf 113811198713999) (lf 9371657643955939688476) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819325111) (lf 141304022384660) (lf 12819325111) (lf 12819325111)) (node (lf 16980353181) (lf 135247849357332) (lf 16980353181) (lf 16980353181)) (lf 3211543)) (node (node (lf 84628054252200188107210760) (lf 7600869300864496861228) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 13826064583) (lf 1157562558757945448) (lf 13826064583) (lf 13826064583)) (node (lf 1621361843598065704) (lf 1098960780235997206) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3293511)) (node (node (lf 26940786647049) (lf 9371846809433940754486) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448463) (lf 891787500392595464) (lf 14027448463) (lf 14027448463)) (node (lf 9298276040563618382004) (lf 1108019656671526962) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3473785))) (node (node (node (lf 92919001391241) (lf 8043483061248158040088) (lf 92919001391241) (lf 92919001391241)) (node (lf 16577388695) (lf 1157552656979132428) (lf 16577388695) (lf 16577388695)) (node (lf 5973401685) (lf 78072707842062) (lf 5973401685) (lf 5973401685)) (lf 9445881521099733975230)) (node (node (lf 82209907429036952849055752) (lf 9372080982320913285148) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 466977) (lf 1157562553255018518) (lf 466977) (lf 466977)) (node (lf 14967038159) (lf 1126007667169984532) (lf 14967038159) (lf 14967038159)) (lf 3408159)) (node (node (lf 102265185861778) (lf 8855337969871575646252) (lf 102265185861778) (lf 102265185861778)) (node (lf 128106595147973) (lf 630578717038575624) (lf 128106595147973) (lf 128106595147973)) (node (lf 893035) (lf 1098986069003108388) (lf 893035) (lf 893035)) (lf 3342675)) (node (node (lf 1342104577880981514) (lf 9372026955618059157562) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 5436416017) (lf 675616911396077580) (lf 5436416017) (lf 5436416017)) (node (lf 135805995245751) (lf 9076897070334237114436) (lf 135805995245751) (lf 135805995245751)) (lf 3506559))) (node (node (node (lf 42334217674763) (lf 6641602569237720039448) (lf 42334217674763) (lf 42334217674763)) (node (lf 16711622809) (lf 882794047180668942) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 9076680867865308987406) (lf 14564368537) (lf 14564368537)) (lf 3227907)) (node (node (lf 1243039680132481045) (lf 7379508364282998194206) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 2105529) (lf 107762944606258) (lf 2105529) (lf 2105529)) (node (lf 1827037) (lf 134148204118036) (lf 1827037) (lf 1827037)) (lf 3195179)) (node (node (lf 52228882882575) (lf 9298122878036193493036) (lf 52228882882575) (lf 52228882882575)) (node (lf 8560262138234951729288) (lf 1044909887320129544) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826572574827) (lf 135247849947172) (lf 69826572574827) (lf 69826572574827)) (lf 3162467)) (node (node (lf 1433647) (lf 9298239993616737894484) (lf 1433647) (lf 1433647)) (node (lf 22683533396) (lf 882782497342259212) (lf 22683533396) (lf 22683533396)) (node (lf 136905775456473) (lf 134148204118124) (lf 136905775456473) (lf 136905775456473)) (lf 7379400270195359711248))) (node (node (node (lf 918820095555379332) (lf 9371846792941266337816) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12685107373) (lf 10804936724) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 82466727706644) (lf 8389369947) (lf 8389369947)) (lf 3326217)) (node (node (lf 118209782161559) (lf 6641602578033813061672) (lf 118209782161559) (lf 118209782161559)) (node (lf 125908377247941) (lf 141300398407748) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 891795194289471510) (lf 1925349) (lf 1925349)) (lf 3375425)) (node (node (lf 1319071) (lf 9298086850338686091310) (lf 1319071) (lf 1319071)) (node (lf 12249052440094493409292) (lf 1098953083654012936) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16846332147) (lf 108858899480626) (lf 16846332147) (lf 16846332147)) (lf 3457393)) (node (node (lf 11879686289) (lf 725156514947497992) (lf 11879686289) (lf 11879686289)) (node (lf 134154915848388) (lf 882782500026875916) (lf 134154915848388) (lf 134154915848388)) (lf 140204713140459) (lf 6346436645261274316816)))) (node (node (node (node (lf 1122313) (lf 9371846788543219826704) (lf 1122313) (lf 1122313)) (node (lf 16376103093) (lf 1157507577001721868) (lf 16376103093) (lf 16376103093)) (node (lf 135804250415255) (lf 1098956382188765198) (lf 135804250415255) (lf 135804250415255)) (lf 139105067049149)) (node (node (lf 113261375783055) (lf 7895981168451274506268) (lf 113261375783055) (lf 113261375783055)) (node (lf 12819292335) (lf 882787994900373526) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 127550328553492) (lf 8523604059) (lf 8523604059)) (lf 3408153)) (node (node (lf 972865490711134344) (lf 8855247897879028072492) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 44535120453701) (lf 141303619682412) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803273) (lf 107756703334436) (lf 136905372803273) (lf 136905372803273)) (lf 3457353)) (node (node (lf 89464347826477860678565896) (lf 8855401025763917086774) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14966972559) (lf 1098953083654602760) (lf 14966972559) (lf 14966972559)) (node (lf 2023543) (lf 891820485741428804) (lf 2023543) (lf 2023543)) (lf 3219847))) (node (node (node (lf 756688309946753156) (lf 6346391613663047041048) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3825639449) (lf 76973196189708) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 891790796242960398) (lf 5973385289) (lf 5973385289)) (lf 1056895)) (node (node (lf 114908697059465) (lf 7600815249972386922526) (lf 114908697059465) (lf 114908697059465)) (node (lf 96718788214909369626001440) (lf 108862456250404) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14966972575) (lf 1098987168514752532) (lf 14966972575) (lf 14966972575)) (lf 3522847)) (node (node (lf 119859250970770) (lf 8855355984270085161004) (lf 119859250970770) (lf 119859250970770)) (node (lf 128107668906183) (lf 5534662808028219293704) (lf 128107668906183) (lf 128107668906183)) (node (lf 2056427) (lf 108858899480612) (lf 2056427) (lf 2056427)) (lf 3359067)) (node (node (lf 1342130966965370890) (lf 9371909869724328706120) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 16174948559) (lf 891789696731086860) (lf 16174948559) (lf 16174948559)) (node (lf 1117028513516011702) (lf 9076843028238220197958) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 6198790635077291409424))) (node (node (node (lf 42334217805837) (lf 7527055291976643887128) (lf 42334217805837) (lf 42334217805837)) (node (lf 11585104751533025091634) (lf 1157552657113350158) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9150562459341049888920) (lf 9224263827654508593166) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3293443)) (node (node (lf 47830836387863) (lf 8855256897381701435422) (lf 47830836387863) (lf 47830836387863)) (node (lf 9445588753034933305504) (lf 141302814277682) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 1126034055449444372) (lf 1826977) (lf 1826977)) (lf 3326251)) (node (node (lf 10551960982613844549646) (lf 9150666019036560490540) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 15772278989) (lf 1107960283042840584) (lf 15772278989) (lf 15772278989)) (node (lf 69826438094895) (lf 137447141654564) (lf 69826438094895) (lf 69826438094895)) (lf 3309923)) (node (node (lf 104465417232526) (lf 9372062999808240975958) (lf 104465417232526) (lf 104465417232526)) (node (lf 6241820741) (lf 76973196214284) (lf 6241820741) (lf 6241820741)) (node (lf 9445854497302006923448) (lf 1126034055449444462) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 9150287701274697891856))) (node (node (node (lf 1171471) (lf 9372026936926361485336) (lf 1171471) (lf 1171471)) (node (lf 12685058205) (lf 107760797122580) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 82470620020756) (lf 8389369933) (lf 8389369933)) (lf 3211535)) (node (node (lf 118209782210711) (lf 9371909852132142661672) (lf 118209782210711) (lf 118209782210711)) (node (lf 954875284611965060) (lf 1126007669787672644) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16443580645) (lf 1098960780235522070) (lf 16443580645) (lf 16443580645)) (lf 3522881)) (node (node (lf 29140078370853) (lf 9371765743541136310324) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027432077) (lf 891787497708077064) (lf 14027432077) (lf 14027432077)) (node (lf 68727597867093) (lf 1126008766681628722) (lf 68727597867093) (lf 68727597867093)) (lf 3178869)) (node (node (lf 1378133375436881971) (lf 74775447896072) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5973401671) (lf 891789699281633292) (lf 5973401671) (lf 5973401671)) (lf 139105067032763) (lf 7379472327789397770256)))) (node (node (node (node (lf 1188989886728896521) (lf 9372080975723843518480) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 34638307680279) (lf 88520081686540) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804116066455) (lf 675618012786769934) (lf 135804116066455) (lf 135804116066455)) (lf 1153060609204125884)) (node (node (lf 26939175854093) (lf 7379517370382741323804) (lf 26939175854093) (lf 26939175854093)) (node (lf 17114325167) (lf 1044923634303172630) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 135247849472020) (lf 6376054815) (lf 6376054815)) (lf 3522841)) (node (node (lf 10671595667) (lf 9371765739143089799212) (lf 10671595667) (lf 10671595667)) (node (lf 57729259986953) (lf 141303753916526) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621449416) (lf 7382384676) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3457357)) (node (node (lf 15637881001) (lf 9372080996614564446262) (lf 15637881001) (lf 15637881001)) (node (lf 5436465229) (lf 639588114242846732) (lf 5436465229) (lf 5436465229)) (node (lf 69826975031351) (lf 1044942872938086468) (lf 69826975031351) (lf 69826975031351)) (lf 3375485))) (node (node (node (lf 900812294652559497) (lf 7379409281792660979736) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639513) (lf 1107974028415385612) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 1098956382189010958) (lf 5973286937) (lf 5973286937)) (lf 2105599)) (node (node (lf 7674638256168252850312) (lf 7895981169550786134046) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1564833) (lf 7248052257) (lf 1564833) (lf 1564833)) (node (lf 1056863) (lf 127550731649044) (lf 1056863) (lf 1056863)) (lf 3260709)) (node (node (lf 10478164998020239958036) (lf 8855364991469339918380) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 128107668906181) (lf 639585921259388936) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930637) (lf 1126008766681628708) (lf 68727060930637) (lf 68727060930637)) (lf 3318163)) (node (node (lf 7315234829) (lf 9372026965513663807564) (lf 7315234829) (lf 7315234829)) (node (lf 14027432081) (lf 1125976880844013580) (lf 14027432081) (lf 14027432081)) (node (lf 66528440393833) (lf 1126008766681940038) (lf 66528440393833) (lf 66528440393833)) (lf 6862873421732043227152))) (node (node (node (lf 112709673787525) (lf 7822230218754297856024) (lf 112709673787525) (lf 112709673787525)) (node (lf 1548349) (lf 141296774529038) (lf 1548349) (lf 1548349)) (node (lf 1558312547588472923) (lf 1098956382189486094) (lf 1558312547588472923) (lf 1558312547588472923)) (lf 3416479)) (node (node (lf 1252047977422454807) (lf 7822257243650597011486) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 178125984563269) (lf 141303753916466) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810593) (lf 891795194289356822) (lf 1810593) (lf 1810593)) (lf 3277107)) (node (node (lf 12819095695) (lf 9372062976718496792620) (lf 12819095695) (lf 12819095695)) (node (lf 14631420108) (lf 7231799291609604079624) (lf 14631420108) (lf 14631420108)) (node (lf 62129856946281) (lf 891820483057057842) (lf 62129856946281) (lf 62129856946281)) (lf 3178861)) (node (node (lf 3288670225) (lf 9372081016405773746266) (lf 3288670225) (lf 3288670225)) (node (lf 64327672045589) (lf 882782497342373900) (lf 64327672045589) (lf 64327672045589)) (lf 69827377979451) (lf 6420178585559972954128))) (node (node (node (lf 43432789811215) (lf 6346391615862070296604) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091037) (lf 141302814277652) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 1125982378402168852) (lf 14832853197) (lf 14832853197)) (lf 3440913)) (node (node (lf 963870386419859607) (lf 7600842279266732589100) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1630279) (lf 141300532609094) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 8560172038198548529174) (lf 1908841) (lf 1908841)) (lf 3227973)) (node (node (lf 160532187643941) (lf 9298077846437966217268) (lf 160532187643941) (lf 160532187643941)) (node (lf 121509793800333) (lf 1098953083654127624) (lf 121509793800333) (lf 121509793800333)) (node (lf 1675407239156768852) (lf 1108013059601662002) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3211639)) (node (node (lf 1482805) (lf 88519813251080) (lf 1482805) (lf 1482805)) (node (lf 6376054855) (lf 1098955282677858316) (lf 6376054855) (lf 6376054855)) (lf 9372081034554964132026) (lf 8855211853688846254096)))) (node (node (node (node (lf 110510650499205) (lf 6862891440528599253016) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416639127) (lf 882782501436162060) (lf 12416639127) (lf 12416639127)) (node (lf 1108004270018969750) (lf 882783596853886990) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 69827243663423)) (node (node (lf 26939175837705) (lf 9371900838335818137628) (lf 26939175837705) (lf 26939175837705)) (node (lf 516145) (lf 88520753266710) (lf 516145) (lf 516145)) (node (lf 14967070935) (lf 107759387836436) (lf 14967070935) (lf 14967070935)) (lf 3473693)) (node (node (lf 14698127507) (lf 9297996777246626889772) (lf 14698127507) (lf 14698127507)) (node (lf 99135754527527676485877768) (lf 1157562559563251828) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1117024664621220008) (lf 891820483057057828) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3195219)) (node (node (lf 7181131821) (lf 9371900854828492554298) (lf 7181131821) (lf 7181131821)) (node (lf 5436448841) (lf 639588120148426764) (lf 5436448841) (lf 5436448841)) (node (lf 136905775538359) (lf 1107993268392394820) (lf 136905775538359) (lf 136905775538359)) (lf 3359103))) (node (node (node (lf 1155085) (lf 7895918115857467949080) (lf 1155085) (lf 1155085)) (node (lf 16711622839) (lf 88520215789582) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 8560172033800502018062) (lf 16711885015) (lf 16711885015)) (lf 3162371)) (node (node (lf 46731190542357) (lf 7527055295275178770462) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548449) (lf 141303753916452) (lf 1548449) (lf 1548449)) (node (lf 729169) (lf 7382859796) (lf 729169) (lf 729169)) (lf 3424553)) (node (node (lf 14832345229) (lf 9298113870836938735660) (lf 14832345229) (lf 14832345229)) (node (lf 128107668906121) (lf 74769206771720) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429788193594314408012) (lf 1108013059601661988) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3473761)) (node (node (lf 11812577420) (lf 9372026966613175435342) (lf 11812577420) (lf 11812577420)) (node (lf 8855378520966094717072) (lf 675616917167456268) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 113643749955258445145505848) (lf 1099005860212736104) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9297843639466133225488))) (node (node (node (lf 95118293049477) (lf 9371765728147973521432) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094009373) (lf 141297310679060) (lf 4094009373) (lf 4094009373)) (node (lf 1827035) (lf 1125977980356378638) (lf 1827035) (lf 1827035)) (lf 3547567)) (node (node (lf 100615582834835) (lf 8043744273325080887326) (lf 100615582834835) (lf 100615582834835)) (node (lf 125907840344261) (lf 1157552660737228868) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105553) (lf 1098960780235407382) (lf 2105553) (lf 2105553)) (lf 3522871)) (node (node (lf 270367) (lf 8043618181331607306286) (lf 270367) (lf 270367)) (node (lf 1679437) (lf 891787497707962376) (lf 1679437) (lf 1679437)) (node (lf 140753663492272) (lf 1098986069003108402) (lf 140753663492272) (lf 140753663492272)) (lf 3244399)) (node (node (lf 11879702697) (lf 9372081032898448162936) (lf 11879702697) (lf 11879702697)) (node (lf 134705007206597) (lf 76973196328972) (lf 134705007206597) (lf 134705007206597)) (lf 13946306041455445884986) (lf 7526983229984559317008))) (node (node (node (lf 9961593105863934074890) (lf 7895918118056491204636) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4228341791) (lf 134151224066068) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 127550328438804) (lf 16980353237) (lf 16980353237)) (lf 3178773)) (node (node (lf 31337759301653) (lf 6715425585324827770924) (lf 31337759301653) (lf 31337759301653)) (node (lf 179226167279687) (lf 141302814310504) (lf 179226167279687) (lf 179226167279687)) (node (lf 66527500509225) (lf 9224254824853300346902) (lf 66527500509225) (lf 66527500509225)) (lf 3162439)) (node (node (lf 1425576) (lf 9372026952319524274228) (lf 1425576) (lf 1425576)) (node (lf 61029271330887) (lf 882780301003620360) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104933028053) (lf 135247849947186) (lf 139104933028053) (lf 139104933028053)) (lf 3375481)) (node (node (lf 29140480991253) (lf 1157552656710696968) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839052823) (lf 675618010907705358) (lf 5839052823) (lf 5839052823)) (lf 68727732084845) (lf 7379508356586416799760))))))
set_option maxRecDepth 524288 in
private def p29124 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xde41a5803f00c613dc44c8e87131a3a5c75c898a9d2f047400786370c76265426d82cd058e10e4750498b8c7218dc4cb826308e6059431d89950c5a262a743c6390c6e265c131847302ca18ec4ca862d0ade10c44c5c5c11d821e024c2c6370c7a264c31c89970a72245c75e811d001e18ec4ca862d09b6135416682c705820b4416e898d0ade10c4235898509ee17043c086570e520f6c08a885f017e3aaa4c2c11d001e0da616582c70335047631b863b132a18f44c982cb058e262c27b84fb11d6066c31b863d132618ec4ca898b09f623ac31c89971d6e00b4015885f100a058c1d4811d131211bc29b8605007e029c33a86570e2a0da2302c6370c7a264c31c89970a6e28b40258984823b18dc31e89930c7626544c584fb11d600ac402802d10be009475b811d0c0a1b2448b8049130b3a1c44c46c985960b040e246058c7218dc4cb863d13260b2c1608a2d0a7206ec48b411d8c6e18f44c983a902c618e44cb862d007e029c33a86570d361e6474b889900c6245c002811d0a7209843648ad1130a09343024e978c7218dc74b8996931718dc31e89930c72265c26f84d5131614e429b891713123af475d8eb506f200fc02e8063100a22640b281db08e6098c75886751d83195c34d81389d7b18dc31d899509b60b3416382371d7a3a8275dc6370c7626544c684310c72265c2b7863d1326262c29b89890a72245c31682cb058217043c186590cee3b0435d880503b63aea760c6370c7626544c684310c72265c2b7862d0b821e0c32c86770c7a264c4c58537131214e448b82cb05823adc75dc1c51d6300fc02e880502ca3ac24c5c6370c76265431e89930c72265c3168a0115fe0ccc19d8eb713161d9432c87831d7a3aec4c6856f0862170275dc6370c7626545008ebd15fe0ccc19d8ae315ee0c341e58ebb08560bfc16c8ebf9be61bfa75ec235046e23ac016885e9d77280457f8333067618dc31e89931d6e262c3b286590f0618ec4ca862d09b613542e08eb98ada0faa4c5c6370c7a264c31684df09aa13342ae83a107360ea44c4898b100a0de405483929d6f07640ed88eb0056201275ac6370c7a264c31c899705ba262429b8a0106762bfa759c1db1d630ea40534eaf85ba0f8a756c25d0c153aae44c806302851b2631b863b132a18e44cb84db09aa15b42b786c89d53098c23985c10c163a9e3c08ea58f361e62751c6bb100a0044750c11510bd1aee26f82cd0596017405c4171956a2b7c35d81709d3f1ae437dc7370df538f6108896e8d771aec71e82da9d072b547418abc9d3b01bc0e74e9b8cbe1a5a74cc02500093a5e239826302713a56567824d160d23464c5849b11a13a4e58f824d15a93a4672387809d1f0b5c746c4e50de63a2e3c687469d1328b40d98ab89d0f135416682c102853a1651a863705960b0455e81bb0366245a741c1ff15013a061268e0a8e470f24325c0010e461d843254e7f82a604a273ec4df09b6002c003834a8cc71e343314e7b8b5a2c4273cc20502f139de31b84ad09c539d6234848b1ce139ce15785bf1ca61baa733c3b31ccd39c6725813a9cdf04740024e51898a39441ed4e6d8a9239ae2628e490f3e1ce2734c16904d20a1c1674e6785ba0d0a732c44307c9398e1d684a11cbe138c1a6844305e9158e31e83b90ac5398631e85629cbf11d423b82f49cbb299453182ce9baf13946eb81aa9cb7155c2a94e598aca16b272bc42b1c95395632f87449ca719643c14e4b898a1a6c3cd873a8267392c0994e518e761e6c39447418cba1d04262479f8f421e7a343c78f0d0d2b1627882f2942714542e8426d942a284c16741e583ca09b40dd4ac395862b141674e4f82d60fec26d82ce9c9b15a4276410d82d60432725c6a1055e197437646cb8ec21b2a089c16b0896044a1fdc16b02250fce1fd83f30989189631784990c49392631786249c8f1e6c34d4e458e42390e3bc87908ca31c942bd86510ee51d5e3c687569c8319043ab853e937b1d2427246898ec21a224b2c63d0c7218dc4e0854b137923ee31c88fb12c938fe16582c100160712383c7370e0d195632a86ce9c7b195437e47018c9e1b32322c6450e020c02337c78f0cdd193636b864d1c77192c0004e398012001271bc3fd1c6b0c04719c3c91c631c043c7871e9c5f0b6c716c6f30c8218fe31f80009c57148c27246c987ca2632324c6c902ea192435a4e298caa1aea713c52b1bc137666ec81a89c4b002c1b982f49c470b2c160800b06e606f40364e219be61c726f6c0011bda05e233fc78d0cfd387e2b8856f1c3b07cc70483c69c371cdc3924e198ae6384a70bc74d09c938562ba8e1389ca0f1c3a6c74d1c231d843914e0f87ca0bca706c3270a2d382e1e481f51c131c9439b86d89bef13946fb81f49c0f002c0024e0581822a02701c74d09c938063688dff8f1a1ac26fec20103e519a63c686689bf7080c6fcc4e503e637de3a68df58ec21b5a6f8cdd9035923ee31e86391be223ea323c647000137ce3c686f29be318f431c853b0a7a25aa47dc8fb0a6e23e26f7c4e50e9e193e328864f000137b6358878d0c7d37ae0da8aba9bd30c046f3c7010c8a190e32180009bcb1d246f1c78f0e0137862728dd7035d377e3bc86c89bbb19246edc74b09c937662728dd78d921de43a54dd5874a076427e855a9ba7137c26d83030681) (ReplayFast.packedGroup 6 0x165408e80e311c6125c262814b00de026405a88149d2318dc31d863d13b6038406f89cd0b2a0472541c023004223b2375c23102c210e405e8104843318e431b863d13ba18ec4ed803f1d9221bc0b18439046e3a5c4bf8e910dd63a4454186370c7a08644718ec910de058c7378ebb000a269c3cb811f04fe19844ea86a50922053275dc6390c6e18f44ee863b13b63a5c4bf857104ba2a0c3168e6f000a269c08f89d508ce176c3034e918c7218dc31e863b1d2e08644718ec910de0b1c15c80cb019e03344e6811d0452169c4bc8e9109e61612360c7690d813a0e0b18eba9cb318ec31b8e588d231e143484a838c6e18f4764886f058e0b040058ece9327081c4c942198c7a18dc31c89dd0c76276c16382c105720864541822901d20014005820712fe15c44c98e82950718dc31e8ec910de0b1c1608a831c0e3b3e1038e918c7618e426d84d5132225e2541c6370c7a163c31d89db1d9221bc11b843902c600fc31c89dd0c5a045c451897908e6098c2b681391d2216f210cc6370c7a3b24437863b043216b42b289798c7218dc31e89dd0c76276c26d84d5058e0b0410583e512f1086608e86370c7618f44ed8ec910de18e44ee82c705823b3c00280070016081c4bf857104323b42375c8a308e602f476189850209086606586390c6e18f44ee82c11d9e0014163820712fe097454180070c76276c764886f046e10e40b1862d09be0b341658153016e2054769810514d228ec4f886910432026c32c86eb055d3b4e31e86371d9e001416082c7040e25fc0058ec910de136c26a80c107c62722768c9931542280c07e8a809d9f18dc31d863d13b6136c2668ecf0b2a2734075c0eb08393b3e31b863d1d9221bc26d84cd01762a9420e8ece95072b5c31e8637058e0b041038abf150607fc4bf4ecf81a227324bcc9c912f225fa766c4f10a2d3b2e0b18109014e1a443c286769d933b1c05d8ec88dbf1e2c10e865f0dbd3b2600284db059a0b1c00381149d8f0b3416384db0221392e72581389d8b1d0c34a4ec384c604ea756c5711d593aa611885c091db18f431b88ed09f23aa2476c63d0c6e23b44d84ec19d7a1ce232dc65b0cf13af63d086a49d7704244c2813a9d73167436987778f1e1dda75bc63b0c7218dc2b285ab0b5a16141f6821303ee3ad61e28e0903e13ac654e8ad1058e0ae41148b1104360472702c899136d2bde57b83fd162126de31e86390c6e26dc70289dc9d5713ac2c14ea989fe23c2476c4fb11d93a8e438859510d93a7631d86390c6e277c2ca89d09c0b14ec4ac49b78c7a18dc29b853d12a525e62b88e04926718dc31e89b70c7226ec4bc8539126525e65688ab90c6e3a5c4bc81ff14f13a5e16382c1040d3a1e19d82f09d0b0b6c71fce9f02ed38f632f867c926722644994aff859618dc31c89bb0c7a26dc16081c5126614e474449e59bca13924cac4610be5264e31d863909b613544c8c3e30b0d263626f82cd059600ac05c498b9d1a0b6a4c4c74709c9261e1e98ade930b1a6c3cd868e92df196c3b34917858e0b042b6821091d710e475448d1858e0b04108489985960b040de485f8c7a18ec28c802d0a2d20162e083210f0e16363b4870e8b0f163427485868d77001c00246058cbe1b1208ec11d0c0a05c626d84d507c904760b884ef0c7618f408e851682e315b430283cb0c6e18f44c9863b132a04744c384f9086a18e44cb84df09aa2bfc29c8537122e262435d8379007e017403188051132262c11a823102e11aee31b863d132618e44cb863b132a04744c384f915fe14dc4c483730c6e18f44c9863b132a04744c384f90c72265c57f85390d92245a302c6370c7a264c31d8995023a261c27c8639132e26342b7860510be002c71f8e85122e1aec29c8afe90bf0bcc56284f31605181631c8637132e18ec4ca898d0ade18f44c9811d130e13e426f84d5058e0b04302898906f200fc42f86bb161e14e448b805d00c6201444c8e87046238f242fc4d509be18dc31c89970c7a264c08e89870c0a26241bc803f0c76265427c82c705822bfc29c891700ba018c40288991d0e08c4103896e8d7718f431d84ef0a2d181629b82d315c5047631b863b132a18f44c98639132e1aec4c48537023a26342b78b0f06d611be57183d314f10dae31d8639058e0b0427982070b19047642f82d10c6e18f44c98639132e1aec4c4853713ca0e84237811d001e18b416582b90306181401f836b1d2e1c5432b86750e761314468880503b63a7405148d18c6e137c16682cb016e021c04188d08c0b18dc35d8989023a003c26f82cd059602e4302880490bf136c26a83e28d770474007863d0c76137c26d84d50d76217c16e834b0a3213bc1f5485f8c6e18f44c986bb11d604740078639132e136c16682c710be14e4751891690bf18e431b89970c7626544c6856f0c7a264c35d88eb09f60d7c57f8b0f09de264235dc11d001e18dc26f84db059a0b1c35d898509ee0d2c1708a79022a217c07e8a9d1d4302ec00249858d762614587835f15fe14347508991861a18dc31d863909b613342c6858303ee15945888ad103e21b4432086f305ae2b8c1938af708320ff44c84ea189b6135475749858c6e18ec4ca8639132e136c26a856d0ade263416e83ea8d77047400786370c7a264c31c899709be136c26a85391d7a245c35d8805130a)) (q (ReplayFast.packedGroup 6 0x18e431d84db09aa0b1c16083e30431182e4c38a76853f182c4cb42618aca08c627784ec83ab06d455a411d8c7218dc31d89df09b6133416382b9083a08a44e8811d0b2a034c552414b8d9218dc26f84d5059a0b2c160814303aa02ec1308933029608c405c80050012195a130c29f04c1052e0a58932853f18ec31c82c7058200141748219840e161a0eac6c90432075408e82c70572098411485650cc218ec31b85ab09e618e42c182dd069e0a7a10cc2cd058e136c08882c109aa050c31b84df059624cc4db8a79153a28b410c865709e6197405c8a0101fa1f0232ec00906520bc232bc9b714f218dc26d84d507c62b8c1e9889f009e2502130c4df09aa0de20eac2131cb20b3416384db02220b0426a81430d9215b404d863b0c6e133420e81d50c16197429c8261114a195c450465d8c7618dc4ab89490caf165434742618426396426d84cd083a15b436482c109aa0b340a182c702220754305863b0c6e09844e780d11539182e31c86371d3a1a3c4e84261887208ac0b1809b0c6e18b426d84d50f2e11cc13186eb017e182c27d84f90f321e7432b865d0f021a842de81390b2a25244e188ef135e012402783e3131a0b7440841d5813618ec31c86370c5a212c415887110e621b434d826108e608b429c842b03aa182a3cbc47304c6182c09b87298f3a1bce3a186a08dd708dc47546e98aca13b2357c32900691a6e31d86371d451a3e0688aa48cc3137c26a84ed09e60de232fc4f309d9196616e83788c83197c357423184321f4402787fa8433012c0268890813718f431b84d5059a0b0410c809b0286228a0f2c3290061052e4db8a2c82930584118409b8136032c31c86370c7a277413184730c76276c26d82cd058e0524007814b13920794141c43102c208dc05f82318212261409b414b829218f431b823113aa026c26d84d5029638e41f1414b819618f431b84db09aa133416682c70572000c091811107c60f94471886f09e60334067811d139a08a420d85a709da0ca41a882f0829318f431b823113aa026c065821909be136c26a82cd05960b1c16082b90172393c40a886f029227240a5812312f20f8c47184f3019a033c08e89cd0452169c276835306a207044df808d126626dc03b8a52829718f431b8149029627220a4c6370c7618f44ed82cb05720b04163809b0196393c43782370872137c16682190172205431c89dd04c611cc0b0862d09b615bc05f8149026e195c34e868f0f02196408485c10e56004c27b83db13620b441a5414b800a0f2c31b863d05960ae416082c70136032c727886f09be0b3410c80b9102a08c414189b1002627a402583c715fe1c740a5864113f61bcc16d429f89b61334183841a8507136c26a82e307c508c604d80cb0c6e18f426d84cd059a0ae4118848d0922122c4df88e3139a056c1c6841a846318e431b863d13ba08c44d385db050508c611882c105720952141c6390c6e18f44ee826308e618ec4ed862d058e0b0422b872f0cc21e5c303856d0ae2082c4bf423188a2026c06586390c6e18f426d84cd059a0b1c15c852f0be615a4114841d023a273406881e5822221ba0eacea70b79052e31e863700120b8417489b11392052c0ea409b843218f431b82cb058e0b0415c81c512a6026c0f281b504d9079604d86370c7a086416082cb038a079204dc6370c7a026c32b87990c72277413184730c76276c3168ead0c16245c4bf41e5836e254a0eac6370c7a137c16582cd043202e440a84db058e04544f8801310dd052631b863d09be0b2c166821901722054394869b0c72277423981610c76276c26a856f0862052c76183db00960b440a4414b8c7a18dc26d82cd058e02fc08a886e82930de457f409b8c6e18f40b082190c76276c26f82cd05961a3c3c0809b12fe05244378439046e041c00780b9102a0044478862d05960b1c1608211033615b427b85c08293136c16682c702221e0410c86370c7618f44ed862d09be0b341658149139a10ac0ea8815017223b4013802911e2147c11a8a27029616fa0eac6370c7618f44ed8149139a079411a81d511e1079631b863d013625fc0a489cd0c6e18f431687810c76276c21584db059a0b1c160811503ca2a0c108856d0b81079616386370c7618f44ed842b0c5a0b040028e91041615b42de41d5859a0b1c26d81150c6e18ec31e89db08561cec31c89dd08e60584316802d004226c41d384c5092e238c06e8004829318dc31e86e90c72277413181610c76276c31680e501ce238c08e822d05060abc31b863d013625fc35381610432137c16682cb03aa205405a806f0291075610c863d0c6e075c0ea88f103ca254a04dc6e90d4e1a3c31c86370c7a27741318161043218ec4ed862d09be0b3416582310dd621bc74b84b5085610d44e689b11d8e039407388e3023a0a0c157815100de02d440a809b0c7a18dc26d82c7053e075c04b88f102a200b447180e507f5026e31b863d0c76276c74b8435136210ac4e684b50d1e1bac43782310dd21a9c31c89dd04c6058410c862d141e039407388e3023a0a0c157815103ae026c478802d13d13a5e31b863d0c76276c34786eb10de08c431c89dd0ae21e0431684db059a0b1c2de85c1022a04445418e91000923b6013802911d9052e39d86a70c7218dc31e89dd08e6058410c863b13b618b426f82cd0596) (ReplayFast.packedGroup 6 0x1360a383d702960cec1f986370c72047440b8165001e12fc3a1867b014e00fc31c863709be135416582c106f207144dd804d12b112fe31b8639028e052c1eb800f0c76277c361819911e608d40c6411d828e052c19d800f009218e431b863b13be0b3426f82cb016a00ac014803f11e621cc11a8439023a12fc4e585bb12b20164453842104b623444c045bb8c6e18e44dd8049013614ec5878ae307f229e225fc04909b613541f5411d8c7218dc31d89df087200fc02484db09aa017402d8959114e097c08e8421817e11b474143f3801e012431c86370c76277c04d82cd09be136c26a82cb097e12e41d483a1102e26ec05a802b0052017402d803f11e621cc4ac88a7046a097c74180bf0239052e0a383d7013618e431b862d059a137c26d82cb149e0d04579814b07e6156c1d483a1102e26ec1b980b487e7051c0248b0307ae003c31c86370c76277c16382c10ece1db43b486f10d8a0fcc439802d11e608d40c7840594ee0844102898087e71a4c3c389e315e618e431b863b13be18b426d84cd046e10e42df81070b1e101c06583f287af026c31c863703b2076c479802b102d051e00780490c7218dc31d89df013618b44d983a5086a051c43983d71606293c5798a7707f20c8438887430ed6052c2ad8dd503b623cc0138816829718e431b84df099a0e040a543f9809218e431b84db09aa0b441ec811c87af18ec31e81990a3d051e0a380cb0c7218dc31d89df136610d404d83a5001e18b40b18237020e1a5434b87430de21e2438985c106420b4414fc0490c7218dc31d89df09b6135416382c104220fac4c085731395052e1c989c0828f18dc31c8ec710e626cc00781470c7218dc31d89df046e012404d862d09b6135416382c1042226040a5866115020b44060811c828f18dc31c8ec710e6133415c82cd02b623944d9800f00922af454581471481052e31c8637099a0ae4166815b11ca081452f8a3b028f051c0af86390c6e18ec4ef8435013613e41d280490c5a136c26a84cd046e033c4e884210b1e16fc3c187870f121e143b487430e7a1c3c34a84c5064204241eb82d1023b0fac4e540a383b60ea40514049823a13dc32b856d0c7218dc31d89df0c7a18b416684d505820a7c0a583f90286229c2028873046e10e42e087830f0a19dc024898d0a3101260b0800f013618e431b82cb0582205c0ed83a90091101608e829f0cae217a1fcc11d053e195c31c863707f2217c43943f9807e0a7c007811d09ee15b431c86370c76277c04d862d02c608dc21c85c10f061e1433b83f91d66205a1fcc63b053e04740a586570c7a00ac28c43f388422742024c0a7009207144ac429f858e0b044c9829f02963a84171836a853f052c08e829f064e086214fc6390c6e0b3416384db022a21cc26d84cd083618ec31b829f0aca16aa14fc6390c6e0b1c15c829e829718ec08e86570c7a145a08ec6390c6e18ec4ef809b059a136c26a82c70582052c0a183f3022a21cc08e89b309f229dc4ff801301fa205c54c80551d41047631c86370c76277c16682c709b60fcc08a8873087208dc16084d50296050c01f86570ada026c31684df069639f41688005022e047c05d88e513ae04742c785650b7a160c3c082dd0f3626ec38a83a108ca0d9a1f9c2c109aa0b340a581430cae15b431c86370c76277c04d862d09b61334163800f000e00147378117023e02ec4d688e513ae044408e827f02be1244439858f0aca08dc21c85bd0b061dfc1f187a105a21a94330814d1366033c194869a86d32bcc1ff8a98829718dc31c863b13be026c26f84db06d2052c1a583f882970da431b8639114e18ec4ef809b09be136c26a800f080a08dc21c83f309f213ec4d988f3068200ac0a58817007e076c1d48ecb017e0f8c4e543f386d20fca202c3690c7218dc31d89df013621cc202802d11e613ec1f944058c6e18e41b4863b13be026c1fcc9b309f20fce31c863709b613541f1860b13950da631b8639114e05842b6863b13be026c31682cd09b60b1c168836913660e9427c843507e6003c3308321053a08b411b870b0e22265c43987a10e86044435287890196039c07185b913a223941fc814c87e7026c31c86370c76277c27c82cd09b60b2c163811513fe21cc00a819b11e50da616886370c72229c2b6863b13be026c31682cd09be136c16383f3022a0d24439814b046e10e401f837313760e84238836911e613ec2e087810f361c541b343f38c7218dc31d89df07e608d411b88f3005a21ca1f9c329001e15b431c86370c76277c04d862d09b613342dd887308720fcc27d88f30056205c0ed83a90d4216f42c7841913a210144dd82dd139602fc3478a72880b0584238804b014e19f433c86f10ed21d1434984c5080a041a350c09b0752076c31c86370c76277c21c81610f061e243c287430cee1a540538109009602fc4dd82dd13950fce31c86370c76277c2dd887308720ca400781610ada026c31684db099a29dc2e080bf0f061e244e587850e860b7439e86951376041c1d0847101960fcc34dc41b13a116ee194800f02c2195c2b686390c6e18ec4ef809b0c5a00a4016881711e6076c1d484fb15e61a3c58285bb0aca1e0c2c1878505ba19dc4dd804b014d1a3e31c863709b613342c783fd08322742330c3a509f210d4402429f84520a7a32bc4f30433))) (q (q (ReplayFast.packedGroup 6 0x1e343b7473d8f1a1d4a272c74f09c913163a284c48e771cfc26247398e7a1312376c73b0989194e39c84c4855f1bb415740018ca600020a6c15f0299053e0af814e814b0594052415182be054240ac52f1029182e1d2860a880b12ac20243478c6e0d1a2ddc16d0b750fe60b683f8838b002c0e2404d82d60132051c1650145052e234814a9123110c73348738a9e259205cc16d017102de0b680b6816b05b405a415b82ce056a2b0c63d0ac1157e31e855e90e318d46ea411582d60452087c16b021d04460b581108c2f18e430b45d18c761742315c6370c55173e31d85ce8b9b18ec2e646298c6e18a2313c6370c4d185631c86148c2718e430946118c72184212cc16b04b11afe3c286be8f2307d436581ac8ea317f42fc46ef855e131472a86ee8e8f13943a887468dcf1b9c15746d783ea06bc365c6cb0dad1d2e0a9808c8e4b02a4034467789ca37dc3a7874b0e6e1de439287910cee0f22347c5290d1d1a5631d86370b5a084c34a486f80120d2234ac4e50e9e37dc39b86730d291c56294861b0e2921b62ff8b0290bf186c04d484b8a4a14a45864817800e3a8240ac6390c6e11842b485f29023080c54348059bce0bf23fdc20102e5137e26f84db05be0d023e8c5b70b3515de2ff85768ef71d843bd47938ec21e4a3ccc799162d1e7657e83fd16411e661fe8afa8f2f05e4358c4e51d161ac23c1c63d0c72026c4e985d713451d9e2918e028e071d74381475f8a5217fc71585e11c861d2a3aec7790ebd1d463c686b102e9178e30d85e28e931d24715474d861a061428f47158bc637743c8471387921d34715470f8a4619e2385c3ff1bd11bae38f83c88d9f02ec0a980f88d9302ec0a9812e8d8b153c31e86371332152c4ce46a5842637da350c6cf0bc61b943ca469b9c2e0f2234bc7370d2b1c941e4468f8c36155233ec153012119ee3c7875c8cf31d4427246778b2e178a339c5dd0bb60122330c8f90a9223da32bc19d0bae259a2a7c54f0a9a026a316c4e51bca0bf22c0c161017e08cc08443f382120c7c1f986968afb15f42c084ec8c1718d40ec84fd0ab9050e26e84d104de050a2ddc1e701690d1e251862a868b0d1426c834688ef0ecc23b84e28ab718d42ad440582d603940ad43f9877602d21ebc16902850b360f381c0853f00242788e8684b3039c11e804c842310f425383ad09c505c62628ec102a1052e0b08259026d051e21680cf020904760b2804b08e204ea02fc201040a3232026c441022101260b8811d009a01bc31c86370136012400780a9000a205c0a3816503b60ea405288a70ce639bc08b811f0f4226b447289d70d4a09fc248814e8093012416382c10c6e18e426d805f09aa0fac4e5863b13be052c31b8639059a0b1c26d811510e6012408e8a03150203f47508aa0823b017c003811c82e3017c02486390c6e0b2c16081bb053e256455e81b31469051e02f80490c7218dc26d84d5058e0b041f589cb028e030c202405f80be012431c86370c76277c16684df09b6135416582c70582002400581430172084408a88a7102e260443980bd150227c42b9801313960b8c4d9405f80be051a0a5c5730809017e02f81710676052a0b8c05f09e2012426d84d51c1d017e026806f009218e431b863b13be026c26f84db058e0b0402f8171139610c41fc84f909f626cc4798349005600b400783d7102e21cc0b283a9014a08dc33c87690d2604240608405841626020b8c04902e1017e04d86390c6e18ec4ef805f136613e41fc405f865218e431b863b13be026c16582c7033623cc27d83f8809b18e431b863b13be026c16582c7009a017c20284bf149e13e427d89b311e60ca40cd44bf8c7a18ec1938ecc880b012402f829f14b5017e026805f080a0ccc193811d809218e431b82cd09b6135416382c10422045414f83eb130221cc08e8a80880b017c02680490c7218dc31d89df0136136c26a82cb058e0b0410883f9130213ec479819b065200b40a383eb10e6047606089ca80bf18e431b863b13be026c4d984f900be04741fcc04916062ad431c8637058e0b04202411d813618e431b89b3074a18ec4ef8435009a0bdc27c831f0e221d0c3c480490c7a18b416382c10a2e13c4108829f1d52260202fc6390c6e26cc16684df0596003c05b8817012a18dc31c82cd058e136c08a8873009218ec4ef809b002612fc50183f913e1013631c8637059a137c26d82cb058e013405b881700be0454439811d141627c404a8a3a838b0dcc033405f8c7218dc02f88a709be0b2c166804d016e205c71181c4897f10e41d481db02ca13e400980a7064219f41f9c6f10e25071631b8639059a0b1c26d811510e6012426f84d506860fac4d989cb002602fc4f8405f8c7218dc0e280050016018402f85bb12b1071600180490c7218dc26d84d5099a3a8408f83e50836275c4e583c113a1052e02486390c6e0b3426d84d5058e0b0408a88731cca082c4e580c11301013631c86370c76277c04d82cd09b6133415c800f009a13e427d89b311e60f5c016802b10e6205c0b1823708720ea40a580a70cf21da434981070196056c47280cf0d35052e01f809b0c6e18e431d89df009a13e44d984fb11e600b4439811d028f012431c8637058e0b04540821114ca26041008a68823b012431c8637059a135416382c10286084445380bd1301) (ReplayFast.packedGroup 6 0x11bc1ad835f142a148c4a084ef154f3a74583494195e218f431b84db09aa2c7c1f083d1128224ec76b82da85cb2bdc228846f0a463c0c5908989137a380c39e867b1c220f241e383ed0f3a100455380bb000a0c2418582e5061a0dec5788e7d07a22c1c2778b1e95ef11442378a0f8a4613a431d86370b56273e1f6869a88df11bc7818b1288df212c2378a9d09d202ec56889cf0b321a545884599909618ec31c861b137a19e470180490eee1b6c708859907920f142b7867307962c3c50781f2939f212c274863b0c6e0b2c16383ed0b562c4457b861b137a0c24185867b06f615540e3817f1d3214340cd446f89d218ec31b84db099a032c77f8f01083a2c447818b131096186c02489cf1c0638441e2856f161e13cc2374f0389d2139c4cac6390c6e2652780c4e91dfe2054589884b0d2a2b4277fc63b0c6e0fb420085ab162139ee31d86370426086c73d4efd88021a6a77dcdff02f13be60de806a9def37cc16d4ef586e60d62779c06102593bc6017850d00613bbe0de80649ddb09346fb459b95b2380c70886790db626f43bb81f11dda2a9c18483ed082e166c5904eed83ee18ec31c8eeb163e161c2c283cb0aca0f142008b209dd7204456c4e89836a253a3bcc21b0ef1285616582c705820ae458981b51585097e74481b5036e2852027c16104be013c7254ee9829a19042624ee787da0f22772c61b0b313b8e52d85449dc31cfc4c447018e023b0276fc20502ed3b766ef81a89db7268c1804ed987fa0f2276bc6fb0a8d3b5627286fb13251a8635081ae9da708a40c04ed18aea1e5a767cafb05b13b361e883c281c3038402648cf9d1a0b623c1c6390f06152c467895e9d97007c05c48cf8a96233a764c5b716293ade2c183cb1d6d25ae2a4896a92d31dec70148cf8bae25a242ec85d019e233a335c0390cd5151e2a384e48f23093401d87909d8f0f4c53d4ec3937a1d142834017802e0bf433387088cc318f431b866091fb00ec3274661926e198447e49378a9e18f431b89370a9624e2760c03b03553aee1898a4e9d673afc17e4a4f85fa293c37f4e8f86263a3a756c52b0c593aa611f85ce9d4f139c1978309087e145a751c1e30ac13a7e016824302293a762ab8e9794b6150a524ca471492138a748c091011a3a2e0f080b891e7071c4794a9987fa0c0254bca99152e0b3a743c157039a02424cec401133939f62ab85010b22154273ac213030139c60e382130dad399e35281829cb3086c0fa4e5587a215ea727c3b51cc138ae22381109c4703c422084189c1f30b418a8b329bcb33a41898ce49bbb0ff417f4dd5875e0c1a075c4ab01d52bfe22883c695fb0f1457dc30d07da0c22579c5b50b05275e32a87628c2f0cec4eb45fb8bf617cc135861695c7001c01a4ac5847e1732552c2d715433a7c0ba4a8b84262282541c213113d29de6ef81ac8d9706b436581f294e70c4c16b4a6980ce077413981bc94cb086c6fb4a5f8bf2185c158862a94b71d5c4c44a4f9be60b5a520ce2d05ad28ee0cb821f0301289e1da856094270ebc2b04a0f83ee161a501c5570a0928060c9817e93ff04a40b4813f09c527ee1ea83c48463159c11849f1843627024f4c30d05a9278e11b86ee93bf0c8c18345f7864e0c1a2fac5f709d617d24eec1c90355276e0e48dd693af002456249d58d0e036a3b4c7690ef91c6e38d873a93a70c9c18449d193ca0bfa4e6c43f0b99272e22883c8939308040bc49c389e213b24e0c20103e126fe18683cb05e526ee0da8178936f0c5c17f49b3842626c60c28180935f16dc2bc49ad8ed213924d3c2f105ea0c341e582ff134738c41e2499d81fa03644ccc6891c75265e32786d903e1264e1e882da931b060c0bf815704a708ec114425184a2094a4c3c1f101820f124c0c20303e1094e12982ce92ff121c13b83d692f315e439f86d092cb0ddc17a4959836a23da4abc1f70b11254e18a82fe922f0f441ea8c7a91f3349c1e98c8491ef06240ba48f38426060a478c18502e923be3c7817491db386c35c48eb83fe227a472c3d504063ad2324c1830302071c0c2864891c70c341bd83068c9319240d548d1878a0d7c1e582ee914f0f4c3ac466b812a191c3358050914b193c451c6b90d9a1e6a450c201113f07c43d0ce0102f11e6e0ba81ab0f1f06143c6c1c702fd197e2b3865e8f0b16dc3bcc9bd0eee166a3b8c7410f4d1dbe12487428ed3386c1e247618c86378c17f4759878a1d5671082da8e8716741e4861908a217ea1f9c43707e51cde0b08e7082670584099473382c239d2210c43308410a0e23682828b0310cc2c046af80121aba0a3c163028d1bc631d8a128b8318cc2e045bf8c6616fa2dcc6330b7104e60b08138826f058409b413582c204d209dc1610275188631786208c4718bc31145bd8c6616f2053c165014d157631a855c8213058c084410582c60412083c163020d181e31886068c1318c430446e38de21b8a351c6f10d451c463a187328dcb1d0c38846ad8e861ab2000c6e500011b6e37286da8d1b1b9434646858dca1a12333c6e50ccd1a2e39b868a8d071cdc341466d8e6e19b238dc7690e351c5e3b487168e5b1e14396472b8f0a1caa386c7850e191cc63cd87308dc31e6c370472f8f421cba3a9c7610ee11a063b086808e9f1de43ac466b8ef219aa3a2c78f0ea919963c786648e7f)) (q (ReplayFast.packedGroup 6 0x12fc1268948897f136c2668ad71592217c25f8ace92d3166c29281d50c7a18ec4a484e5049a1bec56b885f0c362b3c70289e90a2d12fe25f84189293166c38a867915ae1b6c0f949458b362c74749871490230fb42cd863b0c6e16b410988111d022b52408c63b03aa18e42c183cb07da166c29289ac8f3b38fc16c472586f60bf22cdc2cb058e0b0415c8ac31626149c2cd8b1f0cf238a40da87248b370b0416581bd142a2c4c293859b09ca386c33c86db15b218ec31b84db099a1e74497896b08322c844a2859312911e76497879c8b372c4c29381d50c7a18ec31c82cb058e0b0415c859b160e146428b84bf030a0c34578867909ca38a437d82d90796204458f858703ee05dc5614811897e2bc41ec8a868b37166c58988111636155c04d84eb03aa18ec31c8ad912d22c842db8593163e16140fb8b130a4e11ba4b4cad91626204427585270c7618dc2d68213125e19e458f86db1dd607c2408cb130a4e2b644b4892f0cf2139458f86db1c36204456c863b0c6e0b2c15c81f1042616c41f681830792073c228838d06b925a656c8b131636155c04d8527164225a42cd85910b2619e427286db1c3625ae31d8639078a2a9c0f8459b96262c6c2ab852703aa0b2c15c89bd0e8a140418683070b360e3410981cf030525a60ea856b09d9259e1ae830b12ab114477345718c7a18ec2b84951840611ba4a1c9bd0e8a280a412c87f019a20924a0c3ed11c924fe0548030927b04e4499c0a30cb61a7a498ce051265217e2ab885e925f075431d86390aca3ada1b5c3cb06d628d41ea8a0a925b390c6ef81ad0a7a1782495c1b502e9247618682fc913306d43244799807a378203fc66f00fd1c9673c8a868ae315c44da453b922614ec4be4697800e1c9234acdff02ed15c631d8639137214e449845479ca61ce229bc3d105b1137e4b48ee488df380c1aacdf503e10b7e37d82d883ab22640ea8355162e0b7c23784f109e63b24580446f89ce11bc0ea84df0a8e2c34293863d15ce15c429b892f1286380c708835906b60c0c228892705a60f0a29bc63903aa139c2378b0d09be151c2b8869715ce149c1ac835b08a20c0c34a86390a6e24ac70182d31c220f0a34bc9470a6e24b22b8c1d515ce137c1af869485bf075426f8547161a18f431d863912aa253c29b869703aa2c342938571131237fc2a3863b0c7a253c31c89550a6e24c458082df157624a43a3c4fd02e90d562a381d5161a149c31e863b0c720d544aa894f0a6e24c43a384f305ce2aec58a8ed112791d1e0ea8b0d06aa137c2a3863b0c7a253c31c89550a6e1a5e5738695914e29ea2b8c54703aa18ec26d84d509e213bc57383e1162a0f4449e435583aa137c2a3863909b613541aa8b0109e213bc57383e1162a2aec1e883c5127e1c742b88efa86ab075426f8547161a149c1aa84f3162a26b431c82c7058215bc2b9820912250d560ea8ae71d8e07545738b0d0a4e151c55d84f70d2a0d5427f874686ab139c0ea8ae709d218dc31d85ab09be151c58685270c7a249c16c8dd30dee1be43a78e110a860f0c1af845106a91a5627c84fb15420b6226fc1d5161a37ac273846f03aa0fb427486370c7616ac58b830b071a295c01e8b0d0a4e18e426f85911c0a24cc6ed834d1bbe17cc4a681ad0ce62c6a26fc46f05960ae41f681d506160e340e78309061a2c34293898902fe1cf40c2850d0a0e2c02237c1d509d218ec31b8b0d0a4e11bc2d5881507da2b4c34a8b1a88df075431e8b0d0a4e1a5c26d84cd08321e644c48df308de250c29b892d09be13c42778ae713262c5226fc63b128a18f44a18b0109be13e4491469783aa151c31c82c105721a5c40a8ad304aa2c6c126891e8d2f18e426d84cd08321e644a3454783aa11be6f58b0c85cb247458841d58a8e0b94237852309ce07542ab86971bb61d3c3ae8e430a7e0d7c1ad835906f611442a9819d0bc11a5e172846f03aa155c04d861b0a8e1a5c48ec1b5157d1a5e2ab809b0baa283a0eac2e50a8e11bc274863b0c6e075427884ef123a14e42ff853d01362bac30d8b1d0b560fb434b491d85ca012430d84d503aa13bc26d84f107c2151c23785230c7a18e448e8b1d15da0f444e389890a763bda48ec2e50a8e11bc29184e90c7618dc2d583ed0d2a06d4554474d809218f431c896b12cd07562a381d508dd151e172846f0a8e381456f82e508de151c02485ff1c0a13a431b863b0e9a16ac1f684f109de2bac34bc8a71501151e3a682e508de148c34b85470baa3b8a2a3c63b0c6e13a42d583ed0a46151c74b469785960b040de82e50ba611bc31e82c105721a5c29b85d704aa247234bc4e706be0d6c22884e90c6e18ec3a685ab07da18f431c89510a8f1a5c2a3474d85ca11bc3a68e050c36148c31c84db09aa0b2c1608941163a17fc4c884f115da0f841e881bd127d26462918b050aae296c2a049418c7618e426d84d509e62afc3cb81f713211d36291863d0c76250430d80490bfe2b7c27884ef15d62af44c48dff1be605d43a682d695bf026c2ab85230c7618e443684f315be2ad44c48dff1be605e416d8aa783ee0f2c2c3486d813601242ab886c9283148c4c48e9d0eae2c142a284ef0bfe2c72172c4e90c6e18e427382e50be611bc16582c106b60d7c50a8aa7037a2502553c52309e22a9a4a0c6370c7213a427382e50be6) (ReplayFast.packedGroup 6 0x138a0eac049059d054610782bb0419026e003810b127d012631d863d03aa012404d856706d2149c0a88abd036a26241048dff04322c0a104c0490136159c0a88b1506d2149c2978e9d06be0d6c230804882a30da4024809b0ace18f431d863909b6135416582c7058206f410482e502a216dc15c8abb0aae253c4bd89d904be14f42ba8571138a0dcc1f042b985720b940a885b7058e012404d85670582082416581bd06d218ec0da820112210ae617281510b6e0b0416581bd06d218f431d8ad31552155c744415186d2149c4c48dff03aa18f431d815115522b3c0da821991e214620a8c04906d2149c31c863707d608641b48527131237fc31d863d03aa14640c281510a2e0c3417284e51c3626f46f182130572377455943eb86d2149c4c48dff156a0fac4d9815085cb0b1c024809b0ace0b0410482cb037a20541b48527131237fc0ea863d0c762c5c56b82e5157e1fec1008185121e14642ab8b0487d70da429380490c7218dc5678219843237da1b5c46106b90ae6024852f05960ae40c181cf071a259a1b4c36915a22c3429580490136159c5878e031bea0dac0f94369809218e431b8219849211842fa4151836a1fea04dc0490a5e2652024c59b0c6e0b2c16082b902a2026c024825504322c345698539049a0faa10cc1510092026c2cd863705960b042a78219126214e41b481bd12720d3442f43698b360544024809b043214ec30086030a7224c416082b904aa18dc16589210382017403181c9007e201c49e889a843308641b485650b36212c58886790db613322a7c54f0a7708641b485650b36212c6ed86791312377c36d8df30a761334588453b82a2012404d859b1096075431e863b1c0a24c42ab853903523b041268e951432145c1b9830d05ae2b22266c2c1057209540a8859b0c7618dc568824d0b3207d42ca89aa86d30b0415c825506d112fe228837b06b90da62cd8151009212fc04d884b03aa18f431d8369161e14e44368519030a19e4714817515790da62cd815100920da42ff824d15a112fe3628b0c86d30544024809b0c6e0b2c1608369161e14e41f5c1bd12410da631d863702a226ac02484db09aa15bc1f2899e82a3166c42582190c7618e416082b907d6159412a815115a22c3c126867702a2166c10c83eb15a209342b28b0f05820ae412a884b0c760b1c2ea8e1f1c2a082c4b941518b36212c70b821907d615942cd81510bfe2b542ea85d7109618ec31b83c907da1a942d8421d86be0dec1ac4151843a0fb40a8859b0ce6212c34d421d843205442cd86c7109613ac10e8e950aae376c3a7875d0a7e15041af835906f6067472d421d8c7618f40ea851907d618dc2d882190aca0544749859b0ce61b1c16082b904aa212c31c82cb058e05ec0de8209097e1e0c1a688fb0a76152c70c89d882a3166c363861f0c3a0b0415c821907d609540ea863d0c7618e416589a50a9615242ab89611336073c037838d011223640a885a702f6089c4d0851906d1054631c863b1352163c31b84db099a16c44c1841b045a032c10e81510d5a1b72363c2c1057208641f582550aca166c425863b0c722c3458a8ad30bfe093433bc9a90c7618dc6fb867904261b6c2d881f307da15cc4d643eb8d8e2c5c1f585930dae166c4258df70ced0fae36b863b0c720b0415c825507d626a236bc59b0d8e093456943eb8d8e166c2ea83ea8d8f166c4258677049a1b5c2cd861b05ca166c4258677049a376233bc67715a51b162ff8b148a7718f431c853b12ed19de30d8ad687d7212c58b867715a50dae1018a7884330dac10c86c515a202ec54e8eb114f239ec4978eff07d51b161b5859b161a2b4431d86370c362c442d585ad07da084c53c892f07d7239458742198d8e0dac586859b0c7618e426d84d5058e0b0415c8ad104aa09343628873007628b47038a79040e2ae410c81ff161e0fac4ba89730ade25c2439c36b0b362b44126852d1bc11b1e1b58b0d0b3614b416082b915a2095412686c70daf071c73346c783aa13b41a9836b0b3609341bd86390c6e04bc363803d14a6022443989608d8f0dac2cd824d0a5a18ec31b81af0dae1b1c109867b0b5a1a3c588487392c617544af485f8c6e19cc2eb894c902315ec1e38e1b0ee51d7e0bc874d91da0f1a1b5c36b0b361d342ff8b1515a618ec0ea86390b0a07dc2cd824d0a4a37e23a6c36b0b362b4c12682c1057209546f58639059606f448f465786be3b8a1b5c1d509da166c1b586730cae175404d853912620d3c2cd852505960b040de89371bb1198632a81a88caf195c2cd836b0ce619842cd836b0ce614940ea863d0c7618e431b82c1057216b4109825512c226940bd85570a3237dc56746618b36012430d852505ca376232bc59b00920dac339863d0c720b0415c854b04aa269225fc8730e990dae2cd84bf0bfe012430d85250c7618dc3af824d15ae16ac2d683ed06d6155c2a48acf03aa18f431d8517061a14642cd82c1049a0fb431c82cb09ca1c1c17d8acd02f60c0c0de86570cc10dae2cd85ff0a4a07546ed84e50e9e386c766854107862b240db83cb1c4a0daa25fc59b0a4a075431d86390c6e12fc2d589450b0a07dc4088ad7049a37e2408c61b01360124498853903aa18dc16582c109da0d440de894c897f075431d8639102225142c18585079607dc2cd852512d2)))) (q (q (q (ReplayFast.packedGroup 6 0x202c23682b702ce1f740b587b9019a200c09a86991d7a00f41a3880f050b1274142814e80f305b40b387dd02d61ee40668803057e0b1416482b71cba1fa431f817b01161ff403c8a38813b05b40b387dd02d61ee4079880d019e2972039c00302ce05a409481ef000e0bec4f6809d00220afc16282c9056e39740228a6d0006059c35088ad0c7e1374267816d02ce05ac039817b01e2233452e80d111b600f451c8961011901ce0b68167011622f40398a388d4329b415f82c505920adc72e816d02ce05a431f8071147202343508aa503620d3403546a182da05a415f82c906be3be231fc16d02d218fc5208dff06be21540ba45f184c6181a04ec2fb02d605a4410804503de137426b83e310ca11b409a8e4714da0f340018167024e09240948451106e278400389ed02ba1184542852d0be201d4038809d0d42127437645f182ce05a400182fb02521184093816b106e133c0b682b7147202342f8862912cd0bee02282fb108917c60b58167106e0adc34c8ebd029e127443385f10ce5222631f8dff02da05a4520817906be21560d8806a908b05ac0b48821058a0afc4b588650186081c42a47ff82ce25a217dc1ef000e011400182fb0ffe27e407e8a91108a22240ff8ac6911305ac0b380f10426265c5634845800605ac0b387ff008a07bc00389f901fa2a44078801105f6137426782c502da0afc27084d7158e081c0ff88c711d201c40bd808b14911ffe0f7816d02d2000c00382fb0ffe02f405f82d90dfa38a40bc81b100d62114008816d02ce05a42b889eb011a0d34094485b89de170c28e47ff800607bc003884500220bec1628169057e1ffc4fb484585f60b140b38169057e05ac4b8887b111221140bd80f1112e03341038169112a07fc546484582d2059c43d82fb058a05b415f808b112601d452187ff840e07fc44a42fb82da059c0b4816b13ea03f40088a8901e20bec43d888902f6022c3ff889285f705ac0b389f501fa2a24078801102da02f417d88e9118e05ec045895b0fff01d451f42fb858a0afc10341ef808a0b140b6816702d20afc16482b7143a216c0f787dd10f625ec4b18a0885bf09f415741ef8006059c0b489751412216c0228a1d02da05a417d87c712e602fc50b81ef05be1b6217dc85b12f628240228a1d058a05b415f82c9056e05ac17d89e7006e09b44b887fe85f728244bb885b0006059c0b5884501fa25cc506898501e61b641f682fa92ef216c0b681690e0a37d44c1897b0f8e25cc4bb8a09130b07bc50b49838dfe216c0228a1d058a0afc16482b7141209b46f98dff05b203040bb41ef817a07ba4bdc16d02d60614008803713cd216e0b5816910b620824bbc00302ce05a44bac249024d259e142886690b705b40b5897310b61ee40b3883712ce21340bd8037008a00324b9c2131362000c0b58167042603c45068045143a0b140b682bf05920adc1368a0912e21ee441b80d312d6219406181770d661ae46f182fb8c9e01c417d8a0692e302fc05e879c85f705b40b3808d06f60bec1c68a2292cf05b40b3896692d7137426b83e292d305a40944967838e01d40458a0692c702fc05e879d04d921160b6816902d61f1c410801111121ffe3ff817b02d605a4410816710f6000c0788897019a28323ffc16902ce21ec0b687ff0f8d0116001816d02ce05a40b58009001628244f380450f8e21ec41080fd0022283444480f102f61ffe045896311250116004800b13ce1ffc0c280448fff002400589e71412000c162816d02ce0afc0b5884501fa02f450680f1040e1ffc46388e902f6022c4ad896380ea281a422c00b108925861a9834d11f6106a022c00b056e0b2416282bf04da13840228189144a13c44afc5610a35211650482b705920b1415f826d02d6081c50b81ff10a9011650482c5057e05ac42280bd040e23a2021c16d02d2010c02287c6929b0c6c18989fc9293065401b8945847a0602403c3b1100d09061208239030124fe093847b07ad070e1998306837f06fc15e81c28847076c1d4855a883f108c264841e927310f420c49378962056a498c44308760c22497c3d112430f1448fce2105b123ee1c6835891e3158c6ea8e6091b33a9435e41e383c614e42b183069137088c0c1487387fe0f12436c3b51d45217e1a58308909711e430a4815862a293a403c1e1010e02d23fdc3d10b311e0e25185f10c4d1bc614b863a8c07127c30146e18aae150a36ec5ff0af51b5e24283d68d8f359418a8d588d8b11f4104468d882e03d233bc5ad0b6610fc2e84673895a18a2333c6670df918f618a82d68c7712b43154639848603c231bc44b1d3d187e0cc817e868f16a41a3461d86b20c1c301c43d043118061b88325041103be14880ef0baf12ac0ad459b87b20b622ccc56f05b515c601e80008adf38841e3454f87fe38d229dc255024d14e61d781e31cc1138e06d83010d1a1c2226dc52d1dd91356297835a899b16945624477848a1bc2233c0e302210fae25482930b52189a1b4c5271d810b96226824702290b3e22681108597001c1eb41fb84fe18c40af849108ce176c0a786a71d7a3a9437086e70c0e07ec12742c7930a0412160c44d0ba10ae619b851c84bf01b403381e7016d065e0cb82210301012602489fe84a301241284219809211da108c0490421083e0248e62841b012473442098092) (ReplayFast.packedGroup 6 0x7c24f0cdf313c20b6a52ac9e70666070c0cc838502fe060475184cd0a3d294e0cc80349433139437d8a18949b09142e84a1989ce28644bb4a33934628ca516c52b14592926256839294870c5416c49e993d20c2251fc4e5135a1bec7674a3987fa26b251bc32f146b10341844a33935614ac4d58a2d8a4e315250cc4511325285623a847d06b5283e228835a941703ec00c49ff88a238d24fec4e71c061394708870713f30c044e5c37b13960d724faceb305b127b629384e493d70d6c1ac845106f60f0a4f4c3ed1359279e199830887d3105c18443e787d213441f349e1840a37fc39f8e790a7a3952405c9e713c20b6c37e86f91c521d4c405817893c314d4298817913c215ea4f3ce030cf2262c3a98e290af614f40bc49e387fe21aa4f0c7530d6d276612688208c9b19346fe49d18b8e147a4e3c57907da084c2da85ae938b0dd4104499587fe26524dcc60306b926d6296852718b526ae27389a8932b139c4ca459986b20d741af84510b3126a6709898b132311444c849a5819239e409881b100d9268e1e883d3181d26561e2871f0e3a378c6f982db043a0c024c1c5270c91259e0b1896684c3148c130461d8c3a0c2a26fc52909bd24b6293892c922f058c48b49438a46250a027c471009d0fce0b183f290cb11f44ca454782c6151a12ec39910c907ee12e81fa8c030c8c30049698756260a2a6c1d30a990ae627882b8926f10e44b445f188e617c2233c23d08cd0da60db836888ef0a6449b42c1889211da123c2470581133621f84cc859f091c16749a187a237741fe89a2933f0c6c16c499b876202d24cac3e309b20de24c9c2db13230d7c1ad498f88fe18524c2c177040207fc607498389a613641d682f105de13cc1f2497b86e6071408f835a92ef0f547094975844e060a4b9c43509f216fa2a6c54d0ab525c616182bd040d25ae251862892d308dc2df4651840219441e2463b8bf217d42b4863a92cf10e44f149658c3616724b1c16702d204aa48cc0131231258627785c30a2d256e27785c30a3125361fe8eda922f08dc21c8e7291f3158444148e99d4a1822470c7890b81151e31982370872151c2df45118a22398246dc37300163bd41ad820f05e123361fe89fa913b24c41044897860e0c2c18683ed1241225648b88f890bf203c42f487b82c205940af87c3005221ea449c49f083522260b1815f07fe035a435c31313a1219e0e4852b0aa5219621484930989215605a8ae3016d21161ee83df041120860da8102901f0c241d6830a901b39e410284e5101714cc2bd480986b60eac1ae474580120bba159c4050882039415981108a0b0c6c0c488f70a0a1ace3a286b290070ca41844801800639fa3ffc3d305b21be4708875e8ffb14ac27247fb801625923f4c37306ad1e8629785fa8ebf0f4c1e346458a462622171c6810d6d0b1e1e38e450bc109866ed875d1cb5011e19384f10a35011600180668087137426b8451008a0dec1a6875f008e0f2c02183c70e3e378c1f283e309e62474178404388a201141a9834d0ebe011c26b84dd07960dec16282bf05920adc00187a10c8a0b8c00483e500860f0c1ff82c713e6098418b8a968c8b135c26e83e3008d03de322871e808f1d7c022837b02da059c0b4816b08a2011c0e2803b1c6a0fb41ff83fd141a28dc11380f68f7303c411384188f43059c0b587a101e509b60dc8174808f1144022834d0ebe00ec1bd82c502da05a415f82c9056e38d41f683ff0f72019c1368a1d142e081c50483d3008d1ee617b84dd02ce13840b5800301e628345488007068627cc18a804287870c0471883c28f430fb471a475f8f421ee417d4047878e1c746f98dff02da05ac0ff82db0ebe0b6442b880102ee011c186897a8f73061c12d47a1808a0d340b68169057e0b2477c475f83fe1d7a3c1c1ff07a6387212dc03b1445069e01d8a32808b05b40b3808d008900c60b6816b000e00c2022c2fb02d205b402280650362069c1ac835f04b600f45268a5514a21a862918e9c808b11440d3816d02d20bec0e2829d007e096c26e84e1000e0d2c02286a1060a0fb41e4871d1bfe00f452689eb14a2256451f46a1929a00f452641a782da05a415f82c906a2069c77c82fa8087010c022463f807628321a3c16d02d20afc1648eee8547059c0b5898f11c20334435425b85460d1c118825a8b53149427242a385460d1e0b68167011a0bee01d803d140d0b1e1fe83ff15450a8e1ac835f02da059c0b48451038a023414e87fb007a296214ec4dd099e138426b803d14910a6e2ff881084b705b40b48167057e0b2415b8255024e000c77741ef87ca0bb20d3c16d02ce0232021c16d02d2010c40480411139061e0b68167026b0e3404641038f4207ca04ec315008901e60ff81f280e7170c2c2404582da05a40b5804500e61f1c3dc8079017e25ac405407982da059c03987dd02d61ee40b487c7008a000c15b809d0ffe25ac03c880b14ba11b421980f10206061c0a6849d024e04d440741878d4e1aa4723869102760a8c08241358b521e0a081c29b053a0b1c09d4079858a07bc15f82b70592397400389ed00e601145368079030a05fc0e3818702da059c3ee816b0f72040c4f081690f8e05744b5880b08da04d432388891bbe096c0b7813b0de60abc13f81a6826b05a40b680730f8e0114001809d12d6)) (q (ReplayFast.packedGroup 6 0xb5c291853511ee32da2b7c4e706b611445a383130ade0f4c27383590e9a2d2c0438943030a05fa5a3cb8b0a4626ac1e98b4695b311444aec95d1d2e1ffc640495d92ba0c543ff82fd1bc626f42918c8292bb2d942918e1307a62cfa299c4e701521d320d1c98502e6139c1ad845106b20dec0d1895d0a662b6474c84f1196a35f46df83170312330434ac2fd03fe1a5265ac4e7134a005e1ac837b0e9a32d404983170312005a74cc4e706b2068c1ad845106f625742998d9d09ce269464f4ad989ce2e3c4d28b488a67139c1ac837b06b611440d1895d15b214cc6e1c2fd1bc6149c4de453389ce0d641bd835b08a2153c001830d062e14cc2918e1307960bbc6e180bb19f5370e27389a5017631a2299c4e706b611440018e9909e20bbc6e18d73079608042994e999b4626946504ad989ce0d641bd835b08a2000c74e852309ca384c38383cb15b2247648e82ee9703089c2d74ad997022d0a4aec95d15b20bf43828e11078e35141ea8c8095b30bf43828de31c2226f41e385231a960f54641495d861a3a64709895d16c60c5c69184f11a712576186895d0a460c5c56c4e9980060f2c177889495b334942788d3a92bb000c5ae8b6505de148c1e58e128347139c1ad845106b20dec0d1856f07a23ab474c41a389ce0d6c228835906f62b6475c8ebb062a0b44273835b08a20d643a6815107ce021c5a481ff07a638744ae81a31c253aee75d8eb70add3aee18a8b729d733ae475d8e990a4626ac27283d30e0e399c5a64e9997260c5474c4ebb84020f442994eb99d3e148c4d58eb787a63ac61e88c949d3f2dd46c1831507a227d274ecb93134a2d2a74cc7ff198d14f61e8853c95b32b6458083c71c261c742918df305b23a5e18a8b6296030b4444a4ad99a962d941e883150add26164c28c2f18422c042798c3d18962964603474789ca376c4c486fb0e9e37fc3a382d695a72b642a14a5989ce07fc1e98ad30ebe11441ad835f14b12b4e0ff8ad30e392c064c284e702e628cc61e83731cf9261658089849d2b086c75c498589ce05cc73e83730176261273ec00306b60d643a683b1023e097a710c22703012c065808e7c8d2b1a5437f4b0186be3884273835d06f613cc5808c1f1d2730b4744cc0518823a162938b0583fe2b52580c4ef160a1bec2728ebb09de2c02582ca73160a0b6a710c35f069a13cc2778e851d1230fc6208e2118853a262778b1d1812302c5398df30c8a3032742cc01163a307a73ec4e706b20d6c2508a97952e1d32626c7071c5905ce00184e702e602a43a68e171cfa05ac42a835d071e271419f8199006530661e981ff1d090f0e1e983c293d7229c16d83ff0dfa334c342897b8406031a42ac34d024602323a6c00306b6047c03341738176139c4f58173189a301c4d28a3306e630f20b9c0bb13d62a3400184e7130a3bd44bd837312d205b4058835b08a2128408f845b041201b419c81b105de0f2c2238855030a1d340b94985946627ac6168c45180a30641ea88731c3626123cac6db0f2914ce1e38e1310221c742998efa9cff06d44754e7d80063bc2171c0fd040a0f540c480c705c63b7a2cdc3150b3539ee1e982d89c330d7c70c4b8187a60f545c04e75862a0f445874e73862a0f4c5874e698882043a733c31505f918b618b862c9cc727947164a698152000c53486969cbb14ac6f74e5583c20752722c5271bdd38162938e049c7f155c0da85048ccf0f4c0c480fd0636267c33380188e8f1d1c2a14e2d87fe0c021e1c3ff078538860da86a09c3f139c1ff8301160e378c3a48cb49c330c341774e1786e613d24d2c3d506b611441e3871d0cfe37fc0018205134938561e883d3195d38162958db29bd738442938e0281ef0ffc07b887287870c041e186ff132711446f989929bb30dec4fa4dd39c5a267a590c4e71a62148c4d44b1f828a023258ec3d3162d2c6e70d87fc962f139c2cc4b1588a225da4ffc3ff1dea0dcc1bd89ff06b5192e325887296270f544d64b1187a60c4c587c2d91d7e2c361ff82fe960f38d418084510dfe0d6c6f9835f14e527ae51984e71852307c6108c01182a0dcc1ff83d513d52c161e98c0896070f4c4ca4b018a4e314257ec10d0222112c0194af788760f8a578c4c709a2106a576cafd05b12bae4e28209070a0d62573c38b13892b8e7148e78923f21cc18a891e95bf05e42a28ad98e9e1ad256bc52d13112b564c48ad39bfe26ea568ce0907891e7618a879c959f149c4d54a578a5619e24c2ca8d0d721b6452b898494830c545204acd856a0b0c0c98ed295930a5c2d64287850e07524e2c36f1389094e0c1825302fd2b16086844e957b0a1c55e4ac385620af415d82290336060255fc6fb0ff918e610f863903012af61448182957707c44b6c0d1018d230e0ca818090a725b446180cf10a5216655a88cb019a216255cc23d02212ad606980d110652ace087885695530a540ad4aa78a461392546ca8d181e07fc61b498582ee26145468c369547071c0be4a7794ee1bda35bc17706ab0d5435b4aa1852e18a254ec4790c212a5e1d8839294b738a436d8a5a951b08041028c02950f080452d456f8ade0b62540c6fb1c3629ee16d8991078d29e66f9899e94bb1ae436c8a5b94ae05da52cc2db0dfa194671489ba8a7b08041e286510e3a37fc6f981790a7a0b6a52bc1851cea) (ReplayFast.packedGroup 6 0x13bc4ca4bdb802e0b9c5ed4e9787fe0f4c4f54bdb97562c445ed4e3187a221ca405c3d315b22ed4102880b1b8702ec6754bb5817633ba581c017176a2eac5e28bdd1b862f824cac01713291ffe58182e70ffe323a6eccbab07a62f6c1898dd8932b2ed44ca4cd98a4e2c1e01d8dee957f2c34718887285cf2afc7598e9709ce00ec5838cd91602054457f84f105cd2d2633f86d085cf139c01d8b07002e06fc27a80bb09ce337c66d8b4904060f540db82e712ed33662798aff8176335255fceb300763a5c55f84f71d722bfa55fce971d6602ec273803b160e319466c83d306260b6455f8cdc9d730b441e9889509de31fa759ce97002e139c5e6852709ca2d8405d8bb89d5b00f457f4e9f838e0982019c3d300652ed61e983d1176937666ec8b1c95ff139c717800106be1c9c57f835a9d2f3a5c47e8e9e9c0338040f94e9f89ce3a5c5b08ead0a4e005c74f4ead89ce3a5c5b08017131237fc74c89bb1d3f02ec5df4e9981762e9a74bce991d2d3a760ff8bb49d33139429386b909ce06cc01d8179160e07fc01a4e9789ca149c00b8b81176139c61ea8872960f0ffc34a44bf8c0a1db216ac3ff06262c1c25f82d485cf242422882e706b5195e1ad85fd0cad38ce01e8e449c3f080401e864f1bda1b646fe819f09c9385e29381ac9bd300f43274de58a4637ba1ecc3d91b8708144054dab83fe05da69cc4e90b8a16aa683c239040d2b7e2fe8ade914706d44514cb5836a37b2582c03d1bdd005e05d801693ff17e42d78daa8ea311443a8857a93fb14946f749a58a4e2b5248ecd9d09de365a00bc4e713fa005c279837313fe247466d89a51a0d2476273801706e60d6c2288ef506f6149c48e401793fa005c60c8cb519aa33945828cf8996b139c626cb6109c93066293852b1b352e2e01e8e5c971307fc4ec4b8183fe29724ddc1ff13752d9e22e839293fb139c4fe8ef506e627fc1bd835b08a224742938c6e923b000c4de8e131bc60f2c48e4b63830608ec0bf49ed93da2d861ff87071c36272e4e58e2c93ab275436949fd802e31a464f83ff0a4e27f254bca97194613c465c4a9789de13cc64e49f5815200ba4f5c4e71c5e08746f447ff86262c343828e1107fe139c4e584e705aa11443ff835a92fb0dec716403387a232e200bc4e700660d6c1ac84a105ee005c0378a968e9b02ec63340338066385c27b835f05ee005c3a6897d07a6229c58e83ff06f62b644fa830f01760f4c16d86f91c221d7c3a986fd0d0a229c1fb83ff07fa337c4f58203019215e4234854692fb0bdc00b80330e9a25f45804b47830239c40bf4b01817631924bec3ff05ee005c019874d09ce32141e889ad01ee0dec1ae8c8108c21494644474d86be1d341e982db0ae21bf23a6c97d149e02ec637874d18cd293e05d8c7292fb0ffc273803d0d291d2618983d30e9227d24aec24d035908ae06b80db0456042234ac0010c7b1c2439389f8806b02ec637403389de0bdc00b8033006a0c4c69c8d3b0702148c27287071c5a18b605d8cd8806b13bc17b801700660d7c01a42d587fe38cc586403585ae1bd46f1863d05f900ce1af82d5062600d46b9803307020b4427287071c5a02ec6f2403586be0b54189830d0d2a0dec31680350786387c65b4035800607fc1e98c1905b6061437e80350d0a215607d80c68d2b139c1ae8b1d08a20f0c2a78381196d0f0e05d8c6c85ab0b5c37a8de3161a0bf41bd8381163a05ce05d8c70806302ec6764017802e261427382d502e613bc018835d07861a5431643c388a20d7c16b86f50df21bec6f18e1109ca2c341e483ed07fa149c1e1845d0e2714ac2968dca8d2b02a442a403189de0d7c1bd8031149e18b618a8313168e2e22018c4ef06f60d7c0188a4e8787000c2938347138a14ac2748dc912fa341204dc5270a5635ea019cd730a4635c2018c0a9071e0dec1b9835f0006139c1868313006200cc4e2818501360f0c60c8cb71c3e31b21e1c3131bca0f0c647417385aa005c1af84e702e625741ae862d08a21a5438982d70df62c742728a19998e148c6604713862a0be45c78713172525761af837b0d2b205434a895d171a2e3c1e8852b135525763a68b930a46262c1e98b4c8e9b0f44100880a8d2b3a7c5bb8b730a463b5216ac01706be261434a84ef0e9a2c0416a863d86f6286216acb0112ba0b545ab8b6285ab2c04759863d05aa2d845b283c10a4621aa5abceb30c792d262938cda96030c541898b6095b302ec669474d89ce02a43a6885506b9286616b8b1d1be6320c3228c808e9b13bc3a6497d8b8a2e023a6c74d06f61ffe1af8a4e8347068c641474d871e0dec1868313006234e469d89c50a46026c2728c4d19b11a5600b835f02e61a5418a82d70dea378c17e8b010e930dec58b469596ce2d8c5b283d10a46286459f462d87a22c5a2b7c0bb19b9066e0bf81830476066a29ac5350a4614a46a445359a8614946a745338bfe155c4be41a38e92320200bc98509ce0d641bd835b08a2068c27784f3002e14cc2a785350ade370c6cb8d5b16fe062434a8c9e8adf15bc18b80bb19ed15be05d8b568a6b2d746928d231a42148c316401783462614273835909de0dec1ad853315b2139c1ad84510a6a15bc18a87ff002d15be5c483130ffe2d2229ac4e706b20dec1ad84510ade0c543ff82fd0dfe378c6ff8df3137a))) (q (q (ReplayFast.packedGroup 6 0x68c1e185570c8a1d1c3cb8dff0e7a0b4c0fb81750a0226c42da82270b1231ca6e7c8a5036a068c27a852f181a0e34183830b061a373c228835706be0ecc3a38aa5196e3c660c2818102fe169478bcea30a31373e1f683d1079613ac0d183c90e3a37fc0ba8179030a07dc0c082130b4a3a042c48dce9e2b16d42c44f138eae1502788c0bb19e13c3e1e989a89e0b02ec63a49578b6a255a775c0bb19c129de701877b12c9229653b8ec70c0e22942b88c269d8f0e347824a7783460b445808c790a4e29dc1268c890a5e3c0c2768c870ace225438d4a77990629dc600803d18f23bac33c4a7798f22c041c681871d8e0c1c185852f061a0fb421e8c89049a33ac6438b17163611441ab835f138a2ea40db803b14ee0b5a58dcb1b0791097e240825e9e1b14bc1ae48fb871a0c1c195830b11f613ac21e8187162e170c104858308b6120c1ab4ad188022b4472c4a7994f21912671c0bb19c53c2e2b289b89e1315c43034f078c821ea2782c3d3112d33ce05d8cf29e0714bc72649b98b86162247dc187071a26e447d4f0188a20d5a09fc13f04bd3bfe29386469df7170c2d540ed81da060277cc9c504123bde22d83568dbb080c36e492d8b5e16ac496830a9de30a343154eef89060de2579c5fd15e511662978458913b17f444e4ceb8436136a44ec1f70b15068e05d8017034633ac63580bb002e068c6758d0101763bbc00b81a319d60f4c273889d19cd3bbe05d8017034633ac66b4ed1840634ca675c1a31da21d3405d8eef1da2068c6754eef9da2068c7774dd387a6374a777c8a500613b4605d81a31dde00d477881a31dde3b441e184ef18e60f44328c2010ca2298a768cef103463bbc273874706be283c1ac837b17fe3b446384ef183463194777ceef033f07fc30386db03e638a40bc819f0c8d0a5e14b86729ddf29640d1856e9ddb02ec66f4eeb8caa1b6c0d788f303e93b8e12481f49daf18a42d9460787a6298a1b0c5430a820d843034ed586120b0616085ae9da706dc5e94ed18392098272dc5231cb53b3e0da81aa9d5b238c5014e7d81fa031a6dfc1b511412e062958ae696571acc501401983120062590c1891b5513d629384f4963b193c5c04b1788220e461c8830a95cf07fc6df4a7f842623aa533c46106b5068e53f8a670345296652c87fc8347283c0d18c550a56068c3238a0f1815299e53f8a6703460f4c55dcb8b197d29fe53f81a3002e139c54087fd1b6529fe0d1801707a632aa4d5c1b50f35068e29381a293231c9c71789910ebd068e0d183d31355299e2b88a62941f139c4f4499389ce29fc7638c0e8347068c507899288b329d422e845915d5283e63c852714ce139c27a8ec71805264e0d180171919204612681f48a63034c0fa41a389ce068c1e8899304061f441af8a0f07a2080c3e8875f102238442988e028fa3229c16d86fd0d0a1b6c55d47698802086c3b487d094eb0d74573835a9327149c53a81a307a22c5c1c681a307a23ab44c98c0c950b16dc200877894eb149c0d183d114e9264e273899294eb005c2738993195927a60c38ec6834727a40d14a638e4e1bf45764a5987a6286637d8e1b15d927f606380d1078927a658e8a5913fa0e3445289e9184d27f652c83d3002e2c824c9c6451326384a4f4c3d31d592296291864787a6191c75c489d95021ae44dd471b880226b2323c30d13d10e0e38d83828c3334b42778d3289eb06d419841a383462862198c03d1149068e16884f709ea0cc400b8c7d14c6320c29185570346139433d8e1b0c8e114422d845f07920fb4200830b101e321c1bd82090aa2186469c46478aae139c1ae837b071a219c600461d89ce2272198c2d109ee13d43238a7508c2116c22f8331008627f4542433188a213a4273861d0a46155c32287671bb637cc708875d07920fb420083090616203c186837b071a0d3410482d712861544198844906ca062430c8e7d0b562caa30ec451199614942728e1b0792100427484e7199218741c282090816171469c89858b5e24b614986728c8f005c0018a7508a2118408f8cb30e8e0d7c1b28baf00da019c0d88647130a02a46568b450aae1412323c03d049a24b43234a7589ce0d6c1af87478a4e06d43a34a1994ea13bc00b84e7195e29fc50c89ab1d9e3b1c4d14ecf89de28645824ecd865e3b26205830894eb29d42918cb6913b285444e4a75802e139c6548a75160a3024763c8fb071a0c1c4dc830a9d7f0f541e34ebb9c7a131274bc0bb19d136fe33c846f1c523a5a48ec91d09e613c46df4eb987a6233a759c3d31359379e6f38b0c9d2f26cc6d54dd98e0e2c325edc1b703592c0e69184f31a8927b60db8e16939700ec0d98dec9017149c173c52b197d005e00b880b05ce2b624d2c0bb19c91d2610289a4802f202c3a482e7002e1ffc27989cb13da02ec01d8e4519d527b65ee81b50a4e2eac4f5c6b11cf1272e4e58cd91af9272e5eb84f317c1202e1ff84e7101600ec32180011bc61c9c4e5480b85ce005c27389ed17b91ffe5eb8cd91ab51d2617387ff0e9213bc75b880b13d52b3e1028d7c93d72b3c6484995836627aa3a4c99505ce2c0c3a48bdb05ce2b3c6b84bdb932a0b9c1e98b03991e31e464881b30a4e27ae1b28746932b0b9c4ca84ef1605265600b82e71bb11ffe17383ff132a00ec3ff8e9713d613bc758499597b6) (ReplayFast.packedGroup 6 0x7dc2a1404f8202085402783d307fe0f0e29089ac809f040410a83d302e6013c1268ad1078611522efc225039a060a1e1c24d0a42068c1688d3107861ff453c86fb0cf2136c5af82db0ae2084c1af83651842060c5348bc8878734d429080cb1a5a0f0c07e85df133e07ca2efc4eb03ee080c2a18d32878734d4696819700062d7c44e8199007a00ec6108bc901522bf41e1445582e634ba1b0c15f02c60352027c1010a4208541e981ff0fa209340f98e1d0db21b4436a84550d061bec6ff8e43018e032416c81790bbe013a10bc3ff1359040610a852d1e1d013e080839f009d085629682150e9a093426d8ddb0426377c0c181c703522c040da8034842b14b41b081a307fe21ac10b8c8f19261ff410a89ad0e0e386c64b83d11c5a2c341e48c9506f60c3422885c306ae258428e8631876a2b7a10bc36107fe14b412684db09ca376c33c89ad042e1c1c3458e1b1c8615c41e783cd161a22241e48315061e11542ef84c51d3619040a7822a8bbf18bc31885de842b0ffc29482e70e36137c272886b1dfa08541e883cf079a18cc2e087070d1611543c482ff11120c3c3a04aa59c6225564aa87268b7b0c34586436182e631f40b98c8d15662aec0b98c8d195627641008caf03ee06d455284eb0a5a068c1688cad0a8632a41b087470b7a2b4c70945438b8626e42a1844309b22584576c51d15bf07ac2b04ad386be0dec7804aa582e632345598aa5157733ac6584ab3817631aa552c17303461ba452c8cae94ef0ff41e2499187a600044c84a5987a22554450475987fe1d6410e80f691431bf43938a7a913b34b44508b5e8bc30f2c2f047938aca170c2c145e19bea1e4c2f081f282fb06140be45e1913a17824d9c52b199524b62968dee914b14b42958dba8f3315942e1892c82e707ec0b98c9102e629646bd45e3853218aa2e5c5290bc507ee2e589b303f61e640cf840107a60f1470d81730ffa350a3ccc173033e351a0fdc9b30b9607ec55242e78a5229da0fdc17305ce28fc0d181fb09da27a445285670f3233ac33c857118251e666648cd1182209340e48798914b333438d88a50cf107ee0b981a309d6330c660871b043610040fd4aa582e632024d9c9b3033e05cc05d8cda950702ec63b4a3f87a22554531475587a60d641ae835f08a21d524fac03b1c5d26ce0b980348eab1d543af49b18d4604e24c2c0fd01b1181e05d8d088b97172c0d18f03130a14844f486070a5a14ac2b88c5e935715942a149a38196003c07e8ab2933f2d2406349858c8e172a4aac20114b523ee22d835a914b15c44d148a183322d1a2e5c173197e1ff455d86fb0b96302a44fc3d115d9225e1268c768ef71bec4cf46f795a605d229fcaf30a7d195e1e9871a8537081414d4651895218a22e5c187071a2c5c183830b061a10f416b835f06ae116c0918209077604d22a1c5c31372161423f83e28787000c4fa435586aa36aa0b9ceff02e50cc652d867882e705cc19888a509ea27a4601433182e6324c290874d114a06d42978c990662325c20086791c0638a43bd817513662592198c1731926229419884f70e8e1ff437b835f1c360c2c4aa8356866305cc45284f5191e300c0b981a3071a225c1e583d111f63252181c20108dd0b061c6830a83f711bc3bc83cb12ad05ce0b9852703f619e44d4857113d2268a0fdc8a5036a149c0b981fb0582086c200889f03ee1c6c27287790796386c2da83c90b0e114432b42c1914a149c4f486791c5219544d5803d01762ffa0b9c52f03f622940b982c113b208046758a4e82e722940da84eb0a4207ec0d18173043610041984173914a06d4275852103f6163c0d18173060619e41e583611c52296c1e1817503ee06142c4818102fe172c14780bb04510cc644f81f70e361de41e58f1483f707ec19888a513d213d460842c1999e0f441604331914a06d429381a309da15942b4833115021ae4366817902ea08040c28ccf02fe09340e381a88663068c276856513d20cc44d141fd840227620fdc1fd114a3c1427a8c11019633241c68307061607ec21e835f083a127c1ab43038a4228fa160c651114907f60fe8897114a06d427583030ada14f445083ed04260c2416081808607150c37b88a5034614bc1c684f5181e13ac2ac85c3060623be4c285aa8def22940da837b0b7a13d41c68c088b7b19141308dff11dd150e45284f5071a30321b0c3cb036a13ac29085570c8a1d1c3cb873d05a607dc78a850083fb0f341e883cb114a06d427581a31b9e07f41b0854309ea16f41af86f7071a268c2e185590b120c0c0fb8a830b5d1bde45281a3060e0c2c1ab832b07da11441e4871d1bfe3c640ba45bd914a13d41e581b509d614840d181fb071a268c2e185890b0607dc56f45598b86258428e81eb142507ee452830706160c341f681fa8a87065c27580bb18e6170c2c4858304e2081a1b0cdcf07a20f2c4528543136107f60da85210aae19143a387971bfe1cf43ab82d303fa07e40ba8501030a16f40c0878104263a9426d83608a87229427a81b509d6068c2978c09071a0c1c185830d07da07ec1af835708a20f2438e8dff02ea05e40c281f70302084c2d28e810b1237120fdc4f5036a148416b8aa50dea1bdc37e86f9030a1a1c3a78e290db638440c085430a8a05e41e482130ab207d40fd80da93630f2c0da84eb0a42)) (q (ReplayFast.packedGroup 6 0x201c421883b077a0f4c41e8755107e0c1417c8aac831f058c0af81650f5a007c41b82cb0dae063a106c16502be058c03187ad057a079c0f0882f1062067441a8e6f0012007c16588d50dae20dc0c7c48110720b4c41e413d85560a9c27e860b097e063a08fc28f1ca9018e09e801b00c608f4223811101be0012031c20d027a006c0318259059a0f5c139811f0c1111ee1db8378859b096423d8141059a18260af87dd116d083611e8859027a00a4013806304b2057c3e982690c12231c46588c5033a22ec40388c9060a08323e9c13d00c608f41eb84d10222037c469460984d226440af860911e222aa304c991033a23c40af88ad115222c44038305115e083617c8a2103662ab209ec06304b208f40b2815f0fc604f40a0827304de1f54106844702223a8400483e286c3062c46c8608841b057c0b287e1041a222408fc11f000908360af81650fb200844c888f10fa504f60af81650fc60f5c240889d0fc1018e11e825900c61f7c003816502be04f47508e6f15fa1f6c0bd819d0fad04f611e825900c61f7c09e815d015200a4058805b041a0754147815f117a22fc003823d04260d844608447102e04421b0c3cb05a60bbc7508a8f148a00f41b047df800e057c45b8817000a047c71587dd91720f0445a4063800e096411e816502be018c02c87df0fc6205c088844b088e1f7417787e105a62a3c1ff830915b5234e00d8004917b234c0ce88bc91ab286c0d98aaa9183235c0ce88c0917f22fc0ce88d4932306d40db8a1092db07840e7494d82c6057c4a6819d106125360b2815f02c61eb40f0828f039d23c60b78ab68edf0ef43b7489d82ca057c23d888987821f92435c86b14d60f54574486b87a20f4c53e485984de081a429c48107c90d864cc8360901b058c0b0816502be206400d87c2850f08e414345318a621c8a3e8c36513e91e4e42c88528f230ebc751407b80f6036a3bfc41f083a10f4183476f83da02d23acc47515ed1d5623a843b093e08223a3c26f1a0d1cfe11c823f0b091b1617982f108761b12389c32b1baa145a375c37305e11a561e98c828bab0f4c649459d871a04022bbc809090a0de22a8c52d0f2101ce27780728a9b13bc3c945438a4e1c4a29fc39b0a99079600481e487ef1dcc40643cf807a30021e1c3c308be29d21e6c52b13b50f0e53a845b15d507ae0f588f086d7007404743138666147216ac2d5062313bc52a42d58386279c1998199094e147421f841c846314bc11841738332060203dc6870dd501ce2b28072809f0b5403d83131e2205cc2a183fd0e9a0f4c1e2871f1bc6013c29783c306010b56188804f0a5e0b543aa837b07a6253416a804f0a5e01ec78785270c0e0c4e29f804e86230b54027852f00f605cc787852708a90b5603d8b01009e14bc03d81a314b213b42b38a4e854314ac0d9879682fb37fc109817d02e9085e39386fd07a229ea062c3d3042d01ee062807b07a6013c297875880f701ec29082a1018a013c3ac82d507a2323c1188c9485430314150852106260c441508521018a0ffc027875905aa1a541b583d10db20f340d28e58879b32ec1188ccc86d714845b043118346013c15085211c990a8606283ff1d6601ea115c52f14cd0406297836a80f703141ff804f0ba626b470184e51bde0f3c1e686891c221c1c44483c91c5a2c342468399062a115c39a872f1d361904329822b054201ec0a740c5809e05cc29780c5191a0f4c5408100818b013c297817306220fdc230835b06be229c20080c50a7f14bc29f43f782e60fda188c04f0a5e3c3c188453f834639321fbc52b19590c46027852f02e6068c33c84e5137a26a436d8e1b0eee0f4465785671c9a32c4200821b0ede3962187c5570a7e140210ac24915a104063fe8d68818b36d42918db8809f08542908173009e04040fc8a8307a63ae44d689891c26376c188830f05f20fdc33f8df30eba031416d846508ae1cbc32986350c5e154458c43c386f61d5210ac04f0202338c027810115060f4c67981ff07863c3c4508e2904290f0e027810113222a0a0fcc0bb1a0504060fc8521009e040464c83d302e6085c6b741f9809e040464c83d302e61d646b7410182020ffc0fc83d3078604040fc831387a61d6210ac1a102f107e60278c8902020ffc02781a3042a14842758aa50cf221ac4d68ccf14b632f41e583cd03ee07e44dc8cd0842b013c08081a3042a0f441e68ccf0dd20b5466889b303f3086c1ff89bd1bde11bc3bc8de30d0e1ddc0fc85c11c5a036c2ce877f00f63af414242158eb204060b9804f1a6e05cc0278cb307a607fc4528989135a11bc33f896c809f05cc02781010a8608541e981a30a5a3c3c2758dc300621ff44c489ad1c261bec39f83ed07fa114416d82d91e220d7c186831306ae3a5c47785590b6a15dc5da45438176339a080c215020214842ea8679049a1b6c0f981ff040607dc027852107a6068c1688eb9135a0c4c1fe8542818b0584062454389d63bb477585430c5903160b180c48bab013c10a817308aa2e242a0c0bb19ad115605d8d00809f08541e9804f07fe0f0c080404f809e040410a81731a2214841e981731ace06d46b4871b08aa35943a386450aae0d7c3ab8ddb1c2615043ae845106ae17541bd855088ab05cc6b68d67036a13ac290898902e6359c1e981a305a237fc4f081791ad6) (ReplayFast.packedGroup 6 0x22c2978a1d15ba071c572806507fe14ac0d886610c7908e63278ae1154e2b92066c239019a05a40b3888102d6210426e84d714da0f8c05f88dc819b05ac0b6823909ba05a426b8a6d07c62b1c06687bd0f9a02fc40940cd800e0334523823912c609240388e3b1bea14c2066c23912c60924003815d09ba133c0b3816b030e2b7420d83ff10d2237c0668e0b158d08e657080430c9e11842d48aee835f193c3668239035d062e1af822a800f0574003863f02ba2a7c0ae8273147a07240ae818a854b193c366836884e705740b681670116071c0c5c00703162832003c15d007e05a40b681c5068e001c54a8187147a2a7c0e4852b007a2a2454d81b51bad062e32786cd06d22a6a04ec16702d2062c094400782ba28345488007013a27ca11dc5690b5d07b61e9892082bb07b40b3816902b908e60e48a30841b06dc52841ed8176062e230818a813b137427082f70139077e445881b0182223204ec343013906ee0ff835483570f443ce419d8e46193c22886d91dc6258a0c7c523061d06362b3852f09d9062e0b38169057e0adc29d416f8a5e197a0b2c4510e45057605d8128828714ac4ee404582da05a4022413d8a4e257208fc5270355046636f85be822f11f41f240e989e21472071c4a7083903560588183052a0752059c443068502c60c081df030502b62238ab880fb07a405c4063887611fc104405d88ca0166376873108ad00be02c806300ba00bc013815c805f00bc02c806301c608f40b28161054e0aac26082910452163c03e80051c561f2409182590f9a0f043e5407d801e0084011801b059e1f143e387cf09fe08e42df406380ba016411e802f02c205940af800f0f86203443d8027015202b4057807d051e201c43e800501be08a40b0815f10ea23e42c7816102be037c26082ab054e13f4031818d0eca1b0443887870a9216fc44385a3110901f60b0802f02be01640b287c3004e05fa031ce5302c2057c26082a70b7e0b3c442405d80b200bc26182ab02c205940af800f00ba018c3e1887b004e1dbc43a888309fa01f443e899b100e079c43c887701621afc3b288710aba07240db8a0481630aac153818c80fb13f40b2815f02c21f0c15582a70162221c149807d0a7e25b443c40b189fa130c15582a70a92156c03ec76d0c0a063202ec05900ba01f414880e3095e056a03ec059005e05840b2815f0f8621ec01380b3016221d403e84f709fa3984441407d82c200bc0af805902ca1f0c013887b000e003c0b0815f10ea130c26082ab054e063436186e50642013c002405d80fa05840af802f00b2017412c887e80fb0fb41858059005e05840af806310f621f417c8a4b02ca057c074803d042601f43388689102e058c0af80d5152503a60e48af880c7016402ec29101c604f40ad4059805e058c0b0816502be20643d5829100b203a40ad847709961294257811700c6206c02e835680c7058c017816102be206402c829101d211dc0ad84cb095e045c0b287ab0162018c0e7881c80c7018c0b1816102be20640ce881f0242001208bc16102c6208c41581650f561dbc2dd88291036152451781b7161103a6017816102c6057c40c806301d20012031c16102c6001c0df81bb103501660b08163005e05943d58059103602a40dd405982c2058c01781650f5602a40df402f80b2045c3a3814300c6016425e82ab054e0a940b18165001e063c017826904ee047c08c87b50f621edc3d787bf132205bc08d818b0f7a1af42ed88e88233047c08c805902bb020c0bf411f805e09a40c7814302c6059408f4119805e09dc13482bd031e050c0b181650232047e0bd820d003a001208cc0590286018c25e82ab054e0a940b18165001e046c2c387b50f621edc3de87af0f7e26440b785db06c100be0c7814300c60164148815d005e04640ea8191000a0b2c08f84c709a2056c11382cd0b9a3aa40f6801f09de146a08cc291058608ec10f8272805f018c0a180590232046c0c7829102c605740b281590c1608ec11085e3097e020c3da87b10f6e1ef401787af0f820b2c0b785dd090e17d456044bf8232046c0b18165097e0832305c1d50c1306440e5817e8b0f02d44cd83b706ad0b360b1816503761ec208fc05900c6050c08c818f02c605740b2800905961b5c24084870b0e21ac3dd884910c2047c00f82cc897f0214182c6d706ad0b360b188d5033a213c42682d310a109ce0ad84c709960b2c05a802e841b1ecc3d8819d0f6d063e03181be82870164148815d047a050c13981d5032207740bf414380b2038c08b8063028605740c784c105560a9c0b2800f041a1fac00280210046119c16787e70fde111c3fc84ff0fe215cc2e08239831a18143c5420d80c606ea0a1c14308cd06ee4c88ab7036628a20c7c027047a063c08f817e831f0af40bf84670106136405a413d81c6132455c406380b2001c08b800480b3058c031815f02ca1eb409e8059105e02a40038e6f129a20d209ec15f02c6018c106818f105e264409e826904de20d4419819d106205ec0dd413d80c6057c0b1820d031e20bc09e8e6f00c6057c0b1820d031e20bc4c881650f5a057441a819d1062047c11c823b106606ee478882c831f09cc0dd413d82be058c0b287ad003a20b400f88370012000c0ae800f132223540c7826904de20d40978833033a05bc4188a61027a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fa069c27504d609c4480827f093e128c48589150b22121c31287a70d5a053406580d3019e23fc55c8846890f09d413882bd08ed11f624484ad0942129c48a890d121617742c8862088ef1524232c561121d11660a686a71c8e3af4319816102720f8c22c8653086a10e4481884705ba0454482802900961faa22cc399072e240c16e8904880f15fc2e64403819609d41358271120209fc0a686a71c8e3af426c839509a609dc445816104ae11c409c804b0fd60ef41dd890f120618d4329843502bf24442bf83e48187095c3538e47027200fc3208ebd04ea09c406183cb017a0aec15e815f0222045400d8ea0846b120c727861706f1057e26c844d0896110405c89111206242c013863311ce097411a89070dce201c0e888f480eb240413f815f0576095c15e814d029e032c0378111021a0b3c02684d9084a112c488890b120618cc06988ff00ea1fac01380b511ce00fc11a84ff02721a7437986a31ca60abc12e85bf03a2241c2c7859111ea1bc448a40758c66240413f815f04ae01d41d388f50dda391c09c80970dde08d40bd88e687e70e7c3768e47027200fc02580bf816a1faa05ec0bd108e02fc48440bd818602f4424417182be0e7403b8170847b045406f823d094e03e20b8c49b02e10a2e2738eaa82270a2c0ad40238046044a06ec0dd1c550f0e4008ea086c311f416e8af686ab165c310416382c610e43a043478b4212a431542518752094218dc31b1a5e06dc5e4431b836a06cc5f7430f9c4a082c3f442fb83122cac4ac42df93ca377203ec3b100f90b3674a8e588597195452b42c988220c2a162c6c7062e0c6c6ab42bf84961274126814d1e0e188215bc45102590aae0d987008553080c64042a7990206dc5d442a38e5204da14eceb119150a1e1028baa84e709cc0ff82051ae909ce65c8201191d096e12d81ff159d096e6488201198108ee64c8201199d08e6246839700b908be12485f88433074c16f4107884a13640b183ed045e02f405f890d1212240c487848b088a18d4262873912221a8c74d8e530e1a08dc27c813912e600fc10c8107080e0c7a117c42509b208e4117800f04b6252c11d8635016e02e401f8737092e124c45c80851269096e007842509b2058c245825b0e66131401f86a30172052c48c87ec84b718d44a78445078224ea117c42502c6096c245822f098a0aa40a4422f8d463a6c0a58109045e240212dc425121a08bc0a4425183b6029211cc42502c618cc11b823902123b1434887890e72122c492894b09f225cc20183f2847318cc2da83ed084a13640078219007e1cdc3998497092622e411d8935010a02da10cc163001e02e410c8239047611a424582510c661bb47238137017a240c00987ea84a324a400987f88477249400987f4847308e449383a90fdd08e600983a50fed086649180130fe508460a980f2841f089c20b830b0612060c0c08005004a083c42f851504760a5c2d8420f8992112411d8aa10b610656369871f130d06460c8819501a108361d5833505e1001e00386c480c7001c031420b800e1d52104c007050d035600380d483cb001c1e141d5800e3be20e2c0070c3907060038458835f001c4e241a7800e21120cec00711b5061e003860282db001c300416b800e09420b4c0070431059e003821082cb001c107415d800e39da06fc0070411034600381d4815b0db41ac409d82e6294c06f80ac80cb0564748404582a61b3c021c0f3047a0452003c09d02d205b40e28065000e010c000870907fe01144be810080e313cc37440658086193c366816702d201c4228812b04920194139806502da059c09a80430c9e1b340ae81ad01a208320aec52b0a4e2c2a068c0430c9e1b346f081ad039206dc58540658086059c0b48a2b0a4e01940388a2308a2061c0958249035d0196003804302ba1374267816702d205ac17b83ff0836193c36c806508c204ac50b82490c9606740f98a0901862092032c00707fe0116021816502ce05a415f82b704aa04aa021c16702d20afc15b80430256011426a8254808b027403283730086069c0b38169025205b4045808d0a720d3c0ae84cf09ba011420d812b058a0afc15b825b04aa005c726822901a200ec5128a2b0aae28c20d3c169013a05b40e282fb013a13c40ae84cf02ce05a402184dd008a106c0958007058a05b415f82b702d602341b9834f04aa39341188229034e082c3c9803b1412080c50b404582ce05b409a816702d2010c0948065008a0bea032c065013a0afc164837303810196021816702d204a4001816d00ca0bea038c29d0546010c0b3816912c6092404e800702da05ac15381e500e2033c44087e5008208e40e28a0880e3010c0b3816902da05ac3de8841104e01c40208187813a05b40b481c5030e281a153c169054602740b681c504b50a8e14e82a315960a741518007058a059c15f816b14e20a9c4cb820715690a9e14e82a303fe2aba151c3ed013a274c0c3816b013a05b40f282c9056e073c0cd429d853a02740b4816d038a096c391429d813a05a40b681c5030e0bec3914239800e03f405e80bf047109ce4f68af481a3001c0b3816b01a2217415140d1800e059c0b582a301a6034442142399c3a27da066c3cb10e5027604e804f0472033422889630492001c0b6816702d20afc15b812900060a7412a803b030e) (ReplayFast.packedGroup 6 0x240413b888b02c200a401587eb0022037c04f81390082026424482bd0146245425888b304fe053c355865b0141028e12b827104ea09ac480827711160584014802b0fd6004406f809f0272010402589050132122431780a3094a12840c388b3120e242c14280bf073a1aac75e89110ca6196c213842d04a22424423890f0afe143c12340a384ae09c413a826b120209dc4458161005200ac3f5801101be027c09c80410132122448685dd08ae09d413882bd0e6a38f4050c25108c9026606f84890132028445984a5096212ac486891512160a042ee84570e6a1c4437187a7049e0d544cb40a181be122413f8077120e059c0ae84a112162454486862f0bba115c39a872f0e22190432987a7029a0fd4310409f9202037c24486990f3e3af4397809f014222cc13f8077029a241c0b3815d0942242c48a890d0bba100431040a18912129425881711219027e34c8ebd0f3e1a8c480888b0912058421d890b081222cc25284b1095e243448a89070c5e0a042ee8621073a0fc4262401184e209d401587eb005209dc4458257057a0ac42648425089210f4225831f1222242c4238237013e01bc0088e83021200fc0258693120a196c128890f1cc20cdc1bc409f826e1a743488105028e032c0ad88b2802309c413a844b108e112448882370c6610f4485827711160c7c212816104d6240412b82bd00de004404f80a1026e1a743798e470d220abc376814704fa124c45988f50112241a008c44b108e0044473831f02761a7c32d80a3121e144c2b1402b84ee09d4138888b02c209ac4808257057a08d4423802b084a112421e831f1222242c31982370292003c05c80b7007e04ec34e86f30d461a440a388b30106021447a890704fa086424982af121e13140e8839711ce24142898e4e829308dc0a4402b84e209d411a8847005209dc445826b04ae0af406f834307f202e4037800f0056239c11983a1072202f21d0c88b029204dc216869912163af421d439184ea09c415e8343017200ac4738235108e08cc01480df091209d413882bd07c6399416e829f0ada15fc4828e611222243c31984fb08720e840b188e0868700a41388275046a211c13b888b04ae00fc1a1800f003e00ac473823308422424757806c868700a41388275046a09dc13582bb04ae0af405b839100de037c44580051c0e015c1a1890508760f8c3538e4707350e4601480df00de00fc244827104ea211c13b888b04d6240412b800300da100c48480bd086604ec34c869d1d7a1cac21d890b06860b441ed856d0782184448685e9094a24544598281029d0d0e1c883428877122448084ab1166102613f814e88070d841c88890846b0aec2258234805309dc13a8271111609ac15d8257057a0ac426384d10906183c23f8479120a0e6c34e869f0d22196c0148235111624244238403017202dc036800b06860e341ab4403801e00ac2c088e68053222c48280291202243403587eb00962edc2ee83a38c522452014c0bd022a18dc007802911ce1fac02583a303ae029a1cdc139026e012c05e87eb046b00a408a40c381fe09d41388097017e241c135890104fe09dc445816104ae1a9c3568e470f4e04e409b847d046a240c18f80df090611fc48289090096030c3f5431f8886112c05e423581fe09d413882771116190404b863302c20af421a8169898a0e9423240ff84ea09c404b80bf120e09dc445847108d224141a6890c812f09d41358271120209fc13b888b0562132c26c809708e211a4482890d02d20edc1da83ab12061fac487890709f201dc0a786ab12de108c2a4891501a717a43144097872a09d4135827104ee222c3198161057617f406980971d7a194c21a842b0872240c4858847076601342018904812f0e54269890104fe18cc0b0814f012e391c37684350856240c48581670776241c03b87ea812f240413f814f029a0e5406983cb0c66095c09c8137007201d432788470ee6259c21c80ff02c6025c3c487eb077a0eec487890309f215ec2e040d38c66058412b890908621bb42628e470c8204dc03a80bc817f09d41358271120209fc13b888b0c66058412b82bd046a242c06980bf0d32391c75e872f029e01bc03b87eb016e003c18f890908620a0c3768847073200a4481431f84ea09ac13889010416018c48684a902e324542ee845681a709c413a8235121609dc445846d01a610ec48440bf84e209d411a890b04d6240413f8277111618cc0b082bb04ae04dc05f8909017a10c402680750196030c0b887ea817f09c413a8235121609ac480827f04ee222c31982bb04ae11fc105843b00c624342548915017e10e4423804d0196116205fc27504d609c448085dd04fe09dc4458257057a02fc23b8622846b09d41358271120209fc13b888b0c66058415d8257057a10ac18f86a71d7a1904723840902720974329803f12060e741cd83970fd6243c48280b9046a120c32c4409857a0aec138827504ee222c135890104fe0c7c354872d08560ac423684691212243406984c9088e110c4238903019e0be4204858f0b2224542f4862681a709d41388277111611a4486846301a6037a18fc42b0c6605840a7814d00de01dc06580cf0fd6211c05b8027001e00a4473890309fe0e6417c831f0b1a1cec2368e2b121102fe0b087a30f4e391c35687410272053c1ce803f00de)) (q (ReplayFast.packedGroup 6 0x9dc44584690c6a00441ca81610576025c459802b0f4e1d040b1842b108e0134485402b8c42188c2c885930a92152c48588ff120e23d404480ee8047004426c84d3004600a630683e480470044269861100460d442be402384ea09c401489110022132c13b888b05760ac44828471005600fc3148915008212d421a8439012e240c42388b301ba03940118004808309dc13a827111162414238863500221364265839502c2010420c82f7070a241c24c85490705010613a826b04e22404140827711162414238863500220e540b0858f0afa0d4c48384991cd900fe13a82711222004426582b112160e8c215863500220e54269827704ea09c4445816104d624041408591092a028c73584f90a92240c1d6890680570044269861080530044269857f0c220aec00884d90afe174426985ed0bd6270c1f0401184e209d413b888b04d6240415d82bd0022118c25984b908da11a4484890d00522454140802b122211142bf80df080e1744250858f09ee241c2b0890f0a9239243d2896f0ab6076454e88e70bda142c726402b84ea09ac1388029122a09dc445801108d224342368909041612ec259846304ae0af415880ff1166129406f8443088e211c232890312161644480828109f2245c0ed81d30fd623d404181ce805309d4138827711160044234890d0562128c069401184ea09c4158802900c62454015827504e2018c48a80111206017448783a5005209dc445826b04ae0af415884d1007e10fc226890b108e041c2f486270b8a184201fc27504e201dc484842500c62454008890300ba243c1d28029008209dc44581610562244427c803f098a1a8c04f890b0c5209d413885e90782243204fc27704ea09c4445826b1202095c1588441108e02f40a5809f0bd2243201fc27504e20044481805d121e244427c807700c6245401f802904ee222c13582b10c5218ac2f285e90bce2434245890b0882102c05e84ed1952005c096409f8c4e163c05a409981a6243203bc27504e2018c48a80290562034c050406384ea09c402e890f00520044481807701be0264222891109f2018a04cc02900ee037c13a82710022240c02e890f074a010413b888b04ae027c48884f90131027e2128161087e113405b403f84ea09c4008890300ba243c1d28029008209dc445816104ae00fc488809f122a01dc06f8425087e113422280b7921602f424a80a5898a1a8c09b40778052010413a82710022240c13b888b04d6240412b82bd090611fc23c8905121224342178076813f0ac4314862b0c1e171c06f403f89ee09d413880111206017448783a50052010413b888b02c2095c15884350132245404f86290c56243430785e50bce163c06f89c3014a0de401f81390d3a391c72986ed126e122c42384411215029615884d50c51026613a82710022240c21a8029008209dc445826b1202095c15e809901be120c23c890500ee243204cc27504e2018c484826b12020a040088903086a017448783a50052010413b888b02c2095c15e84d10146242c2208847017a029424c849d120e22cc04c88ff0b2602d649b87811c8e04da052c23702c21ce44b387370d22076c01f81090fd6003c05c40a3892a16443a087a70f1218842dc85d30ada1842031c27504e20044481805d121e0e94014847f00c6037c4858447092a16442a38846814309d413880111206017448783a5005209dc445826b04ae0af4031890b088e041c423409f88f217a431389610c210136072804c813303bc04287eb00260a0a03bc39f02c2177411c848f07e6241c262806f0d46190420481391166012c04287ea80bb0af42b040518b92037a020c27104ea0af415886350c5e18cc487891512220104028805d0b8e189c2f285e709d9017615e8e6080a314247304041856200ae06f860f0c5100a613a82710022240c13b888b04d6240412b82bd00522414020802b0c6a1192020c4c9098e09d413882bb085e10d421484371212244448588470afe101c2e8841507f60a7c1f0402b873e12240b083f3098a01bc320840911661294258890d122a177402e402984e209d4135890104ee222c24480111206058412b82bd06be00a43f5802b116609fc02087a900a205a4138827504d609dc3178915094604aa028c4c9091209d4135827112020aec217843508522424488890b080e127c254858f121a24542ee86208083095c15e86a30c8204e4204803f00de02d2015c48902c2129425884af0956243448a89071216177431782810732097421487410dc61a8c3d3824f02720d5401d81f100a219a4368402984e209d4135890104ee222c24480111206058415d83a7005200ac4238437008222cc25284b1121a24542ee862f00b101062648489098e09fc0208077120e05742538915121618bc0678ee88083053c3558ebd0cb6194c15680a4805709dc13a8271111609ac480801112060aec01483a70912058415e8041116601d401586ab0186196c4888251014a243c0eb851111cd01062648489094a12c42558467121a245448588ff0bba18bc14084290ee20d52015c3a709921224263816100ee01d44838ebd02ba129c48a890b0c5e10a432940298992003c0098115108d004613b827504e2222c13582bb04ae00a401587eb0022027c09b8139007e012c4828041001e045432c80bc8083095c138827504d6) (ReplayFast.packedGroup 6 0x6240bb428780760aaa142c4ef135508e601e83cc83bf15b411c415b807a056a01fc449007d02f605e81de808b02ec022406589960192131c4ef0ab10866131821882bb149c0ae402989e200a2107c0bb041d0a0e2b28efa828700f40a1421181760842140c00b0dd509fe2778f0a827309ac09c427d8a4e228a13bc1b5130509c62e1856509de160c1388f0a849f16bc25485ac83c7078c0bf420d80060244046824f041a3a2a105c137041509d62d985ad15e204dc255843f01bd0976119817484af048c3f4424f81de3a42123c3b71d15016e02d837883a307440d981b5173d06b610181ac848b102c06f423987aa0a7211bc3d31471017e0ed8d6b00be34420d6c1ff1a95051e0d68147050e2f1211ac1b517e908ce15381b3036a2ec2112cb87170a155c5c142198be211cc151420d876e0bc2104c73d0a0505260a48c6683b7076c0ff8201195d076e7688c7c83b312a4778405180a239820ebc5230dc1074e112822101a107465cc81b7184906b60a3820304022ea20b8c003000e0c220b4c6fb1c36227a0b1c5230c8a155c720416183f600120afc45f0fd102d605a868e82bb00f476740e5864e03920adc1c90286275c72d4155852a175a0a7cc6b07fa31d20a6c14b18e60f4c67d414b87aa0f44634414983fe0814677414797a23a745f0413b807606b209cc5ef109501760c4805d12b104de26584d9083504ce1b680de813f14bc77a86eb1c4a0eb404f40ad870a02b208ec78f04c1042677089ae820f0dc41b6838b02da3b2406f410587aa0a6a051c971014503fe27384eb0b1103be1d683bb011903b61c3835881cb13c41848307041a13c400340e38612038c18340dd895e022455440d387861b2413483d6819f005c00240c381da0c2205fc5df0162034205bc0f1081e045205ac7030601029e18589df061d029629484e48147099410440a188921732003c4a7000d027e29781a705ba11741ad409d83e22d2473e40998676002430b809d0009025e1ea83c70e3a386c6ff83f6812704bc09482690dad01de2db8ec280eb226c111829501e1018e0948113025901763598506809b1c1c37d82fd043a0b5a025c525132901060aa8128807f136421f8309072500ae15882bd039d00a619385f713a628dc2538385034e037c1b882ec804f13c47068047048a27344e9402385ea21bc1764013887a037a008c27504e209ac13b82bb04ae0ac4480888b02c200441ca84d900462424236802900261fac1de83bb07620edc4878903120e241431a82d3005602f40888115007e003c013873b11ce163427e8320805709d4138801100261fac0118909077a243c31a82b104ae0aec135890104ee222c014846d072a0584052827504e2004400987eb0762241c26582b10099004e011801104e209d413b888b04d6240415d8257056200ac00984b70082240c1d983ad07722414483890f00961264249848d03b62454485890d0bd20d1c1f5891111fe08b413d813280830ac412b82bb04ee09c413a826b12020044011802b0026222c484846d072a010409b869d0d3e394c38b805d121e018c48383ab120a012c169836680c70044265827104ea0ac424c8493091a126c48a890b121a22cc2f4834701de189c48888ff0b1e08b44b9405d84ae09dc13a82711116008c484846d04d6004401582b1120204dc34e872b0576004c01483af076a241c4828499091a0b4c48a890d07b617a42b68a9c80830ac412b82bb04ee09c413a826b12020044011802b0026132c445806f0082241c026c499091a026448a404187560ebc482890f009624cc08e4013911600a4484846d09b2010408a8847009a18d44f7890f00260ee4481404d872a0584052404191162424236839502c20104487863501490106049890911160ee41da89030e8a241403582d300962eb2015c0930562095c15d8901111600a4484846d09b20e540b080bd02220454015890f07720ebc1da89030e8a241c482806b05a600fc0258a1f1c9500ae05e82bb09b2045400781110562095c4808029121211b41ca81610c6a00ac025890507660eac4818907007e194c39d8ebd0b1a01d445980e512160be41e9831c807f124c24d890b01ca22ca015c1db121211b41ca80a70cea391c09c4029921211b426c84b5085e10c421389031222242c1d983ad07760ee41a38905120e1fac4878915050215241cd86990d3e1e7c4b78e490846163c27b85ce804709dc13a827111160044011890f076a241423883bd0fd6012c1ca825713621c6401482d106cd00a600884d909a60f8a011c27504e2008c486801100560eac483848d0766240c1db87eb04ee222c234863509b2132c1ca84d302c20ac401f8911086a13e43a0876b0846152448a80290c5100ae13a827104ee222c011890d08d200441ca825705622414015848b091a1244485890711660ec41d687eb1206012c0ed8139127a1a7c037865b080a029c0098846805709d4138890504ee222c011890d08d218d4008839502c2095c01f8911012e22cc01587eb0096010409c8e57121500ae158827104ea09dc4458011099618d4011890d005624540b083bb0762240c48384350472174c31440418c6a05840258139127a391c03786ed056610e4423403f802215fc26c84d307c900ae13a82710046243400884d909a6057c247827504d609c448085dd0502))) (q (q (ReplayFast.packedGroup 6 0x2b40a584f3137a19ec0e281ad0406155c507818718520dec43341c5823a03840568209002e0384056814b09e607146a542099c0637d40f982490ea638441ea89af041215ec0d185ff1aa9005e04e80ad002e150208ec0ad1906052c0568c7909e6321400b8c7d09e2047463f409d815a027463c8261013a02b40a584f309e234646898d1705370b740704261802e02b4688809d802e02740a580ad09e634cc2788d2d01c234c42918767150a38443a98d3518fa0826274820307aa25444e389fa813b052c2738003013a099c14d81870716041c1ad816388b6037a08ec0e10296000c0e285570c8a04742b985750e7a0f2c2808e1902c5032e0c08183030a071c130409d815a038404e8523029613cc27884e909ce032c1048d51154e086c17389bd1bee386c1688d528413052c27880ad01c2027406582090569032e06583ed08020c2c4018d3f06f63a7c0f24209815a0274070814b09e2084c10d81811a7e06140e285570c8a04742b98208856b02b4070809d0a462394643871b0ef215cc237409d829613cc0568d4b09e234ec07084e919060f543b48d4d013a084c0c08ed507da37ac4fd409d87aa080c472809d07da200c5b240e1815a005c69780e1141e3092070c0ad0ae2295c6a140118022184a056c0e1015a005c64680e10296005c0568d670a4e06d427989eb1ad50386056814b09e613c40708d711afa32446e182b505c62dca070c0ad029613cc27882d301c2323c6ba8b71056b0ad440140e185a606d4056814b01c22d04194830706f6283c649815b1805038616981b5015a052c279874916ee0ca440180e102ea1ae417786b481c3052c40181850d5e090c07042ef9c360fb40a584f300061d3c46881d71b050ad61f682b485a702b40a584f105de0b4c64742ef836a02b40a584f309e20bbc6ba8e9704e639e41ea86b90d0639f2177c0ad05a7256435c8dff141e37a43228c34856b0f5410289fb04ee1c740c2867f10aa1aba13bcedf11da27ea133c3251d91090e121894484c30984471894283cb060c5b1819b056a08a2015c02b0335071629181a58c8a11bc39e8213030606040e381851d5a09820d1c4e909ce1d441e340ad815a071429381a5038a052c27981e50346331a0f2c1c5036a068c0a584f3002e32bc4c9814b09e613c400b8cb9195e0bf40ad41c5963a397465f41a5836a099a056c14b09e6005c01e803b034a09dc29580ad03b62b5465540ad8296139c0018a0f015a061c1c581c5172e0dcc0f2832505dd09de00b8cad141e30320d2c1ff0343296c33c8103834a0684081426794fe22620d1c1b50a4e068a09ec13d199d068e545889882bb099c095414b82ba0b4c01e814b0346193c27285271b3508be10980d8841f07fc7008daa8297068c27484e7045e09dc0a58a570db60be44c0414b8296083c18185230aae376c3ae830105fa154a181c27703462e04581430182ba072416942fd86f6061a17cc52b04260f5410189770cf2380c4d684510db61d4c1f681f30af615e412485fd0bb616d42ca89fe841f08bc0d180171b1a347c107864485bb0f5408e415d941e05740d180171a3d05760d1801704ee05740ff8a5b14ae363a169c1a3002e30f41698c1e841f37fc4dd820e85a708bc0d18a0f1886083c5c0822f845e068c0ae8c2d056713d46ad422f8346343a08ec5230c8a26b439e83ed06120c2c186837b023a280a0aec1a3002e283c6ab414b85ba068c0a5815d1ab9052e16981a3134a02ec13b81ff14b61dd439382b309de068c27484e719f233ec0a58ebf0af611442fe85ff104208bc67f42dd84ee068c16982dd134a07fc52d80bb0e1e33e216ec2d30566057427782770346005c6ad8d5f02a2355c291820503be29541f3871b16da358476689a285a7068c57f815d1a1d09de0d18c8b041f068c65081a3002e326c13b8ca5041e31a40ae852b193e26f433d85570346005c64d8187141e0dec4338c0484ef068c650852b04ee13a427380bb18d2100410d87fd05ce37dc4de8e1b194e0b4612487770e8509de0d18c8a82bb0acc27781a302ba349c13b820318f509de0d1815d05660b4400b8d1f043634a476684ef14aa2d746938c7b07aa05441f389a282bb0b4410d82130566068c00b84e902ba24746c68d9f040206040c18ecd0a16272c2d6824f17ce0704550415d85a2086c10982b309de068c00b84e702ba36446d382771d9a00ec0f28bea82bb068c00b84e7040205746c98277036a20841268197030600f41248d95187a073415184610202004431d415d840206040c181850a1a071c18483ed02ee1ae435a8e1b1bbe0f141ea81a302ba283c60242d185a20acc0d1801709de0b4c16e8dbf1cfe328a16ec91d04b62dfc64f83d501390b4e169891d1b1a327c4a089e685a7149c0da88eb06062a5a168c2b309de068c1688b5d1a4e31ec44a820301390b460d184ef1a4e005c68f89e707da239463d42b38346356405d8cf7193a0acc1688c3f007a0b4c1ea803d0ae238ec4cb87270d0227f2169c91d196a3482168c1a3002e283c6c542b383fe34820c3c187060d0ac601e8e26830f139c185835d030e0d62157c51d0c62145a156caed0a2d0a4e2e182830b5e0a4c4b542ab84020a52153c5850b16111475442a38396074c05f429f844e03e2003c00910060ca414d8007060d0a6e4b489de852b) (ReplayFast.packedGroup 6 0x1224124824b023231fc119818a82331d9c3a98e110a5e14ac101895116260f544668e7103460fbc2bc8e4d02323b4c233448f9a7a2f440db818b83161a82246c069090e002c24687671c22123c6448e7119c60012247c52b049a37ec002841116011236005852b000a104477644878a56121c2728489049a11d2244c6790caa37ec5d482330275121e5e88d53007606dc1268df088ff3504615855708d111d647e8bd485cf086c173430f89e6136419b81158b920ab2022c153022a010c022838f083101160a9804500ca1ee2179c2f505e63c341b8830e80d301a427880f900160a04712830d079611d21a4c227032501a663c852b1a2a344c03484f301f20a04712830d0796250c1c88a39030a334c7108d1a81f3121c68a40699a32121c295837300d234742978b1506b501a600583731a26155c29582f708fe376c0d8875d00d211a460e80050d2e02ac06780f90692110c712448788fa2f1223fcad70bfe3c4a1cec03b073911f601d8de4854b00ec15244798896084223bc3d50db911d655f8ad9000911ce186828082bf0e3c0af4471870200f4402446d87022a62234c38110cd0c0e1b9800b06063bd41ad896916cd119e4bb86a108a20d7c26a44658e4e0f6a231cb07178d1176745874a872b0c5c1c8404d809a13921bbc3170ec104fe0058377027d0a1610d839484df06cc335420784362672051cecd032e15943cc85c3050a16b4389820704de028c122827108ea04b2029c1b300760a6c13e83650dfa1d6c336854500a60b6c1e9821886d3100c1cc8655030a1e341b4445987a63202016c0bb0059115e1d28c448213042469343e993ce05cc2d283128213225463d8203021100b61f48e21044e00b4346444f8e960c2c04681590efd11364bc81f2838707fc6fc408793ce0ccc0e1808702e509665de8b25177225645df40878332187c12c8086888f086c23789570ef10c0601d830086270c441894087810e00da166c61b05991106295895086130c24185838b02d90e161c2832b060d10ee5738c76887314b42154437850e2f5a21ac52d074d0c062968300863f086c18f443195ce3012180c1b30c92084c2a8410f849a0ac2079c10f01e50b0e3bd84e480570af40154077830605fc109818500ed0a6666f829b1781083600b820c847b0a64180405b890a016a01fc4c9007d043e11e810e804f009c1718a1305861732216c1ff047510ae14d867887130e244ef409d8e0a378c344809c884f2f5c35d8b6c884b0c740ba442397b21aec5b7441187fe0e444d6830d082107860a981e088430ffc67e44158d762cb2208c3cb05b9103e27883370501102e2958b06881300f438544079d4201841e1440585ae0b6c18683cb089d100e293867887f70ffc27143ab817638e20b8c22b02020e2c0b683ab002e05c21fcc13302da28d21cec1b707390fde7228d4287eb149c6a143f389ca0fc670d870707fa27e21f5c33f13a10f8e1bd8e62843b0c54520821d10090f867388d5e8607002c77a896906050f6e53b89bf1bb903861b980ed01c10bc66ff864482cb002c1b98ef506b613c40b282f0879b148c4ca43998a4e0e621e2c00d000906e60dc85570a461bda1e0c9e51ccd064e2b285c303250ed62d28648874f09341d384da8763072c50043af8402193c52e43ad8536295a1d3c8f31bc10e9633c8e291c0637d4543431383320c4a102c2051bd90e8e0d3858287431ac4155439f836a0e7633c86551c2d07c60ff81f087370aec30a873e873326246ff892a872f03d40c28a0a872b1004173424f849a00f432641938b5a093c5508182808f170c2b284f113a6011c38981970822064c1ca81a704e10b4e1fe82d285cf0b9c4b240478bee05fc3c88046872b074c0688ac903050e466ec8aa687070ff44a94367864e0fa21aac1ff07a63ad21a3c31513410d0e746859a84ff09c4103827e868305fc751895a8677089c0b942b183920ac219cc35b10123bba194cc5517123032009c49f00250c8e01e892c8643095449f812e863f06cc2a8431d836a06cc5ee430f86720362182c323070a0c1a146c28d0c5103661c380d88607038470340f98006005c1784043808603e200ec1e9076e015c00e80b8860312c431442fd87660d0217ccdb71b76155c6d842ef860a04b20b1c16306ad029e0538e0685cf1df4345898481cb002c07241d98f42076452f424588220912171c32709e20ab216ec003002e0bca04fc4f30016027a099c37102650786750867d011a078476542d3935a26fc16f42b5901e0ad418442d188b60d7213cc15104f10b265e883d1178d0ad619780de853706cc01d8e290caa1e6a050c4cd047e0284184407780ee2bec3c2411785e6045c178427b9c2a326c6c880971b19099e1bc835884c325fc096425f87fe036a0b4c16909c908b618a8536841315e413d8119845a04620e2c4e7035b0f4c4504195803e0eec05c4191849a30ca0c3c43d0835052e0c8817e823b13a427385fa814f005c00183731c4a0a0405383570cba24c4191838d0716097c06f40a7802e06741a980a681c3005c71282811dea285422180d9871e037a056c267002e000c18382c902da037c72f8356813b065406c4017829613c4056809d0c5a038400b80ad1a2d005e00b80ad0296038408e84f305363462070c09d01c202b40c385230add061e00b811d01c2)) (q (ReplayFast.packedGroup 6 0x18e402284d10992034c05a84510426172c3ca8810812b025405d8017000601040b6824b014e057c71282811a2215041e58187049a2b4469a85df0c5216ac2d985b50426204436c8e1b078e11443f48969034e34cc02f844c849702ec00b823d071a0c14003830b00ca02b43bf423d979211f4697416d9a6e029c11e41199a22017c126831b0d9502560208e07047a025422d845f02320e341828307064a037a04ace071c7204641c68307012a05b41ab41199a2209346978119179108f65ea803b1bca352211bc10b006d03b61b780ec82870924352407f8b8e0aba01ccbc7007201fa06ec4f30aca17141d140d7842602d2034c9c3061e15aa020c04100d20374034804101ae013c00b8f031a5214bc09dc3f10ff9035e020806901ae03760278d2481af010402780690082068c6878d2b0a6a037417b8aff01760ffc72e803b178e035c5ae80a9135a136c731889504260dec2b2808d047a09d206bc06907c6035a09cc19704fd03760278d0f1a56050c694824d059a2bfa04ecea100ea0032026c315009901d60a986c9078609a402a82550512022a020c04100ea0fd46f7803b0d762f3a03ac04100d20274020852b00ea1aec09c861f046e037409d8def007a307206ec10101ba03da09ccb07027108de35d861f018a04ec5838bc4827705cc1098b0717722ea45ea83d3027504e65dc89e3179503c60b9823f0c3e06644a4851f015e3a8a062c101011203da058c03d00762e6203ac0c502720102010c22712ea388407880b1004201d40a981ce84671f4468a4139800a1aec09c8e5d007a00ec5cc815301e104e62958e5d00762ea411b8bd281e3089c710802101e103de1158461012503160348041013b1aec04e404180d201046928b65018a337434a891e818b01045b280f706f601a469283151cce20146f1803d0076309c5e78203018903de020806916ca040429a8d25062a03dc119803d0076309c09c8bce846701a4692831501ee00f401d8c27024e2f3a07bc6430ec219941f683fd00923532062c5351379012611383971c4101060348041009203dc119824b018a2cc2125c315123e379c1e983ce84672d4c60a831508e103de60f8cd5018b0e04204409d8a56118a024c0490a56027459f80c516a5027618a809d1d72319204ec31513ca2c32024c52b16ba335402483e30201012666a83ff1a1e14ac17b8d2b049a0b3469485df04662f1c63d80d706f60e3c1c386731c5a153c07b809d08a22254109856504ea16b42e2804881af31ec07e83ff1a462c4c69380d7072a348206bc3ff032e13bc2e1827f079621cc55f871f061a1a1c4b082ad01ae0ef458f423380760e9a05ac1531c461b3a020c069016a0bdc00283c504660dec125822b08c20dbc03080410725092e0d1824b062a399c40286ff007a37cc73d8c0084972dac598810f16b508ce08081a30a562c145988c01062a3ae20d1cd0f1a56043c60f40b580d2054c2958e5d0076068c05a813906f6225476d83ed07fa0a7c6438d5102860d0c5b441399d4222543a5805706ae114470940b58a56397401d81a304063a8409380b506f6054c1e08b3f07a63b6c1f683fd053e2da205ac37b02a602d409c42038456118420340b5838e0dec6958297016a089c2b280f105ca16b205ac143016a34a209cc15312ea022c0a180551c6a114440041279d42054c08080910e96073402b80ab00aa0d5c1ac812708be139c2758255027207541328585088a162a0d1cbc5164e2f1c18a81a30592233a0d1cb2703460dec1e041a382a60404048874b17aa3a2c12683b701da0d5c27384eb08a2384c2f08e0282870ff469440959c0e019203fc09500fe190a034c0691a2e050c6a14193849a04620a1c1430a4e064c6a7852f160e2f3c1b9800b1dea0d6c1bd84511c6e35340678e4c8327352c12685271bf6320a0a1c52709e6050c118852f0ace027c7268d3b179e353401d83fd14720ddc1e58b65088e0eac66e414389e6149c6a7824d0cf219540b28bcf1c4a0a0470383cb061a2afc2b7413b90e6382440841198a4e0e72034c11900d213cc2058bcd0016389414083cb061a2afc7508cda80d3046409d806909e60a041868e2507962afc2798373001608c44d383ed07fa050c2b285c3052623bc3f441439d423382034c069023204ec29584e511fa14ac11886790db613945ea824d09b607cc10981f703262f4c1fe8a3909be0fc41e585b501fd04ee08c84f300d204ec712828107960c3429584e51c261c1c22887250fd104ee279813b0a5e1ba429584e51bb61c1c70d875d028623f45e58bd307fa28e44db83c907962c9c228800905e504ee29584e51bb61d7409d84750a5619e432a824d02ca068c0048e3908223a845dc41a38a5619e432a824d02ca2f2c26d821309ca1c1c5938317136e0e441f686cf1771059601d8bda823301a408c840b179a0dcc6a28165045635220b2c52b0cf21b6c12682a903e5046603481a309e2080c2978e4d02ca14ac11984e50a5e14ac2448249049604641f88c8684672c1c5e8420389e2121c0058e2505020f2c18682030ece1d4c0028abf19c611dc580420389e20a041868e250796002c55f8eed0009050e29586790caa080c6118bcb036e050a101c55708d207440c5413b8a5619e432a847f049a043c5cc81d10275068e03482f7091a14bc181852b091e) (ReplayFast.packedGroup 6 0x7a404740db800a006429081a303c2177c0328629001a13ac01580d506ae051413a813306da007443682130442071c15180f501ba05440b0816301b60ffc0848cef029214cc67440db937a1a1c4d680db19de0f5463341e18a4207940e08ac3038e073412a82ef08a2076601586791c52139470d83c907fe0a1c12c41a3800a003427584e70a42006401581a30bbe076c03f837b071e0d4c339841b01aa0a0c2d981450112084c0bf818507f619e40b08e29029205da03fc4e703b60194314807f06ae116c0ec41db89b2171c19b82ac83b3224c06f8283066a07ba03fc4e705c201fc09941a38032068c0e0c353036f03540ab808904a5068e00c8acd000a0034290802b00ca04d40e386791c52068c573814f042606040c2825c8347148433c8e2909ca386c006802b02c6062c1ab845107923b641ff8cf08317139c01582e10266289c187851b030a09b40a38176829f14842728e1b15ce0584187813306ae11441e483ff029d05b61fe8ee482c70a1c5ee401982a6035400d80191c72116c228852b00a20364272810b1c363b9c10840fb88b6187c0cc805101b2201c19f823680a31d2c23d8358803300ac00d815301aa116c22f8451000a003405b80b50426087c111815b008a0c841c3834d057a02e4045817b00a214ac2728e1b137a199470983c907960fb41fe821101f6112c17684f302c22de46bb8317003105862378df7049a10b2028c9c309e20cdc28d82b900a215aa00dc15301aa1144002852106a618e43a5815b0036273c108415b816e034c26c804480673a3c01982da82ab13ac31485ad0cee16cc2e2841a826b263404841258442167c2d38ac4823333fc26d8ce4821f158406f85c70a3104265e182a51a1501ee1ff807a81f3139470d8e1307a60f241ff8c7481eb09ac130401d811e00740bf40d5825e04a41348abd04a90266048808d048e0d5a04ac4cb071e3a42021c4c709a210640214073855a10fc0714063860a0b8477b824480b30c2c032877e807f0e3400380a7041900ae01f802b00e601640318c791a1e013c1e986bb04662f12031c52b00c614bc4f4809503f61aec3238c01175208e43fe81b708b2286204ac52f13d2307c69081c9137a040433d837b1cb6348a031c31313ce08c4266817280b300ac003803f808201cc015803f1a3e344402786bb179231f41e98ab1155a174c29580631a5a1ff44678e13135a1bec214831909160b6c1b1805880c705cc1188213088234ca01fc041005601cc04c8d2d007e308408080f906f6056c697403f808200ac03980991a5a14bc004800501c234bc18d818a8057043c015809c807307ac0f1402b807e046408780f500e600ac080837b007214ac0e08101071608ac2308063002e07ec0c68f031a4222540848b5c80c700140308129025a018c12480950d4a035201fc0f50232043c039810108c208ac1bd8039071608c41c2852f03820dd401f8ecd065e0ad40ec84e9055900e6006803902c2072460f4119821e03d40398119020f04040b884610456029c1c58309020e024c1fc815503c9046608780f500e613c41938307060a009c78182e3007e038a087c0f50b3a01ca084c2c3021234a207ac0f500822e2c61040f984560dcc18d40f580823444039804116be31f407a8d1f009e0f4c07c80b719ae03f478181c51a5e1a1453c897b0c3102de0a98227053e18e405b40f9808203d469a8c7d1a3e0f4c0278461000a08ac006840700c2335c10a812c81eb01045af8c7d01ea150400b852f1c9a038469a8bc90076081a07ac0411c0e08f2003c007002e38e2058c4f30ff615341388614812b090c206821f01e900e60068161183e00e45ae407380e6025204ecb8b1839009e18280270bed0256020809d012a02c463c8d0f1e123072058c09d0082025405881a3021e064c60040b1985634ac7848c88813b14d40208095014e027407c80b1074d00a6182802780520d9c51b8026815302ec002830506160c1c206841305c2058a04ecc2b17aa07241528d48812b344469b810f184101ce04a853500820464039838d06160c1c1f6830d087a076c092832d013a02a40ea8b17089d02761c68307065a0934186830b07da078404e802502c2348c5e382cb02c900961c6830b07da0c1c00f8025026a06040a2821313aa2042092c38d06160fb4183830d03b605b4009812483b731e40f68d0e824b0e341858307087a0c341f6809d049a04945328c87162e06bc1ab845116350496126838d06160fb4183830d013a39a40f6838d06160c1c21e83ed1a462d7407e82e71a522c5c0ea81af070a03bc1dc83571a4204942ab8862813b33540f68c648027054c04e80ef08b6004a0c9c3d3143202920b6c00d000a013c6878d2303262f1a039c0410a6a347c02780730d762c1c5e440738082347c0278005001a2d7c08c8d11049a31f41e985351a5e29e4696807308a201d466b80fd15a234d42ef8197021a05b41c38673071e092c1a08adf03b5092e0a8805f07ce215a0edc961030e0a0a0b6c04f07a616641ab84eb06be0dbc02b8061114e023409683ed02b20a342d585c703a901ce38a8e1d058e34d40fb81db0bfa01ca08ccd371a563b1c64440d388ba19f204ac5350082025427589e91a6e034c070823c81a713ac4f48d11049a31f471c8e0716be2f2401d81190aca34d41038cd702a6)))) (q (q (q (ReplayFast.packedGroup 6 0xe0c59e40bf9d0e14ac4c48df31c0e1aec002835706be0184096812904aa056415d81af021a08a40c08185017e034c1cc8d5a81a710144c585c91d6d02fe4c48df3074a2b9c037840505ae172418a8b4c80df0e6464f405d8022381c35d802b000a054c03a804308be02d4037805c80f72b9c6fb824d19650176002807508a21aec703852b00ba0dec03d86791c0638a470880bd15ce1d7c6ab40bd968a32a44ac8caa80f7114429589bd1bc601ec05cca9916f2399c6b0407b9c0638444de8de315ce0f241fe8b4f1cce329202ece070a56001403a845f016a084c228812700f614ac02e406f842601d422f84510056006407680df00a214ac02b806f00f709ec709406f805614ac02b805d9c0638441e483fd02c235fc64b80971b0d015e277811480a324e423c40238e96015c1ac401988be139c1a9867d0e96072c0bd80ab0ac2146c28c844903a9004600c80110046014402e8e390056229418d89bd1bb619e433d8ddf1c5205d40c2818102fe084c0e3806f06f6154c17c8ec109b62f62037c3590372136405783b3029101760088019114a00ac002800d00ba01c402f831b0f2d0176028802300322294015831b011e19e4714817500ba06245a289bb16dd017665489bb1ac9014600c815301aa114422d805d00a20364085821107da229434d405182a6017471c80d508b60044028405d82a6035422f802300220064452802b000a003405b80cd016a136411180d306420dec15e80b90116071c18d89bd0cf219ec71485530aaa05d411282f90c3606246d740238022001401781d9004500be0a980d5005e38e407d402f800a008e006801b80d20332008c019114a00ac18d80110046006c33c802f1c520d4c0ba80d5030a02240bf402f80ba182418d81bf09d6139c33c8e2902ea05e40c281f700be06040e980bf08a2384c01783cb12fe03fc16780bd05362eba02ec31b09d6139c0e081350cf20734714817502f206140fb805f030208a411f873f057601ea011c02b0032004427388a5000a003400d806f0bbe008c002800d00ca04240e5831b037e13ac27386791c5205d40bc818503ee017c0c0822103a6043406d845106a2384c01783cb12fe0bb407f80bd061a16d45a28ca900ba32aa06dc35701ea0db406e813280df0064008801b063613ac27381c1158604d40e681cb04aa0344177824108a2212c01588a5005f19e47098e29079605e42c5805e8023006418d81bf09ce001403780db001e38e4304819b0c3e06640b981cd005e006c0788177045204442b081a30a3614641f3805f02a2007c26685a30022245442387eb1216244c48789090c5e12542198251075211ac75d40db80320c6c0df84e7000a003401980db071e0e1c1a981c101aa177c0ed80890c52106c0bf828315be017c0a88915121e152c47a40db801a036c2ef807e81b701940068135039a023c18d82f100562b3427584e702ea05e40c5818500be0d5c0c0845b073608a2047cb851b6e359c6558d01050a36d2019c153147603541a9815a8033006401980db03b238e4015852b011e0dec1c78387026e177c31481b701b20de41ad84511cc6384c272814d1c361ba41e483ed1a7106de1bd845b01aa0d6c0448485030604b410982491cc637dc2158bba826f0e1c295813706f20d6c22880f8826f116c0db408f86ba0d640dc845108be136409b80af0766023c55081e11292044401b817b0b6616c42b28a4c83c314ac07cc4e51c3603e2078c61f039a05cc0cc833f01e214742e3822883b306640b981770c3e073471c8ea30372022406a832108b60aec06c83eb045106e6168826682ef136419e80af02932ae401b40db80660064002800d019a01a406d414787ba0bb206dc52b000a036c1bd86791cc638a40f1411983ca2b0c0e680890641036e1ae835908a214ac00e81c703b101a627881db00d10336066838f01b204cc47d40cd80ca04cc1ac40bf800a06e471c80d506ae03d4041886503c101ee4c785888067036c015801909d6148403d85df0cf238a4019837b06a619cc73180d5011209d40bf8213030a052421240338a42036c71c802b0032033433c8e2900f6177c27584e70066230c0c08155017e061422f814702ed00ce1098e390a42139470d803308a20f241ff811902921d7c63340338a4238e42728e1b0df618240e98005037205ec10980d506ae03d4041835f10ca0784019816102320f8464541e185160b3c2e282fd006d06e61b5817e80f738e401580cd0c1213ac27385210382139433c81351c3638a40e6807b11860604068818502ee051c22880f99db20f2407c8420828f07dc015835701ea0d7c432858b04e6096c0dc814680f704d40e6821304520aec120825506420bbc0a28451109601ec70982a70299033671c84e70c3e06640b981cd0426066c11480cd03bf0d4c04480d48347066442d833d06810336015852109ce26f427286791bc61bec70d80cd03460d5c2288e1307920f2c0ef83ff02720a620d1c35f10da146c1868b0d05ae0462066c52109ca386c0b08149019a04e20cdc1730332187c078823f067a3c5a06dc4e70032001400681a303c2177c06d8023870e0d4c1a780d50112066c15e8255025a0f5c24084d10045036e00c81a301b611440f4c52109ca19e470d8e2907920ffc0f1cb0704b105262908ae7112e37da084c17f0336) (ReplayFast.packedGroup 6 0x9400681d5035e0cac05580ef06ae042408d8451038e01ac1e481b11dba1c82022c2c1071a3a1c3288307000a018c20b89e909ce31c46398c6f174e028c35d8c6d1c7e2cf2021c2c1071a3a1c3288307000a018c20b830d13d2139c6348ca1193e00940fe8b4319460bec0518c9c805f003c160838d1d0e1944183800500c60fb44f484e70a42332c64c8cc5194e14f40298ccf176e028c35d8cbd1c7e2d42007c2c1082e0e34183800500c62c5c186843d07da00bc02181ed1aba356c022800f05f600346ac838503a901161b4842680870e3418382c1087a067c0ff8b89049a33e40f980250da22dfc0068dff052a07541958d96805f0b041c68e870ca20c1c0028063061a0fb44f484e70a4200bc0f68d62805f067c0ff8da51b42296c0d287271b3227ec0518da8803f00440158c83000a0e34160830707da0c34009806303da3492009c2c1071a0c1c21e8005089e3a1c00f801300b2094c20e80550106117c0944013871a0c1c16080a9002500861058292803b07fc150401b8a5a361200cc02b1a6100460088019003634c46d68d691b7632b412681ff03e61b446ff8179164206cc5c386bb17e1006e02080190022001400d801d004200bc6768c931aba2c446b9402f806601fc6388cb70a86278a010c021016d00760088e07003a2f7c011c543160d00760088041003638e405b8e07003a1144011802f19960c045d9402f83fe296c39383c91d7e0ffc68640238036004400c8041003a114471c80b71c0e07a4038401d9c7202dc70385df000a03540ac8629003a008c066835d06b6022417582e905c2060c09284ec8047148402e401d80e21594290827504262b9c26d8cca803700440208019000a006c01186bb005e007405c84510a8603e200ec07508a2117c06b801c805f35ec5ba8d7303120e62011c0110082006c00c80230a862b9c33c829b1765008e6c28d7b17be35740258d72803b023c01983fd06aa382c1268cca8037004402080191c0e38e40df801b083e046456181e51d0e09540e381cb06420bbc068811b08a2212c1208023011e00744aa8ed88047036c6bd401d811e0ff405f8ed9036a38444858947111e246c70181ff0bb2086200dce391c0e0044020815301aa025431c845102b601141bd834d00a2006c0328c931af6025c6c1401b89e6051a00cc011005e010400c80110036008c35d80b7003a010c019805700ff07fc1e98ae714b614844504057969631c473a8cc6806736946508b891b35007635d80b7027200cc00e8387016500ce2b280d280470044002801b0032065c00680230c3e06640b9833b0346182429084e70546084c0bb80f10ac2146c186801f03be00cc6768d5d1d6e2c3a019c08d02b2037c22d814106ae04b41af824903ea1b6436a86fb1bbe0b5c5f481651b35006e00c8e39016e13c470385df00220014020801b03b61484275807f01b20d4c3398af101aa0a0c2d98089042605fc0c28033160e2f7a019c1bb0d6e0804663401980220064017cd311ad236ec6568b891b65008e002802f03b2003200cc041002200cc35d8e070032008c021cced19262dd47398d5c8047381c35d808f00860dec0118d0519d6372a011c0230a4e0172011c4ef00460d74228852701f1010e2a1807a80470ff429084eb14722b9c1e5844718e100660198e070d760044020800502a601d4021845108be02d400c80ed0046037c1bd805100ae01946498d7b1aba0f646c140659c6e023a019c0050066003430f8173039a01940ec822909ce066a032c609033200140a9802f01aa139c1a9874b032a02bc4af40338022010471c80331c72006c0e08135038e1484032816301b70a945ef40659c72006c0478e390a4207045738065029e086c63840bf9a0a372c18f8bf4811f33246e48b891ba101761d28ae7198d00ce019802e802300ac00886bb1c0e017405b808f017e229433c8e29017a2b9c6b28b6f19ce199c6ab40bf811e01742ef80110d7602dc703802b01ba0074228845f0c5202fc02f80db191a35bc6b381051ad5036e52d80db0e4e38541e340dd8056065c08683870166017c06e8c8d16de339c6ab8eb701fa092a06ec8a50661036e6ca89d91b19023e01580110d76381c047852b1c0638441a2805d0bbe02dc03d837b0212072c2af80db08a2117c22d8e13079218a41f683ff029a15942d585c5035e037c05583be81b726246f989bd0d0e177c703800506ba0d5c1af8061025a04a41248255028a056415d8155042637dc12f8ce914e63392069c759052502fe09c8759050502ce09c80b304c5023e00886bb00ba02dc0158e07032e14ac7018e1100f60dec00e84511c260f241e583ff04fe053203dc6791c5226f46f18e6300f6399c5ac8b5513762cf203dcc6919f226ec672401d8bbe00141ae835709ce13ac030836f06ea007409481cb02b2043c314817b04e901760088e070d7600ac02e807b017211440f0808f017d02e635d8005158607940e68255025a04bc030808906ad01ee02e841f0022381c35d802b017201ec05f408f914a036c6b68dbd196209343c1407b914a023c069807b191a195c673407b95ce01ec10d8c6a81b7380c7088efd0ebe31aa069cd6d1b7a2e2465840bf9aae326c6ca8b7d19ea0a146c940b98056381c35d852b137a378c07c8451017e0dec05c8ae7137a378c7318c7518d2)) (q (ReplayFast.packedGroup 6 0xd46168231186a30c42ab850516661aec5cd829b06ca011a003c017005a30cc00d8f03000e28cc616401b836a30d42958c370c8a37cc3b38e110062006c44f8c2c806330e461a8c37186200e42db8557019601dc050828f039e07744a7402f9aba0724017402d802e00ae01e864f0136139200bc017005630846258e85180d00ae00b803d1c0a37ba00bc02b03f605c400b8e89183d005e0b881fb0096005c0b881fb007a063472e83af1b4500ae015802d184e14ac00380310462309461180cb000a050c0214031983e309c2958169185100b6015800700a61aec0188567005900c6018852b00a2115a029c02b000e014c1188a2d078a10c40cf8415181a302c71f8c0880a700c42958a8d0661014651f83ad174500c66218a3f18b9001e0038030808708ac2308ef300a100ae021803d00560fda016c6bb0a5e1184080822b00a20ce41c58093157a17cc089802d0c5501462978461045615dc0964043807a193c58e87fd04fa32fa01ac04f185900c600d8106805300ac6134023802e067200dc3050a5e270c278832713a617dc014856900e5003e295801a8007003c2ce8002803300ac68b40138a4e010a006c1b50a89000e009800d0006359c00c800f036a35a40278d570a5e03845ec803b14ae0e6432a81850f1a047a001c013001a013c00b800f0a5e39340018d6102763572001c00f013614bc07080170a5e3934001802305a62f8c080803b06f61c2a011c0170a5e393400180311b861d34011864507960f5439e875705ba0bd45da830d06be08c42b3818f1d2d00ce1ff84e5135a1c1c0194013801a00d400b800f0a5e3934009804f1c0a01546c9805100a61c6c20085670796111a02ac00d006a381400b800f0a5e3934009816f00a2014e33c86db00a632c47428db480a7086c4f881f1195d014622a8e85156500d60078013002e14bc726804f006a306402784e515ce0fc46524035802e14bc72680e102de00d429585270086371c5fa8201036605e435c8cbf1c36233201ac051189a139470d8607006a23345fb801d1b8d01460da84031d0a313471489c9149d011e3ad81d680330104688400d802600640078047001a35a46ab8051084632346b38d570a5e06d402982311ad62b8c10b40539aca0b1417d40518a5606cc14d86fd0eb6359c1b281d705b635941e882311ad50036002852f001a1aec02880551c0a014a02ac05f1c2a296c45040538a5e08c42b384ed00a607fc52d81c480a71ac405e40519b1a326c0ff882104921184779822a808f0064023800f001a1aec0028461020208ac101837b06be018409481450112060c10983fb16aa205467240478026006402386bb001e014460c807f10150146080820306f601ea023c00f00320036002800d0c1214bc23080f7018a011c0ab8b63029615a40b580f50bf1011e07b80c502a62632021c52b1b910066002800f0a5e006472682eb045500660078e391c0e031400c403f849a009200fc03b1bd9003e007803f003e013c1c682c1060e10f4023804b00a22c5c02a824503aa116c1ab835f00a6021c0218d5b063a35643508d5c80a70e341838055058210f4029834a80ab03bc1d9812306ad014e58b838d060e0b0421e8e87070a0ec40cb824503aa034422d81bf013205041ab812106c2120c09c827880a3003c027801f007e012c1c68307058210f41f68e8713d213ac29080bb002e094c227841d01060eec263845f15ee0d5c02d812b04aa099415d826b0452162c0c0818500a2322c13b8d5e80a32b9c037404b80563492023cd2b008e358a01fc00f007e007a022c02b1a9d00fe1c4838d058200fc18380ad087a03aa019c3cb0b7a0b72011ca391e21007e009800f0046007c0194025836a100c32a81a9038e0092019c04f0066355c6ae89a519160ffc296804f1ab62a9c4c489ad036a0e643458dff030a05e40c080c1045d00ce0278033008a326a019c0bb0a5a013c019804f15ce327a019c52d171207f40198a6b14de31a455383ff0722398c70d83c9135a10bc1be837f08a6394200fc01f001e005c1408e2508860dcc001815f0096214c1f2806d00ce134c22d81e703aa06f4042815c8097057c00b82811c4a110c1ef81a701b2095c07740238026003c02780231ac6013c023cca71d0a3682011c00f0a86008c6b78d811b0a10446794023801e007c2a18013004636dc0da80171c4a0f2c07084eb050202ec0af81f91966061c38d88eb1b7a084c2ef8ed68047003c00b801f05020c3471283cb0026150c05d8abf0875007e0078013009e008c00f87ff0087010c5d68b8917cd01165c48d8c80870c043ff401f8046003c009801f00862ebc5ec8b8917dd010e021852d017601145ee841117750116021852d008a10445738bb0808b02ec5df8b891d31008e0078013009e008c6d28d63194e00745f640238176150c0118bf317fa2f0c2088bf880872ecc5ef8b8917e900be21b8d0e803f14b45834019803e054c00c4025931205f46fb401f8306094c14880198122022c03e817e8027010400c401196f62f940d9864f040a1ae46c488f7008e35e2007c011003e004c160838d1d0e1944183800500c60c341f689e909ce003c0128c931922322c490829d0146323c1e682fb17561aec5a04025805e003c160838d060e00140318b17087a0fb44f48521049a010c51f8301008a) (ReplayFast.packedGroup 5 0xd2405880210fd1006e1bd835f16ad004600d8007002200940168029003e009a014cc4903fa3102012c52f0052080452c852f08c22024115810105ee272c5ce83751882009429383f3188d00a6115835f0a5e1184404810105ee2ce4622831514820b5c01d86f51746378c1ba8ddd004a3182008ce1f0021007e18a8201035608b41e88e75068e24bc0c486fd0df20fbc36d87531bfa08244e04011807a007c003801b0ae2193c37e86cd00521ff40088a4307a6371c0da813c802300f40084029925a36a200fce1f003d00962978e4d1492047200fc22b06be006c003803d1c6636745208b8e80370094003801f005226d401682010742272c01789d9173e006c628402f98a6006c5d2402d98ae318c54689d8805308ac1b981d1005208046f6817902061ac2014cc5719b22e8a012c03d000e007c32786b9004a00a4100824f0556272c0bc81b51b82006c5fc4029807a193c36c80291b9a093403c8cc0805300f432786b90a4e06d44dd8df11bda093411d4025807a193c35c801904560d7c1b9826f004a080411a8178804b08ac1b98bfa803f007c0128b39004f2cd40fe8b3a804b00f432786b90db200441008dfd02f209340da8b9080232e545c7852d0021007e1158373004a2ce40e88b230402007a012c03d04560dcc00c8b930402272c6f681b51651006601e86430cde15c43b18709070214ac0e482b108da1c2c2aa82bf0101003e0ff8c12800f003c00c8025001e001c29a8029007a0e9a012c00f000e0112007c00f004a001c6b7852d160a30ba012c00f000e00c4627824d0a5a070c603401587a6013c0ff86830df6386c06380c905b21d7c098801508a204b4124820e803b07fc34286db019201e40988249056e384a00dc00b081e13c408b8e25066a04fc7324011849a0e7a007c01d001e001c61d8c350022029c61681931805004661d84391735003e003801d004a006c008800f007a193c2b88a63014a1752007c00f01ca0aca007c00f007a00bc007838513a6009c171831d0769004601e80111ac63c2464c4011814e009c0088c98804b0c8c01e801d000e35e40128be5014e358c02786bb16f6374c64c4025836608e46c2401d806200740168037033e09342968025181500de0538c0517123102016c3010a5a00fc5cf401d8062001c00e802d1891007662f80a7174a00746094031800e2e2c01e84351b963a146654027870a0c9c0138acd01c615847538068805b067c609401b87d2279c188819902e60ccc16a80c301ce00dc28d86bb0edd005e2a18dee800f001c00b809d1a2d001e0038017185e359c0da82391ad1001e00b8007005a30cc29381b502de))) (q (q (ReplayFast.packedGroup 4 0x30c427880e9050206141368b9a802b001c17b852f08c20404115880906f60e4c1b88373099212bc2538b9b00761c2c60b80bb01e50046080801b0455003e3848464801b00ac005c0170022001c005800d0032007c00784e518860054606400f8a4214b4624821d001e068200fc52b0cf21b6c32a87fd0df6007c12684db00f2084c60581b5073206a40c28aa2803f312418a8e7b1825006659d824d0a5a19e436d8079165900362b38461020208ac297880906be00346218b37145a0132006c37b05ee14ac3fe83931bb61c1c256874f0be617f40068b351cce3102005c011002e002c00c832918bd006604f8ba119b23152005c01109e6005c00382f70a561ff433c8ddb0e0e386c71486db0e9e00640108def0076002c00f8c5b032201e4605401f93762564604801f172d002e2798025173e002c62c40258cf238a44dd803f1825008659d802106022c342398b2280432cec59783010176381c59140198ace1184080822b013e14bc0e8880907260d7c0bc84ad03fe17cc2fe800d1815005e0038011002e00642b885430cf1006600c803d0ae2159c3ad8461020208ac297880906be0bdc1c984ad0be617f40068d9b14822e32006c5270019005e008803d02de005a005c00b07b5007e2e184ef0aca02c4140801f07be059c477401f8aca) (ReplayFast.packedGroup 3 0x13c35d8092801300147498001800a00f40008def0a4230640d6880a800b003c0088c33000e002c61a852300120eac0028411182d0046007800b000e00241d580050026008c29080110066306a009c005002231542058b9e80233a14516803317fd003e003800b001200f40678001001e37bc29085431c9a004a006cb071735002e003800b001a30d459980151c1e30b40088c3b0a5226244de82df0cc6378c61c801918650056005800d000e30d45998015187614a44c489bd0cc637fc6f187771866005c61c8019061a0c5c61884f1050233645cd401987220bfc60b83ed0176012200bc3fd1bba05b44db830d0b6a)) (q (ReplayFast.packedGroup 1 0x14a435d800c80130024000800b001e013c35d89b50cf200446098301172d004602783d30039003e004800b000e0bdc2978101045611844048393095e) (ReplayFast.packedGroup 0 0x1800700820004002800b001200d40078c3b186a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29124 : (runProg 6 (evenMask 217) (s29124,get4 s29124 0) p29124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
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
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h41 h50 h51 h57 h67 h74 h77 h82 h83 h85 h89 h101 h115 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u13 := (R u77 Z618 77)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u105 := (R u41 Z2083 41)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s29124 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z4831,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1316,(R Z6012 u118 118),Z1316,Z1316⟩,⟨(R u41 Z2205 41),(R (R Z7039 u74 74) u82 82),(R u41 Z2205 41),(R u41 Z2205 41)⟩,Z3166⟩,⟨⟨(R Z326 u3 3),Z5068,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1576 32),(R Z6224 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z7210 u74 74) u82 82) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3417⟩,⟨⟨Z569,Z5432,Z569,Z569⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6660 u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7365 u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3644⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5652,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1996,Z6845,Z1996,Z1996⟩,⟨Z2989,(R (R Z7726 u89 89) u118 118),Z2989,Z2989⟩,Z3859⟩⟩,⟨⟨⟨Z181,Z4911,Z181,Z181⟩,⟨(R u83 Z1395 83),Z6065,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2240,(R Z7086 u82 82),Z2240,Z2240⟩,Z3234⟩,⟨⟨Z366,Z5182,Z366,Z366⟩,⟨(R u32 Z1631 32),Z6284,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2429 112),(R (R Z7253 u74 74) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3456⟩,⟨⟨(R u77 Z656 77),Z5463,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨Z1844,Z6712,Z1844,Z1844⟩,⟨Z2681,(R Z7525 u82 82),Z2681,Z2681⟩,Z3701⟩,⟨⟨(R u21 Z1052 21),Z5741,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R u48 Z2044 48),(R Z6897 u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3031,(R Z7762 u118 118),Z3031,Z3031⟩,Z3881⟩⟩,⟨⟨⟨Z249,Z4932,Z249,Z249⟩,⟨(R u96 Z1450 96),(R Z6116 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),(R Z7132 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3318⟩,⟨⟨Z475,Z5228,Z475,Z475⟩,⟨(R u96 Z1651 96),(R Z6397 u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2467 48),(R (R Z7284 u74 74) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3512⟩,⟨⟨(R u77 Z707 77),Z5493,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1865,(R (R Z6753 u74 74) u89 89),Z1865,Z1865⟩,⟨(R Z2756 u50 50),(R Z7556 u82 82),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3762⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5837,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u41 Z2084 41),Z6929,(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨Z3078,(R Z7836 u118 118),Z3078,Z3078⟩,Z4750⟩⟩,⟨⟨⟨Z291,Z5005,Z291,Z291⟩,⟨(R u32 Z1534 32),(R (R Z6177 u74 74) u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u101 (R u77 Z2341 77) 101),Z7170,(R u101 (R u77 Z2341 77) 101),(R u101 (R u77 Z2341 77) 101)⟩,Z3341⟩,⟨⟨Z542,Z5299,Z542,Z542⟩,⟨Z1751,(R Z6550 u118 118),Z1751,Z1751⟩,⟨(R u112 Z2485 112),(R Z7318 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3591⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5540,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1941,(R Z6800 u82 82),Z1941,Z1941⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7695 u89 89),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3823⟩,⟨⟨(R u96 Z1235 96),(R Z5887 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2183 u105 105),(R Z6989 u89 89),(R Z2183 u105 105),(R Z2183 u105 105)⟩,(R Z3130 u57 57),Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z6034 u74 74),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2214,(R Z7047 u74 74),Z2214,Z2214⟩,Z3182⟩,⟨⟨Z346,Z5078,Z346,Z346⟩,⟨(R u96 Z1600 96),(R Z6238 u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2401,(R (R Z7214 u74 74) u82 82),Z2401,Z2401⟩,Z3427⟩,⟨⟨Z591,Z5436,Z591,Z591⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6673 u118 118) u119 119),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2665,(R Z7390 u118 118),Z2665,Z2665⟩,Z3651⟩,⟨⟨Z1005,Z5679,Z1005,Z1005⟩,⟨Z2010,(R Z6869 u118 118),Z2010,Z2010⟩,⟨Z2996,(R Z7731 u89 89),Z2996,Z2996⟩,Z3863⟩⟩,⟨⟨⟨Z185,Z4917,Z185,Z185⟩,⟨(R Z1409 u89 89),(R Z6081 u118 118),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2247 48),(R Z7092 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3261 u119 119)⟩,⟨⟨Z380,Z5194,Z380,Z380⟩,⟨(R u32 Z1638 32),(R (R Z6360 u82 82) u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2433 112),(R Z7259 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3463⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z5470,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1848,(R Z6726 u118 118),Z1848,Z1848⟩,⟨(R u49 Z2692 49),(R Z7529 u82 82),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3708⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5750,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u48 Z2050 48),(R (R Z6903 u74 74) u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3044,Z7767,Z3044,Z3044⟩,Z3886⟩⟩,⟨⟨⟨Z261,Z4959,Z261,Z261⟩,⟨Z1466,Z6132,Z1466,Z1466⟩,⟨(R u112 Z2285 112),Z7136,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3322⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5239,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1655 96),(R Z6496 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2473 112),(R (R Z7288 u74 74) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3521⟩,⟨⟨(R Z745 u13 13),Z5498,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1869,(R (R Z6759 u74 74) u118 118),Z1869,Z1869⟩,⟨Z2795,(R (R Z7560 u82 82) u118 118),Z2795,Z2795⟩,Z3767⟩,⟨⟨(R u21 Z1164 21),Z5849,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R Z6950 u82 82),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨Z3092,(R (R Z7844 u118 118) u119 119),Z3092,Z3092⟩,Z4761⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5042,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1548 96),(R (R Z6192 u74 74) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),(R Z7178 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3372⟩,⟨⟨Z550,Z5342,Z550,Z550⟩,⟨Z1756,Z6557,Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R Z7347 u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3615⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5579,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1948 u37 37),(R Z6804 u82 82),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R u113 Z2930 113),(R (R Z7701 u89 89) u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3830⟩,⟨⟨(R u96 Z1244 96),Z5956,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z6997 u119 119),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,Z3134,Z4789⟩⟩⟩,⟨⟨⟨⟨Z158,Z4875,Z158,Z158⟩,⟨(R (R Z1359 u74 74) u82 82),(R Z6045 u82 82),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2232,(R Z7051 u74 74),Z2232,Z2232⟩,(R Z3205 u118 118)⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5101,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1604 96),Z6254,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3434⟩,⟨⟨(R Z614 u74 74),Z5440,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1820,(R Z6684 u118 118),Z1820,Z1820⟩,⟨Z2672,(R (R Z7513 u82 82) u89 89),Z2672,Z2672⟩,Z3658⟩,⟨⟨(R u83 Z1021 83),Z5697,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z2021,(R Z6877 u118 118),Z2021,Z2021⟩,⟨Z3005,Z7738,Z3005,Z3005⟩,Z3869⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4923,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1426 32),(R Z6086 u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),(R Z7122 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z391,Z5202,Z391,Z391⟩,⟨(R u96 Z1643 96),(R Z6367 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2437 112),(R Z7263 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3488⟩,⟨⟨Z671,Z5478,Z671,Z671⟩,⟨Z1853,(R Z6734 u82 82),Z1853,Z1853⟩,⟨Z2742,(R (R Z7535 u82 82) u119 119),Z2742,Z2742⟩,Z3735⟩,⟨⟨Z1095,Z5785,Z1095,Z1095⟩,⟨(R u112 Z2065 112),(R (R Z6912 u74 74) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3050 u115 115),Z7786,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4736⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4972,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u77 Z1502 77),(R Z6150 u118 118),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2295,(R Z7158 u118 118),Z2295,Z2295⟩,Z3326⟩,⟨⟨Z522,Z5257,Z522,Z522⟩,⟨Z1712,(R (R Z6516 u89 89) u118 118),Z1712,Z1712⟩,⟨(R u112 Z2477 112),(R Z7292 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3553⟩,⟨⟨Z749,Z5504,Z749,Z749⟩,⟨(R u101 Z1905 101),(R Z6763 u74 74),(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨(R Z2808 u51 51),(R Z7564 u82 82),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3774⟩,⟨⟨(R u32 Z1206 32),Z5862,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u41 Z2144 41),(R Z6956 u82 82),(R u41 Z2144 41),(R u41 Z2144 41)⟩,⟨Z3104,(R Z7851 u119 119),Z3104,Z3104⟩,Z4767⟩⟩,⟨⟨⟨Z302,Z5055,Z302,Z302⟩,⟨(R u96 Z1558 96),(R Z6198 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2363 48),(R (R Z7184 u74 74) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3386⟩,⟨⟨(R Z559 u67 67),Z5414,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R Z1761 u97 97),Z6568,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2551 113),(R Z7351 u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3620⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5601,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u101 Z1955 101),(R Z6833 u89 89),(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2959,(R (R Z7718 u89 89) u118 118),Z2959,Z2959⟩,Z3847⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z5964 u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u41 Z2192 41),(R Z7005 u119 119),(R u41 Z2192 41),(R u41 Z2192 41)⟩,Z3147,Z4806⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4904,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1373,(R Z6060 u89 89),Z1373,Z1373⟩,⟨(R Z2236 u105 105),Z7058,(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3211⟩,⟨⟨Z357,Z5137,Z357,Z357⟩,⟨(R u96 Z1608 96),Z6272,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2409 48),(R (R Z7247 u74 74) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3451⟩,⟨⟨(R u77 Z647 77),Z5454,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1830,(R Z6699 u119 119),Z1830,Z1830⟩,⟨(R Z2676 u115 115),(R (R Z7519 u82 82) u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3679⟩,⟨⟨(R u83 Z1025 83),Z5728,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R u48 Z2035 48),(R Z6887 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7758,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4928,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1440 96),(R Z6102 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),(R Z7126 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z405,Z5217,Z405,Z405⟩,⟨(R u96 Z1647 96),(R (R Z6384 u82 82) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2462 48),(R Z7280 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3495⟩,⟨⟨(R Z695 u13 13),Z5487,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1859,Z6745,Z1859,Z1859⟩,⟨Z2749,(R (R Z7552 u82 82) u118 118),Z2749,Z2749⟩,Z3758⟩,⟨⟨Z1114,Z5814,Z1114,Z1114⟩,⟨(R u112 Z2073 112),(R Z6918 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3073,(R Z7792 u119 119),Z3073,Z3073⟩,Z4741⟩⟩,⟨⟨⟨Z287,Z4985,Z287,Z287⟩,⟨(R u32 Z1522 32),Z6158,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u101 Z2329 101),(R Z7165 u118 118),(R u101 Z2329 101),(R u101 Z2329 101)⟩,Z3333⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5266,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6532 u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R Z7314 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3560⟩,⟨⟨(R u77 Z765 77),Z5508,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u101 (R (R Z1920 u69 69) u97 97) 101),(R Z6774 u118 118),(R u101 (R (R Z1920 u69 69) u97 97) 101),(R u101 (R (R Z1920 u69 69) u97 97) 101)⟩,⟨Z2844,(R Z7691 u89 89),Z2844,Z2844⟩,Z3813⟩,⟨⟨(R u32 Z1219 32),Z5869,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2156,(R Z6983 u89 89),Z2156,Z2156⟩,Z3114,Z4771⟩⟩,⟨⟨⟨Z314,Z5059,Z314,Z314⟩,⟨Z1570,(R (R Z6216 u74 74) u118 118),Z1570,Z1570⟩,⟨(R u112 Z2377 112),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3395⟩,⟨⟨(R Z564 u67 67),Z5427,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1770,(R Z6585 u119 119),Z1770,Z1770⟩,⟨Z2645,(R Z7357 u118 118),Z2645,Z2645⟩,Z3637⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5624,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1976 u118 118),(R Z6837 u89 89),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7722 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3854⟩,⟨⟨Z1309,Z5990,Z1309,Z1309⟩,⟨(R u41 Z2201 41),(R Z7030 u118 118),(R u41 Z2201 41),(R u41 Z2201 41)⟩,Z3156,Z4810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4839,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1317,Z6020,Z1317,Z1317⟩,⟨Z2206,(R (R Z7042 u74 74) u89 89),Z2206,Z2206⟩,Z3167⟩,⟨⟨Z334,Z5069,Z334,Z334⟩,⟨(R u32 Z1578 32),(R Z6228 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),(R (R (R Z7211 u74 74) u82 82) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3418⟩,⟨⟨Z573,Z5433,Z573,Z573⟩,⟨Z1796,Z6664,Z1796,Z1796⟩,⟨(R (R Z2650 u50 50) u51 51),Z7369,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3645⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5661,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1998 u37 37),Z6850,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2993,(R (R Z7727 u89 89) u119 119),Z2993,Z2993⟩,Z3860⟩⟩,⟨⟨⟨Z182,Z4913,Z182,Z182⟩,⟨(R u83 Z1403 83),Z6066,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R Z2241 u105 105),(R Z7089 u82 82),(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3235⟩,⟨⟨Z377,Z5189,Z377,Z377⟩,⟨(R u32 Z1632 32),Z6286,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2430 112),(R Z7254 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3458⟩,⟨⟨(R u77 Z657 77),Z5467,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨Z1845,Z6713,Z1845,Z1845⟩,⟨(R u49 Z2682 49),(R (R Z7526 u82 82) u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3703⟩,⟨⟨(R u21 Z1057 21),Z5743,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u48 Z2045 48),Z6898,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3032,(R Z7763 u119 119),Z3032,Z3032⟩,Z3882⟩⟩,⟨⟨⟨Z251,Z4933,Z251,Z251⟩,⟨(R u96 Z1456 96),(R Z6126 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2279 112),(R Z7133 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3319⟩,⟨⟨Z478,Z5235,Z478,Z478⟩,⟨(R u96 Z1652 96),(R Z6398 u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2469 48),(R (R Z7285 u74 74) u118 118),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3514⟩,⟨⟨(R Z723 u74 74),Z5495,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1866,(R Z6754 u74 74),Z1866,Z1866⟩,⟨(R Z2757 u50 50),(R (R (R Z7557 u82 82) u118 118) u119 119),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3763⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5842,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),Z6931,(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,⟨Z3080,(R Z7837 u119 119),Z3080,Z3080⟩,Z4751⟩⟩,⟨⟨⟨Z293,Z5008,Z293,Z293⟩,⟨(R u32 Z1535 32),(R (R Z6178 u74 74) u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2348,Z7171,Z2348,Z2348⟩,Z3351⟩,⟨⟨Z544,Z5309,Z544,Z544⟩,⟨Z1753,(R Z6552 u118 118),Z1753,Z1753⟩,⟨(R u112 Z2487 112),(R Z7319 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3596⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5541,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1942,(R (R Z6801 u82 82) u118 118),Z1942,Z1942⟩,⟨(R Z2892 u118 118),(R Z7696 u89 89),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3825⟩,⟨⟨(R u96 Z1236 96),Z5930,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z6990 u89 89),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,(R Z3131 u57 57),Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6036 u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2223,(R (R Z7048 u74 74) u118 118),Z2223,Z2223⟩,Z3184⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5089,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1601 96),(R Z6240 u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2402 48),(R (R Z7238 u74 74) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3428⟩,⟨⟨Z600,Z5437,Z600,Z600⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6674 u118 118) u119 119),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2669,(R Z7391 u118 118),Z2669,Z2669⟩,Z3652⟩,⟨⟨(R Z1010 u19 19),Z5686,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨(R u101 Z2014 101),(R Z6870 u119 119),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2997,Z7735,Z2997,Z2997⟩,Z3864⟩⟩,⟨⟨⟨Z186,Z4920,Z186,Z186⟩,⟨(R u32 Z1419 32),(R Z6082 u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2248 48),(R Z7094 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3262 u119 119)⟩,⟨⟨Z383,Z5197,Z383,Z383⟩,⟨(R u32 Z1639 32),(R Z6361 u82 82),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2434 112),(R (R Z7260 u74 74) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3464⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5471,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1850,Z6729,Z1850,Z1850⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z7530 u82 82),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,Z3710⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z5751,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u112 Z2058 112),(R (R Z6906 u74 74) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3046 u115 115),Z7768,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4733⟩⟩,⟨⟨⟨Z262,Z4965,Z262,Z262⟩,⟨(R u21 Z1477 21),Z6133,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2286 112),(R Z7140 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3323⟩,⟨⟨Z512,Z5241,Z512,Z512⟩,⟨(R u96 Z1656 96),(R Z6498 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2474 112),(R (R Z7289 u74 74) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3522⟩,⟨⟨(R Z746 u13 13),Z5499,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1870,(R (R Z6760 u74 74) u119 119),Z1870,Z1870⟩,⟨Z2796,(R (R Z7561 u82 82) u119 119),Z2796,Z2796⟩,Z3769⟩,⟨⟨(R u83 Z1180 83),Z5852,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2136,(R Z6953 u82 82),Z2136,Z2136⟩,⟨Z3093,(R (R Z7845 u118 118) u119 119),Z3093,Z3093⟩,Z4762⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5043,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1549 96),(R Z6193 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2360 48),(R Z7179 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3375⟩,⟨⟨Z551,Z5362,Z551,Z551⟩,⟨Z1757,Z6560,Z1757,Z1757⟩,⟨(R u113 Z2515 113),(R (R Z7348 u89 89) u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3616⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5582,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1950,(R Z6805 u82 82),Z1950,Z1950⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z7702 u89 89),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,Z3831⟩,⟨⟨(R u96 Z1245 96),Z5958,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2188 u74 74),Z6998,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3137,Z4800⟩⟩⟩,⟨⟨⟨⟨Z159,Z4884,Z159,Z159⟩,⟨Z1360,(R Z6046 u82 82),Z1360,Z1360⟩,⟨Z2233,(R Z7052 u74 74),Z2233,Z2233⟩,(R Z3206 u118 118)⟩,⟨⟨Z353,Z5105,Z353,Z353⟩,⟨(R u96 Z1605 96),Z6257,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7244 u74 74) u89 89) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3436⟩,⟨⟨Z616,Z5441,Z616,Z616⟩,⟨Z1821,(R Z6688 u118 118),Z1821,Z1821⟩,⟨Z2673,(R (R Z7516 u82 82) u89 89),Z2673,Z2673⟩,Z3660⟩,⟨⟨(R u83 Z1022 83),Z5704,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R Z2028 u119 119),(R Z6878 u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3006,Z7739,Z3006,Z3006⟩,Z3870⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4924,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1430 32),Z6090,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),(R (R Z7123 u89 89) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z392,Z5209,Z392,Z392⟩,⟨(R u96 Z1644 96),(R Z6368 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2456 48),(R Z7264 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3489⟩,⟨⟨(R Z692 u13 13),Z5480,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨Z1854,(R Z6737 u89 89),Z1854,Z1854⟩,⟨Z2743,(R Z7536 u82 82),Z2743,Z2743⟩,Z3739⟩,⟨⟨(R u21 Z1101 21),Z5788,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u112 Z2067 112),(R (R Z6913 u74 74) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3051 u115 115),(R (R Z7787 u118 118) u119 119),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4737⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4979,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u77 Z1508 77),(R Z6152 u118 118),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u41 Z2301 41),Z7162,(R u41 Z2301 41),(R u41 Z2301 41)⟩,Z3327⟩,⟨⟨Z531,Z5258,Z531,Z531⟩,⟨Z1723,(R (R Z6520 u89 89) u119 119),Z1723,Z1723⟩,⟨(R u112 Z2478 112),(R (R Z7309 u82 82) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3555⟩,⟨⟨(R u77 Z761 77),Z5505,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u101 Z1911 101),(R Z6765 u82 82),(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨(R Z2810 u51 51),(R Z7565 u82 82),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3793⟩,⟨⟨(R u32 Z1210 32),Z5864,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u41 Z2145 41),(R Z6957 u82 82),(R u41 Z2145 41),(R u41 Z2145 41)⟩,Z3105,Z4768⟩⟩,⟨⟨⟨Z303,Z5056,Z303,Z303⟩,⟨(R u96 Z1559 96),(R Z6200 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),(R Z7185 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3392⟩,⟨⟨(R Z560 u67 67),Z5417,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R Z1762 u97 97),Z6580,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2556 113),(R Z7352 u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3632⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5605,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u101 Z1957 101),(R (R Z6834 u89 89) u118 118),(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2962,(R (R Z7719 u89 89) u119 119),Z2962,Z2962⟩,Z3848⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5966,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u41 Z2193 41),Z7008,(R u41 Z2193 41),(R u41 Z2193 41)⟩,Z3152,Z4807⟩⟩⟩,⟨⟨⟨⟨Z178,Z4906,Z178,Z178⟩,⟨Z1376,Z6061,Z1376,Z1376⟩,⟨(R Z2237 u105 105),(R Z7063 u118 118),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3222⟩,⟨⟨Z359,Z5147,Z359,Z359⟩,⟨(R u32 Z1627 32),(R Z6274 u118 118),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2410 48),(R Z7248 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3452⟩,⟨⟨(R u77 Z648 77),Z5458,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1834,(R Z6700 u119 119),Z1834,Z1834⟩,⟨(R Z2677 u115 115),(R (R Z7520 u82 82) u89 89),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3684⟩,⟨⟨(R Z1041 u82 82),Z5730,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u48 Z2038 48),(R Z6890 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7759 u118 118) u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3875⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4929,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1444 96),(R Z6104 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),(R Z7127 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z5222,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u96 Z1648 96),(R (R Z6388 u82 82) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2463 48),(R Z7281 u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3496⟩,⟨⟨Z697,Z5490,Z697,Z697⟩,⟨Z1860,Z6747,Z1860,Z1860⟩,⟨Z2750,(R (R Z7553 u82 82) u119 119),Z2750,Z2750⟩,Z3759⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5816,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u112 Z2074 112),(R Z6921 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3074,(R Z7793 u119 119),Z3074,Z3074⟩,Z4744⟩⟩,⟨⟨⟨Z288,Z4992,Z288,Z288⟩,⟨(R u32 Z1531 32),Z6160,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u101 (R u77 Z2330 77) 101),(R Z7166 u118 118),(R u101 (R u77 Z2330 77) 101),(R u101 (R u77 Z2330 77) 101)⟩,Z3335⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5271,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6533,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R (R Z7315 u82 82) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3561⟩,⟨⟨Z775,Z5511,Z775,Z775⟩,⟨(R u101 (R (R Z1922 u69 69) u97 97) 101),(R (R Z6795 u82 82) u89 89),(R u101 (R (R Z1922 u69 69) u97 97) 101),(R u101 (R (R Z1922 u69 69) u97 97) 101)⟩,⟨Z2865,(R (R Z7692 u89 89) u118 118),Z2865,Z2865⟩,Z3817⟩,⟨⟨(R u32 Z1221 32),Z5870,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2162,(R Z6986 u89 89),Z2162,Z2162⟩,Z3115,Z4773⟩⟩,⟨⟨⟨Z315,Z5063,Z315,Z315⟩,⟨(R u32 Z1573 32),(R (R Z6220 u74 74) u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),(R (R Z7205 u74 74) u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3397⟩,⟨⟨Z565,Z5429,Z565,Z565⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6588 u119 119),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2646,Z7359,Z2646,Z2646⟩,Z3639⟩,⟨⟨(R u83 Z967 83),Z5647,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1977,(R Z6838 u89 89),Z1977,Z1977⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7723 u89 89) u118 118) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3855⟩,⟨⟨Z1311,Z5992,Z1311,Z1311⟩,⟨(R u41 Z2202 41),(R Z7031 u119 119),(R u41 Z2202 41),(R u41 Z2202 41)⟩,Z3157,Z4812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z4848,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1327,Z6029,Z1327,Z1327⟩,⟨Z2208,(R Z7043 u74 74),Z2208,Z2208⟩,Z3180⟩,⟨⟨Z335,Z5070,Z335,Z335⟩,⟨(R u32 Z1582 32),(R Z6230 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2389 112),(R (R Z7212 u74 74) u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3420⟩,⟨⟨Z588,Z5434,Z588,Z588⟩,⟨(R (R Z1813 u67 67) u97 97),Z6668,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7388 u118 118) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3647⟩,⟨⟨Z989,Z5662,Z989,Z989⟩,⟨(R u101 Z2004 101),(R Z6851 u118 118),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2994,(R (R Z7729 u89 89) u119 119),Z2994,Z2994⟩,Z3861⟩⟩,⟨⟨⟨Z183,Z4915,Z183,Z183⟩,⟨(R u83 Z1404 83),Z6078,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2242,(R (R Z7090 u82 82) u118 118),Z2242,Z2242⟩,Z3236⟩,⟨⟨Z378,Z5191,Z378,Z378⟩,⟨(R u32 Z1634 32),Z6288,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2431 112),(R Z7255 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3460⟩,⟨⟨(R u77 Z660 77),Z5468,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1846,Z6715,Z1846,Z1846⟩,⟨(R u49 Z2686 49),(R (R Z7527 u82 82) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3704⟩,⟨⟨(R u21 Z1062 21),Z5748,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R u48 Z2047 48),Z6900,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3035,(R Z7765 u119 119),Z3035,Z3035⟩,Z3884⟩⟩,⟨⟨⟨Z256,Z4942,Z256,Z256⟩,⟨(R u96 Z1457 96),Z6129,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2280 112),Z7134,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3320⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5236,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1653 96),(R Z6400 u82 82),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2471 48),(R (R Z7286 u74 74) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3515⟩,⟨⟨Z724,Z5496,Z724,Z724⟩,⟨Z1867,(R Z6755 u74 74),Z1867,Z1867⟩,⟨(R Z2759 u50 50),(R (R Z7558 u82 82) u118 118),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3764⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5847,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R Z6948 u82 82) u89 89),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,⟨Z3081,Z7841,Z3081,Z3081⟩,Z4752⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5014,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1546 96),(R (R Z6180 u74 74) u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),(R (R Z7174 u74 74) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3352⟩,⟨⟨Z545,Z5312,Z545,Z545⟩,⟨Z1754,(R Z6554 u119 119),Z1754,Z1754⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7343 u89 89),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3613⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5557,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1943,(R (R Z6802 u82 82) u119 119),Z1943,Z1943⟩,⟨(R u113 Z2921 113),(R Z7699 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3828⟩,⟨⟨(R u96 Z1238 96),(R Z5934 u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z6991 u89 89),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3132,Z4779⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4862,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z6038,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2224,(R (R Z7049 u74 74) u119 119),Z2224,Z2224⟩,Z3191⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5095,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1602 96),(R Z6250 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2403 48),(R (R Z7239 u74 74) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3430⟩,⟨⟨(R Z612 u74 74),Z5438,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1818,(R (R Z6676 u118 118) u119 119),Z1818,Z1818⟩,⟨Z2670,(R Z7392 u119 119),Z2670,Z2670⟩,Z3654⟩,⟨⟨(R Z1014 u19 19),Z5692,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R u101 Z2016 101),(R (R Z6874 u118 118) u119 119),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2998,(R Z7736 u118 118),Z2998,Z2998⟩,Z3866⟩⟩,⟨⟨⟨Z187,Z4921,Z187,Z187⟩,⟨(R u32 Z1420 32),(R Z6084 u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2249 48),(R Z7118 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3264⟩,⟨⟨Z385,Z5198,Z385,Z385⟩,⟨(R u32 Z1640 32),(R Z6365 u82 82),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2435 112),(R (R Z7261 u74 74) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3465⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z5475,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1851,(R Z6731 u74 74),Z1851,Z1851⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z7533 u82 82),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3719⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z5752,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u112 Z2061 112),(R Z6907 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3047 u115 115),(R Z7783 u119 119),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4734⟩⟩,⟨⟨⟨Z263,Z4969,Z263,Z263⟩,⟨(R u21 Z1484 21),Z6146,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2287 112),Z7142,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3324⟩,⟨⟨Z518,Z5248,Z518,Z518⟩,⟨(R u96 Z1657 96),(R Z6500 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),(R Z7290 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3524⟩,⟨⟨(R Z747 u13 13),Z5502,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u101 Z1899 101),(R Z6761 u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2797,(R (R Z7562 u82 82) u119 119),Z2797,Z2797⟩,Z3771⟩,⟨⟨(R u83 Z1191 83),Z5859,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u41 Z2138 41),(R (R Z6954 u82 82) u118 118),(R u41 Z2138 41),(R u41 Z2138 41)⟩,⟨Z3101,(R Z7847 u118 118),Z3101,Z3101⟩,Z4763⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5046,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1556 96),(R Z6194 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2361 48),(R Z7182 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3378⟩,⟨⟨Z554,Z5381,Z554,Z554⟩,⟨(R Z1759 u97 97),Z6564,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z7349 u89 89) u119 119),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3618⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5592,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u101 Z1951 101),(R Z6829 u89 89),(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2946,(R Z7703 u89 89),Z2946,Z2946⟩,Z3832⟩,⟨⟨(R u96 Z1247 96),(R Z5962 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2189,Z7000,Z2189,Z2189⟩,Z3139,Z4802⟩⟩⟩,⟨⟨⟨⟨Z161,Z4900,Z161,Z161⟩,⟨Z1370,(R Z6048 u82 82),Z1370,Z1370⟩,⟨Z2234,(R Z7054 u82 82),Z2234,Z2234⟩,(R Z3208 u118 118)⟩,⟨⟨Z354,Z5117,Z354,Z354⟩,⟨(R u96 Z1606 96),Z6258,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2407 48),(R (R Z7245 u74 74) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3437⟩,⟨⟨(R Z617 u74 74),Z5442,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1822,(R Z6692 u119 119),Z1822,Z1822⟩,⟨Z2674,(R (R (R Z7517 u82 82) u89 89) u118 118),Z2674,Z2674⟩,Z3672⟩,⟨⟨(R u83 Z1023 83),Z5706,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z2030,Z6882,Z2030,Z2030⟩,⟨Z3009,Z7740,Z3009,Z3009⟩,Z3872⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4926,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1431 32),Z6092,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),(R (R Z7124 u89 89) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z403,Z5215,Z403,Z403⟩,⟨(R u96 Z1645 96),(R Z6380 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2457 48),(R (R Z7278 u74 74) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3491⟩,⟨⟨(R Z693 u13 13),Z5483,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨Z1856,(R Z6743 u118 118),Z1856,Z1856⟩,⟨Z2744,(R Z7537 u82 82),Z2744,Z2744⟩,Z3741⟩,⟨⟨(R u21 Z1102 21),Z5811,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u112 Z2070 112),(R Z6914 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3052,(R Z7789 u118 118),Z3052,Z3052⟩,Z4738⟩⟩,⟨⟨⟨Z284,Z4981,Z284,Z284⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6154 u119 119),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u41 Z2307 41),(R (R Z7163 u118 118) u119 119),(R u41 Z2307 41),(R u41 Z2307 41)⟩,Z3328⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5259,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6524 u89 89),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2479 112),(R Z7310 u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3557⟩,⟨⟨(R u77 Z763 77),Z5506,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u101 (R Z1918 u97 97) 101),(R Z6768 u89 89),(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨(R Z2813 u51 51),(R Z7566 u82 82),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3794⟩,⟨⟨(R u32 Z1215 32),Z5865,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u41 Z2146 41),(R Z6958 u82 82),(R u41 Z2146 41),(R u41 Z2146 41)⟩,Z3108,Z4769⟩⟩,⟨⟨⟨Z308,Z5057,Z308,Z308⟩,⟨(R u96 Z1560 96),(R Z6210 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),(R Z7186 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3393⟩,⟨⟨(R Z562 u67 67),Z5418,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R Z1763 u97 97),(R Z6582 u118 118),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R (R Z2574 u82 82) u118 118),Z7353,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,Z3633⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5606,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u101 Z1959 101),(R (R Z6835 u89 89) u119 119),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2965,(R Z7720 u89 89),Z2965,Z2965⟩,Z3849⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z5974 u82 82),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2199,(R (R Z7027 u118 118) u119 119),Z2199,Z2199⟩,Z3154,Z4808⟩⟩⟩,⟨⟨⟨⟨Z179,Z4907,Z179,Z179⟩,⟨(R Z1385 u19 19),Z6062,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R Z2238 u105 105),(R (R Z7084 u82 82) u89 89),(R Z2238 u105 105),(R Z2238 u105 105)⟩,Z3225⟩,⟨⟨Z360,Z5148,Z360,Z360⟩,⟨(R u32 Z1628 32),(R Z6276 u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2411 48),(R Z7251 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3454⟩,⟨⟨(R u77 Z650 77),Z5460,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨Z1840,Z6704,Z1840,Z1840⟩,⟨(R Z2678 u115 115),(R (R Z7521 u82 82) u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3697⟩,⟨⟨(R u21 Z1044 21),Z5731,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u48 Z2039 48),Z6891,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7760 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3878⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4930,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1445 96),Z6106,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),Z7128,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z471,Z5225,Z471,Z471⟩,⟨(R u96 Z1649 96),(R Z6392 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2464 48),(R Z7282 u74 74),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3509⟩,⟨⟨(R u77 Z705 77),Z5491,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1863,(R Z6748 u74 74),Z1863,Z1863⟩,⟨Z2754,(R Z7554 u82 82),Z2754,Z2754⟩,Z3760⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5833,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u112 Z2076 112),Z6926,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3075,Z7796,Z3075,Z3075⟩,Z4746⟩⟩,⟨⟨⟨Z289,Z4998,Z289,Z289⟩,⟨(R u32 Z1532 32),(R Z6170 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u101 Z2335 101),(R Z7167 u119 119),(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3337⟩,⟨⟨Z539,Z5293,Z539,Z539⟩,⟨Z1749,Z6534,Z1749,Z1749⟩,⟨(R u112 Z2483 112),(R (R Z7316 u82 82) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3578⟩,⟨⟨Z777,Z5514,Z777,Z777⟩,⟨(R u101 (R (R Z1923 u69 69) u97 97) 101),(R Z6796 u82 82),(R u101 (R (R Z1923 u69 69) u97 97) 101),(R u101 (R (R Z1923 u69 69) u97 97) 101)⟩,⟨Z2866,(R (R Z7693 u89 89) u119 119),Z2866,Z2866⟩,Z3820⟩,⟨⟨(R u96 Z1229 96),Z5871,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2176,(R (R Z6987 u89 89) u118 118),Z2176,Z2176⟩,Z3121,Z4774⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5065,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1574 32),(R Z6221 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),(R (R Z7206 u74 74) u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3399⟩,⟨⟨Z567,Z5430,Z567,Z567⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6600,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2647,Z7360,Z2647,Z2647⟩,Z3641⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5648,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1983,Z6839,Z1983,Z1983⟩,⟨Z2978,(R (R Z7724 u89 89) u118 118),Z2978,Z2978⟩,Z3856⟩,⟨⟨Z1312,Z5994,Z1312,Z1312⟩,⟨(R u41 Z2203 41),(R Z7033 u119 119),(R u41 Z2203 41),(R u41 Z2203 41)⟩,Z3158,Z4816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z4858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z6030,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2209,(R Z7044 u74 74),Z2209,Z2209⟩,Z3181⟩,⟨⟨Z336,Z5072,Z336,Z336⟩,⟨(R u96 Z1599 96),(R Z6232 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2390 112),(R (R Z7213 u74 74) u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3424⟩,⟨⟨Z590,Z5435,Z590,Z590⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6672,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7389 u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3649⟩,⟨⟨Z1001,Z5671,Z1001,Z1001⟩,⟨(R u101 Z2007 101),(R Z6852 u119 119),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2995,(R Z7730 u89 89),Z2995,Z2995⟩,Z3862⟩⟩,⟨⟨⟨Z184,Z4916,Z184,Z184⟩,⟨(R u83 Z1406 83),Z6080,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u48 Z2243 48),(R (R Z7091 u82 82) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3260⟩,⟨⟨Z379,Z5192,Z379,Z379⟩,⟨(R u32 Z1637 32),Z6292,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2432 112),(R Z7256 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3462⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z5469,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1847,(R Z6717 u82 82),Z1847,Z1847⟩,⟨(R u49 (R u21 Z2688 21) 49),(R Z7528 u82 82),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,Z3706⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5749,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u48 Z2048 48),(R Z6901 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3041,Z7766,Z3041,Z3041⟩,Z3885⟩⟩,⟨⟨⟨Z257,Z4953,Z257,Z257⟩,⟨(R u96 Z1458 96),Z6130,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2281 112),Z7135,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3321⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5237,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1654 96),(R Z6494 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2472 112),(R (R Z7287 u74 74) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3519⟩,⟨⟨Z742,Z5497,Z742,Z742⟩,⟨Z1868,(R Z6758 u74 74),Z1868,Z1868⟩,⟨Z2789,(R (R Z7559 u82 82) u118 118),Z2789,Z2789⟩,Z3765⟩,⟨⟨Z1148,Z5848,Z1148,Z1148⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R Z6949 u82 82),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,⟨Z3086,(R (R Z7843 u118 118) u119 119),Z3086,Z3086⟩,Z4758⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5020,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1547 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),(R (R Z7177 u74 74) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3359⟩,⟨⟨Z548,Z5314,Z548,Z548⟩,⟨Z1755,(R Z6556 u119 119),Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R Z7344 u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3614⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5564,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1946 u37 37),(R Z6803 u82 82),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R u113 Z2924 113),(R (R Z7700 u89 89) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3829⟩,⟨⟨(R u96 Z1241 96),Z5954,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2186 u74 74) u105 105),(R Z6996 u118 118),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,Z3133,Z4784⟩⟩⟩,⟨⟨⟨⟨Z141,Z4867,Z141,Z141⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z6040,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2225,(R Z7050 u74 74),Z2225,Z2225⟩,Z3194⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5096,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1603 96),Z6253,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),(R (R Z7242 u74 74) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3433⟩,⟨⟨(R Z613 u74 74),Z5439,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1819,(R Z6680 u118 118),Z1819,Z1819⟩,⟨Z2671,(R (R Z7512 u82 82) u89 89),Z2671,Z2671⟩,Z3656⟩,⟨⟨Z1015,Z5694,Z1015,Z1015⟩,⟨(R u101 Z2018 101),(R Z6875 u118 118),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2999,(R Z7737 u119 119),Z2999,Z2999⟩,Z3868⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4922,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1425 32),(R Z6085 u119 119),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),(R Z7119 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z386,Z5200,Z386,Z386⟩,⟨(R u32 Z1642 32),(R Z6366 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2436 112),(R Z7262 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3467⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z5477,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1852,Z6732,Z1852,Z1852⟩,⟨(R u113 (R u101 Z2724 101) 113),(R (R Z7534 u82 82) u118 118),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,Z3733⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z5778,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u112 Z2064 112),(R Z6908 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3049 u115 115),Z7785,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4735⟩⟩,⟨⟨⟨Z267,Z4970,Z267,Z267⟩,⟨(R Z1489 u13 13),Z6148,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2292,Z7144,Z2292,Z2292⟩,Z3325⟩,⟨⟨Z519,Z5254,Z519,Z519⟩,⟨(R u96 Z1658 96),(R Z6512 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),(R Z7291 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3525⟩,⟨⟨(R Z748 u13 13),Z5503,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u101 Z1900 101),(R Z6762 u74 74),(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨Z2807,(R (R Z7563 u82 82) u119 119),Z2807,Z2807⟩,Z3773⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5861,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u41 Z2141 41),(R (R Z6955 u82 82) u119 119),(R u41 Z2141 41),(R u41 Z2141 41)⟩,⟨Z3103,(R Z7850 u119 119),Z3103,Z3103⟩,Z4765⟩⟩,⟨⟨⟨Z300,Z5053,Z300,Z300⟩,⟨(R u96 Z1557 96),(R Z6195 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2362 48),(R (R Z7183 u74 74) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3384⟩,⟨⟨Z557,Z5407,Z557,Z557⟩,⟨(R Z1760 u97 97),Z6566,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2550 113),(R Z7350 u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3619⟩,⟨⟨Z894,Z5597,Z894,Z894⟩,⟨(R u101 Z1954 101),(R Z6830 u89 89),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2958,(R Z7704 u89 89),Z2958,Z2958⟩,Z3842⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z5963 u74 74),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u41 Z2191 41),(R Z7004 u118 118),(R u41 Z2191 41),(R u41 Z2191 41)⟩,Z3141,Z4803⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4903,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1372,(R Z6058 u89 89),Z1372,Z1372⟩,⟨Z2235,(R Z7057 u89 89),Z2235,Z2235⟩,(R Z3210 u118 118)⟩,⟨⟨Z356,Z5128,Z356,Z356⟩,⟨(R u96 Z1607 96),Z6270,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2408 48),(R (R Z7246 u74 74) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3439⟩,⟨⟨(R u77 Z645 77),Z5453,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1828,(R Z6696 u119 119),Z1828,Z1828⟩,⟨(R Z2675 u115 115),(R (R (R Z7518 u82 82) u89 89) u119 119),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3675⟩,⟨⟨(R u83 Z1024 83),Z5707,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R u48 Z2032 48),(R Z6884 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3018,(R Z7754 u118 118),Z3018,Z3018⟩,Z3873⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4927,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1432 32),Z6094,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),(R Z7125 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z404,Z5216,Z404,Z404⟩,⟨(R u96 Z1646 96),(R (R Z6381 u82 82) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2459 48),(R (R Z7279 u74 74) u119 119),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3493⟩,⟨⟨(R Z694 u13 13),Z5484,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1858,(R Z6744 u119 119),Z1858,Z1858⟩,⟨Z2748,(R Z7538 u82 82),Z2748,Z2748⟩,Z3756⟩,⟨⟨(R u21 Z1105 21),Z5813,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u112 Z2071 112),(R Z6916 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3054,(R Z7790 u118 118),Z3054,Z3054⟩,Z4740⟩⟩,⟨⟨⟨Z286,Z4984,Z286,Z286⟩,⟨Z1519,(R Z6156 u119 119),Z1519,Z1519⟩,⟨(R (R Z2319 u13 13) u37 37),(R Z7164 u118 118),(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,Z3331⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5261,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6528 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R Z7311 u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3559⟩,⟨⟨(R u77 Z764 77),Z5507,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6769,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2841,(R Z7688 u89 89),Z2841,Z2841⟩,Z3810⟩,⟨⟨(R u32 Z1218 32),Z5868,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2155,(R Z6982 u89 89),Z2155,Z2155⟩,Z3109,Z4770⟩⟩,⟨⟨⟨Z309,Z5058,Z309,Z309⟩,⟨(R u96 Z1561 96),(R Z6212 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),(R Z7187 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3394⟩,⟨⟨(R Z563 u67 67),Z5423,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1765,(R Z6584 u118 118),Z1765,Z1765⟩,⟨Z2628,Z7356,Z2628,Z2628⟩,Z3635⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5623,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1968,(R Z6836 u89 89),Z1968,Z1968⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7721 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3852⟩,⟨⟨Z1307,(R Z5986 u89 89),Z1307,Z1307⟩,⟨(R u41 Z2200 41),(R Z7028 u118 118),(R u41 Z2200 41),(R u41 Z2200 41)⟩,Z3155,Z4809⟩⟩⟩,⟨⟨⟨⟨Z180,Z4910,Z180,Z180⟩,⟨(R u83 Z1394 83),Z6063,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R Z2239 u105 105),(R Z7085 u82 82),(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3226⟩,⟨⟨Z365,Z5177,Z365,Z365⟩,⟨(R u32 Z1629 32),(R Z6278 u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2428 112),(R (R Z7252 u74 74) u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3455⟩,⟨⟨(R u77 Z651 77),Z5462,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1843,Z6708,Z1843,Z1843⟩,⟨(R Z2679 u115 115),(R Z7522 u82 82),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3699⟩,⟨⟨(R u21 Z1051 21),Z5737,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u48 Z2041 48),(R Z6896 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3029,(R Z7761 u118 118),Z3029,Z3029⟩,Z3880⟩⟩,⟨⟨⟨Z247,Z4931,Z247,Z247⟩,⟨(R u96 Z1446 96),(R Z6114 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),Z7131,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3317⟩,⟨⟨Z472,Z5226,Z472,Z472⟩,⟨(R u96 Z1650 96),(R Z6396 u82 82),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2465 48),(R (R (R Z7283 u74 74) u118 118) u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3510⟩,⟨⟨(R u77 Z706 77),Z5492,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1864,(R (R Z6750 u74 74) u82 82),Z1864,Z1864⟩,⟨(R Z2755 u50 50),(R Z7555 u82 82),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3761⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5834,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2079,(R Z6927 u118 118),Z2079,Z2079⟩,⟨Z3077,(R Z7834 u118 118),Z3077,Z3077⟩,Z4749⟩⟩,⟨⟨⟨Z290,Z5001,Z290,Z290⟩,⟨(R u32 Z1533 32),(R Z6172 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u101 (R u77 Z2336 77) 101),(R Z7169 u119 119),(R u101 (R u77 Z2336 77) 101),(R u101 (R u77 Z2336 77) 101)⟩,Z3339⟩,⟨⟨Z541,Z5298,Z541,Z541⟩,⟨Z1750,Z6548,Z1750,Z1750⟩,⟨(R u112 Z2484 112),(R Z7317 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3579⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5537,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1924,(R Z6797 u82 82),Z1924,Z1924⟩,⟨(R (R Z2888 u118 118) u119 119),(R Z7694 u89 89),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z3821⟩,⟨⟨(R u96 Z1232 96),Z5872,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2179,(R (R Z6988 u89 89) u119 119),Z2179,Z2179⟩,(R Z3127 u57 57),Z4775⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5067,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1575 32),(R Z6222 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),(R (R Z7209 u74 74) u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3412⟩,⟨⟨Z568,Z5431,Z568,Z568⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6656 u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2648,Z7361,Z2648,Z2648⟩,Z3642⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5649,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1994,(R Z6843 u118 118),Z1994,Z1994⟩,⟨Z2984,(R (R Z7725 u89 89) u118 118),Z2984,Z2984⟩,Z3858⟩,⟨⟨Z1315,Z6008,Z1315,Z1315⟩,⟨(R u41 Z2204 41),(R Z7037 u74 74),(R u41 Z2204 41),(R u41 Z2204 41)⟩,Z3163,Z4828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29124 ok29124)
