import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s32556 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 702640709056036880) (lf 286731) (lf 286731)) (node (lf 57727649128457) (lf 8043600154838469885976) (lf 57727649128457) (lf 57727649128457)) (node (lf 7583965201) (lf 9371873833230728282170) (lf 7583965201) (lf 7583965201)) (node (lf 140204310323415) (lf 82472499068936) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1171471) (lf 963857187447791646) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 9372026939125384740892) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 9372062999808240975958) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153061709118423230) (lf 76972793872396) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 118209782145171) (lf 954865381221621818) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685107381) (lf 7600959370658021179432) (lf 12685107381) (lf 12685107381)) (node (lf 9298154428528259072156) (lf 88520216100878) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3490077) (lf 10066935830) (lf 3490077) (lf 3490077))) (node (node (lf 34636696870927) (lf 6862891436130552741904) (lf 34636696870927) (lf 34636696870927)) (node (lf 125358554284164) (lf 8855401021365870575662) (lf 125358554284164) (lf 125358554284164)) (node (lf 200118633070636) (lf 91270270238758) (lf 200118633070636) (lf 200118633070636)) (node (lf 3424597) (lf 1107975676206317604) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1188972293469110281) (lf 1134986279256612880) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12550791341) (lf 9298275989428408090648) (lf 12550791341) (lf 12550791341)) (node (lf 1522266157712302146) (lf 9371873840927309676616) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 113643749955258445145505848) (lf 7748380183268449107976) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9346855575561) (lf 927833887449874467) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322663) (lf 8855247890182446678046) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384969) (lf 1157502079175065608) (lf 14564384969) (lf 14564384969)) (node (lf 3260675) (lf 108861181181966) (lf 3260675) (lf 3260675))) (node (node (lf 972865490711134344) (lf 1080976068271767587) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8523341871) (lf 9371927866530652176424) (lf 8523341871) (lf 8523341871)) (node (lf 14966972575) (lf 141303619682324) (lf 14966972575) (lf 14966972575)) (node (lf 3309863) (lf 90170288537626) (lf 3309863) (lf 3309863))) (node (node (lf 7010483411371519295630) (lf 7379517363785671557136) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 57729259986953) (lf 8855355988668131672116) (lf 57729259986953) (lf 57729259986953)) (node (lf 17181843632) (lf 2105448) (lf 17181843632) (lf 17181843632)) (node (lf 3342691) (lf 1125991174495617062) (lf 3342691) (lf 3342691)))) (node (node (node (lf 900812294652502148) (lf 1080947480969371672) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3288719399) (lf 8855193845887406506012) (lf 3288719399) (lf 3288719399)) (node (lf 51132995624981) (lf 9298140910026889052236) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204713140411) (lf 5682236762817187397644) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 7674638256168252850316) (lf 1080958476085649452) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639157) (lf 8043699237328807100446) (lf 12416639157) (lf 12416639157)) (node (lf 67626072629275) (lf 141296371826696) (lf 67626072629275) (lf 67626072629275)) (node (lf 3244301) (lf 747687700647411732) (lf 3244301) (lf 3244301))) (node (node (lf 120407060603027) (lf 1117009263874179139) (lf 120407060603027) (lf 120407060603027)) (node (lf 96718788214909369626001440) (lf 9150503889449974857772) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777873) (lf 747686059164614682) (lf 1777873) (lf 1777873)) (node (lf 3440961) (lf 135250265948186) (lf 3440961) (lf 3440961))) (node (node (lf 1351717) (lf 6715317487938654404632) (lf 1351717) (lf 1351717)) (node (lf 12175256455500754599946) (lf 8043618185729653817398) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104664576213) (lf 141301337702474) (lf 139104664576213) (lf 139104664576213)) (node (lf 3482023) (lf 137453047332946) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9887797121271134789642) (lf 1080949679992627228) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3288670225) (lf 7822257242551085383708) (lf 3288670225) (lf 3288670225)) (node (lf 65426781003847) (lf 9298239990318203011150) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067245789) (lf 7305649320498383061004) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 30238650343447) (lf 963869282075574307) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845873339) (lf 8855211866882985787432) (lf 16845873339) (lf 16845873339)) (node (lf 6241869853) (lf 945844441829752844) (lf 6241869853) (lf 6241869853)) (node (lf 3326229) (lf 108856617779220) (lf 3326229) (lf 3326229))) (node (node (lf 51129237069837) (lf 1117024657037197379) (lf 51129237069837) (lf 51129237069837)) (node (lf 9445588753034933305504) (lf 7600878309163263246382) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15503777959) (lf 17248321572) (lf 15503777959) (lf 15503777959)) (node (lf 3162443) (lf 11006459940) (lf 3162443) (lf 3162443))) (node (node (lf 1324087979945549858) (lf 7822176175558769311768) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 114912858267791) (lf 9150548930943806783542) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023543) (lf 1157562559697469558) (lf 2023543) (lf 2023543)) (node (lf 3187075) (lf 137447141605450) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1196164) (lf 783705503086960656) (lf 1196164) (lf 1196164)) (node (lf 97318121824421) (lf 8043618169236979400728) (lf 97318121824421) (lf 97318121824421)) (node (lf 16174948559) (lf 9371909862027747311674) (lf 16174948559) (lf 16174948559)) (node (lf 9372063017957968363734) (lf 84671522357256) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 43433863667727) (lf 1080950779504255006) (lf 43433863667727) (lf 43433863667727)) (node (lf 134153036562613) (lf 8043537107742221467678) (lf 134153036562613) (lf 134153036562613)) (node (lf 9076798002144061571222) (lf 9372026973210245202010) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056893) (lf 9529622542) (lf 1056893) (lf 1056893))) (node (node (lf 963870386017198226) (lf 1080966172667043898) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685058221) (lf 7896134297435675148328) (lf 12685058221) (lf 12685058221)) (node (lf 6376087583) (lf 1157559254183215118) (lf 6376087583) (lf 6376087583)) (node (lf 3490079) (lf 135249997512726) (lf 3490079) (lf 3490079))) (node (node (lf 52228882882575) (lf 7379409277394614468624) (lf 52228882882575) (lf 52228882882575)) (node (lf 1468220762355195970) (lf 9150666020136072118318) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 7583948847) (lf 141298385092646) (lf 7583948847) (lf 7583948847)) (node (lf 3375457) (lf 115459861659686) (lf 3375457) (lf 3375457)))) (node (node (node (lf 92918464454789) (lf 783709902542848024) (lf 92918464454789) (lf 92918464454789)) (node (lf 1523886) (lf 6641539521041959993372) (lf 1523886) (lf 1523886)) (node (lf 133605361361107) (lf 8855419050058031251528) (lf 133605361361107) (lf 133605361361107)) (node (lf 9445854497302812229816) (lf 9127657480) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 82208726765350394861289480) (lf 1080956277062172707) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1107989974287310998) (lf 8043600158137004769310) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16711885013) (lf 738678858701897736) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 134149948997646) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 963883575726948387) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 9372062974519473537064) (lf 12819325087) (lf 12819325087)) (node (lf 1056857) (lf 1157516373765963798) (lf 1056857) (lf 1056857)) (node (lf 3522857) (lf 9002749782979330211866) (lf 3522857) (lf 3522857))) (node (node (lf 8191210140627843072142) (lf 8855364976076177129488) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14027399367) (lf 9298086853637220974644) (lf 14027399367) (lf 14027399367)) (node (lf 16443662547) (lf 17248993398) (lf 16443662547) (lf 16443662547)) (node (lf 3260777) (lf 13288407110) (lf 3260777) (lf 3260777)))) (node (node (node (lf 5033271307) (lf 1143997876692082712) (lf 5033271307) (lf 5033271307)) (node (lf 11879702695) (lf 8043555121041219354652) (lf 11879702695) (lf 11879702695)) (node (lf 14564368595) (lf 9298276018015710412876) (lf 14564368595) (lf 14564368595)) (node (lf 1144052860663513306) (lf 9395404812) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 14161207443) (lf 810743594935025710) (lf 14161207443) (lf 14161207443)) (node (lf 12416622761) (lf 9371873817837565493278) (lf 12416622761) (lf 12416622761)) (node (lf 138003676356819) (lf 1157562552315494408) (lf 138003676356819) (lf 138003676356819)) (node (lf 3244303) (lf 945846087204503572) (lf 3244303) (lf 3244303))) (node (node (lf 120409073901723) (lf 1080981565829988419) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564833) (lf 9298113870836938735660) (lf 1564833) (lf 1564833)) (node (lf 1712289) (lf 88521021407258) (lf 1712289) (lf 1712289)) (node (lf 3547567) (lf 84669375266842) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 9371648634557661675544) (lf 99517413531813) (lf 99517413531813)) (node (lf 5167996941) (lf 9150485880549023481910) (lf 5167996941) (lf 5167996941)) (node (lf 139104933028021) (lf 141304022384714) (lf 139104933028021) (lf 139104933028021)) (node (lf 3342709) (lf 137455463252086) (lf 3342709) (lf 3342709)))) (node (node (node (lf 95118293082253) (lf 1144000075715076124) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702697) (lf 9150422815860589019164) (lf 11879702697) (lf 11879702697)) (node (lf 65426780905495) (lf 9371927890719907987540) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345000124) (lf 747674508923813900) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1252030385236410391) (lf 900819985864613942) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1126004373065261210) (lf 8855247895680004816936) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241755165) (lf 1098966829160628236) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 135247849668628) (lf 3277079) (lf 3277079))) (node (node (lf 85837127663781805736230924) (lf 1144046255204073539) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14295867593) (lf 8043618181331607306286) (lf 14295867593) (lf 14295867593)) (node (lf 62129453998121) (lf 1098968479837356068) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293515) (lf 135250937036836) (lf 3293515) (lf 3293515))) (node (node (lf 127005875314855) (lf 7822194189957278826520) (lf 127005875314855) (lf 127005875314855)) (node (lf 114363102445710) (lf 9371927874227233570870) (lf 114363102445710) (lf 114363102445710)) (node (lf 69826975031351) (lf 630578719588712456) (lf 69826975031351) (lf 69826975031351)) (lf 3375485)))) (node (node (node (node (lf 11074117765) (lf 900799095143686160) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335497) (lf 8043744270026546003992) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027432081) (lf 9371927876426256826426) (lf 14027432081) (lf 14027432081)) (node (lf 9372063017957162926262) (lf 9002704737087451774984) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 113810124972175) (lf 1134993975838007326) (lf 113810124972175) (lf 113810124972175)) (node (lf 1499191) (lf 9371720695450234617886) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 9372063014101892137072) (lf 5973401625) (lf 5973401625)) (node (lf 2105597) (lf 675618016410648590) (lf 2105597) (lf 2105597))) (node (node (lf 13745439023113) (lf 954873077803057219) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091053) (lf 9298086847040151207976) (lf 16980091053) (lf 16980091053)) (node (lf 14967070935) (lf 1318932) (lf 14967070935) (lf 14967070935)) (node (lf 3227941) (lf 82470352011286) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614550798358) (lf 6420223621556246741008) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 127008023060679) (lf 9372080992216517935150) (lf 127008023060679) (lf 127008023060679)) (node (lf 201218144714798) (lf 13288874054) (lf 201218144714798) (lf 201218144714798)) (node (lf 3490145) (lf 137450094542886) (lf 3490145) (lf 3490145)))) (node (node (node (lf 110512261111941) (lf 900803493190197272) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879686309) (lf 7895918118056491204636) (lf 11879686309) (lf 11879686309)) (node (lf 120410953375891) (lf 9372026963314640552008) (lf 120410953375891) (lf 120410953375891)) (node (lf 69827377979483) (lf 891787497976676360) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 79724190736521) (lf 1134999473396146216) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 8043618172535514284062) (lf 1515577) (lf 1515577)) (node (lf 16711884953) (lf 891801246032773128) (lf 16711884953) (lf 16711884953)) (node (lf 3514795) (lf 945833992576909326) (lf 3514795) (lf 3514795))) (node (node (lf 50029725442059) (lf 1117005965339246627) (lf 50029725442059) (lf 50029725442059)) (node (lf 17114325175) (lf 8855247897879028072492) (lf 17114325175) (lf 17114325175)) (node (lf 1827033) (lf 141297311105046) (lf 1827033) (lf 1827033)) (node (lf 3424565) (lf 747682205505208346) (lf 3424565) (lf 3424565))) (node (node (lf 270361) (lf 9150666003643397701648) (lf 270361) (lf 270361)) (node (lf 14564270217) (lf 8855419039062914973748) (lf 14564270217) (lf 14564270217)) (node (lf 2007157) (lf 141300532330566) (lf 2007157) (lf 2007157)) (node (lf 3244397) (lf 14093533258) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1155085) (lf 783712101566103580) (lf 1155085) (lf 1155085)) (node (lf 11745419407) (lf 7527082315773431414812) (lf 11745419407) (lf 11745419407)) (node (lf 16443416787) (lf 9150548944137946316878) (lf 16443416787) (lf 16443416787)) (node (lf 1144052310303523002) (lf 675616914885754892) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 46731190542357) (lf 963865983540813870) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622825) (lf 8855401012569777553438) (lf 16711622825) (lf 16711622825)) (node (lf 999920078253867162) (lf 1157507577001721868) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3408145) (lf 891803990382395412) (lf 3408145) (lf 3408145))) (node (node (lf 981886983952629915) (lf 1135024762163740739) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548449) (lf 9298140892434703007788) (lf 1548449) (lf 1548449)) (node (lf 1990885) (lf 1098966830100152346) (lf 1990885) (lf 1990885)) (node (lf 3260743) (lf 945840591123136538) (lf 3260743) (lf 3260743))) (node (node (lf 810742502202318980) (lf 7895918115857467949080) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14832738445) (lf 7896134305132256542774) (lf 14832738445) (lf 14832738445)) (node (lf 139104664461493) (lf 134151224066152) (lf 139104664461493) (lf 139104664461493)) (node (lf 3309943) (lf 1107994367903744070) (lf 3309943) (lf 3309943)))) (node (node (node (lf 112710479093893) (lf 810734798842003486) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686289) (lf 8043699236229295472668) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415303) (lf 8855419057754612645974) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523833463) (lf 9395847180) (lf 8523833463) (lf 8523833463))) (node (node (lf 87421443301523) (lf 1080963973643681827) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094124061) (lf 8855256902879259574312) (lf 4094124061) (lf 4094124061)) (node (lf 16980353243) (lf 1157562552583929868) (lf 16980353243) (lf 16980353243)) (node (lf 3424537) (lf 90170020102166) (lf 3424537) (lf 3424537))) (node (node (lf 990879889489084556) (lf 1144052852273938499) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14295834757) (lf 8855337970971087274030) (lf 14295834757) (lf 14295834757)) (node (lf 1621357445551554600) (lf 1125990077601628196) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3293521) (lf 891802893152731172) (lf 3293521) (lf 3293521))) (node (node (lf 126455515512999) (lf 7600842268271616311320) (lf 126455515512999) (lf 126455515512999)) (node (lf 1712209) (lf 9372062982216054931510) (lf 1712209) (lf 1712209)) (node (lf 1684415537855774774) (lf 639585920856735752) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3506557)))) (node (node (node (node (lf 22541666230281) (lf 1080943082922598416) (lf 22541666230281) (lf 22541666230281)) (node (lf 792726454291169416) (lf 9371909843336049639448) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1728595) (lf 9372080998813587701818) (lf 1728595) (lf 1728595)) (node (lf 66528305946681) (lf 738665110645800968) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 113260302041231) (lf 819747495654899752) (lf 113260302041231) (lf 113260302041231)) (node (lf 93696104730989123407757334) (lf 8043564129339985739806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901705) (lf 141300532297761) (lf 8120901705) (lf 8120901705)) (node (lf 3195139) (lf 693632414920163342) (lf 3195139) (lf 3195139))) (node (node (lf 84628054252200188107210772) (lf 1135017065582231619) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341791) (lf 9150548923247225389096) (lf 4228341791) (lf 4228341791)) (node (lf 14967038159) (lf 10805133332) (lf 14967038159) (lf 14967038159)) (node (lf 3162407) (lf 945838392099880982) (lf 3162407) (lf 3162407))) (node (node (lf 105014032031887) (lf 7379481334988652527632) (lf 105014032031887) (lf 105014032031887)) (node (lf 126457663258823) (lf 8043618184630142189620) (lf 126457663258823) (lf 126457663258823)) (node (lf 925777) (lf 2105418) (lf 925777) (lf 925777)) (node (lf 3195235) (lf 945847186716442662) (lf 3195235) (lf 3195235)))) (node (node (node (lf 110512261243017) (lf 954846689523949592) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390243469) (lf 9297870667660967264284) (lf 97318390243469) (lf 97318390243469)) (node (lf 1089990970819895442) (lf 9298086866831360507980) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1702429936701104218) (lf 74773770616840) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 114908697059465) (lf 927836086473162787) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639541) (lf 7600959365160463040542) (lf 8120639541) (lf 8120639541)) (node (lf 52232909905947) (lf 74775448338440) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 738672804676943892) (lf 3211529) (lf 3211529))) (node (node (lf 10404369013426366930954) (lf 1144027563506122787) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 516153) (lf 8043618180232095678508) (lf 516153) (lf 516153)) (node (lf 1810649) (lf 1157560354231730198) (lf 1810649) (lf 1810649)) (node (lf 3440955) (lf 10335371290) (lf 3440955) (lf 3440955))) (node (node (lf 1319065) (lf 9372080975723843518480) (lf 1319065) (lf 1319065)) (node (lf 12175256455500821782594) (lf 9298239976024551850036) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 68727329169461) (lf 1157559257941311558) (lf 68727329169461) (lf 68727329169461)) (node (lf 3244399) (lf 16778215498) (lf 3244399) (lf 3244399)))) (node (node (node (lf 42334217707533) (lf 927827290380328988) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450033) (lf 6863008536317934354460) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 9150566958536455831630) (lf 1761367) (lf 1761367)) (node (lf 8389615677) (lf 693631313395269644) (lf 8389615677) (lf 8389615677))) (node (node (lf 1243039678521868309) (lf 1135002771931029550) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1414197357364871227) (lf 9371927861033094037534) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1126021967331868826) (lf 747686058225090572) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3522833) (lf 606228) (lf 3522833) (lf 3522833))) (node (node (lf 15944730714125) (lf 1080983764853276739) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105529) (lf 9298276000423524368428) (lf 2105529) (lf 2105529)) (node (lf 16443547813) (lf 1157516374705487908) (lf 16443547813) (lf 16443547813)) (node (lf 3424585) (lf 7305658340891777351716) (lf 3424585) (lf 3424585))) (node (node (lf 1026919682631049348) (lf 6346436649659320827928) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 43435743043599) (lf 9150539923744552026166) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298276040563618382004) (lf 141304022384744) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3449251) (lf 1108000964973576266) (lf 3449251) (lf 3449251)))) (node (node (node (lf 918820095555379332) (lf 900806791725080606) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174686353) (lf 8855419025868775440412) (lf 16174686353) (lf 16174686353)) (node (lf 135804116164807) (lf 9150666042126304673878) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138711704186634616894) (lf 135249326424076) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 118208171548823) (lf 1135007169977540662) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107765) (lf 7600896320263237877800) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 1157515273717448718) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 91269531746326) (lf 3244315) (lf 3244315))) (node (node (lf 1302559) (lf 8043465042451602014224) (lf 1302559) (lf 1302559)) (node (lf 15369609349) (lf 8855364992568851546158) (lf 15369609349) (lf 15369609349)) (node (lf 7583932461) (lf 11141128230) (lf 7583932461) (lf 7583932461)) (node (lf 3277139) (lf 1098968476817113124) (lf 3277139) (lf 3277139))) (node (node (lf 22542605918217) (lf 9297969744653746339864) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965261) (lf 8043699252721969889338) (lf 7583965261) (lf 7583965261)) (node (lf 136905775440087) (lf 9126969352) (lf 136905775440087) (lf 136905775440087)) (lf 3506559))))) (node (node (node (node (node (lf 548875) (lf 702640711203520528) (lf 548875) (lf 548875)) (node (lf 89462576903014139050622984) (lf 8855256894083166552088) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 101553901283135817486237712) (lf 8043735281518988918842) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140204310323383) (lf 7305586267904576503816) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 25840603766799) (lf 981871586225446942) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859460773) (lf 9372080982320913285148) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116066455) (lf 9372081014206750490710) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061708849987774) (lf 1098955282677579788) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 118209782210711) (lf 963872580610506787) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107373) (lf 7896107275837910876200) (lf 12685107373) (lf 12685107373)) (node (lf 6376087639) (lf 141296774234126) (lf 6376087639) (lf 6376087639)) (node (lf 3522845) (lf 115458787917846) (lf 3522845) (lf 3522845))) (node (node (lf 52228882915343) (lf 8043483056850111528976) (lf 52228882915343) (lf 52228882915343)) (node (lf 125358554316932) (lf 9150548926545760272430) (lf 125358554316932) (lf 125358554316932)) (node (lf 200119438377004) (lf 141298384846886) (lf 200119438377004) (lf 200119438377004)) (node (lf 3539285) (lf 9224480012531250675748) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1188989886728896521) (lf 711652308504789016) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12483674284) (lf 9372062965723380514840) (lf 12483674284) (lf 12483674284)) (node (lf 1522266157846519874) (lf 8855401035659521736776) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 113643749955257345633878072) (lf 108860778528776) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 26939175854093) (lf 927833887450095656) (lf 26939175854093) (lf 26939175854093)) (node (lf 135801968320663) (lf 9297969747952281223198) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885015) (lf 1157503178686709768) (lf 16711885015) (lf 16711885015)) (node (lf 3293443) (lf 9530064910) (lf 3293443) (lf 3293443))) (node (node (lf 972878685320454294) (lf 1080976068271767619) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8523341855) (lf 9150666016837537234984) (lf 8523341855) (lf 8523341855)) (node (lf 17114587295) (lf 141303753916436) (lf 17114587295) (lf 17114587295)) (node (lf 3326247) (lf 7305649328194964455450) (lf 3326247) (lf 3326247))) (node (node (lf 8191075032088930599054) (lf 9371765723749927010320) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12101532535098593321030) (lf 9298077846437966217268) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 140753663295664) (lf 16375881844) (lf 140753663295664) (lf 140753663295664)) (node (lf 3178857) (lf 9224317884044176670758) (lf 3178857) (lf 3178857)))) (node (node (node (lf 900812294652559497) (lf 1116976278524944408) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4228243495) (lf 6641602571436743295004) (lf 4228243495) (lf 4228243495)) (node (lf 64327135158293) (lf 9150666036628746534988) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067032763) (lf 78074720927756) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7674638256168252850312) (lf 1116987273641484332) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639145) (lf 7896134291938117009438) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357961242) (lf 1098966828892192776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326221) (lf 11006148628) (lf 3326221) (lf 3326221))) (node (node (lf 120409073885339) (lf 1135023662652096579) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564861) (lf 7896134299634698403884) (lf 1564861) (lf 1564861)) (node (lf 2105561) (lf 1157516374034399258) (lf 2105561) (lf 2105561)) (node (lf 3473729) (lf 137449289236506) (lf 3473729) (lf 3473729))) (node (node (lf 1315075283132653602) (lf 6862891440528599253016) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1679437) (lf 9297996782744185028662) (lf 1679437) (lf 1679437)) (node (lf 134706483601589) (lf 17247830090) (lf 134706483601589) (lf 134706483601589)) (node (lf 3178869) (lf 16375513192) (lf 3178869) (lf 3178869)))) (node (node (node (lf 86321394720901) (lf 1116978477548199964) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583703081) (lf 7896044218846057807900) (lf 7583703081) (lf 7583703081)) (node (lf 47834326425623) (lf 9372062995410194464846) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067245757) (lf 9076536751577721241612) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 47830836387863) (lf 1080962874132160564) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325083) (lf 7379481348182792060968) (lf 12819325083) (lf 12819325083)) (node (lf 6241820749) (lf 1157540562351046668) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 115454224449556) (lf 3162391) (lf 3162391))) (node (node (lf 51131384569877) (lf 1135039055815114787) (lf 51131384569877) (lf 51131384569877)) (node (lf 581699) (lf 7896026214343152943150) (lf 581699) (lf 581699)) (node (lf 135255433986214) (lf 141298250629156) (lf 135255433986214) (lf 135255433986214)) (node (lf 3195211) (lf 115459727441956) (lf 3195211) (lf 3195211))) (node (node (lf 1324087980348203042) (lf 7895963151853741735960) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 122609439662223) (lf 9298122883533751631926) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827109511255) (lf 5682227753418909384712) (lf 69827109511255) (lf 69827109511255)) (node (lf 3219847) (lf 1108019656671526986) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 9463472261) (lf 810727102260609040) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335525) (lf 8043681219631762702360) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027448465) (lf 8855419042361449857082) (lf 14027448465) (lf 14027448465)) (node (lf 9372063017957968363702) (lf 7305604282303086018568) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 9961448981879765196810) (lf 1116979577059827742) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 134152768102564) (lf 8855193846986918133790) (lf 134152768102564) (lf 134152768102564)) (node (lf 9076798002144061472918) (lf 9372063002007264231514) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056889) (lf 78070291791886) (lf 1056889) (lf 1056889))) (node (node (lf 963870386419859607) (lf 1116994970222878778) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685058205) (lf 8043708250025619996712) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 1157560353694859278) (lf 8523604055) (lf 8523604055)) (node (lf 3522847) (lf 137449020801046) (lf 3522847) (lf 3522847))) (node (node (lf 52231030431767) (lf 7895918111459421437968) (lf 52231030431767) (lf 52231030431767)) (node (lf 1468220762757849154) (lf 9372026949020989390894) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 8523472943) (lf 1157559255793827878) (lf 8523472943) (lf 8523472943)) (node (lf 3408225) (lf 11140923430) (lf 3408225) (lf 3408225)))) (node (node (node (lf 110510650499205) (lf 810731500307120152) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417261) (lf 6715326497336932417564) (lf 1417261) (lf 1417261)) (node (lf 120410819158163) (lf 9150566955237920948296) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153058410315055288) (lf 134149546344456) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 82209907429036952849072140) (lf 1080956277062393896) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107986675685179542) (lf 8855256897381701435422) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14564368537) (lf 747686057956655112) (lf 14564368537) (lf 14564368537)) (node (lf 3416479) (lf 135249460641806) (lf 3416479) (lf 3416479))) (node (node (lf 17044376608779) (lf 981897974504865827) (lf 17044376608779) (lf 17044376608779)) (node (lf 17114325179) (lf 9372080988917983051816) (lf 17114325179) (lf 17114325179)) (node (lf 729121) (lf 10805755926) (lf 729121) (lf 729121)) (node (lf 3391789) (lf 9224110711864247484442) (lf 3391789) (lf 3391789))) (node (node (lf 1318945) (lf 9150512881256066826256) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 8855392017465150701620) (lf 14564270279) (lf 14564270279)) (node (lf 16846348531) (lf 16778535034) (lf 16846348531) (lf 16846348531)) (node (lf 3309929) (lf 134153707094086) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1812062219) (lf 711654505380560924) (lf 1812062219) (lf 1812062219)) (node (lf 11879702671) (lf 9371720694350722990108) (lf 11879702671) (lf 11879702671)) (node (lf 134704738771155) (lf 9372081008709192351820) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144052860663513274) (lf 76970780164108) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 14161240211) (lf 927837185984806947) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 8043735266125826129950) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066907) (lf 1157503178955145228) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 90166933094420) (lf 3260687) (lf 3260687))) (node (node (lf 120409073868947) (lf 1117010363385823267) (lf 120409073868947) (lf 120409073868947)) (node (lf 2105535) (lf 9371900847131911159852) (lf 2105535) (lf 2105535)) (node (lf 9445732885817342951584) (lf 141297579540506) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162439) (lf 1098962979258974234) (lf 3162439) (lf 3162439))) (node (node (lf 95119098552453) (lf 6198817661073102192664) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436448781) (lf 9371846809433940754486) (lf 5436448781) (lf 5436448781)) (node (lf 136905641205973) (lf 141301337882706) (lf 136905641205973) (lf 136905641205973)) (node (lf 3211639) (lf 945864778902487110) (lf 3211639) (lf 3211639)))) (node (node (node (lf 112710479126669) (lf 1144000075715338268) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702673) (lf 9297996768450533867548) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748167) (lf 9298239993616737894484) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609606779068) (lf 7748380185467472363532) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1252047977422454807) (lf 927841584031383587) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1548349) (lf 7379517376979811090472) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 1157559254048997388) (lf 8389369885) (lf 8389369885)) (node (lf 3293463) (lf 137447141359636) (lf 3293463) (lf 3293463))) (node (node (lf 121506572230797) (lf 1135043453861691459) (lf 121506572230797) (lf 121506572230797)) (node (lf 15369609417) (lf 9297996778346138517550) (lf 15369609417) (lf 15369609417)) (node (lf 66527500509225) (lf 1157559255659610148) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342667) (lf 137449960325156) (lf 3342667) (lf 3342667))) (node (node (lf 127005875364007) (lf 8043555118842196099096) (lf 127005875364007) (lf 127005875364007)) (node (lf 122059751022734) (lf 9150666024534118629430) (lf 122059751022734) (lf 122059751022734)) (node (lf 1684415537923154006) (lf 630578721601978376) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3391869)))) (node (node (node (node (lf 1155205) (lf 927820693310300176) (lf 1155205) (lf 1155205)) (node (lf 101716168319113) (lf 8855401009271242670104) (lf 101716168319113) (lf 101716168319113)) (node (lf 16174948553) (lf 9150666026733141884986) (lf 16174948553) (lf 16174948553)) (node (lf 9372058511608756486326) (lf 9076491713382424199176) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 113811198713999) (lf 1144001175226703902) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424633159703) (lf 6715398556030482104350) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385289) (lf 9372081028500401651824) (lf 5973385289) (lf 5973385289)) (node (lf 2105593) (lf 9224047654872394416142) (lf 2105593) (lf 2105593))) (node (node (lf 31337759301653) (lf 963880277192015939) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980091037) (lf 9371873823335123632168) (lf 16980091037) (lf 16980091037)) (node (lf 14967070927) (lf 2105364) (lf 14967070927) (lf 14967070927)) (node (lf 3260709) (lf 1098960780235718678) (lf 3260709) (lf 3260709))) (node (node (lf 86441664369572614550798350) (lf 6715371526736136437776) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 127008023109831) (lf 7896026217641687826484) (lf 127008023109831) (lf 127008023109831)) (node (lf 201219084238894) (lf 17248600134) (lf 201219084238894) (lf 201219084238894)) (node (lf 3514795) (lf 891803990651093030) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001391241) (lf 918817891968114712) (lf 92919001391241) (lf 92919001391241)) (node (lf 12684992677) (lf 8043492070646436053020) (lf 12684992677) (lf 12684992677)) (node (lf 1089990970954121427) (lf 9372062992111659581512) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 69827377979451) (lf 891787499989942280) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 97316511015053) (lf 1144006672785104936) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825655833) (lf 9150422816960100646942) (lf 3825655833) (lf 3825655833)) (node (lf 9150562459341049888920) (lf 1157533965012746248) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3547567) (lf 78072305500174) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 1117005965339246659) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226783) (lf 9150395803058917769260) (lf 12819226783) (lf 12819226783)) (node (lf 1827025) (lf 1157540563022135318) (lf 1827025) (lf 1827025)) (node (lf 3359031) (lf 7748380193164053757978) (lf 3359031) (lf 3359031))) (node (node (lf 270353) (lf 9372026932528314974224) (lf 270353) (lf 270353)) (node (lf 972891882211819656) (lf 9298140896832749518900) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 68727597867093) (lf 1157540566243360838) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342701) (lf 852042) (lf 3342701) (lf 3342701)))) (node (node (node (lf 24740152582155) (lf 810733699330375708) (lf 24740152582155) (lf 24740152582155)) (node (lf 12819226767) (lf 8043591149838238384156) (lf 12819226767) (lf 12819226767)) (node (lf 16443449557) (lf 9298122896727891165262) (lf 16443449557) (lf 16443449557)) (node (lf 2072701) (lf 9224047653772882788364) (lf 2072701) (lf 2072701))) (node (node (lf 46732801155093) (lf 1080959575597105187) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622809) (lf 8855419026968287068190) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 1157509776025010188) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440913) (lf 91264431472660) (lf 3440913) (lf 3440913))) (node (node (lf 981886983818403986) (lf 1144031961552699427) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2105533) (lf 9150666019036560490540) (lf 2105533) (lf 2105533)) (node (lf 1990887) (lf 1157560354500165658) (lf 1990887) (lf 1990887)) (node (lf 3293511) (lf 1107970178648178714) (lf 3293511) (lf 3293511))) (node (node (lf 1026919682631073957) (lf 8043492068447412797464) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 120960239378572) (lf 8855364996966898057270) (lf 120960239378572) (lf 120960239378572)) (node (lf 139104664330421) (lf 141303619682408) (lf 139104664330421) (lf 139104664330421)) (node (lf 3375481) (lf 1126008766681661510) (lf 3375481) (lf 3375481)))) (node (node (node (lf 112711552835717) (lf 819741997224189982) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686381) (lf 8043735265026314502172) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631495) (lf 9150566962934502342742) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523833439) (lf 115458116829196) (lf 8523833439) (lf 8523833439))) (node (node (lf 100615582834835) (lf 1080963973643788342) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107771) (lf 9150404808059149271080) (lf 8389107771) (lf 8389107771)) (node (lf 14832853149) (lf 88520215658510) (lf 14832853149) (lf 14832853149)) (node (lf 3473689) (lf 738672807227195414) (lf 3473689) (lf 3473689))) (node (node (lf 990895282853224602) (lf 6198790635077291409424) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 15369576581) (lf 9150485876150976970798) (lf 15369576581) (lf 15369576581)) (node (lf 1621361843598065704) (lf 1157562554194542628) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3162451) (lf 9002902910864219226148) (lf 3162451) (lf 3162451))) (node (node (lf 126456052383911) (lf 7527082313574408159256) (lf 126456052383911) (lf 126456052383911)) (node (lf 5436465229) (lf 9372080996614564446262) (lf 5436465229) (lf 5436465229)) (node (lf 140204444672243) (lf 693629111150739464) (lf 140204444672243) (lf 140204444672243)) (lf 3539325)))) (node (node (node (node (lf 40133852274697) (lf 1080943082922860560) (lf 40133852274697) (lf 40133852274697)) (node (lf 828755251310133384) (lf 9371927857734559154200) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 50033618231379) (lf 8855365006862502707272) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950943320) (lf 9076536749378697986056) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 113261375783055) (lf 837761893560287267) (lf 113261375783055) (lf 113261375783055)) (node (lf 101717107859607) (lf 6862999530218191224862) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973286937) (lf 141303753916449) (lf 5973286937) (lf 5973286937)) (node (lf 3219847) (lf 90169483231246) (lf 3219847) (lf 3219847))) (node (node (lf 84628054252200188107210760) (lf 1144024264971190339) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341883) (lf 9371909852132142661672) (lf 8523341883) (lf 8523341883)) (node (lf 17114587351) (lf 17247584276) (lf 17114587351) (lf 17114587351)) (node (lf 3211559) (lf 1107967979624923158) (lf 3211559) (lf 3211559))) (node (node (lf 122606218076303) (lf 7600842263873569800208) (lf 122606218076303) (lf 122606218076303)) (node (lf 126458200129735) (lf 7600977391653600460852) (lf 126458200129735) (lf 126458200129735)) (node (lf 925745) (lf 14094180434) (lf 925745) (lf 925745)) (node (lf 3228003) (lf 91266445033510) (lf 3228003) (lf 3228003)))) (node (node (node (lf 756688309946753156) (lf 963853888912908312) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 103915460010125) (lf 9371657643955939688476) (lf 103915460010125) (lf 103915460010125)) (node (lf 1089990970954113170) (lf 8855392030659290234956) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1702428837122097210) (lf 1098953083654324232) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 114908697043081) (lf 963864884028997667) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825541145) (lf 7896107270340352737310) (lf 3825541145) (lf 3825541145)) (node (lf 67626072694859) (lf 141296371580936) (lf 67626072694859) (lf 67626072694859)) (node (lf 3293449) (lf 10066509844) (lf 3293449) (lf 3293449))) (node (node (lf 10404369013426501148682) (lf 1144027563506122819) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 516145) (lf 9371846803936382615596) (lf 516145) (lf 516145)) (node (lf 1810641) (lf 1125988427595989014) (lf 1810641) (lf 1810641)) (node (lf 3350935) (lf 115459056353306) (lf 3350935) (lf 3350935))) (node (node (lf 1319057) (lf 5829873772398985314328) (lf 1319057) (lf 1319057)) (node (lf 99739700883462732043010058) (lf 9372026952319524274228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1675407239156768820) (lf 1157560357452955718) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3260783) (lf 14093713490) (lf 3260783) (lf 3260783)))) (node (node (node (lf 42334217805837) (lf 963856087935901724) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719405) (lf 7896026204447548293148) (lf 3288719405) (lf 3288719405)) (node (lf 48934106587159) (lf 9298140911126400680014) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389566557) (lf 9002704739286475030540) (lf 8389566557) (lf 8389566557))) (node (node (lf 1243039680132481045) (lf 918833285130903604) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 11585104751533025091610) (lf 9150666011339979096094) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241869909) (lf 10805673996) (lf 6241869909) (lf 6241869909)) (node (lf 3178773) (lf 14093533204) (lf 3178773) (lf 3178773))) (node (node (lf 33537051025429) (lf 1135026961187029027) (lf 33537051025429) (lf 33537051025429)) (node (lf 1450145) (lf 9372062976718496792620) (lf 1450145) (lf 1450145)) (node (lf 1876133) (lf 11006148641) (lf 1876133) (lf 1876133)) (node (lf 3457353) (lf 747687703063347236) (lf 3457353) (lf 3457353))) (node (node (lf 1368103) (lf 6420223625954293252120) (lf 1368103) (lf 1368103)) (node (lf 5302214671) (lf 9371900852629469298742) (lf 5302214671) (lf 5302214671)) (node (lf 9150688575524852891828) (lf 1157560360539963508) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3473785) (lf 1126015363751493706) (lf 3473785) (lf 3473785)))) (node (node (node (lf 918828891648401540) (lf 927828389891694622) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 9150566931048665137180) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 9298239994716249522262) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061709118619870) (lf 137448349712396) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 118209782161559) (lf 1144014369366392867) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094009373) (lf 8043618178033072422952) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 10805690382) (lf 16980353229) (lf 16980353229)) (node (lf 3375389) (lf 747680006481952790) (lf 3375389) (lf 3375389))) (node (node (lf 17044242358287) (lf 9371630615761105649680) (lf 17044242358287) (lf 17044242358287)) (node (lf 125358554317000) (lf 9150512897748741242926) (lf 125358554317000) (lf 125358554317000)) (node (lf 8389238829) (lf 17248337958) (lf 8389238829) (lf 8389238829)) (node (lf 3293523) (lf 1107975676206071844) (lf 3293523) (lf 3293523))) (node (node (lf 57727112241189) (lf 7379517368183718068248) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436448785) (lf 8043708259921224646714) (lf 5436448785) (lf 5436448785)) (node (lf 136905775308983) (lf 74771756908552) (lf 136905775308983) (lf 136905775308983)) (lf 3539327))))) (node (node (node (node (node (lf 141841429446666) (lf 711647908310794256) (lf 141841429446666) (lf 141841429446666)) (node (lf 89464347826477860678582280) (lf 9150404799263056248856) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027448525) (lf 8043744288718243676218) (lf 14027448525) (lf 14027448525)) (node (lf 140204310192311) (lf 675614715862499336) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 43432789811215) (lf 981871586225709086) (lf 43432789811215) (lf 43432789811215)) (node (lf 103366442524836) (lf 6715371534432717832222) (lf 103366442524836) (lf 103366442524836)) (node (lf 9076798002144061571270) (lf 9150666044325327929434) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105473) (lf 1107962482066538508) (lf 2105473) (lf 2105473))) (node (node (lf 819742003801809042) (lf 981886979388497978) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12685107357) (lf 9371846801737359360040) (lf 12685107357) (lf 12685107357)) (node (lf 6376087631) (lf 945844441963970574) (lf 6376087631) (lf 6376087631)) (node (lf 3359007) (lf 10067181590) (lf 3359007) (lf 3359007))) (node (node (lf 52231030431771) (lf 9371648630159615164432) (lf 52231030431771) (lf 52231030431771)) (node (lf 1630279) (lf 9371909855430677545006) (lf 1630279) (lf 1630279)) (node (lf 8523751503) (lf 1157540564095877158) (lf 8523751503) (lf 8523751503)) (node (lf 3539291) (lf 108862791794726) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1188989886728962057) (lf 756688304778575896) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1425580) (lf 9372080980121890029592) (lf 1425580) (lf 1425580)) (node (lf 120410953392339) (lf 9150548940839411433544) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153058410315284696) (lf 9127411720) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 44531361898509) (lf 954855485616971816) (lf 44531361898509) (lf 44531361898509)) (node (lf 855785096552431766) (lf 7379517371482252951582) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564384921) (lf 141296371138568) (lf 14564384921) (lf 14564384921)) (node (lf 3318163) (lf 115458251046926) (lf 3318163) (lf 3318163))) (node (node (lf 7969822190145161576584) (lf 1117004865827602499) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325111) (lf 9298239969427482083368) (lf 12819325111) (lf 12819325111)) (node (lf 778329) (lf 141304022384660) (lf 778329) (lf 778329)) (node (lf 3424553) (lf 738675006250450970) (lf 3424553) (lf 3424553))) (node (node (lf 8191210140627843104918) (lf 8043618164838932889616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485877768) (lf 8043708256622689763380) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577896691) (lf 17248977012) (lf 16577896691) (lf 16577896691)) (node (lf 3211625) (lf 13288161350) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1006739467) (lf 1116976278525206552) (lf 1006739467) (lf 1006739467)) (node (lf 3154436111) (lf 6862963500321660567580) (lf 3154436111) (lf 3154436111)) (node (lf 102762974726248130400632852) (lf 9298239989218691383372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204578660539) (lf 639588117866725388) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7674638256168252833928) (lf 1135001672419213347) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639129) (lf 8855364983772758523934) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139091) (lf 1157559253780561928) (lf 138003542139091) (lf 138003542139091)) (node (lf 3162383) (lf 891802890870751252) (lf 3162383) (lf 3162383))) (node (node (lf 102815008776339) (lf 981902372551442499) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564857) (lf 9371873825534146887724) (lf 1564857) (lf 1564857)) (node (lf 1777825) (lf 10805788698) (lf 1777825) (lf 1777825)) (node (lf 3506497) (lf 891797393581326362) (lf 3506497) (lf 3506497))) (node (node (lf 1315079681179164706) (lf 7895909108658213191704) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 5436448843) (lf 7896107283534492270646) (lf 5436448843) (lf 5436448843)) (node (lf 139104933028069) (lf 141303619682378) (lf 139104933028069) (lf 139104933028069)) (node (lf 3277173) (lf 16509747304) (lf 3277173) (lf 3277173)))) (node (node (node (lf 95117487743109) (lf 1116978477548462108) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583703057) (lf 8043618171436002656284) (lf 7583703057) (lf 7583703057)) (node (lf 65426781003799) (lf 9372081009808703979598) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153060609606975708) (lf 91268860657676) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 47832447000599) (lf 1116991671687995444) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845889723) (lf 7600842277067709333544) (lf 16845889723) (lf 16845889723)) (node (lf 8389369941) (lf 88520082128908) (lf 8389369941) (lf 8389369941)) (node (lf 3211543) (lf 6979928084) (lf 3211543) (lf 3211543))) (node (node (lf 85837127663781805736280084) (lf 1135039055815114819) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 614467) (lf 9150404811357684154414) (lf 614467) (lf 614467)) (node (lf 66528037642313) (lf 90170758856740) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244363) (lf 11006705700) (lf 3244363) (lf 3244363))) (node (node (lf 100617059377319) (lf 8855193843688383250456) (lf 100617059377319) (lf 100617059377319)) (node (lf 122059751022790) (lf 9150566945342316298294) (lf 122059751022790) (lf 122059751022790)) (node (lf 69827109511223) (lf 76974940848136) (lf 69827109511223) (lf 69827109511223)) (node (lf 3244411) (lf 1126034055449444426) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 11074084997) (lf 819734300642795536) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 7896134288639582126104) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027432137) (lf 9150566947541339553850) (lf 14027432137) (lf 14027432137)) (node (lf 9372063017957968232630) (lf 693629114372014088) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 9961593105863934074890) (lf 1116979577060089886) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 134153036538020) (lf 6862963501421172195358) (lf 134153036538020) (lf 134153036538020)) (node (lf 5973401673) (lf 9372081016405773746266) (lf 5973401673) (lf 5973401673)) (node (lf 1056881) (lf 82472901722126) (lf 1056881) (lf 1056881))) (node (node (lf 963870386419851410) (lf 1135009369000796218) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091061) (lf 8855364989270316662824) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 1157562552718147598) (lf 6376054815) (lf 6376054815)) (node (lf 3178789) (lf 891795194558070806) (lf 3178789) (lf 3178789))) (node (node (lf 86440483642843358226989070) (lf 8043492064049366286352) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 118211393167559) (lf 9298276001523035996206) (lf 118211393167559) (lf 118211393167559)) (node (lf 201219084517454) (lf 1157560355305472038) (lf 201219084517454) (lf 201219084517454)) (node (lf 3440993) (lf 134151559610406) (lf 3440993) (lf 3440993)))) (node (node (node (lf 92919001325701) (lf 819738699561877528) (lf 92919001325701) (lf 92919001325701)) (node (lf 3020201997) (lf 6862900449926877265948) (lf 3020201997) (lf 3020201997)) (node (lf 133604958691475) (lf 9150666034429723279432) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153058410180837560) (lf 135249057988616) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 82209907429036952849072136) (lf 1116985074618007587) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651826838) (lf 9150404802561591132190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885001) (lf 10805641224) (lf 16711885001) (lf 16711885001)) (node (lf 3449251) (lf 137448483930126) (lf 3449251) (lf 3449251))) (node (node (lf 32437673631771) (lf 1080977167783411747) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292335) (lf 7527082324569524437036) (lf 12819292335) (lf 12819292335)) (node (lf 106390194915959185433296928) (lf 17248206870) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440943) (lf 91269800181786) (lf 3440943) (lf 3440943))) (node (node (lf 270367) (lf 9371900831738748370960) (lf 270367) (lf 270367)) (node (lf 13490512009) (lf 9298113875234985246772) (lf 13490512009) (lf 13490512009)) (node (lf 16577880275) (lf 17249026170) (lf 16577880275) (lf 16577880275)) (node (lf 3342697) (lf 135253218738246) (lf 3342697) (lf 3342697)))) (node (node (node (lf 5033287691) (lf 711654507528044572) (lf 5033287691) (lf 5033287691)) (node (lf 97318524477583) (lf 6862972507520915324956) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832804051) (lf 8043744299713359953998) (lf 14832804051) (lf 14832804051)) (node (lf 1144052860663316666) (lf 6051207673089068548108) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 115459056910483) (lf 954858784151855150) (lf 115459056910483) (lf 115459056910483)) (node (lf 16711622837) (lf 9371900839435329765406) (lf 16711622837) (lf 16711622837)) (node (lf 138003407855771) (lf 88520081440780) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293455) (lf 1107975676205760532) (lf 3293455) (lf 3293455))) (node (node (lf 837756402579759250) (lf 1117010363385823299) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1548473) (lf 9371909854331165917228) (lf 1548473) (lf 1548473)) (node (lf 23757078562) (lf 1157540563290570778) (lf 23757078562) (lf 23757078562)) (node (lf 3211591) (lf 1107970178647932954) (lf 3211591) (lf 3211591))) (node (node (lf 125905692598437) (lf 6862900447727854010392) (lf 125905692598437) (lf 125905692598437)) (node (lf 12249052440094493458444) (lf 9150503894947532996662) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136905641074869) (lf 1157560358258262098) (lf 136905641074869) (lf 136905641074869)) (node (lf 3252619) (lf 108858631077958) (lf 3252619) (lf 3252619)))) (node (node (node (lf 112711552868493) (lf 783713199668355102) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686383) (lf 9371783744745506291740) (lf 16174686383) (lf 16174686383)) (node (lf 135804250415315) (lf 9372026969911710318676) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153060609204125884) (lf 9224119711366920847372) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1252047979033067543) (lf 963870381587218467) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094124085) (lf 7896026211044618059816) (lf 4094124085) (lf 4094124085)) (node (lf 14832853205) (lf 1157560353560641548) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 84672461881366) (lf 3326231) (lf 3326231))) (node (node (lf 121508719730843) (lf 1144050653250650147) (lf 121508719730843) (lf 121508719730843)) (node (lf 13758963845) (lf 9371783754641110941742) (lf 13758963845) (lf 13758963845)) (node (lf 1621361844068098120) (lf 1107975679092113444) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391821) (lf 891802891139465252) (lf 3391821) (lf 3391821))) (node (node (lf 100067236446375) (lf 9371720692151699734552) (lf 100067236446375) (lf 100067236446375)) (node (lf 999913480378695822) (lf 9372026953419035902006) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1684415537923153974) (lf 9224002615577585745928) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3416479)))) (node (node (node (node (lf 1351813) (lf 954842291477438480) (lf 1351813) (lf 1351813)) (node (lf 6789194545579406164104) (lf 9150548914451132366872) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399313) (lf 9298239979323086733370) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 9224065665972369047560) (lf 2039929) (lf 2039929))) (node (node (lf 113811198828687) (lf 774711499381112872) (lf 113811198828687) (lf 113811198828687)) (node (lf 11437260579666835849238) (lf 7379481342685233922078) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 8120901717) (lf 9372081032898448162936) (lf 8120901717) (lf 8120901717)) (node (lf 2105585) (lf 84671925010446) (lf 2105585) (lf 2105585))) (node (node (lf 31337759301641) (lf 1080973869248479299) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228341815) (lf 8855392010868080934952) (lf 4228341815) (lf 4228341815)) (node (lf 17114587355) (lf 108862456250388) (lf 17114587355) (lf 17114587355)) (node (lf 3309861) (lf 1107967979624677398) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572614550765582) (lf 9371720687753653223440) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1035945575865450695) (lf 9150404814656219037748) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1974385) (lf 1318986) (lf 1974385) (lf 1974385)) (node (lf 3539297) (lf 7748524314949199642662) (lf 3539297) (lf 3539297)))) (node (node (node (lf 110511187435657) (lf 927825091356811288) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611185293) (lf 8855148809891132719132) (lf 11611185293) (lf 11611185293)) (node (lf 981902380739747986) (lf 9372081006510169096264) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 68727731871803) (lf 9224263824355973709832) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 114908697059469) (lf 819749694678155308) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639543) (lf 9297996769550045495326) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 74771757015048) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 1098956382189207566) (lf 3383707) (lf 3383707))) (node (node (lf 50031738740763) (lf 1135020364117164067) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325167) (lf 9297969755648862617644) (lf 17114325167) (lf 17114325167)) (node (lf 2105567) (lf 88520753217558) (lf 2105567) (lf 2105567)) (node (lf 3424567) (lf 9224119719063502241818) (lf 3424567) (lf 3424567))) (node (node (lf 1319071) (lf 9298275985030361579536) (lf 1319071) (lf 1319071)) (node (lf 50033081294923) (lf 9371927873127721943092) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727597867061) (lf 108862456528966) (lf 68727597867061) (lf 68727597867061)) (node (lf 3162479) (lf 16375513162) (lf 3162479) (lf 3162479)))) (node (node (node (lf 24740957921293) (lf 819740897712562204) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015105872015) (lf 8855247889082935050268) (lf 105015105872015) (lf 105015105872015)) (node (lf 16443482325) (lf 9371909873022863589454) (lf 16443482325) (lf 16443482325)) (node (lf 8389615733) (lf 6125012663782550487052) (lf 8389615733) (lf 8389615733))) (node (node (lf 46732801187861) (lf 1080959575597277230) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 9150566932148176764958) (lf 1531963) (lf 1531963)) (node (lf 1126021967399051418) (lf 738678858970333196) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3457297) (lf 91266444738580) (lf 3457297) (lf 3457297))) (node (node (lf 981886983952621714) (lf 1144031961552699459) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515697) (lf 9298239971626505338924) (lf 1515697) (lf 1515697)) (node (lf 16242229476) (lf 1157562553523453978) (lf 16242229476) (lf 16242229476)) (node (lf 3342663) (lf 1125984577426096154) (lf 3342663) (lf 3342663))) (node (node (lf 1026915284316102788) (lf 8855148807692109463576) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1695823) (lf 9150512902146787754038) (lf 1695823) (lf 1695823)) (node (lf 9298276040563618513108) (lf 141303753916520) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3408249) (lf 115455700910154) (lf 3408249) (lf 3408249)))) (node (node (node (lf 112711552966797) (lf 819741998096760862) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879653521) (lf 9371900838335818137628) (lf 11879653521) (lf 11879653521)) (node (lf 135804653068499) (lf 9298140915524447191126) (lf 135804653068499) (lf 135804653068499)) (node (lf 8523833407) (lf 9396092940) (lf 8523833407) (lf 8523833407))) (node (node (lf 118207768879251) (lf 1116992771199516707) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074925) (lf 9371765736944066543656) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 141296773791758) (lf 14832804045) (lf 14832804045)) (node (lf 3490073) (lf 738672809240461334) (lf 3490073) (lf 3490073))) (node (node (lf 8117414157133615939724) (lf 6420151563962208682000) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15369674957) (lf 7896134300734210031662) (lf 15369674957) (lf 15369674957)) (node (lf 8389533773) (lf 11140382753) (lf 8389533773) (lf 8389533773)) (node (lf 3195219) (lf 945846087204814884) (lf 3195219) (lf 3195219))) (node (node (lf 126456052433063) (lf 7896017195049270280216) (lf 126456052433063) (lf 126456052433063)) (node (lf 5436465225) (lf 8855337977568157040698) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672215) (lf 738665108095533064) (lf 140204444672215) (lf 140204444672215)) (lf 3359103)))) (node (node (node (node (lf 40134926016521) (lf 1116971880478433296) (lf 40134926016521) (lf 40134926016521)) (node (lf 828759099802173576) (lf 9150666008041444212760) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12470404365078758056002) (lf 9150512912042392404040) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 113643749955258445950943288) (lf 91268592222216) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 113261375897743) (lf 900812289283219496) (lf 113261375897743) (lf 113261375897743)) (node (lf 135802102669479) (lf 7527082316872943042590) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901657) (lf 141304022384673) (lf 8120901657) (lf 8120901657)) (node (lf 3227907) (lf 738668409180684302) (lf 3227907) (lf 3227907))) (node (node (lf 84628054252200188107194376) (lf 927853678659469347) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228309023) (lf 8855419032465845207080) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 141301337702420) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 1125982378402840598) (lf 3227943) (lf 3227943))) (node (node (lf 105014031999119) (lf 7527082309176361648144) (lf 105014031999119) (lf 105014031999119)) (node (lf 126458200178887) (lf 7822338320538517733428) (lf 126458200178887) (lf 126458200178887)) (node (lf 7583965233) (lf 17248698450) (lf 7583965233) (lf 7583965233)) (node (lf 3260771) (lf 1098969576328740902) (lf 3260771) (lf 3260771)))) (node (node (node (lf 900803498022609028) (lf 981868287690825752) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 846773498580074636) (lf 6862945485923151052828) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1744981) (lf 8855419052257054507084) (lf 1744981) (lf 1744981)) (node (lf 1702429936633724986) (lf 1107960283043282952) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 114910844559497) (lf 963864884029186092) (lf 114910844559497) (lf 114910844559497)) (node (lf 8120639529) (lf 8043681222930297585694) (lf 8120639529) (lf 8120639529)) (node (lf 50033349713947) (lf 1157540562082611208) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 738675003700232212) (lf 3326217) (lf 3326217))) (node (node (lf 87421711769747) (lf 981901273039798307) (lf 87421711769747) (lf 87421711769747)) (node (lf 499761) (lf 7600977387255553949740) (lf 499761) (lf 499761)) (node (lf 2105565) (lf 1157562553255018518) (lf 2105565) (lf 2105565)) (node (lf 3375425) (lf 10335617050) (lf 3375425) (lf 3375425))) (node (node (lf 303139) (lf 6198808653873847435288) (lf 303139) (lf 303139)) (node (lf 12175202411205714526218) (lf 9372080995515052818484) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1675405039931916340) (lf 1157562556476244038) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3285391) (lf 134154512400466) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9887652997286160605194) (lf 981870486714081308) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3288719377) (lf 8043600157037493141532) (lf 3288719377) (lf 3288719377)) (node (lf 65427317907539) (lf 9371927887421373104206) (lf 65427317907539) (lf 65427317907539)) (node (lf 8389566525) (lf 9076491715581447454732) (lf 8389566525) (lf 8389566525))) (node (node (lf 1243039680132513813) (lf 927840484519739427) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1414197357364863002) (lf 9372026940224896368670) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 6241869901) (lf 17248124940) (lf 6241869901) (lf 6241869901)) (node (lf 3277077) (lf 851988) (lf 3277077) (lf 3277077))) (node (node (lf 51129237069845) (lf 1144034160575987747) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105521) (lf 9372080991117006307372) (lf 2105521) (lf 2105521)) (node (lf 16577781959) (lf 11007172644) (lf 16577781959) (lf 16577781959)) (node (lf 3490121) (lf 7748380198661611896868) (lf 3490121) (lf 3490121))) (node (node (lf 30239724216359) (lf 6641584554839210524696) (lf 30239724216359) (lf 30239724216359)) (node (lf 6375989319) (lf 8043744286519220420662) (lf 6375989319) (lf 6375989319)) (node (lf 9298262528114529304756) (lf 1157562559563251828) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3506553) (lf 134148204068938) (lf 3506553) (lf 3506553)))) (node (node (node (lf 918828892453707908) (lf 954849988058832926) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64324987297813) (lf 9298140883638609985564) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164759) (lf 9372026971011221946454) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153061709118619838) (lf 891789696999931916) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 100615985488019) (lf 1144014369366499382) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107757) (lf 8855274917277769089064) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 17248141326) (lf 14832738461) (lf 14832738461)) (node (lf 3391773) (lf 747680008495218710) (lf 3391773) (lf 3391773))) (node (node (lf 34636696870935) (lf 5829873768000938803216) (lf 34636696870935) (lf 34636696870935)) (node (lf 116561924391044) (lf 9298086850338686091310) (lf 116561924391044) (lf 116561924391044)) (node (lf 200119438671948) (lf 891803996489564198) (lf 200119438671948) (lf 200119438671948)) (node (lf 3342675) (lf 1125990074983989284) (lf 3342675) (lf 3342675))) (node (node (lf 57727112241161) (lf 7600878297068635340824) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965257) (lf 9150512904345811009594) (lf 7583965257) (lf 7583965257)) (node (lf 140204310421719) (lf 74773770174472) (lf 140204310421719) (lf 140204310421719)) (lf 684626310546522128))))) (node (node (node (node (node (lf 1204357) (lf 756683904920084496) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678565896) (lf 9371765728147973521432) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027448521) (lf 9298122885732774887482) (lf 14027448521) (lf 14027448521)) (node (lf 135805189939383) (lf 9224047651573859532808) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 43433863553039) (lf 1080950779503992862) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 7895963155152276619294) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8191327264458147414166) (lf 9298239996915272777818) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056895) (lf 1125976880844455948) (lf 1056895) (lf 1056895))) (node (node (lf 963857191877664914) (lf 1080966172666970147) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16980091067) (lf 8855355982071061905448) (lf 16980091067) (lf 16980091067)) (node (lf 8523604059) (lf 141296774479886) (lf 8523604059) (lf 8523604059)) (node (lf 3408159) (lf 134150485868566) (lf 3408159) (lf 3408159))) (node (node (lf 34636696838159) (lf 6715326490739862650896) (lf 34636696838159) (lf 34636696838159)) (node (lf 1468216364308684866) (lf 8855419035764380090414) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 8523751471) (lf 91270270484518) (lf 8523751471) (lf 8523751471)) (node (lf 3318163) (lf 11140677670) (lf 3318163) (lf 3318163)))) (node (node (node (lf 84122371432581) (lf 783709901133471768) (lf 84122371432581) (lf 84122371432581)) (node (lf 1523884) (lf 6346391615862070296604) (lf 1523884) (lf 1523884)) (node (lf 118211795902611) (lf 9371909869724328706120) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153058410315284664) (lf 115457848393736) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 26939175854089) (lf 963862685005709347) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107989974287311014) (lf 7600878300367170224158) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368585) (lf 1157507576733286408) (lf 14564368585) (lf 14564368585)) (node (lf 3326211) (lf 9530310670) (lf 3326211) (lf 3326211))) (node (node (lf 972878685320454280) (lf 1135019264605519907) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325103) (lf 9372026945722454507560) (lf 12819325103) (lf 12819325103)) (node (lf 761945) (lf 1157515274254319638) (lf 761945) (lf 761945)) (node (lf 3457321) (lf 7748371185964799000602) (lf 3457321) (lf 3457321))) (node (node (lf 8191210140627843104910) (lf 7600959357463881646096) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12101532535098593320968) (lf 8855364995867386429492) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16846332147) (lf 16510099574) (lf 16846332147) (lf 16846332147)) (node (lf 3228009) (lf 115462009143366) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1812045835) (lf 1134990677303123992) (lf 1812045835) (lf 1812045835)) (node (lf 11142112670088899641358) (lf 7822194192156302082076) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12544308438262711230484) (lf 9372026965513663807564) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 138005018534075) (lf 693631310173995020) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10403111059) (lf 1135001672419401772) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 9150512888952648220702) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439131) (lf 1157560353292206088) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211535) (lf 90164919828500) (lf 3211535) (lf 3211535))) (node (node (lf 120407194820755) (lf 1080981565829988387) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564849) (lf 9150539918246993887276) (lf 1564849) (lf 1564849)) (node (lf 2105553) (lf 17248239642) (lf 2105553) (lf 2105553)) (node (lf 3522881) (lf 945840589646675994) (lf 3522881) (lf 3522881))) (node (node (lf 1315079681447600162) (lf 8043483061248158040088) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 6241755211) (lf 8855337975369133785142) (lf 6241755211) (lf 6241755211)) (node (lf 139104933028053) (lf 141303753916490) (lf 139104933028053) (lf 139104933028053)) (node (lf 3309941) (lf 16778215528) (lf 3309941) (lf 3309941)))) (node (node (node (lf 112709673787525) (lf 1134992876326379548) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702701) (lf 8855274910680699322396) (lf 11879702701) (lf 11879702701)) (node (lf 65427317907479) (lf 8855419056655101018196) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153060609606975676) (lf 7305658327697637818380) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 47832447049751) (lf 1135006070465912884) (lf 47832447049751) (lf 47832447049751)) (node (lf 16845856923) (lf 8855220874082240544808) (lf 16845856923) (lf 16845856923)) (node (lf 6241820701) (lf 141296640262156) (lf 6241820701) (lf 6241820701)) (node (lf 3227927) (lf 134148203823124) (lf 3227927) (lf 3227927))) (node (node (lf 85837127663781805736280076) (lf 1144046255204073507) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 680003) (lf 9371765740242601426990) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 141298250874916) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260747) (lf 134151425392676) (lf 3260747) (lf 3260747))) (node (node (lf 127005338443943) (lf 6641602569237720039448) (lf 127005338443943) (lf 127005338443943)) (node (lf 999913480378695822) (lf 9298140897932261146678) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 66528440148023) (lf 7305541231908302716936) (lf 66528440148023) (lf 66528440148023)) (node (lf 3277179) (lf 1126035154961088586) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 1122437) (lf 900799095143424016) (lf 1122437) (lf 1122437)) (node (lf 97318121824393) (lf 8043708241229526974488) (lf 97318121824393) (lf 97318121824393)) (node (lf 16174948557) (lf 9298140900131284402234) (lf 16174948557) (lf 16174948557)) (node (lf 9150697582724241866934) (lf 7748326140072920563720) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9961593105864873598986) (lf 1134993975837745182) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1098981675520925860) (lf 8043555122140730982430) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901719) (lf 9298276037806919712880) (lf 8120901719) (lf 8120901719)) (node (lf 2105599) (lf 675618014397382670) (lf 2105599) (lf 2105599))) (node (node (lf 1253401) (lf 927851479636181027) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 9150512894450206359592) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 141298384551956) (lf 8523603999) (lf 8523603999)) (node (lf 3195173) (lf 945838390623420438) (lf 3195173) (lf 3195173))) (node (node (lf 86441664234464075638292494) (lf 9371657637358869921808) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 127007486189767) (lf 9372062977818008420398) (lf 127007486189767) (lf 127007486189767)) (node (lf 201219084517422) (lf 1157562554328760358) (lf 201219084517422) (lf 201219084517422)) (node (lf 3473761) (lf 135251071254566) (lf 3473761) (lf 3473761)))) (node (node (node (lf 110511187370117) (lf 837753097467224088) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068316686594672459788) (lf 7822131141761518780444) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 133605361377491) (lf 9298239987019668127816) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056315) (lf 137448081276936) (lf 2056315) (lf 2056315))) (node (node (lf 82209907429036952849055752) (lf 1116985074618228776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1107989974220062870) (lf 9371765731446508404766) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564270233) (lf 17248092168) (lf 14564270233) (lf 14564270233)) (node (lf 3482023) (lf 891790796511559694) (lf 3482023) (lf 3482023))) (node (node (lf 50029859676187) (lf 1080977167783411779) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 7822230229749414133804) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 1157533965952270358) (lf 1827037) (lf 1827037)) (node (lf 3391797) (lf 7305658335394219212826) (lf 3391797) (lf 3391797))) (node (node (lf 270365) (lf 9371909838938003128336) (lf 270365) (lf 270365)) (node (lf 14027399305) (lf 8043744285419708792884) (lf 14027399305) (lf 14027399305)) (node (lf 16846315731) (lf 108862456283206) (lf 16846315731) (lf 16846315731)) (node (lf 3178861) (lf 137452242026566) (lf 3178861) (lf 3178861)))) (node (node (node (lf 5033385995) (lf 756690503801831452) (lf 5033385995) (lf 5033385995)) (node (lf 12819226791) (lf 6862999529118679597084) (lf 12819226791) (lf 12819226791)) (node (lf 134705007206611) (lf 8855401038958056620110) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135045111048782010) (lf 82472767504396) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 29139004497941) (lf 963865983540641827) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416524441) (lf 8043744273325080887326) (lf 12416524441) (lf 12416524441)) (node (lf 1126021967399051474) (lf 141296639574028) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3375377) (lf 11140382740) (lf 3375377) (lf 3375377))) (node (node (lf 981871590655615122) (lf 1135024762163740707) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1548465) (lf 8855419034664868462636) (lf 1548465) (lf 1548465)) (node (lf 1892581) (lf 141297579786266) (lf 1892581) (lf 1892581)) (node (lf 3227975) (lf 1125984577425850394) (lf 3227975) (lf 3227975))) (node (node (lf 125905424130181) (lf 7600770210677578252312) (lf 125905424130181) (lf 125905424130181)) (node (lf 14027432077) (lf 9371864823832450269238) (lf 14027432077) (lf 14027432077)) (node (lf 139104664461525) (lf 1157562557281550418) (lf 139104664461525) (lf 139104664461525)) (node (lf 3277175) (lf 1098987168514785350) (lf 3277175) (lf 3277175)))) (node (node (node (lf 95118293049477) (lf 783713201077731358) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686313) (lf 9371846795140289593372) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748119) (lf 9372081013107238862932) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089087) (lf 108861046964236) (lf 2089087) (lf 2089087))) (node (node (lf 1252047979033116695) (lf 963870381587324982) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094124077) (lf 8043600163634562908200) (lf 4094124077) (lf 4094124077)) (node (lf 14832853197) (lf 1125988426924900364) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 693636812966674454) (lf 3408153) (lf 3408153))) (node (node (lf 846764701413228684) (lf 1144050653250650179) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15369674953) (lf 7600959373956556062766) (lf 15369674953) (lf 15369674953)) (node (lf 1621361844068098088) (lf 1157560355171254308) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3457357) (lf 7748524313849688014884) (lf 3457357) (lf 3457357))) (node (node (lf 1035927981531660455) (lf 7379481339386699038744) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 122059683840142) (lf 9298276005921082507318) (lf 122059683840142) (lf 122059683840142)) (node (lf 1684412239320891446) (lf 78074452492296) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3441021)))) (node (node (node (node (lf 1122313) (lf 963849490866135056) (lf 1122313) (lf 1122313)) (node (lf 828759099802173604) (lf 9298122867041077215256) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16174948497) (lf 9372026955618059157562) (lf 16174948497) (lf 16174948497)) (node (lf 66528440393833) (lf 90169080578056) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 95668115996815) (lf 783718698635870248) (lf 95668115996815) (lf 95668115996815)) (node (lf 11437512781245968597014) (lf 7600842271570151194654) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 5973385241) (lf 10805583892) (lf 5973385241) (lf 5973385241)) (node (lf 3162371) (lf 7305604285601620901902) (lf 3162371) (lf 3162371))) (node (node (lf 48929945346057) (lf 1117002666804314179) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341807) (lf 8855401018067335692328) (lf 4228341807) (lf 4228341807)) (node (lf 14967070879) (lf 141300532297748) (lf 14967070879) (lf 14967070879)) (node (lf 3326245) (lf 1125982378402594838) (lf 3326245) (lf 3326245))) (node (node (lf 87421577519247) (lf 6715398548333900709904) (lf 87421577519247) (lf 87421577519247)) (node (lf 117661570236615) (lf 9371765743541136310324) (lf 117661570236615) (lf 117661570236615)) (node (lf 925801) (lf 1056842) (lf 925801) (lf 925801)) (node (lf 3162467) (lf 9224263840848648126502) (lf 3162467) (lf 3162467)))) (node (node (node (lf 110512261177481) (lf 927825091357073432) (lf 110512261177481) (lf 110512261177481)) (node (lf 12684992653) (lf 9150296715071022415900) (lf 12684992653) (lf 12684992653)) (node (lf 1089988771796639890) (lf 8855365009061525962828) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69827243499579) (lf 945830694042025992) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 97316511015049) (lf 918828887084204067) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825639449) (lf 9371783745845017919518) (lf 3825639449) (lf 3825639449)) (node (lf 52232909905995) (lf 88519813447688) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178761) (lf 1107963581578166286) (lf 3178761) (lf 3178761))) (node (node (lf 50031738707979) (lf 1135020364117164099) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325151) (lf 9371765739143089799212) (lf 17114325151) (lf 17114325151)) (node (lf 1826977) (lf 141297311350806) (lf 1826977) (lf 1826977)) (node (lf 3391803) (lf 108861986488346) (lf 3391803) (lf 3391803))) (node (node (lf 1319069) (lf 9372062961325334003728) (lf 1319069) (lf 1319069)) (node (lf 50033081278475) (lf 9150666023434607001652) (lf 50033081278475) (lf 50033081278475)) (node (lf 66528305913909) (lf 141300532576326) (lf 66528305913909) (lf 66528305913909)) (node (lf 3211631) (lf 16509747274) (lf 3211631) (lf 3211631)))) (node (node (node (lf 42333143965709) (lf 900805692213452828) (lf 42333143965709) (lf 42333143965709)) (node (lf 855780697969049742) (lf 9371756723147742019612) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1098999269854716114) (lf 8855419053356566134862) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8389615709) (lf 84671790792716) (lf 8389615709) (lf 8389615709))) (node (node (lf 1243022086335823893) (lf 1116988373153112110) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1414164371881811994) (lf 9298140884738121613342) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 1126020867820241050) (lf 1157515273583230988) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3490065) (lf 13288128532) (lf 3490065) (lf 3490065))) (node (node (lf 1286173) (lf 1080983764853276707) (lf 1286173) (lf 1286173)) (node (lf 1515681) (lf 9372026947921477763116) (lf 1515681) (lf 1515681)) (node (lf 2007269) (lf 747687708901818404) (lf 2007269) (lf 2007269)) (node (lf 3375433) (lf 91270471270436) (lf 3375433) (lf 3375433))) (node (node (lf 1026919682362613892) (lf 9371657641756916432920) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5302214727) (lf 9371873831031705026614) (lf 5302214727) (lf 5302214727)) (node (lf 9298276040563618513076) (lf 137449758998632) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3424633) (lf 1098993765584617546) (lf 3424633) (lf 3424633)))) (node (node (node (lf 774704907479523460) (lf 837756396606275614) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16174686377) (lf 8043744272225569259548) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631447) (lf 9371927891819419615318) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800671) (lf 134149814779916) (lf 8523800671) (lf 8523800671))) (node (node (lf 100615985504407) (lf 1116992771199623222) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074909) (lf 7379535391378320605224) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 1157507577135939598) (lf 16980353237) (lf 16980353237)) (node (lf 3195163) (lf 9224110709665224228886) (lf 3195163) (lf 3195163))) (node (node (lf 990895282853224588) (lf 7895891089861657165840) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14295867525) (lf 8043708253324154880046) (lf 14295867525) (lf 14295867525)) (node (lf 8389533741) (lf 11141390374) (lf 8389533741) (lf 8389533741)) (node (lf 3227987) (lf 90166933405732) (lf 3227987) (lf 3227987))) (node (node (lf 1384489) (lf 8855247886883911794712) (lf 1384489) (lf 1384489)) (node (lf 5436448841) (lf 9150485882748046737466) (lf 5436448841) (lf 5436448841)) (node (lf 140204444672183) (lf 747672307484491784) (lf 140204444672183) (lf 140204444672183)) (lf 3383707)))) (node (node (node (node (lf 40134926082057) (lf 1116971880478695440) (lf 40134926082057) (lf 40134926082057)) (node (lf 828759099802157192) (lf 9372026936926361485336) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1522263958689046594) (lf 9298086864632337252424) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 113643749955258445950812216) (lf 747672309900558344) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1187857) (lf 918826688061136936) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 8043591150937750011934) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384981) (lf 725156514947497992) (lf 14564384981) (lf 14564384981)) (node (lf 3252619) (lf 91268994875406) (lf 3252619) (lf 3252619))) (node (node (lf 828750302635278472) (lf 981896874993221667) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228243487) (lf 9150566937645734903848) (lf 4228243487) (lf 4228243487)) (node (lf 17114587343) (lf 17247830036) (lf 17114587343) (lf 17114587343)) (node (lf 3260711) (lf 6125057707475405668378) (lf 3260711) (lf 3260711))) (node (node (lf 122606218043535) (lf 8855247882485865283600) (lf 122606218043535) (lf 122606218043535)) (node (lf 1646665) (lf 8043699249423435006004) (lf 1646665) (lf 1646665)) (node (lf 17181843664) (lf 1319016) (lf 17181843664) (lf 17181843664)) (node (lf 3309923) (lf 1107976775717699622) (lf 3309923) (lf 3309923)))) (node (node (node (lf 900812294115631236) (lf 1080947480969109528) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1433647) (lf 8043537106642709839900) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 9150566957436944203852) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204713140443) (lf 1125974681821200392) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 6493974569610265067656) (lf 1080958476085461027) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639513) (lf 9371846796239801221150) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694811) (lf 88519813693448) (lf 67626072694811) (lf 67626072694811)) (node (lf 3178765) (lf 10334978068) (lf 3178765) (lf 3178765))) (node (node (lf 102814874558611) (lf 1080980466318344259) (lf 102814874558611) (lf 102814874558611)) (node (lf 466993) (lf 8043699245025388494892) (lf 466993) (lf 466993)) (node (lf 1810593) (lf 738678859909857306) (lf 1810593) (lf 1810593)) (node (lf 3408193) (lf 134150754304026) (lf 3408193) (lf 3408193))) (node (node (lf 319523) (lf 6346382606463792283672) (lf 319523) (lf 319523)) (node (lf 12175256454401242972170) (lf 7896044233139708969014) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1675407238955171892) (lf 115459526115402) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3309935) (lf 135254024044626) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9887797121270329483274) (lf 1080949679992365084) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288702993) (lf 9371765730346996776988) (lf 3288702993) (lf 3288702993)) (node (lf 52232641470487) (lf 9150666037728258162766) (lf 52232641470487) (lf 52232641470487)) (node (lf 114852675792889672658288700) (lf 90169349013516) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237015) (lf 954862082686738484) (lf 1237015) (lf 1237015)) (node (lf 12685107355) (lf 9372080983420424912926) (lf 12685107355) (lf 12685107355)) (node (lf 8389369947) (lf 88520081883148) (lf 8389369947) (lf 8389369947)) (node (lf 3293461) (lf 16509747220) (lf 3293461) (lf 3293461))) (node (node (lf 33537051025421) (lf 1117024657037197347) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105505) (lf 7600869301964008489006) (lf 2105505) (lf 2105505)) (node (lf 16577781927) (lf 11006910500) (lf 16577781927) (lf 16577781927)) (node (lf 3539273) (lf 108862657576996) (lf 3539273) (lf 3539273))) (node (node (lf 1324083581899038754) (lf 6715371531134182948888) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 5302181903) (lf 8855401025763917086774) (lf 5302181903) (lf 5302181903)) (node (lf 9298276040562678857908) (lf 1126035157578367094) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3539321) (lf 135247849914442) (lf 3539321) (lf 3539321)))) (node (node (node (lf 7527046286980976582788) (lf 963857187447529502) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 93091568025198314593222676) (lf 9371927859933582409756) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804653068487) (lf 9298276023513268551766) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099733975230) (lf 945832893065281548) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118208171532435) (lf 927843783054671907) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107741) (lf 9150422822457658785832) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 891801246435426318) (lf 16980353181) (lf 16980353181)) (node (lf 3473693) (lf 108861718052886) (lf 3473693) (lf 3473693))) (node (node (lf 52228882915351) (lf 6641530507245635469328) (lf 52228882915351) (lf 52228882915351)) (node (lf 125358017413252) (lf 9371873826633658515502) (lf 125358017413252) (lf 125358017413252)) (node (lf 200119438671916) (lf 1157533967026012198) (lf 200119438671916) (lf 200119438671916)) (node (lf 3391829) (lf 9224317882944665042980) (lf 3391829) (lf 3391829))) (node (node (lf 57727112224777) (lf 7896026202248525037592) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436416017) (lf 9298086856935755857978) (lf 5436416017) (lf 5436416017)) (node (lf 135805995245751) (lf 6051207670890045292552) (lf 135805995245751) (lf 135805995245751)) (lf 684626312694005776))))))
set_option maxRecDepth 524288 in
private def p32556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x431e347869517da1a445f990d90d1e1a545f6869317e243342b38af5006e268c01c8a0721be4374870836906d6438c8638b3700aa42f452f50c78d1e1a545f6869317e2159c57a869106ba0d4c11e90c70392177a871c6910d1e2fcc3498bf117b616cc34a8bed06ba0d4c67585770bbe2cdc0e4823ca1c31a3c34a8bed08021a4c5f8849d03621a445f98051015e1b4436986d50d561ab435786fd0de21d0c3c7811b21b6297c03a8be4a1b7037c348868f17e61a1429a835f069613ac17f852d02ce0d040c58129034a2aba866d0cd21b64382866c68f0d262fc42a1835f06b20afc86f90cca1c33304347869317e22f6c24a869117e616cc34286230fb61abc39387d70d5a1b4c34a8bed0aea2f3c2bb8b3706ba0d4c86e90d7047a0dac0e08dd3040e177c0e48af4a1af014403689a30366435a86fc2bd057e2bd401c8a06a1bb098c1328af5006e268a86dc68f0d2a2fb43488bf306d243662ba8bcea1af100405750d589823702869c7d521a31fb43f550cfa196268c00c90cd824e281a865c54706be0d7403680c4a19316d46d250c78d221a3c5f9869317e22f6c2d98da4a18b072414250c3806200225f4cdc31bb21a3c29e8535099e372c25d8be89a47348c30b8d1ea18341b43ea50bf8fc21e5a85ec53d06be0d4c0bb50bb86a60d2c57782e8a0b716bc82d50b986ca01341de50b787ae36f261fc6950d2630fc2ba8c84a16b065c0a750b380461c6435bc7e10d6d42c681c81e2a15f018c0bb505b8d221a3c32484cd15dd1c8e391905b071142b623d839ca157032c00450a984fa071a853c68f0a3e152a852c68b091e140c29650a3869614d40d3413f827e00223fac1b702e51e2629686790fea1e22850c30b036e05040b9509b836e13cc84d509fa11a134284ec5a70aa9426e289854aa133129c22b50978a26424c84345a38d2a104c2d150958d2a168a849c4ed09de0e0a848c73f0681423e2cb8590a10f101c843854aa11b10d421b85af09a92a568468087010a2a52846cab901062dba845c1c9043d42262d2860aa10f0eac1f3460d8c1a154c30850858b561822841c6b30f291e4635687d68e5714b437e87ed0f1508be1a0822f0e7e1fb439546b18d621e4429647f58fee1fd237bc6f70dcb1f8c3724f7f9efe12f47be5081895a18aa37cc7cd0df141fe20c80cc99af09bc18481c919ae33541b04d719ae235cc1b0507d837241d42a183608e631f64398507b8b56155283cc1c906120a1a08fc1b9023d41de0da81b9139504960dc84af024941d60dc8124834306d419481a08d8f1b1c3f1876297af2f5c38d50738eca1dda838c71d20df1f34364445f88be116c29643cd876a0f32836c7ed0df941ae3bb90698f9a1f92833c23500ed41962ac85548f5f1f843d75063a072077a57fc71f0dd31ef43744afd86ba0d4c00a801304792bde34a869315fe2bdc2b28afca05b16b481647538f0e1d4a830c04f2031417e8118718a0971a54349904a8d531aa4391505d8e460e2c82dc6a90ea941661b38feaa0af05ec09d808f0dee41563f186c6a0a70d8c1ec9018a0a31d4c3c387208d431a84002504f801e0022826c6950d2615a42b58beaa0770d9c81d504b8ad215ac63c50498192002281dc4611fd70e2c211874d17af1f8c3ba47658f9a1d92577c6910d1e3fac32686490aa6169c2d585af15dd1a5e34b800495df36741b381bf0f3a2bbc1b386930d1e36a45b384230bce17a46454aef86ce0d2c0ed8359054e36a4577841f1b4a110c6894b679b3212f46a34aef8d2a1a443478aef2076178c5f68bd717e616245b3822117cb15dc59b4aef88b2151c29a83e507360eb46a381db06b20d7410e8be51b8a374c66284bd03fa2bba5f2c69320922f9425e8d98a0931a3c30b85e31b8612f45f447178d521c5a7f5c53d0a6a3fac268442186ce1082823c047200d41161ac83530511402e002900b038d1b6e3f086daa08707dc0ea4139808e056409c4bd38b16161c5e95037837e40da3bdc7870ef541061448bbc8f3b1e742a6503f8a9a10843cec79d0ef31ef43bc469b8e9a1a6c81ec7990a9940ee34a86930d1e2fc45f5858517a940e62a6871b0fc61e6281bc24503c540ae349868f06ce23dc47e88ef0bc637327f5d02b1fd540d60fd81e0a0630f5c6dd4feb9b320d946a384b5037e40c480a8d471b32013c1b28feb078240ce1ea839ca063013c1b284b5086240541df83c919ba40be0098008a05b1a4c347835906961824305847d054940ae6a38d99009e153c25a81bf2056407c1e18013070610ac004502b9b32013c1b28cdd07921a7a814c0d31a41409e0ac80dca04b1e742a650238fc21c32810c7e10d7d407e1b2869e8d3b1f3434e501d8162026a5c7c5e9171d406e2f38c62a03340541e047698f0e1da234fc3bf0eca1a7c80bc69d000940567fd8764a0273ff43b150118d261a3c23c8608a01f0d942a6500d83c64006800871a8d4b15343cf86a38d4a1a8c002500b8e1a1f8434b5009809e08b41e4900782b20182802c38b20071d34800c69b0d331a640024fff8a9a0e2c3cc8ffd8fc61d327fdc69f1ff31e6c2a64b5f8d261a445af8b7b0b6a2df27fbcc5d0b0e315a7fac47b08753fce2bc857b190d3fc63e6879a9fdf1f8c38d4fed86c60d946d84feb9a8e36646c98365009e0f5c1e04fe9837e078a20ec3670839) (ReplayFast.packedGroup 6 0x34e4244825c840314d41af834b0402069209ec53d06be0d4c09e81728403037c05481db0d1e1a4c34a8c91221a287c15f849d0d22324c342853d06be0d4c1a58a5702e616c4540861f09d60bfc3e987d50d6a1aac39987eb0532197c18a862f05d2305a054c6950d1e1a4c6488013015200241008add01fa03fc88742018d221a3c34a8c9306a602a40098009018e14f41af817315020bfc8868a1f14ae16c406f869319220afc24e81b10d0a0d741ac834b19ee1aac377873f0faa046c311861f002e178410e82a7164e1b44100910299ef1a44347869519260d4c05480130012031c29e835f02e62a0417f84eb221a287c52b85b1019206c402886850a6a1bf43f581670cbe04bc31784d31911295e348868f0d2a324c3498c910a8614f41af835906a60324063828908ae05cc5dd8c6d14ae16d469040a980261a3c34a910d143e0d641a980a9001233dc6948289055b1a5434986910d1e150c29a83590696156415682a50baa1b440728c7d084e121c87a84889a531a5434986910d1e2eec6948559055a175a694c6910d1e1a5464986932192324267bc68f0d2a1a4464986931922435c5dd85b51b4a4434054868f0d2a287c86b86930d220ab4662c5570bad0ab634a868f0a8614d41ac834b0b4a16a41568489222509760728c7c8487362c6b581f9198909066369029177502a61ae834b0482095c34786930d2a32448868a1f057e12740d8805106ba0d640408243002e002c058811b136600ec37886ad042e1b4c11a80a904be2d5a121cca71a521a54347835d06b234dc10e911a848334a434786930d2a32448868a1f057e06c4028869119261a145c582450486090467b825d2232070411a8b5705fa08ba88dc1fd164d0976040868f0d261a54648910d143e0afc24e81b100a2005c058811b13661bc412e86ad0da602a288ccca71a521a54347835d06b2085469381f9164d445e0d8811d015e445637887d90da5444e63e80e50da14436884910d22231a543478693192203d4079910f98fa1b4430685e71b514436004910b8a860d7c1ac800b024d44261af83590a86048a395c1af025e14243958166a20f1e4c37a50ed8ad243b2882cdb707ae370a881c31d068143c617f8168960b1a543478b050aca43c2582c6950d1e2c14618510186ba0d6484550c78ace431a87fc08521fb14b405586af0f1d1e1637887d90f191abe35786d48d671acc3c250fb87ae318a87cc7f70e091f2e3f187caa1ef06f46b050e58a8614d424490e51b5143d6349868f0aba182a879c6930d1e0d641a582a5054e16942ae84830c1143ae1ae835300f208f2872c6950d261a3c87550db8d2a1a4434790db21ca324a878c56b164d43be2ac81d6960b159c58250ed803a3302511ca230bce2862875d0e70aea3244874c5e718f9439e34986910d1e32542f38c82a1cb15e45ae50db8d2a1a3c86d50e18d2a1a4c3478c91143e2c9c618856b003e330286dc5750af62d5a86cc5e71a7140a62da9028a1af0d641a98284a1971acc36c50c780323302862c5651b41311e3478695188e2fc62cb8da097db1a443478d7b0caa36b45f4c64b17cb0b9c57747978f2e15325edc6fd0fda1bba5e7c35906a60a3a5e5c00b04792e5e31183a70eb71f6c2efc7c10eb517662ef85510bb1295e06980d114ad2cde008800895eb0054557c00f043d297e1ae8359042e08744d1c00d00111b4634a86910d1e2fcc5f686d117c91ca60e0828e8da31a3c34a8bed0d222fcc86c868f0d262fc45578a07057e06c48638bcb09321a545f683fd166e1ca4028807500da297c4d1826521ae1b4436986d50d561ab435786fd0de21d0c3c790db02351ca659b868f0d262fc43488bf3179e16d45cb8aaf140e0afc34a8bed218e2f2c2b2849907fa0d741a9823d038207241d38af50ebe098c10386b30e512f3e347869317e22abc50382bf0d2a2fb48638bcb0aca12641fe869117e61a1431185750fb62f3c357875b074e2cde3478aaf140e431c5e580170036432c4d14aaf955e2cdc5ed85430a7a0d7c1ac845702462bf48244b378d1e1a545f6869117ca2fca557c68f0d2a2fb43488bf30d262fc48638bcb0aca15d45e78577166e16c45ed849906b20d4c228855721c20144036807517d2268c52f85a7155e175c15e90c515e94386347869517da1a4c5f890c71796159468f869117e615dc59b85430a7a0d7c1ae835906a608f4673817714be05646a790e1140e049c09190e3818e413a870c1c10d1e1a545f6869317e2431c5e5856509321a1415f80cf0c462e5c3ed81c90d5e2bd43938263003e081a5edc68f0d2a2fb43498bf1218e2f2c2b2869117e62f6c2d990e115fa2f92870c3810aae374a863c68f0d2a2fb43488bf3218e4362867c6930d220d641a985570bbe0e0c00a8284a19b08d403d50c78d1e1a545f690cd15ea431c00b869117e6150c1af83590aee433c59b50df818e002286ec5a90aa92abe348868f17e60bfc275869517da100413281b30d262fc4342835f0c461f543eb86ab0d5a1bf4369878d02ce02ac2968129030602048518aaea19b1a443478bf306d22f6c3498bf10b660dac34a8bed218e005c2bb8b3706ba0d6410f81c90bbe165c6e950c78d1e1a4c5f8869517da1a445f9835d06b243342b38af5218e087c2bb85750ab62cdc5e781c906d22e5c2ef85b51989)) (q (ReplayFast.packedGroup 6 0x1a4434786951926028c35586fd01523344078835906a6444450f82850fd62eea100c68f0d2a02a41a9835d01e208f45ab854706be015411689b31a4e0304062904f044a089c06382512176356207cc0f101520d741a98c47047a436a078c0f901e2028c355877f0d221a3c34a8c9309d61a4c648820106d231b42d98495088e034450f8241209d080662382f90792080468d42f981523372100cc4701e200340ac83c90012352c0638d30831f156c1c040f981e20034347869501f208040c78bbb019e287c004824186be0d642a1911102450806078800d01521a54347869319222c1469b8ce702b2437c6a7418f8152151c29e81c921b606361e98c4681f31a3c34a86911926028c355869319220bfc39781c101f22eec0c681c9160a347a0c6c6910d1e1a5464982ff01461aac27580f1035e1bf40b28129001a156c0ea820d1a1e42ec11340f98b6a0ae413f40f18d2a1a3c05186ab014a31b42a3835d06be02a406289b30dfa150c1ac80f1024e287c0678bbb01f20da4623805721b632840e48019164d03e6347869506be0d642a18127143e033c5dd854706ba02a406289b31862438405381c900aa2d5a078c68f0d2a151c1ae835f015203144d98691192613ac0d790f100ae311c1b48c310d1e1a542a3835d06be02a406289b30a860d640938ca50036287a052c68f0d2a1dfc3488c9309d61a4c64885b3092a111c34a868f0a860d7c1ac80d10149029e34786950a8e0d741af80a9018a26cc2a183591942006c052c127143d028e348868f0d2a324c0d780a90d2632442a3835f06ba1bbc0518bbb014a287c24e82bf0236046400b80d1018a31b44d9801900362c9c61880a703922d5c1b4857b188d029e1ae8359043d02962a1835f06b2048c3ea80a90d1e1a4c34a8c910d0a151c1af835d014e31f424780f1136603140c78033164e0af46738d1f0c42056405240f18d1e1a4c34a8c91014e31f407c82bd01e22c9a07cc68f0d2a028c5dd80a718fa1a3c34a86850faa1a4c648848f0a860d7c1ac8353024e03e40068241051e16c431140f986b21a3c34986951922123c342835300120be414485b10c3d03c61af83590a86049c34786930d2a3244247878b0d22324c27581af0d0a00e40168c3107fe14b42868add01e20022053c68f0d2a1cfc3488c9305fe06bc3498c910d0a03e407a80fb15ba1b4415a831d06821a3c34a8707035e02a43498c910a8e150c1af835d06b2049c05389b30182063c0408d1f19ce05640c640a78d2a1a3c1308b27005a0022051c73f0e0e1bbc348868f0d2a324c17f81af01521a4c64886850a8e0d7c1ae82b90402287c35a8525091e126463e8c31221203e407d8add0da20c741a08195010203044d980a3014d1c9e2a1835f06b203d409140a38d2a1a3c2a18359067609840518b27032a00e456e80f920e9029e34786950d26324435a84991862123c63e85250dde080450f82b90e7e1c1c3488c9305fe06bc054868519a203e407d8add0da20c741a0819504c2029c59380391941063e0198035160902963c587070d221a3c34a8c9309d606bc054869319221a142a3835f06ba179c36880f715ba1434296818f0102029406089b285f31a3c349869505f2324235ac68f0d261a5464882b90d22324c2da86850faa187c31186ef0402287c2a1835f06b2049c091824100120be607a80f318fa179c3684241805e00b45824201857206bc24e80cf023102a6348868f0d2a324c3498c9100a2443450f81b1093a0afc0548bbb04821ccc12080130d1e1a541008add221a287c0d8853d06be0d4c0b98129027e0be40048c170fd2050418c86b519121c14284819085f31a44347869519261a4c64880a9177616d417c80130d0a04fc0048c170282322426f86350cbd0906348868f0d2a324c3498c9101522eec2da801304022b748868a1f057e1274028868506b20d2c06f80e301c231f436882a90bc217fc30f87d50d561bf43f58a810e4e00240658cc504811fae0d884eb019e43c2393c53d06be0d4c0b9425b9a463482117c7c10e4d02a6054801306b20d4c82282850ab208d40ea40a980261a3c34a820115ba02a48868a1f0a8e14f41af835d06b20d4c14282890382156410681c916ae08bc36880e104b607d417e8a570fd60414063817300ee09440614a578d261a3c84447eb8d1e1a4c34a8c910a8614d469c848921d10bf6349869108a216a42ea425b8d1e1a541008add221a287c36880e101521a4c64886910a8614d42a985610abe1754228848518fa042c86c422f8d221a3c34a8c9305fa080456e80a90d2632448868a1f057e06c4028868503ca2e2c18f825b045d1bc63ec86f084030d641a582010fd60aa407e902e8fd740bc3478695069614d41af820101520a8c0d281290bc21a4c648910d143e0afc24e81b100a21a446498685027a032c540824109d60bfc2d881672182187a100c0a90d1e1a548868a1f0d2608042af860b0b4a16b4120c6910d1e1a5464986931922150c29e835906a60a2422b8240840308043684733950213ac06790f117b60462100c2011a250a663a0834084031a54347820100120d4c1ac8011050a2eec8868a1f019e2a04037807104bb436c62342018d1e1a4c34a8c910a8614d41af834b0402179c63e80ff0912032c0d242018d1e1a548868a1f0a8614d410080c70196) (ReplayFast.packedGroup 6 0x1872053d0c7165500d6005800880671a3c3488a83035e16c43498c9501461a141af854306b20bf401a8c3507fa159424c8d1f1b96029c00b8733074e0ce419f82b5057a0afc3ab875d0eb22fcc5958a250fee1e4c3ec803302461c143ee86d31372037c07d80f70c3602bc6418adf02b211740c840a781461a443478693192a15946e58d1f06be151c2a1853d0a6a0d741ac81271982289400d8111137234dc062902f018e370c2688d4f097a323201ac2fd0d1e1a442ec8bbd150606bc2d88693192a028c342835f0a8e150c29e853506b200d409383b3144a029c15f849d0026117c625807d07f213a48808b2b0ace347c6608dcb0c4604443eb8d370fb200243c680c70a5a353c25c84d11919117e17e85570d261a44347853d0a6a0da463785d501a2169c68e8d251a36133c25d8c8c806b1a443478693192a00d415e82bf165600e45124035875a005c17e85b10d221a3c3498c9501461a142a18535006a289424e845f0ace2cac01b89b904ca100437a861f0bc21214641846718960da463780d11a3a1cbc68b4467835e13a402b80af0db21b543a487c10f2a1bcc296846702351bd6051840104ca1a443478693192a12740d787d70fba1f643c986d30dea02bc08e805701a2312c1b48c6e88bf1a443478693192a00d4512849d075a005c17e81af0b62028c34285430a6a347c6e5862301a21f5c3ee8c6f0fb21e4c1b4878d0dea312c08d83f909d2037c22f861d890e320a01ac3ad002e0bf40d785570b621a443478693192a028c3428035007226e459582650802159c6e58db70e5e375430e85a50fae17543ec83690da6312c02b80ae8e5f1a4434785430a6a1784230848519051766348868f150616c43498c9501461a141af854306b209ec15c872f144a049c00b87330bb230d2399c3fd0aca12645cb45d986be0d642a18127001e1a4434985d906d200d401c90ef21d60972397c0cf1a251ad6115807c848343b461a40a98d221a3c3498c950a8614d41ac834b09120aa464186d10bce039c69c40a7814e090405480c70d6a0972380c47b020d1ad6349869106b20d4c0048377002a0a142ec40a986b20d2c05486d105520804356c5a507951aae00783ad06fd02a605482fd8aae0bf2054c29101520d7c1ac85430246029c051853509121aac35a85770d261a3c5ad8b4d0bce1ab235ac6910d1e439c3568c828d57028c348868f13da15dc51244458f261c02053c4450482150c29a835f06b2029c35590f30da202a400a8009018e032c35a81231b521224623872f03921cfc399877f875a0102399c68f0a8e0d7c1ae80c50efe1ccc4d7477f8d261a3c2f380e5165226dc00c8ca68e7f1a4c3478a228e67028c349868f1902431c58d472f8d261a442ec85d706d21bf62a9839a8d6b031c06590e48d57090405384450ac21aac62380150012031c06586b50ddf16942aa46b581461a4434785430a6a0d7c1ac834b0912048c15485750da2439c6418a250d5b039469c46ab8ac2111434986910a8614d41ac834b15fa0bf40048555018e169424482a9073607cc1b481c90bb114360cb825684830d4c1a5824105d2028c57785a7079615842cb8d888797155c2aa42f9888a1552078c0f114fe29b409a8a3a81e303c455b812f182109061e582410a7a0d4c1af817501461a44347854707a6311c2ba82f9150632340998c18888b0d741a9855904790f2e348868f055b169c32542418aae14f429a82fd09a506366738d4f02b2347a07cc3ad007d03c6099812d15b102a62d290f4814f0d741a9823c81471a54347853d06be0d4c05480a302ee2a02051c0a90d1e1a542a3835f06ba0d641a9834b0146037c05380c520fa26cc50f80f1188e015c6508111199d03c62a380a90a7a0f4a053c0a90a8e14f40c68445035e1a443478695192613ac17f801701e231b405383cb02ce03e450f86931922127415f8241019e2eec05180df0152151c1af835d06a6015c02d89b316ae030411e800d03920024156825103e208040f644458d221a3c34a8c9309d60bfc00b80f118da029c07c8a1f0d26324424e82bf088a09021e5c6910d1e1a5464984eb05fe005c0788c6d014e03e450f86931922127415f8241079616c4222c0cf208a2eea1e5c6fd0d561f543c5868f0d2a03e450f86931922127415f80a90d0a187c66e80a90d2a1a3c00b80f118da029c29e854707a6311c17c835306ba436c11e800d0bc21a4c64880f9143e127405180df0d22324c27581af0d0a150c29a83cb001214b40658467091231f217ccd4b0792334a120c1af0481029e05180df0d2a1a3c2a1853506be0d641a58129034a2b7409780a7191103c605180df0d221a3c34a8c9305fe13ac3498c910d0a150c29e853506be0d641a585b3092a0be409481a515ba04bc64484d509a218bc20c865f0fde1ab43c0844501a203c217cc68f0d261a5464886911926028c06f82ff09d6150c1af835901e212540d782bf01a2090608e8bdb02c908061ac834b054a157c15440f98146037c88440a7814e03c60918a1e814f1a3c34a834b0a6a028c06f835f034a2b743488c930d26324434285430a7a127415f80e301c231f436884250912134c2f086070bfe18bc2aa80a50b6a2eec2ad90d6814b0bfc275865f21a6187a051c0f901461aac34a868f040203c482780a5014e31b41b48c3081e3))) (q (q (ReplayFast.packedGroup 6 0x1f562a38543209e0eca3c2c6910da22f043188bc28c6b18dc31a80328f031d7c62e863318b51db62a7801306fd1d7e348868f17f630043188bfe8ebb04bc59c47598a8e14d42b083e48eaf162c2c480a28e7f1e6c8074733837e418a385c3c90e151cbe34a868f15922b142c38a968e47310461e8577167d1c2e62386950d2230dc2c28b3d0aee30e2382cb6f1842161c60d46c9952a269a34ec17b011e001434e86c88df706bc06882bb023917062e085cf0aa91bd618781768db309c406046d78b220ef43b487be8dab145434146cf96ca2e3c5c1458f8b1e159c2f646b3882e09e4061461d862619aa19ec1930e0a1fdc36786fb01560cf40b3461b881a13bc2a545d9882a0302274c691059a17243144177836e05da261c0fb058a058a25cc52f0a660f4a233c4a10a32101c2a543f9835e142409780e70322130c359870a879b06cc02b84e902d1096e13e8ed6848314b43c2811882c7129409140a78b56192a038c72303c100ce038808100661a443478693192a028c2a3854306b20d4c053824118de12540b185650ace30d459583b3006e00e400b85d9137228940d98401015a0afc36a87c10de60474069904082c71a3c348824118de1a4c64a803302c6374a120cda1014e01c404080330d221a3c3498c950146151c2a1853d0aca159c61a8b2b07660da41b88037002e1764625800913720fe40d980ad0db21d243ca8457084e10ac6418c8d09ba4292103c3d306f9029e05380a30d221a3c3498c95218a30d20b9c2510451029e1d680a7002a002401986910d1e0d7c2a1853d06b20d4c0b980c70196048c120828908ae0f34512417380661a44347835f0a8614f41ac8353024e09040b982890dea2892053c6910d1e1a4c64a80a306ba0d6410f8b2b0ace081a03fc55d014d01c612d807f00e21a443478693192a028c1ae8359040e159c595825d875a087a12dc07f0d221a3c3498c95014630d42b282078066374c6b386910d1e0d641a9861a831b0af4103407f80e200cc348868f06be151c1ae835906a601fc4dc80c3018200341d6855b06fe01b414481d880ff01c403f83ad0d221a3c1a9853d06be01fc006825b02ee2a0c051809f0d2632542a18359186a00f42b2812321be063212dc0170146100413281b300e20e14348868f0d26325402880af0db21d243af825b186a159424c83a484b70eb4038416386b20d4c12d407f80e2058c008807f0481096e2db9040848300cc69086910d1e1a4c64a85430a7a0d641a9825b0aba0a245de85b718de115c053c5ad202101fe348868f00a2090461a835f06b2150c0938a25013e1a4c64a80a3097201fc05342418d1e1a441af83590a86049c5128693192a106c05141638d1e1a441af83590a86049c51281c1014614f41a9817708ce2a0c06880cf18de2ef40b1805500ae2d7462581c906d2090459541638d221a3c3498c9501460d641a58ca10836006461a8b2b06d2335c12e407180661a44347835f0a8e150c29e835d06b20d4c0b180c3137201c40938177144a2a0c23380cf2081119e6678ca5014233d2038c6910d1e01c4028854706ba0d7c0b180c313721a4c64a80a30a860d640938a250026106c61a846700322cac03f86d688cf058c65184671965106e24e840104ca06cc2b2801b015e0e9c0a0c6d90e921d7a038c6910d1e0504004807100de18745ae41418d221a3c3978c350a8e0d741af8163018626e400380330d221a3c1af85430a7a14d41ac8353024e05cc51290df0196050400d8457090e323465e8c6f0836320a397c163002612e436bccf508ce345a25cc0330d221a3c1af85430a7a0d641a9812702e6289400480cb21320a241e6cc6f01a62ef20b1c6910d1e1a4c64a80a306be150c29e853506a60d2c00b84b90aca159c61a8b2b0bb200e401b8031144a26e40d882bf093a10041e680af222e1b5c36c86d50f261d243e087450f2a1bcc08d80df03522b7c0718c83090e058c03f90ab02e501fe01986910d1e0d641a98a8301a2033c6378bbd06d20a3c0e4807e82c71a44347853506960d7c06f81a915be1a1429e8353199605dc0c3818915060d040b1852c879b1a3c34880a30d26325425c856716561cbc10683cc8e5f0144051868f0d221a4c64a84b90aca30d42b38b2b0072289468980330d221a3c1af853d06b20d4c0bb828f0deb2a0c0678bbc8c3b1a3c3488c4b0af2028a30dcd1f051e09f45de45d981461a44347826304ca2cac01b89b88973341c6db84678d221a3c2a3853507be119a1e6c5470a6a0d741a583cc88cf0fb463243cd87da095c348868f18ca0f34051445f8f261b5a22ec265080202aa1e6c58917210ad621380088153169430440338d221a3c3498c9501460d7c2a1853d06b20d4c019817302ee0ad40938a25015230d42b28d1f1982006c08889b91a6e018c86f40a98d221a3c3498c9506be0d642a182b5024e289424e82bf06a614f4019817700a205cc2ab85b101461a142a383b300260bf4004813d0282031c56f8c8d015217842d2855d0c3e175430487d506d20e343f68c4b18ca1db41fc833f89ba0f3215ac3530a7a0d7c019817702e604a42d886910d1e1a4c64a80a30d0a150c29a8359002e002c004813f019604f40a080c718322b7c646812301520c640d68509144a178415f849d0c3e1f4c3fb87050e66064461a80e3075a) (ReplayFast.packedGroup 6 0x14d41ac82a70a8612145c28759048a2e463678da8970b02041a5835d04ae14d42a383ed0a861214588cd9307be26da57ccb0f0d261a44588863315f2159c5fe47f79b7a1fdc6f047598eb236325a1c6950d22313c629857716852e066db8dd508c2372a5bac3df1afd2dc63188ddc96c71a543478b75160b2e042c28b848eb335fc2308d848e1b1a4c3ac870c960719c432a803295030f6c1ef8db08fef11846e747598d262c1482587f680bb33f402e856106be151c1ae8251044a2a04004875916e2026c006823501892a0602e825115021a3c2a986910c960b9c1af853506962c0c0648759034a02725adc7e30e9a2c861b1838696071a3c2a986911502192c17386490a6a14f42684a8180ba157c2b085470a6a0d641a9834b15020944581822504520ba459082a907ca26ca590c0090ac207b40e58b70963f072c5e5821e950301742af8a80960701742b085470a6a0d4c1a5825104520ba40a283e501392a066868d071a161e163388b5a8e1b2c14612856716051afe0e3854d217e1c3202ec5530d221a3c5c8805d0aba154c29e853506b20d2c3c282a719fa297c00486bf163e10dc21d837115022bcc26a4a8186960d641538a80963f15741a58359054e0e4423d8a8195922d8a35fc00914be15741a58359054e2c7c35f8af3032e0e4c5408098963f15746d4835306960ba429e8535099e36b42ae834b06b20a9c5ed8bc31b422c7c5904be78ce21b445118d89052634da5edcbdb21aa35325edc4bf0976352a590c6930d1e028c645856716412c7e34a86930bd217946398c85163e0e442b48c2a8f0b01743c28bd38a7a14d426a8bbd8196133a3c2c55d06960d641538353177a032c06482e9159208a411f87851b1e35546e481bf009e0d9480647858f0a18d45e14bbd8aba2ef406386bf86960d641538ac90da214d42a1848920561a4c5e48dd91bc2373c69e8465164e2f842c385670d7e2bb25e4c6d1178f19c46d44bbd86a60d2c1748dad177a2fc45dd4bc38d221b443c2863317cd2ef65b38d9c97771a5434880a3190e18cc6054b978d2a1a44051863118c101762a986910d1e01745c8c64b171f0b9c5778d7a96232c442b48c1e97170d8c1c5859117132c6c3a74b838b662c525bbc01503a91e6e32a854d0c7641a43cd4b73837e3ffa5b8c5470a6a0d741a983e501362dbe032823c96cb0d8c82e8fe88e0b1a54347870496bb1a443478c5318aa18c462646078d221a3c3038635181218c46034b1996321d3a58dc7cd0f711e7634a868f1b8e37341eb84bb0f392bde57b90b71b912bde6f08dcf1aaa372456ec4bd20752a0e368858517bd1fae2ba8c468fcb15ac62f479d9fee2dda303c6910d1e1fac60241378c7a3fec3f2405d99fa158c6c98b5d04021a4c347805d018e065c00481370c1a041c1488add1636025a09bc0c70012065c1b184590c0e2a0c082823f0f3a053c25a8add01320f5409b8d891b0a165c21185910f6e1dd256ed10b06be151c1ae8adc8f3b442c85e405d96ba0804349868f16ca0a44306845900ba35ec09b83d71b82352c25f879c826f06fc1b18ffe80bb11641a9834b05d208a411f8227045614d429e84d306c6151c2a18d8f1bb2373c6aa8b6f000e03d469286bf026e01740208af703fa332235fcd8f037e07dc83141379bb20d8c2a38543026e01761cf83b3071200ec3a5809f01621f8467886bf008e056402e4b6f9bb2363c1ae835906a60d2c52f87d5001204dc57b81fb03fa35c40068cc8826f288c09b8b6f097a37225b7c6950d2630a4642856b163904de0df85850f3a04dc56f4b6586a60d2c1748229163708fc58d42018d261a3c2a1853504012d766c98b5d01961f5452f85531b42165c3eb8bed05fa3692573c6950d26165c5734b63956e36825aec6930d1e0d4c1a582e9045208fc5ae860d05222c6e6bd836316352d761a5835305d21a543488dad1b422d8c2cb8b65182a2d74318843118152d9634a86910c6a18cc643843114be1f543eb4b6396b636825aec69314be1f5457b8b0f0ad2159c5fb4b5b8b2e028a58dc1bf21612c663e687b90b252c365868b1b1b752c3658c8b0c8f3b0d8c0df879c96af161c62f49b78d2a1a3c4db8b74967b2f4c36842018402121c3064b2b8d261a3c0518c810aca309a594cbd10bca3142593c6950d2631e42f28bde963736cc2328d2e963311842348d32960b1a545824b17a062371a564cac91af52c3e51186950d261f5c3198af7182615ac5fa47d78d2a1a4c34887d6961b37342318d38960b2c5c8258c2294471a4c34780a3160a288c2b48c329603159c2b48b7295cf2e24573856b16e12a0e0cb8a83012d2bce063819702192bc6063819702a92b7e1b190048f3b1e742114add804e031255bc6950d262adc8268bc70ace2f2256ccd61001a32ba564cda9052634b255bc6950d262bc4579856515d52a5e81c81e095070024540c35f0a860d640828027024d29b66e38db10d1e150c29a89b31a62122c2348b84944b2c3458785651601288e349868f160a2ca250fc6710b251b3e349868f0d9d26e634a869316f62de42b28b6e936f31542c38c4e8d9f1b3c4db85e50bc62d8a4dbc68f0d261b3c36885e7170926ce0cb809c8f6f1f8c3db47f78aca2c623f7cddb05fa37323f5cc750c6631da3d0c7a10a991fa62f4863c8faf323c592856b185d)) (q (ReplayFast.packedGroup 6 0x26a40948229047e095c0408af315922c3436881e3177e2f8c390831b0c660bcc3c382db0dd61cdc3f687070e1a36ec64c8d2f0cee064c077470d83b62b241a58359054e150c29a8485161a1a5438649a98a8614d42428aef1b2636b429a853d15de134c303872f1b511e762a18535090a076c34a835d06b20d2c15390bb1b261b3c11f825715e62b24586870d95061c32367d0bb05ce150c29a84851b26151c1f28dad0a7a14d426781db06960d64153879d0d9e1d5c39789b68c230174349868f0a8614d41ac834b054a121c30849a78d261a3c3a6871b07162c147f447d586c60e1c1d0904f198d1cbe2308d9c8e1b2b245868b648e0b400c1c346cd8f0e1b3235fc1bd0d7d175e234838a84030d8c1b38db280bb08042eb83590ac21c141ae821d042e003400480cb069601740408257178608a22ebc5d70e0a079c100835d06b20d4c11282290e1a032c58f80088e1b14d42a3805d0102175c1f6870503ce154c34a86930d221a3c1af83530696428c6d082e90c922a0438680090faa2adc4dc89a713551c3629a854700ba02042eb83ed0e0a07a40f3855f040203242188ab9136d175e02e8a8100ba02041a5835d04ae08a411285350a8e0fb438282010aa6153c349869106be0d6410b870d046a07240e580c10bae1cbc85590ba8e5f02041a5835d04ae1a546c48d8b0e5e165c5af808313511c36382805d01021c3452f4ab986be0204851872f15ce354c0bd8d38934f2ae404189a70aca26a255ccac50aca2ae24d5cac7010626aa34ec04b0d392b9e349868f15ce406c3684ae78bc617a45ea4ab786be151c1ae80c300160302382cda10e0a158429a854700ba02041f68ab70e0a158429a854700ba02041f682010a9e150c1ac835307660bf4007828903ae2a042cb8af8956f2a044c547d58ac21f52382c05d01020d741a582570e09289630b85ee93171a54512898b0ad6159c60d498b8d2a1a4c62f856918391c1602e8ab7131615746c68dd5048a2b9c1c7870507b6371a4c5c05d0102151c29a898b161e0fb45ba87051b112c3e4c5805d01021a4434785470a6a0fb45408b7f0e0a2df402e8a811fda080482d86930d1e158c6db8dd91b8618c402683c10ec61f8c3a6871b071640dc582c4590522183255bc20113162adc58786cf160a0e4482d8ae71b112c3e2f0835906960a9a582c2010d9e0e4423d8ae717ce376255bc98b0bc2017404085470a6a0d641a582a707da2a045b086930d1e2dfc2f28b7a9317262c6bd4a23819204324c5c24500b91f9e1b1838b0bde1d443e7c7bd0f9d071e0de81c68e171ef43f347058d2a1a4c5728b7b0ace2de2100c70508b208042b0835d06b21c2c4c5821d075a0e5a4c5c05d010208042b0834b06ba095c1148b8f040215741a5856106b20a9c385805d01020d7412b870508b22e44349868f0eae09146c48d8d1b1e19c40518c630ace2c4a385c05d010208042b0834b06ba095c114822506be151c1ac838f1316085c10e823503960024060803d0e162f0a4c5c05d010208042b0834b06ba095c38284590aba0d644c5824515ce2c3c6ea498b86b20d2c6c48d8d144617a41538ab68e1b0d7c29a834b034e031c0d4470580ba0204100856106960d7412b855d06be151c2a1853506b2089411487050e1a085c10e8235039603040048b0516220f544c54b0586be14d41a58145034d1c36382805d010208042b0834b06ba095c38683910eae2fca386c70500ba0204100856106960d7412b86950d1e1d5c582470580ba0204100856106960d7412b82250aba0d7c2a385430a6a0d643828217043a003411a800901821c344db8b118722122407a803c8e1b0174040835d06be151c2b0834b04ae08941ac8217046a030410e800d001208a42ae838f072600f4153870b217636346c48b2b0b2e2c9a385c35f0a860d6406381228e0b017404082010ac20d2c1ae825704521574347870d136e0e443828d891baa09145bf867117ca3762382c7050d2a1a4c3858a228e1b0174040856106960d7412b855d06b20e3c1c9870d1b1237541228b0f854e1b3a100c5350aa61a44347853d0402192c32482e709a12be61ac8353050a1a54349869118be31848648ba68e1728945e589b8840314d42a3805d010208041f6855f0e1608a40f38b1117021fdc5868b29018e1f545878a230b0a2be2594c2010abe2c443fb870b0a6a151c02e808107da1a44347853d09a62a045ed878096230804385822903d6150c29a855f090a14f426785350a8e017404083ed0d261a3c3038a811bc21f965948c548e17150c29a82010abe12142a3805d01020fb429e835306960ba45888b81161a031c3ea80090fca07ac0f3822102122adc511910b0bd20f4c6768a810e16371a3f2c0090d2a1a4c1128b6303d2288c57387570b0e1c143f28a2496c70d741ac81ed0212072c016c02d043d2c462a185350402157c242854700ba02041f68b1104422a045a14b118a8614d4100855f090a151c02e808107da2c424c5cb63010e02244c5420180ba02041a5835d04ae08a45c78200978742ec6bd420197860174040834b06ba095c114820106a60ba406387d514be2fb45f9cae71b412fb652f87d500ba0914040834b06ba095c29a854707da1a543498d8916ea1c145118a251797161c3f24a258d2a1a4c5124bc380ba02041a5835d04ae) (ReplayFast.packedGroup 6 0x65c04c43ef816201ea1f6c0b101310fa60df9034870f0d8c230838686bf15347f887b885f30fbc29983e8839f013482940a79ffa1c3a018c23d044900b66c98031005a1a4c347805d0b5a182423e845906c61a441af85470a6a0d2c0e780a70c9240b417384b5034a0f940f187d507161d343f1876319fa366402683c083c7094404e41cf9b4200c401685ad00ba40b40e786930d1e182422c85350a8e0fb43ea8dad06c633f46cc804d07161d343f18763134d073e02e855506ba0d641a9834b04a205cc11281f105d20734065904f043d00c601681e300ba1a4c34785430a6a00c42d5860b0c12121c1518d7a806300b402e85430a6a073c01882f9090e0a8c52b8dad0a6a151c1f6853d099e1f543488d9d1b4a366425d865518b50be60168031039e1a3c349860d05461f5417c438789763faa17ccdad06c61a443478d9d1a5a118c7f5838b0e9a1f8c3cc854d129e18c44a941cf80ba151c29a835d06b20d4c1a583e5039e09440f88229044a027404d82e9028a00240e587e4839f14f429a84cf0a8e0f9401681e30d2a1a4c1a9834b1b12363c6c286111b0612ec3c083d718ae31641748567018e297c585403183c635ea016c38703c60174348868f06be151c2a1853506960f946bd86070e1a1f546d685af0aaa192426681a71b521cbc2458431005a368402e8555001200c40f28373131500c602e81f100ba15541ae83590012143411281cf043e00c400589b905f2161c57c402d80ba0d741ac802c8e5f14f429a835906961e6c15480c9211a0dbc6d0879b0d2a1a4c4c5875f03ca26dc4dc85e316ad1c3602e835306961d6438682e90b5e26a42aa460783c60e1c6bd85470a6a0f94348868f0a86121430387d50fee1cbc173864d045212d44d5879b1b5126ae2a18535090a151c1ac834b05520794063800913562e044c58a6d801e0eca4d5c3630d2a1a4c6288c4f1612159c7f58dca8e5f36a41c385470a6a0f940f18d7b0c0e1f543fb868f0d2214f4268864d0a86121439789b704422d0a3fbc5430a6a121434a86931bc237643fb879b18a226dc627856703ca2c22303c5470a6a0f9402e835f06ba0d641a5825105b6027404d81f1055203f43038224935301741ae83590696094416d809d013608940f882a901fa073400487e58052087a3cdcae70d261a3c3f2402d801207cc08281cf00591d7e349868f0146318c2b28c20870f18bc29a89ab0a8e0f941c381e30f361c343ea875f17a626a2386c05d06b20d2c12882db013a1c3407e82a89357078c1c385470a6a0f943cd862f06a60d2c17480cb0eb21f544d4cda1178e1436349868f0a8e150c0518c630ace1594589850d1841269e1e08597172d1f5654083d71a051e6e349868f1b1236346c1867107ae318c30b82fd1b151d6602e835906960b6c36782a88e37087c01480968e1b01741af854706ba094404d822303e2181e0048065005203121c3c5430a6a121431781e30a8e14f41a9834b07ca133c1c38607161a2e043c082e9018e1b3c3c283631b9a371c68583d7097601343ea901307811b3e12889b28c0f151c29a83e50c5e0d4c1a58b5d0c0e2a043ab83d705d2340c6e382510ce229b21c3c53d0a6a18bc2678543090a1d646c183d716b901ce039800885b709440fa41e38d221a3c0f18551070e0b6c5f48dbc85b70b6c02e81bf03c60d8c34985510d1e182c14886cf0c110b6e1c382db20b636b2367c4590d9d0b6e2a18535090a076c1a58359054e0e1c2a383e50e1a1c6c16d8af30f361e7617382288f371fdc5c28cfc8e372bbc57b470d83b60d2c1ac82a70d2a2b2459e870c8d9f1c6c367838a8e370d8c0df869a826f19c409b43879b26078c0ed805d070e40b43c085510d261a3c02e86090c16076c81686110206040429e85350c5e133c7f6854707ca0d7c1a990bb029e002438d8a8119fa42bc04c471b80ba1544349868f13511b3e3ab90b0870f18bc29e8535070e135485d879c870f1b3c0df8fed0a9a1e643f1874d03b60d2c1ac82a70a8e14d41f2835d0f361c6c1c5838708b22b9c1cf8af31baa095c67e824513711c6e2a3853507ca2a048828cfd0e3608fc4d946cf8d9e1e023cdc34b06b20a9c5648bc88d9f42ec16d86ce8a1b430c1d94201847e423a0f1c79b0a8e14d41f281e300ba076c81682010c2214f44d380a71b9e133c6e4850d1bb2355425e90b7135514361ae834b018e0554286822893571a54349868f18ba316462b85670b0e1cca053c6910d1e029a4d3c79b21760b9c6d6479b934e36c40f1805d03b640b46d984bb1b6e14f429a862f099e1e6c2cb8bba8f37269c6d881e300ba076c8168db3097608040df82d50f361bbc6dc49a783c601740ed902d134e1e0629e85350c5e133c2a383e513561d7e3af86350f01269e29a805d03b640b42a383e5040218444d389ab87ae36624d3c62f06a60d2c17481bf0a9a1e643f189a7047e09144d98cfc9353182422c8b728f031a44347878083c7078c82d8dad0a8e14d41f281e300ba15546c985a91b521a4c34786711b4236946cc861721f51e762a3853507ca36842cb80a3177619c458b8b968e370d8c0ed81bf0a9a1ccc3cc81fb03fa1f8c38d8fe91592032456c800885b7076c1a58359054e150c29a848506ba08fc12b8af30e19078e2a18535090a076c0df869106ba0d641a5879d054e)))) (q (q (q (ReplayFast.packedGroup 6 0x165c1cf86950d260f0c2bd8cc116a62bf41bf4cc1873e165c1e18ccb0af615ac570c69506fe2bf46608ae0982b1f5c4b289631829332e34886950b2e258c4b2839f0fae30563cb87af0afa0f0c66046358c5e1a5434883530696032c5e982e9190e18d460a45eb8ce217aa662c05d07311f0602e87c099830dfc57ac35d06b22bd2555cc4d155532f60fd81de996708340ea4caf84fa0712653c74f1641329629e8535084a133a650c1fb0386417c0ef4c9983be1aa43d64c9586ce0d946e082fd1b8904fe003853d06a604fc3fa4c9382ee053a648c753164132363388cec991709140ef4c8980961a8a015c02b0189320e868874299030534031809698fb12ec2114c2b8f9e4092557c367185517fe2ff8c749557151c29e835d06b2063c55782069407280c0718aaa98ef37643388dd498eb0d641a582a898e71c3c7f781e098df40f4636c7810ae5319681181c296b72d6c3b14c638d7a1d5262fc20d03e13176163862a98b714e429884ab094a427a62cc4ed09a9315e00a837e98ab09b484a4c538666069a628c039059e049a627c55708a60eac626c01307012dee2cb8b7b0b01312e2d784cd1883032c21c4c398c2e15ba61bc09d013230d613580c498670f5c1de4c319a6e34d41b04c2b88ca295a614c6c30ed5309e2528126984b197c8689090984712d421c4c218526078260fc4cd01962d7260ec22b2085306e1a7835505111d36168874c9833069404e4c178612099c1b04c1399c633841b04c118c2e15ca2ddc6170b752fa600a855b17d209dc1bf8c09881e4252603c4ab02453016139909498031f3c38f4bff88c20e225fec4f507a52fee204839897ef0b2410e4bf587aa11641cb4bf38fc61dfa5f6c45907392fa600a855b0b4609dc13981d48db3104436c4be788b20e6a5f2c3c307052f6e1de85790b212f562a78398979711645844bc98b5e10e421b846b16fd1b56327864b06621b525e3c6510c920c1c3364bc3861a19b24a7c2c70c510abe21c8433000e11644a742ab855e0d141554bbf8bce15ca5cbc1fd03c12e462ab845107052e3e25a845916b90e9e1d385df0eb12e165af8438970312842454b7f898a13242a54b7d8c9e19b41a1868296f71ebc3cb4b758aae0dfa5b9c45116c710dc5afc00707052d762d7843a96af1d4c1c5473f877a1d9439f4b438812425259ec34706aa0aa2595c75307112ca62cb8570964f053c0db816b0a952c7e221841e8fb312f43ec4b17870610f42104b13801e0eb41c04b1187520e62587c40b07c92c360fc81c2961710141bf4b0987ae0e2a582c2931fd12be638483408daf1f3c36b4af7a0260f02573c3c3087a0e0a56cc4a30c512b1e39b9090958b0e7c21e838095730e841c44ab7852207dc0f94a83841a0742540c6170b79297e3cd854c94af044407686e90d4126e60cb8096936f0b0c15442818502082c87749ab8ab61e624d4c4ff062605da4d3c3d10705262e1ec8ade929f0e041cf83888fef09ec2ed47ed9ebe1d2474d47e583fe070a3f1c45920651f8625e839907360f5422c87d9878241cc3bf47d58eca0f023e6c77b0e291f16188866c8f870e7c3e0c3d507311ef621e837c8f73169c1e547b18f9617ba3d2c55b07051e8e2ad801507051e7e1b380048f371dec20f4799802a07623cac6991ffa0e223c9c5a720c91e3e1d6803c8f0f0f241de477f897a108a3a4c3d907151b5e2f884230cde12d4328433d835e0cf2270c3650dad029634480a487f313841fc472b89c21caa37dc4970df51cee007877e81f3003c07c46238d16188a310c68b0c41059e0d7816682cb06bc0b24169835e05a233cc6870cf1187e345861e838706f40e1438986c60e220e2c1bd038902be0d980ae815706cc055411d8362047208cc1b10231046e0d8811a8cbf1a2432f43bd86ca0ef21dfc365077d0eee1b283ba87730d941dc43c186ca0f02381c7490e051c263c98708800b1cec00246ed8e761bb2370c73b0dc11b0e39d86c28d7b1cec35e44038f0e100a375c7870dd51b7e3c386de8d771e1c35d476f8f821dba39ac7d90e691cde3f687368f1b1ef43e246dd8f7a1b723c5c7cd0f611b063e686c08f031f8c3d246b98fc61ae23b8c7e10f851d7e3f087a28a9b1e7c2a6452d8f2a14b23acc78f0a591d163c6852c8e871e2c29644038ee2100a1a0c74506811a9e3a18340800b1a9c002441f86ce107a211c367084506460d68190832706b40c940ad836602b20f0c1bf03c1077e0df81de87170d8c1c54195835a065237ac06f0de91b5634786d48e9b1a4c840461d8d22187236cc1bb0db117660dd85d882c706e40b1418f802a063a22ec1b308b91d1e0de90a88e830044833473d859241e2062c1bb018902fe0dd80be818706ec06140c1837603020b8c1b702e105be0db816e82eb06dc0ba41a9836a06a20d2c1b50349168634a85a08b3f1a542cf41278372049a090c1b90241048e0dc81228cdb1a44336462d8d2618b2341c68f0d0518ae349862a8c531a4c31446278d26189a312c6930c49068e0da81a2834f06d40d346818d1e1a0233fc68f0cfd19f6347867c8cf71a3c33d466b8d2219aa334c6910cd1199e34886668ccb1a4433246b383761aca261c1b909851cbe27990a0840b0814392c3410e821c363ec87248c230d0429690830e8d182e39e83408c0f0d043a487468a1b) (ReplayFast.packedGroup 6 0x14f4094853509a200cc09f8d990d1e18d425e86579b9a072c2d58dce8c6b29fc50d82bf093a02920e5c243039517be3c087cb0ae62adc2f744959966311a1d1c6950d220e8c59f8b510aea2d3a1d1c22b0d2a1a447f983a2880706fc54b413f805a04fc03f824300ba125420190dd1bb5100e3c284028afb07f40ef44958caa00cc016813f00fe100c6cc83650d2a1a442cb863512c63fe43c5857d079240bc6464403805a04fc03f8dd508062c0c6e9440385fa04fe6d08d99027e12ec6ce413f9b3a090c018891f0a7a18bc29a84cf00263664016836500ba1a5434986910d0a165c0518bbb190a321c4ab86710ce619d432c86550cae40f4812854d17061e043bc8495001215c409f82bd084629e430f8459035e1f743ef839d0d62181c1ea83c504c2100a48fc53d0c5e14d42678d990a8e0f4c5838b150a8e14f41e98d9906ca256c48f8ce692b7151c29e83d31b321a543488b4107922d545c1895b0aea255a5c1c365207d2d5621e90cf19d6110c6674b418d2a165c61e4b1586ca0d741ac83530696304c48fc04907920efc48f9014960f151c29e83d31b321a54348835d06b20d4c1a584bb1b96304c1e48c470c62165c6224ae1801642aa038c1bf08d20a4c03847eb950a2bb407189de8fb70e7c59047d789060a9a391cc0f025a29f21fbc3f718850e8e34a86910e45090e2ad83a304860d641ae821f075a00b21f7c00b07dd05060a083a48bbf408c0e243f78d261a44624857716810e8e2ad824306ba0d6410b821f06a600b41d1823d001e01742a385430a6a0d64662839b07d602c48178ae100790e8e0168cc5182a0892121cbf10fd6090c01683850ab6154402e86950d261a443478c8f18c22c9415e8b150bc218241c68c2f0fae126431087db0bbe0e8c6228557160d0e8e1fb83a2962b1a4434a87eb04863184016855b0aae1a54348835d06a62c1c6228b1500a20f2411e8d63045a2d5258ac6910d2a2c943498c8f00662c541b783ad071a31ac63d8bcf0bc635bc0ff8cc6962b00cc2a8805d0d221a3c3eb839b19ce31dc8178bd30c912c1e34a869106d60dd43eb8bcf18d51fae6cc85571b4a156c01682430aae1fac6d083650caa2c1c6b981bd1ff21e5c58d875f211e08fc02e86950d26150c29e81f11b1e07ec5918c390b66378458a807f08ad2dc602783c0960f1a3c34885510c9212d4325836505ce43dc8308d468fd7155c121855b0aa21a4434785970aea359c6e18dd3037a0d9432a8dd90c9212d43abd0150771090e016805d07aa334c12187eb06d60e62121ccd30aae30ac3ab83d5005a156c02e8b83073a0e641b5837306de0eb45838cbb0aa21a54348868f0c922dc41da8c3f170e094412185b318cd2dc6051869518762dc461e4b078d2a2c1c1da8cbb16392e0e669855718560f6c1ea802d0ab61a543498cf91a0e3424662836f075a2e0c6514cd398560f54016805d0d2a1a440198585073a0e641b58373188a0ed46438cbb80122f4e2a886910d1e14f429a843117a613440a5864a979f1a443498695191e374c2db8bcf17711d163c8874498570f54016855b00ba1a543488d63185600cc2c28b2519760e622bfc78b0afd32ee1d68dc303fe32ea615c55b1ac60f5401686950d26155c6e18dc50b2e33141b783ad19762e0e0ff8b8316451fae2c287ea86bf0d7c50f45eb985617aa637c8ad18dd30ee34a8693188616cc61d4727875a1cec393839a99970d9c81f4cc1847e0892659c0a30aea00ca37bc17b009604ec37b80ee96b70d8c3524aef8b2e37623e0c04b20ad15be1ec8b5b217104f609e902e806300c401640a98b2e310a018c0a9006236b20eec23500220752018c1dd15ea00c41cf87c108531a54349859712be0d9402e853d0a6a3fe481e8b1b0f02423c2b7823f03ee1e740f88aef09a2350c6c284bd1909077657a8031073e017434a86931b82165c3e0836712be0e6c22c85550b563fe481e8dc716361e043e5908f0ade17bc11f81f703ba07c46c141cb80ba1552018c031085212d40e580a91b592d4e1e186aa95c303d409141cb80ba1a4434785550c9a169c2d582e715c22bbc6c64031806200b41cf805d07320e6c1ae8359182a07c40fa821f0396002408084c38bfe15520e5c1cb044900c6016839f00ba0e641cd835d06a62d4c2618c151966002c0184cb38a8e01741cc853507d630541cd8b5306ba0d4c01e80b1006132562d5848889870e7c016805d0732130c638c1f5182b151c29a825107d5130e1cf802d00ba130c1cd4b5380ba010410684c303e52b8630b8da48083003410680408fdf003465944298aca0e7c34a8691182a15ac2b2839f08520f0c2bd8ae0885336641b285650ad60e7c214854d0ed20ee41ea805d0fdd2bd602e8aab8b5e1552214c69506b20d4c00088a9077e2aac57a87610ece10f43d787790b02108411590f71b3a076417e828881530e7c31785970146332c318865516a6330402e8695192a334c21489570a9a1da40548c711b8902a664a869512ae15343b490250ef210f402e82fd0152116420e8dc118e30ee41ea87ef873200b2054c0a300ba1a54349868f18e2178c05484210fdd334e2a3853d070233461bd8ca580260f4a214c53d0c5e14d4267841901460174349868f0852329430486710fdd330634a86930a8e14f46428c4317a640bc1e94b539996)) (q (ReplayFast.packedGroup 6 0x167a349c51d03451a46077838b0d1f1bb43aa46858652145c0a481a48ceb13041e0467384e22dba32ec36520310fbe058800b07de01e432cc30f0fe9195e062826b0449191e251862a8c6b127c21284888a57149c294852b0c660c6c612461b819211f42d684368adb0b44316454b81ee048a2a3c51b0662181433f4543862219aa29ec4b105a6049a29ac4b10245130e241839c892b12c43164467844a0c9c113445b89de13d421c442980fa01e413880c2805b00b460b43f7805a2c9a1e3c02d17910e8e0168b7e86c300b430d435d805a119a1acc02d212d0d4e016909a851b00b4843428b805a152a12ec02d06c1090e146834d0515051e1858288827f1c8c56b413d825e29aa054cb6b16da18c45b4407f8ef61f1a02ec571183a1602019c61706b900c61158224805b04fc6d6802d0066051c01840338a8e14f46524031805a2bf46ce824300ba155411382e70c8e2d9c1d1402d8012090c02e802d0192031c2aa85a70a8614f422b853509a236646898d9d1b4a2d9c221893d170500b669686930d22037c019807f005a00c40548c7e806300b403f80310066037c34a86930aea02a463c40ab8a1e0c8c3c4402d806200cc06f813f005a090c2a1835916a641d466483530d2a1a4c34880aa80ff00c401980df027e00b412186950d261a442a1835900fe2d4c83a8cc91a4a0444055ca1d0aea288203fc07f08ca00b402e8459073a0f546cc8033028e10a46e5407f88b204fc01680ab08b604f403f8656827b373c09e8dcc815704fc22c825d005a01741ce80311966142c6cc83c707920f1401986930d221a142a385350d621d643fc86af0cf20cec191832107d6020405583f70aea2e3404989b487ef1a543498adb012226c21a5c5970ada423c58d87a684bb327464d813d80ba1a4c347908480632fc401840a9848601742a18535028e32542aa40318d26037c01885470a7a19641e980a90d2a00cc56d824300ba150c1ac8123143a038c0708c7909862faa054c5350696069409e902e806304fc6ec80330d2a1a4c2a3853d00620f4c0544031848604fc6ec803104ba00cc6cc83650d2a1a4c0ee81f70c320d762cb895e86a70444692425d80660fdc32c80130066037c016824300ba1a4c34885430a6a0d641a9834b001209740a385550b56169c1548489050e0e741cd849506d22b245ec8bef172a16e46d2425d805a04fc02e825d03ee1c9c31a425d848600b409f8dd9006200cc34a869306ba0d642cb8b2304ba30b232cc13f00661a543498c4315de00cc06f802d0486017434985430a6a0d641a581470aaa16ac1548489179a0e7424a8ac88c6b376466481ff1ae50fde34a86930a8e14f41ae835307a608f41fb4619a07a1e0459445ff946203844e2459d9456038c4e04033827e00cc6d6814784862bd2019c24300ba00cc83d81468067037c1ac834b0552051c016805d01be14d42a18489073a125401982430d220d641a985551592169c1448da90bc62f8c8648b92892b0174638441b94e22b040968bf885fb032c266814e8397289c54781331519062e21284d0831302c401e416785ce089a0a3c13f1b5904f6348868f028e051432640a38aea15dc5964075973a15d45d5403381be14d41a58033221206240d481a500ea0bfc0b340758a8e14f424a83d30102004c02880a3006615dc09f8d990d221a3c342813d00ea27240048673036212740a381450196100420d845d14fe19342ff90cb1b9e12dc296413d8d1e04f452541678a8e14f424a83d30252020400980510066028c09f802d00ba055c27581670dfe111435787f108ba197c2d885b3031601b40488bed0cb1062e34785430a7a26b485584568313151c29e849507a6014405180330aee04fc347868505fa18d40c589d7139227b40d682ff09d6059c03686ff088a41b44bd86af0fe20994200845d0cbe061c0c483410c321d0a0c5c63505fa151c29e849507a6014405180330aee04fc347868503620afc24e818b0396061c0c4865d0ce60bfc2758167088a41b41a0859d0e8519ce525806d130919760c481871b32013424e82bf0362151c29e849507a60144659803301460d94347868504ca100420d8085077a1dac2ff861105fe21a400245ff89d61394537836914e9072e0288a91147601b417f84eb131e059c20d8445157e1fc41b4865f0b662b320c5c63505fa151c29e849507a6014405180330aee1a3c0c58a91147601b417f84eb131e059c22e86af0dfd062e24e82bf0362151c29e849507a60144051803301be1a1407080e30da2196403681cb04ca100422e86d30d5e1e440c5861f0bc231d20c5c65d0cb61a9c0c5875883971a3c4d785ff039519662a3853d092a0f4c0098051014600cc2bb813f0d1e150c5258b4d05fe13ac0b384450fe2197c2d885b31696002421384568c6b151c29e849507a6014405180330aee037c01682430d261a44347807500d62a444f6899501c2038c20d86d1169a2cec2ff838d06d217545a28099169602142d98d0885fb14f41a981290fea04fc121863505fa1964339861715ea3772339c13f048601745558dd88cb300b403f813f0caf090c57a8de08c6b04a4019813f0a7a14d426886590c6a16cc32b8d99009e1254016805d0d1e1f8425e836918d119666cc804f01be00b402e85430a6a1784244839d07aa367423287d88c6b) (ReplayFast.packedGroup 6 0xaf622c81bd06960a440df8f5705463da415e82f90a8d1f5612381f08a8f06f47af81bd1d3605141ef838b119621ec3a880830f9e204c2f884178b0e24b420b82d984f2425215ec1bd037e3d5c1518f6905360a7c22c834b1ebe3a6c1488d5f1ab61bfc000823f0492079412e82eb07be0e2c5c587e70e9e41bc58d808f011a287c0c082651ed60b8417c88ff11420b6415e8ac6869706f474d834b1ec20f6c0de85471e4211640df8f570ac20a4400087d91ec611ec23c8ef11ed205ec07786e70dd641bc3b287d1011e2dc433a85f1047e12d47b5866f03e216bc1618651064a0aa22a3c459037a0a440008547096a1eec7b587d508463d8c23c8f611ed20f6c1e087630f96257633885f08fab1ddc3b281bd0a8e12d43ea8f6092af12841b047d580020f6c1e047bb896a06f400084cd1ec23d8c211877707b61f522a3c1bd110605140df8f570dfe151c7b5879d05ce0924127822702a2055418781010196097414e8683091214e44434547837a3d843178547037a11640df8f570ac20a440a2895709763d8c065847b08f205547b4832505520b0c0f8823f07b619c450f85f10f9e1eea4abc459037a00044ae83db07821d9c3bc84231ec611e4469c6711ed1220e0a281bd0a5e144423f84730902146c7b48f631de23d844418f21110e3dac25d867112b9221e173864d0ca2089c2d387c4910712f40bd8882869706f474d89af037e3d5c2b0839d0a26147c1a543c585c2089a1a5c1bd1ec206fc7ab8561073a0f541cd8407073e05146af8d5b0002234c11f8c551eca165c1a5888712ae251c4b384e10c2a123c2f184dd078a3da40558609097616b47b149b592ae259c31b890691a706f40df8f570ac20e741cd8407028a07c416183ad1eca167c10f859704ea221c4698083103126c60fb839f037a043c01c80251c2d26be0de81bf1eae15841ce839b080e0faa495c019107d207640385671039050e18281430fe91b1e8478f64852b158414a4321844a0c941618258852b07c41618229064a091e1908228828b06f40df8f57048e0a5419786c7028a3d7c39cc56107391b1e14a81bd037e3d5c12386ca865f0cbc08182b18a3a06a20a2c6c7028a23fc15884b5052a0cbc0de81bf1eae091c39c81a70352031c15181031ed21a0c494846112723d8c31b8b5d1ed51ce6363814511fe0ac425a81bd0a3a148c49489390c6e3dac32885af0b563d8c2308f68856305e40de824705623a6a365c32f0a420be41f581a90ac2101c081839a8d8f06f412382dd9d360f6c7b04295837a091c74d8179052a12d4158c2b1047e0b747b0449585a6125216ec00107b60f04363808e856305141144295936205140de82471d363d841ed86cb11fe24ac4758229062a06f437f81bf1eae091c74d8f6107b605140bc8001047e09241278c53011e06a409486cd01be1efc2c9866f0c6e3dac16e864d0e72089c188873504ba0ac414a46cb837a06fc7ab82471d3626c47b083db028a05e400082f907d615840fa8405080e08fc127839b011e06a422c848308f61b2c3668f690d063d8c3bc87bf143e107c7b5843d0ca215441bd4145837a3d840de8329048e26bc4d881a705ce3dac0a481bf1eae3a6c0bc800107b605147b184bb078224ac3b182f920aa15840fa823f011d05160de86ff037e3d5c1238e9b07b626bc4d88329034e0b9c3408f6b05be05140a481a9136a11f423d8f6905f227063388938936b042421d855303ea07cc12482cf04b926c60de81bf1eae091c74d85210a3a145c2918f6107b624e4495892911d617a47b4855f0c2616ac2d68f6b09763d8a4d7c1bd0dfe06fc7ab82471d3605e400089af047e08844d885211ec20f6c04788b920aa1b343b187bf17b526c6124832918a606a416f829b04b926be0de82471d3608944d785330a42148c7b083db1272232c2c38c05125926be1818329037a1bfc0df8f57048e069c0d4879d05360a8c7b5868104ba3da4139867112ce1cb62cb8f648d2308dc1134247837a06fc7ab8173037a06fc7ab824703ee0944348835504220b441618f651c2e07d42b0855f1ebe3da41d081bd1eca16842cb8b2911e2257c3d585e716551a4619481bd0dfe06fc7ab824704a20c86112825984de0c0c12e4247837a06fc7ab825101021bfc0f881ed131e15842af829102e608947b28f5f1ed20c0c34880df053603dc081819f04ba1a0c12c827304e2165c46988191152259c41f894705760c8400c8491048e046c378872c8d2305e40de8ef108d21a441eb8f60935b1084370877c932b082c2a7855903e63aa475385a1053a0b1c2cb8eab0c2e257a4c7c1ed130b0c9411448018462089237fc1bf036e06d40dd8d770dfe1d0448f8cdb195a2004050878919f5200640081bf1aee1bfc48f8cad1a2206ec0dc87fd022234ac4bdc0c712b700540044801837e35dc37f891f195a06dc0dd874119b634446a281590fc220040508cfa927b0e341f3491f837606e4006820d00751f860dd81b50f13094404b44c38aba130a3c2c01300ed1c9e393874399f601346ca4727837606dc393874119b601246ca47279aba1c9c11f82511aee1d0c3878fef197a367a3a1c22b1aee070c0fd8d9e8e4f06ec0da80968dff06f46ae46d1837606d40dc8a0d12ee02144e8407186c601c2357c40918a91a9e3a987aa8d2b15841cc44138826))) (q (q (ReplayFast.packedGroup 6 0x7cc0fb81450ebe2ca47b242f5837a06fc7ab8027017a157c0fa82dd057b08fc3634145802e06f40df8f57017a157c01381f303ee07d416e8249047e0b6c74d814500020e7c17a82bd000e004c72f80bf01422014406808d0d8a1adc010810f01c2041477842bd837a06fc7ab8027017a157c0fa82dd049208fc0f9800906fe0df42a882bd087a183c7b28459084e423c7b1879b0f7d0bd60de81bf1eae009c05e855f03ea0b7411f800107863d8439684e0852f0a5c39a8298857b0b4410f40bd817a06f40df8f57049e0af417a83038a3e1a0a17ac303037a3da4013834b05ea105c2f285e311d90bd605e82bd0d5e06f47b283031ed2009c0df8f570b2623b417a8f5f0ac20e6c3a681f28b2706f47b485e90b2e251a1a5c303017a0b741a581bd037e3d5c11f8f69004e051447d859312a61efc17a80e70d763d7c77885610736042c4d881f2882f23d44a585e912d90c0e15e80bd037a06fc7ab824f1ed2009c28c8683082e15841818f650d5e151e2cb88f112ce17944af4417817a06f40df8f5704a20be215ec0bd05ba06f411f8f69057a3d7c17a872d17150af605e82dd004e23ac0de81bf1eae094474d824f1ed215840f9839d11061a0c49c85e5057a24c216ec1bd037e3d5c12882dc869705140138873037a06fc7ab80bd04a23a6c11f8f69000221ec04786cd0f7e164c2f285e9111621fc17c8561060707cc15ec2d10c8d02f60de8f69017a06f40df8f57004e0bac7af82f5057a0e2c3a787650dfe00040f68229048e0b8c1728f211ed619d47b040bd837a3da40df8f57004e0bac7af82f5057a02f217ac027028a06f422c846908c23bc45118f62857b06f40df8f57004e0bac7af814507aa078c2a340bd837a06fc7ab802705d63d7c1c587510ef202f47b182bd083d02f60138145037a06fc7ab80bd019207b41678104817b06f40df8f57004e3da41818e1705ea02f2181c21103d90bd60de8ef11eca3da400b845108923d9c3128ec30242185c088884285d715840fa42bd837a3da421e80bc81f7044401240bd804e06f40df8f5703da07d40fb82d1059208442a785530ac23d942ed8e171ebe3d9c1d0838b0c2e1a9c2b94027828a06f40df8f570dfe0a440138251013a1e241ea80bd1ec60af42a785530ac2157c07d8f651ebe3da416082c708c20e2c3f387510c2e1de47b3841f087a176a15ec2bd037a009c0df8f5704a21bfc0f882c3048d0af60de81bf1eae0af401340bd837a1bfc0df8f57004e094414a80bc85b312bc62840bd8dfe06f40df8f57004e094405e82a10abe0a743ea40bd837a3d7c37f81bf1eae009c0a282510f123da405e80fb03e2091c15ec32502e507a62898519087503ee0f482250322263c138825c817b05140de81bf1eae009c128809d07aa0a4416182c105360b1c0f88ef10a9e154c2348f650fce185c7b384510bb5009e0de834b1ebe3a6c1ef81bf1eae02f477882a31ed20a6c14f80fb028a1bfc15e892908c23d8c16c85af004e1b54114822704920c4412e42d9837a3da47b5867d1381009e0648009020e21ec37f8b5d05c20b9c12e8c5b0492049c46580270106204a15ec34b05f106461148303044902f607d81bd06963d7c0a281bf1eae1bfc05e887f08d23da4150855f053a064412e82490fa9098e1248273044906460de8f5f1d360f7c0a2887b037a3d7c43f84631ec63a6c0c88f2104c60b54170830706063dac44782bd0c62224c16bc51f0d010af666087c084c705140de8227046e0c3c72f884b02b23b0a0c8c1450196061e16f8203029902f606f80fb037a0d2c7af8e9b028a00040bd8f21030e02f41a1834d05be0aa47b08191078212d40a88203861e089a0c8c1bd1ebe3a6c0bd8f211ec20b7c0a287630ec23ff436d87ed08c6038c7b180cb0b5a10dc0a6843d02ae03647614187837a151a05ec1bd1d3605ec79080df01f60d2c7af8291037e3d5c37f8001030e064423184691ec63da406585ad086e0a842af829d087613b412e84b5099613347b08f6b07821d9c38580bd0492209c2559075041e07c205ec6ff047e020c11482d50c7a19bc30484a905160be441a8813017a41d20c8c38b0d1e03b20c3c1bd1d36061c07d834b1ebe0a440df8f570dfe038c494838b0ea21f3c0c8823f0106205c20582d9128e161c4a985f106623da414e825d04e208920c8c1bd06963d7c1c5874f20de03ec74d8d5f1ab606fc7ab86ff0002233c0468249049e079412e88a705822e2c131819111c20bd417688bb0442240a07dc1bd06963d7c74d8291037e3d5c37f800108b21f641c5874f0ea241bc58d86e90f9e23fc20b823f0492093c0f2808f011a2e2c2c982650a1e0c8c15e8f2101f6037c076820305be0b9c12e8f6b053a234a101c1bd1e4211640a281bf1eae1bfc101825d053a3da43388f6b0f76193444384ff02a1080e0de8d5f1ab60bac1a682a90bf6064444d88ad05ae0afc5634191837a06fc00c82bb0e4a080a07dc1bd1e42357c6ad81bf1eae1bfc7788191053603ec383870904ba1cdc17582df05ae0d0444d82bb105d0af600081bd1d360d2c7af84590fb20e2c3a7906f082e08fc04782bd02f63bc220bc1bd06963d7c22c87d907161d443e788ff05f206f474d814510f6232c49c8083082e204a47fc459052206f433786050be23da23ecc1bd06963d7c2a3c3df1d35) (ReplayFast.packedGroup 6 0x17c0e9820b0e4a003401d4725804e017c10587250fcf156c0ee47d98fb23a9a392c02700be074c39286c300be009c105854f0ab226540f985a1058e0a7414d85470fb200cc050881d0ecd1f663ec8f0483a7082c16582c5082e074a3ecce2901421ff40888edc8ecf206449588a8806738b40198e2a839b009c02f81cd041607b40f882c10a9e1b9e00a81d68a8f37947278e491cea165c088883e83df02843fe880f003e201a0e6c22500be009c37f82330462097419281ed0dfe009c119823104ba0c9417283290656073411a805f041a07bc2af85a10dce151c3c480c50816078a2a3cea70a8e3aaa373c081017e017c175808105f21b9c43d876710091b9e37388090112204a373c0830ece232a0f7c05f0dfe009c119823104ba0c940fa41cd80be009c11981ef039a07243ec85550dce18ac2d2862c8dcf1b9c01347d98aa6157c31586270a7212a43eac66b0bb907be02f802703de157c3e0c6e70c551eee1138229046608c43d2c24f04b91e6e75083d71d45017e0df805f1f0d0bd611a82f48ddf10242cf44678ab21bba17ac225044e119c17a4775920e259c31989628ec30cd439bc32b04511b9e25684a9031d1b8e19689848c7b19342e1c6510b4e19b225bc0150ab61f02246c5110516128424f818e876b0d7428c818f093e0a2a109cef9018e3cb2030c51112ad017e02f81bf0b860f24732405f842601840df85c31cca009c2ad879b00be3e2a109c761091a094c25b86ff01d718f412e405f8456165c02f4061837e01843b0848d07ae3e1412984b70b8639941ea86e301d60e741cb855d1f16168c7c787370b2e24844788947097217a4341896681d71d8425b86ff037e1234129863d04ba1e9477c806107aa027c04c817907ae3e142e18e6508b214740d28ecf042603ac373878b076a0e642a7879b1f1608ac1e485970b010ed60df8027076a3e2400a90aa8427009c0df810f02223874006821300750ed61da80608dc706fc3d28ef9091a01841ea809f013205e41eb8f8505220aac2ae8399073a116423c80ef1f120ed637386e30dca1e2c3af877508460ed43f347a5891a06fc03083d50ec2027c04c83d71f0a094c25b85c31cca065c0cf8f2d0f4a040c1ce83970aba168c7678683054e05641a6816f10d2161442f47a58ec212dc37f81bf091a094c31e825d00c20f5404f809907ae3e1401387bb0e4a002407f87a5073a0b342a781d68f771d8425b86ff091a094c31e825d00c2027c1ea8099004e0b444ad87a58c7a06fc24681971e5a01841eb8f850b8639941ea80ff1d9e05bc1ce81590aba215442d88630bce3e3a246c1bf091a01823b3c087010a21b23b0c1bf0b86399403083d507b63a7c04d809f044a08ac1e4805f0b2e3e2a2e1c027046a089401381bf0dd208d403086ff07b63a7c12982f5044d160e2338256896f01840df824b091b0f6c74f4061804e1bfc030823508ce0894113855b05eb004411a81dd0e6a1eec0ec40618fda06fc01380011cca156c00a87a507920ef43b0876720421ebc3bc82f500c208ac0ec86c30b8617941444061879206fc00080610b06055c329848d1f1a19547c884b71f123b3c0ac8f2d019613343ec44b7837e108425a84bd1e5a1e74173864f02a219342d583330a421a0a246c1bf08a23b3c7c4815908423cb425a84bb1f22169c3ea42f5800206fc73283c9077a1d9c3bc87610ee21ebc81087ed0f4a009c00a855b1aea35e448e836909ea243c1e983f10a82103c17a822b00c2160c27582ff102e16c42288f89083e108424684bb096e209e641865e902f06fc0138f8d102e23740eb85b50ada24c240bc92d004e06fc13d81c90b7a22842b38f8a85eb06fc73283c9123a1e9427a83d3081e00041de8027002a156c0ec82f50b862f0a406c4bb08411f06113822503aa076436183010f811fb621e87a48f770c043dd47a5804e000400a818f0f4a0f0c1de87630ec21e043d787e7837e3e2c1cf8027002a156c02ec59700b91f6617381528b8710f43b387790ec21b6c13d81bf08a2170c2e98ecf1f12409c2108f2d096a12ec7c887d585ce193a3e0c3270f7709a412e47b589fa05da3cdc027002a1b0a3a6c4f902ed1b0e0ec82c903a901fe03f8a8080bf000402f85810d861eca39bc1bf07923e1a39ac2350022077416481d88e5b10e424f848a8c7b009c11986e90c7a1c9600a80268e1302841ef8e228e0f003410686c48dd3156c01346d58e961d7c59446c789ea0a2a362c1d50612075a347c307044d18f60ec85e58602089a2c9c7ef041a105e2a781f2869710141f542f5917224b42bb8934817b02f449088b70aee249a16ec2330e82004418581d8828b003454140bd817a15e42ba88c4817b22fc2bd8962804f1bfc0de8001037e3d5c01380bd0abe0b6c74d81f503e608fc124824f05ba051470b821104ba3d9417a8e5f0696423c2cb85a10f7e1ed436687af011a160402a822b10be0c14113434b837a0bd472f81bf1eae02f42af802703e6051470b8f6503ea092437f824f0422097416e823f05b63a6c000908f0b2e16843df86cd011a016402b88bf061e217a17ac1bd037e3d5c01380bd0abe07d412486ff049e07cc0a28e170422097411b800b1eca0b7411f82db1d36000484787bf0d9a0234113809f060a01da0a2c1450f6a0bd20a2c1bd037e3d5c01380bd0abe)) (q (ReplayFast.packedGroup 6 0x5a60e4812d05de06d417880a90a8a06ac30387f302d22a7c14c8ad50ada16c42e48297079b197c56b4299839204b40da8169153e08140d582ef05e204f456986070f061fcc1a8853f079a19b42d885d31596139c20d41698356072409682ef05e20a643788205019e05a408e441b81a2111a1e6c1c905e204b405481b5036e0a5c56b865f0b6a15dc2d88a9f0e7a072a18cc159015d0bbe0da868d05db04f45694169836a0724096854906b605a4346827fa12a2b4a0b4c1c9036a04b410281bb131a006c55e80cf05e206ac0db8341088a0f3420d816906d22b2a0b4c5490a7e139c0b4805107a507261028357037606d40d581b706a214fc1ad8a3313060c642f98a7d0cda16c40e485c90b8e294c53982ed056e034c24b8c9703ce28fc09e8a7904ca0a643788731023a09fc00b81c1043d079e00c82610e4a04720e4c53f06a206dc2f98a7d0cd619b42d381b514660c64102854906b629ec84a8a790cb619fc17782ed1492294c2e88555039228fc2b38d9e83930d5c1ad81c9042e079c114467f836e06ec4c18265093a0afc34585b10a6e06ac1a486070fbe22b232dc1b70be629f429f83510b87170c33545f3836a06dc5198319040a0bcc2f98a7b057e19fc34481b70376260c0d5854906b6425453c82650c0e0d0422f91070ca6196c32646e18b56193a32dc1b706b6152484a8a790fe61f7c0dd89830802127415f868910ba06d451980a90dfe06ac32d865f0a5a16cc2da818302fe1e8422e81190dc2409a32dc49d0a6e0d2432d88ad882e1784341467f815206dc2a4835b0cfd17ce32981b7015215241ad85f30c9a19fe84a8dd70b2e29e22f9c6530a8a14dc1ab83490be619fc31485a70c9d17ce32981b5036e28cc10280a9037217cc2fb85f514ba042c070864f1a7502a629b83490c5e1a040544745836a06dc559812f14d118de0da81b70372270c09789cc8c6711740ac8118852f04b42758ad6840b06d40db81b913a604b44e3413f8d160afc24e87450c4104f62a4835b212902a629f83510c5e19ac0da81b701e204fc09e854906b642546058587015214fc1a8862f0cd604fc09e854906b6425460581bb134a09942c38671036a2ac40db8a65181e0bfc28783230372282434381ab069218cc12b81db040a2bec0f28bc101c20acc14b420584ca006415d8597040918ce0dd89a50a920d6c84a8c0b04ca06dc53282ff037228240da8ab1120a1bfc0d5808104a218cc2cb87a10d523fa46c3463381c20acc57c8194827f06d40db86370c6604fa09ec1b5036e18c409e8ab48eeb06ec0db835106b61dd411e48a98b9618b2453c87f0eaa2c82450c33504ae157c341489b84ce08f2449c4f30fe919662798658911f09440f8488b84e20312443c04b0009220e2298455051521fe0df800490970134425487b8736101c1ce4873837a1532436c121094a12ac219486986120a12431c00f06f9217e27783d290b71e043874855875a0e6a425c36507b64062421c00721691236277818f081a1232125c2530496097241fc013134d20d62ea82cd0bb920be1d58380903b1b74389463b89761084835863a903313ec33248179ff2204e58d908e901f001c03c47db8fb60dfa404c22d03851f5e1ab81b5069206e408287d7020d201e0218805807a003410b47fd836a06e45ef8ad101c2284a3f6c1b50372273c0728ac28fb306ec0dc800f00751e6e0dd81b501311d9e6ca8767009a33ea3b3c7671b2a012466d81bb036e1dd600980788ecf36540dd81b501320f541e184b500011c060da81b901921c023abc5ad0aa9000600080030ead1c9637882988327143c19181928e1307cc2a285370abe158424546e9837606e457589fb00322682373c2c9058207ca0c5c4ed0a22062a302c4bf084517660cb8af1018e0534279817682370afc24e811b222a02b22d1c083063e06522a3c2c304d2079410e4417857e187a1dac52303510c0e253849f073508ee297853b07d508e611c823b04b90a7e198851b0c0a1a0a136c3e107c607bc14583ab073507be1c683b518ae13d40c741eb8b462fec84a41d384da1abc2d1869483a3157c83d414589461892011c6b7004503ae14f81f4817b118c20f405f882a030a019c55b03ad009e02f8027017a03ac37f87bb0dd200cc16586e68067017c075803303e615842af81450b2e017c0e9824904a2009c05e8227046a03ac37f87bb008202fc11f80011cea3a9c7148fa9014207bc1ef808d073e41bc653414580be074c1248251004e02f4113823501d61bfc3dd8041017e1684127823f11e220643b38def1bca38b47118709028a2e2c18185e912cd00ce02f81d30492094401380bd044e08d407586ff0f76010405f85a1049e07ac14e829b058e105c2cb876700661e4c33e81d0882f009c05e8227046a017c0e9824904a203ac37f87bb0082168405f87d90a8d074602f81d30492094401380bd044e08d407586ff0f76010405f85a104660742020c00d00820b2c162841703ad010601d85d9008107460e887671c5d03ae02f81d3049e092401386ff041603aa359c79b0b270f6c1ef8fa483a702f411441d18eea26d40e6c4f10cd5051605087091c52165c49640bd80be1bfc0e68249049e094411080eb00be009c10581d3028a1acc05f80c3002214ec208828103a22f0c05e4145828a0b042c941d3804e) (q (ReplayFast.packedGroup 6 0xcfe4578c6e84db156c136433b86ce297a0d6c04d131502ae0d680aa8083083402041ef8ab607ba19cc1bd20490c7e0de86a2863b0c741fc417f880a05fa0bec5a902f90c6e1b1887e8633093c4c743179116195a14ac29505d5062612488008017002c0c443158aae2dca17bc3f3067d086e1b185d68433086c1aa821885e703247fa42ef858a152a176c5110c690aee0278674827b0cac09e42b7866e0ed2159c56107350a661698534852f13ec2a1427f8ab6315a117c4f90de9081627f861c83cf12d422c843a839307cc0fa820b04121e920cac009007a031c0c6c2cf0245061620580c0830715842aa418186020a3a0bfc53b0a82101c1bf837d0aae115a0bec451086e001c1c0416989b214bc26b41618886332a0afcb1b0e3905762af82a303e9056e24c85650c4104fe13b8b42827b191428a8680823b04b4529411b8c2e17ba08cc55f0aa903c61ea865c815f16b423c843a8003000480f40a9836a06dc0a88d45036a06dc0578119026a04cc09e8a35037226ec29b834901e202a434186010c06042c5188a2b01ca165c69a40a9836e02bc08c8135036a04cc09e8a3501520d4429f863d023503c60db80af023204d40da8133027a28d405483510a7e03c4336811d0a7e0d44336829881e3056c0db80af023204d40dd81b5026625f409e8a350802099434681b9137602a40d585b1027e28e426f82f30cbe1fc43588497092212745178a31146e17340b48a2901e20adc295413f8a7e0d44335815b036e02bc08c8135036a04cc09e8a350c7a06dc0da853f06a219ac2d381bb12fa10040dc89bb0a6e06ac1a486830bc215542e085c5145e28dc26d8597027d056e0578119026a06dc0da8133037226ec29b83510a7e0d242818507146203c434186810bfa18042aa864f0cda173c2e88a2f1452034c6884119815e06d40db8119145a04c443b86ff0d49046608c853f06a2170c0db80af025e04f4533811901520476326811b8b2e375a08cc1b7015e04bc2a4835b023242545334119815e04bc0db8119149a06ec4c085090c6e14dc1a8853f06921a0c340811d0bc216ac3a2849d02b6137c535866d0b62046c20b86010c061f4c5318a5921f2039c2d14119823202bc284812f0c6e14dc0db83510a7e0d6c1a486830d0217842d5811d0e8a12740ad84df14d619b42d8811b082e180445086030fa6298c0408a5921f2039c0ca415b815e18dc24e82bf037606dc097898108021a3428481ab06a214fc35887dd0c3e16c4336864e823b0d240db812f0c6e0d5c0da835106b606e418b816914b2042c07085971861046e0db83510a7e137c26d8a6b14c217043364119837606dc057812f130218dc0da833b064606040be831f063a03c45268a59027a0c5c53387450802046c00c841b147902be057854906b606340dc80af14120474606849d057e07240db8a65037626940da8ab106ae06ac1ad82650802057408c82f705f6056c0af8b991672445c00b801921162bea0aec1b9141206ec4d281b5156206040be831f063a046c5b48bc1002e00642a38afa823305fc20082650c220d040ae816108be441c22e817b023105fe1328185030605fc1a0845f220e18ca08ec1c9015e06e450481b7037626940da8ab1015215140f3811d05760acc15b8afb17822e6409e8317181603c4200850f0ada06e450481b714ca06d455881ab0b6217342e48c030e46139c24b8826839302bc2a4835b0d1a063684a8c0a823b02bc10281e7023a06e450481b714ca06ec4d281b5156202a42a2835703560d04848910721a2072457d80190df6300c0c6862c839302bc10281e7023a06ec4d280a9027a07242008c0a840b06d455881b706460c7407883171781079e0db80af14ca06d455883510a7e0bdc17f8b99088e1c8a0e4c1b9141206dc53281b5156215140d583412122441c868856d031a300c273849701a218440bf8118831b16c42e3872309d6197a08ec1bb134a099409e8c0a815f02a40dd81b5035606dc10281c9025a0bc44c680af0a4a14a42938497092212745658acf15aa04740b480f1031a079c303826505d9079e2a281b505760adc5448a9f0b9a15b20c6c54506ae06d43fd87f30cf2178431485b10b8e0f320b4c537069217d4341411d836a06dc18a831b15520c5c07840af836a072409681bb131a0bc41028357035606dc1a881691512006413082bb04fe03c409e8ad30d1a10040f3831515520c5c56a8567023a445c05780cf0da62a7c3c8870d0c4606342d88728823b0aec1308019036a06dc1a8835b00a201540ac81cb023a08f437981c1045e06320f3c2bb04c200641a081e708be0c6213fc205057606ec0da812d131a098400c82f1035615241ad86870636079c1a0815908be02bc200827e82d306d40e4812d0376263410280a9035606dc1a8853f05de05a419c82b3057e0adc5548ad5153e04f45698401062e03c422285e10bf62b3c28586790ff21ac414b84478b9219b2222c1b5036e04b418b80f10376263420082f10a8a06ac274894f052e2b5c32685b11bbe197c3f886770d610c5e29b83490bee1a0a0b4c1c9025a06d40db8169062e0c5418d8a99155203c420dc41b053314dc1a482988837079429b835706a214fc1ad83490cd619b410b86830c061e4a14cc6830dc21a020b4c1c9025a06ec0da898d0a920d6c0b4826504fd) (ReplayFast.packedGroup 6 0x3c6c0638f5281e315343bd877f097a013c078413b82f604ea078c45901e20e721dac3490a7e0d4417483b482bb1574063815c924f12f47d049218aba41ea2d1c5a3038524763548717088d1bfe00386fe85af0b5c304441b960a119420d47f78c2a1fda487c7cf12b9241e0248e54920b0ba405448f1923e23c2481cf0b018e3d0a0b5c16b085123fe11a81d891f713041df48f584ba092c171822291e31c1c62f820d0fde07cc0eb8267065a1b9c12e48ed8dce00b2465c32b0d050bd617a82350b9120063f082510529191e2ee85d5059a191a378c1bf0de10576465815d1002130c2908c5291a709f454048018986232c04a815c837b06f40fd880091970a8c24183f303e60b6408548c582623d7a45fc3010511204e409871c8eb73a940658e94874b1d6c1d240db8222036a43fc85b165121ce23c839c9003400464547fb87c60f8414547dd88fe0f8c1ce46a5837a1a923e8c51d013106560ca803e800b009c00247bd804e1a92223c1fb088d1e560238e448e7b08ac398c23f19411c9e0038cdb0e4e172237dc3db09c1141e3bd87d08663119419d42d78c1e0cc416b450388e20e6a098c55b026110860278506877b3d8c0648ef08683110c21041318262009c7b083410d6a3bc476180c91ec612f40b085571ecd0d0609880271ec20d047b180cb10fe3c821a0c131004e118c761833b0aae110c7b341318a0604c440e855711da1b8402787a50fa60d041de80c90e623a921dec81d0dc2013c0de83630f420c6c3ca434184fa207402781bd06c6001c1ec873d0df61a5c80587150eaa1dac36d822d16420ef43fd839f07861ef41a047d39e0e03247de47a59e0a03247dd46e19e0203247d845bd8792402461483be8263140c2ab81bd0f4a16f443f85570a061e942de86e1037a0d8c0988fb48dc3155c28187a50b7a06f443f8ed88b7b06f41b187dd0dc209f422187f3204a1e8435f878d0e2e16fc2de8caf0af607ec2b5856f0fa51fce78080c71e711e960de8fb311d63f0c25e81611db91e5e163862c856f154415b45038f4a234c2814731837a1cc43f945038aae1e942818fb31db206f41b1854d0f2e1cf48118ea3195e07ec45f4503837a0d8c2818fb48f4b155c43988cb11e21d1446281bd06c61e5c3529023009a32bc0fd87a5019620023a2c7451e7923c679f80cb1f79232e2ab88cb10e70d8c7da88bb10e63b6240ec81d0196032477648ed9db6032475d48eb9e0a23860638f3c91bb09f476c48d3837a21fa467c3d915ee1d22465c1bd116d057e2cb815e916f118c45b48c59db6032c75f48738f261dec43948bb91763ec245fc3211f0d22ee0658f3891730b9411448b786c615343a9877b0c22108c1db86a48edf12f466547598ede1d62369c1290da50ade2a181a1056e1942131c2630b4122b67ea80cb1e91228645080cb01923bba450cf51018e3c62443c46316111cc61b1873090ff013c5ad48778ed630ca42ec7530bad180e301809a904f06fc5ad481d9e06031c79d48019f120c8475247fb9ce6032472747f98a4206923f9c3211f111fc672b80cb1ce504c613e88730886332c36f81308fbf009c5ad47dd9e0e031c79f47d38f2a031c3d2cf2d06423a523cacef906423a32101c16f060a080a0c2c27503091e4e22180bc8f23165c0fe8c990ae11e0e63981c48e8b032c7dd473d86c63222098c0dd02621a8a398c6a30e491ca6207859e8e4b07ec38a8721088f070c2238cbc8e4708fc3ce470d83ea0b0c0f846ff816200ea37dc363110d1bd675c80c71d791bce1b180270de3012c35246e19d76031c75f46d5853a07d2369c0df20fd1ad635a8f208d7b043c06d43218fc2153c12882db111e0c840b946b5818e3bc2358c25102b91a7e0f881f50586087a34dc0270d3519fe7b281fd1ead19e60fd8cae8cef0d8c33ac0270a99197e013903c8cb71b5459045a38b46160231ec27d088618f232bc1ff09bf0c7c26f464d8f9a32ba322c11104fa110c0ff863d81b6207465746378e2e32ba31ac4a5024118ce7fe8b088c4702c4003800b031b063401f45c38a5e14ec1f2411f823e00ea2c8c5c3195d057e2c8815f1979188608889e48c3f07ec0ff8e208c0f02c43038517013118761d081ff01f51846231838a8683001c13e83408c0f02c480e860381320ccc0d245fd897a135c3be841c8bef118c2f9c4bd0bdf0f5c82c45d788c60e2208fc11f024612bc01f45d380ee01ec27e87f48ba3144c62c45cf88b21ce22e6c1fb03f237c22e4c1b7037601da2e3c7710b8b009c3cb45c38d761c522e0c3090bc9168e3c587108aef029c590454b8eaa0e222a3c3250a9504ce1a1834f069a0aa410f81f2825f15442a78546823b04bc08e8a2902662a7a08ec135023904be5278b99025e2a6a2a5c32705d5151e2358303086d150e28b81a28a6b01e4187807a8a5709ac0614529838a14262848ea88a4f0cd4340452589e21992285c39f0565142613e8e888a0f12f41df4503809e1a92274c1bd0f421c5c0fc8b0d088e1cca26fc715038913660fd84d289af013c00244d3852607846008a24893b1af43d644918062071a22fc10f004911760fc8b0d03be111e1158cc0888b13b4145441b97ae107a20bc4bd009e1a7a1fcc76b077d0fce241839a879b013c3ca43c58976332a11bc23707890ed626980a8868303743a381570d69)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35da53ec4e1037606d43c4835706b61f6410b8a6b8ab641ea532c1bb09c206e43c748cf95561222270c1bb036a1e242708d8106ca1ef43b3804f01520b9c6a044e1837606d43c48cad012e02641ea84e1047e233c6cf8d5d194208ac00985c894af0d9402489db8d461c92467c6c919b6365411f81df10271c841b280490d45138611f81bb036e1d044098d8719b23604024859707921382409c23f1b3e07f440981de8f0f01243c3480f837606d43c4841706ae0d2415247d78a8a15241d9477f882e34aa3bbc0470d451c061b18a7d03bd105e0dd81b71b2a0d943bb8cdb0efe33ec02684171b220f6438080790786295c85c47018026336a20bcd950efe33ec02681b503721c046cd8417020e293422c89db1a89105e3808d9b0eee336c6ca8365018e203c6a283c3082d1dfe3bb8cdb0a6e06ec0da853f0f12025c54187010fae001c06385c909a229aa3bbcd9506ca14dc29f80490eee031c0648d111a8a366c26884bd01520b5409c4777837606d43bb8cfb0f121f5c54147778eee12d46ca81b50372233c6a2877f1499233e3bb84b51b2a14dc0da853f037204a4268877f919e041a3bbcd95037606d40dc8a791a8a29fc6bb8789020e33ec22c8a650e02366c3bf87770eca0f6c4a34a65837206d453f8d77020e11640dd878919f636540248a651b2129fe53f8d94950714dc2a483e50f3529fe0ed8a791a8a0d241a880a905d20b54024836506ae06d40dc8d11027212f46cd8b5d08fa0a9c08249db897a290a364ca7f0d92361a4c8cae31322006c4ed499b9afa266c6554a7f83f207f46b24a7d8d461c824cbc1bb036a265a523cd0514870d9c52148cf88b21c044678d90948729a421149bf948626fc0698a46827304e437c8a2c94f711641cf854a940f281c6d74a79836a06dc0a7454b86c6152a53ac3df144d29ce1bb843894df1d9c351499b8742361a1f3c35b0692095c29b854907ce293c537824513350236046907103bd178e83d83b48157178c0554a7183f2077a537c35706b6087465f8cab048a2b945808b7894d7088405449838d46260a534c0050ef90ed629b83b48a9700142a543f9800a0fe2533ca67178a038c5524a6781ca038455d4a6587b2289a531ca570781298665b81111a31297e29b854907ce06d452786d117a203845614a07909633fa4ffca0513fe178c50340719b2201c46d34a5d8526369a512ca250f9f1f3c5154a4f87be293c6d74975803e00744ba4a59964200143aa4a578eca28b24f8c37f073e229a4cbcb61132e0214549499b837606e44f8899b00322b92529c17b0fdb06d43f68aa6901f06ec0db880e949f0f5c1ed8cfe949b14dc0da81b70a7e053c0a682e7099d292e1b383651b7d28f61b183651b5d28ee351871494730f0c4e1c367082d009e01389c28e0b009c38240f1804e03c21e2c02707890cc601383309303009c4c0454d804e153251bc027201525f6013897c882f009c20b45fd804e17f226bc02709ad0f3601383cc82c3009c0b041ad804e06b2425c027109528d60138cca902f009c40b465d804e197230cc0270c310d7e013835e8bd7009c2f54a33804e2aba518c02716f504de01381368e7f009c39f4a2f804e295a34cc0270d311a5e0138696945b009c80b46a1804e1a823d0c0270f4128ae01390249453009c7fc469d804e1a72513c02715bd073e01381ce9313009c80f46c983fe07f46ab4089837606d404446a3804e1a8a044ca950d92266404489888d9306ec0da86c88003009c0004a238ce21632510c3ad0439287e1678162943b12ac09046a7874215cc3538388941b28240fa833304b91ea63c687a8941307cc13481f493f7199c0e6844f0cd527b613a80c493af127c27b828a82832dd422b40ad893200742b581410159273e2ad81d4939b13fc33649c9846a088a185c30b02ed113e22789a093870d9c35149ad888626b481349c1854607ca4dbc4ed0a2a0a2a09dc04b027526d64da8f2b1e4e12ec79249b59efe130425f8f74806700540194927924e3e8c79984c11f31249e49384bf09763cc2493c9271e6926c627784d484e31d8c3db8a1e80d309c4034823c935f14e424547f9812e1fe404d49a789f21fd24d2c5210122068a4d0c5a9087126562568624931f16a422884368e0b0e84382498d89da127c288828a93170e041c1806108712616289828a8d8f0e041bf849f0d8d260e390903688cf157423349678022259a4c0c3650f41233e02688ce8a9b0d942a6497d86c61a8a26bc36509ad229e1b188a681571a1c055479f800e3202020c3550081123624687a2837f06fc3cf49638abe258a0bec55702f91e3e007878e862b16a418a43f38aba0fca4b6c17902a91f8613b81ea81b31b7406c46d58abe09443f086d512d90bd600882f492db223c1288963048d25768478b8916411c1e16a817284631c1c48f820d0fde08c44ae48b7804e22da19dc0270675259e0eb81d9041608e24b1c2a104aa07d24afc02708c60cea4aec31904b9255e230841e8233169408c495385b6223c37189b68bdf118c25d85ee870f0f5c1c344479fde408c223494f88ca134a31cc6710c711dbe013876e8a0f1194283494b809a01147384947897a2dc249cc275018524d628d867a8a0f0a4c2834931897a1df43b58bf316e124b619b86828a0f12ec4ae8507084524ae08880ec9253) (ReplayFast.packedGroup 6 0x18b485586af0d0e0c8c0c98a17142a005450990f905fe0a3c13289f50572182a039c03b037606d404c838d08f2105c0658a7905da063c1c9842f012e06e43c7880706ae06dc1ad8789044201cc10a8555076a02244de897300aa276219ec03b0252105c2a2853706ae06ec0da81b706a2152429f835b069206e426780a905aa178c24385ff13a6271c4bc8621010229e404c8097000e0e341108681141601dc4f58a1b07fe081c02a83230a1e0cf421e8cdf19de304c275863a8c4317fc29b853f099e00ec0da81b70c42340452380490e4e053a310c1bb037225e40da89d30a6e152404283eb141d17fe0dc81bb082e14dc2a285e3090e1e3c3bf8d11022232b22f1c5370a7e133c3bf841706ae06d40db8351069206e45088acf14ee03845ee82a51a2204440678baf195a247c142403b8a6e0d4429f83490076241208ac5ff14b500ee01d8545082e14dc08a848b06ae0d2403882a90ead0aee2d78432822b045400a80130692105c01d835705520d4415d82e906e708a444d8226857700540dc81bb0f1e0d5c1ad879b09c20dcc10f86e903e60ed40c5411586a20d2408a80a905d206e40dd878f082e00ec1ab82a906b6178c2ad82bb043a158417586e9073a1abc09d85971b3d0aee2ad80710692105c1ab82a903aa0884175879b0f720aea2f1c34906a202a4174879b037206ec3c7835706b6087c1a8834901520ba4038841700760aa43dc81f305771dd467d418b83160aea08ac5370a7e135426885af037206ec3c7879b022a15522e4ccf3109634621ddc597197d062e0c5877e876b1b2465f8ca903f632aa15dc77f036a06e43f5418b8316039c072907683171dfc0da81b913c60384543413b8efe06d40dc813b14061ff209dc77f036a06e43fe80e701ca275208bc69b0c2102961eb82ba80e7004c2e4807314c502261ab855b06b6085c2ab8351051e1dfc0dc8ccd19ca336466a8ce9193e09f40fd811113b900ee044854506ae155c316855b0aa2153c2f0853706a20d2401d862f076a0ba434080a90c1210c482780a4807700ec82781158ab602961ab835b043e152484a877f037232b46ae8d9f1a2207fc2cb862080770d6c2a4909506a214fc2ab866d0a8a0d5c316855b050e06ec0dc8007027600ec0528cad1aba367c0ff859715d22c942da8b22814b0d6c2a4909506a214fc2ab866d0a8a0d5c316855b0efe06dc0dc8d691ba2330c2cb81ff13ca29045928b23022a045c052413b8262156c1ab81bb06b606e410f878f1b21022620b83570692178c15285450a6e02241da807120f6157424387568113178c29b853f011212d43b384d500e22aac2ae8a3d000a1dac0c5813b001e1f5c1bd83c319f6365452783ba8317105c1ab8349054a062c3ab413b8bc6022429b853f09aa2aac2ae813b0a920f4c1c1413b8ece28f451686f9000a1dac1ad83490a6e14fc26a807104ae12d43bf8a63078608a416a8cfb149e04ec1dd8d488113178c1ab81bb036e0d441ad8349037202a417480711556157404480130e82172410b87ed070200ec3eb47ed8026298c20b835706920a9467d87ed084e01ca044c5490a7e0f4c04443e7800e29ca044c34906a202a417480710bc62aac2ae85ad0a920d6c84a82570a6e0fac2a28357170a11443168a6f002a003c1b8821719f602241f3899a94df02a42f185ad06920d441748071155615745c2841706ae0d241528009084e1d5e3f68cfa8bc7157c3ab85e294bf11e439c49fd800e10ac1c1490589aa24123f6ca4f0a6e15241f5877f03721fb452f80e701c627f2535c1110d421b7406b4a6586ce1ef2531c1bb036e01e2529c463144d0fe625d83f8940b119452149979b560efc0da81b7096a12ec0a780cb1b35264e29b81b5036e14fc0548bbd029925761ea8a62919f1c5c3d04807836a06dc0a6480581a220aa3ecc39f031d1dd63ba88050fb21dfa402c79b14d51f663ba879b0fb2156c37447d99aee297420b835706920a942a2862d036a06e46cf8da31b4e185c5568a0501c62f823bacd77082e34ac1a487d90f361ba4270835b00e2095c3ba82248fb30d5c1ad8217082e0d2415285450c5a1e6c4028a5d0fb208fc7f48721100e0b9c60f80a9149629ba403ca5d0a8a0d5c31681b5119e25746cf88071a8925760da8d6d1a7e359430b817b1559233e0da8dd11ad23544403c1fb02f62a123ecc41706ae0d2415287d88eeb0dac3ba47d98f3615141ab862d100a01c429b854907d61f62402c5ab0c1d1e6e2708071082e0d5c1ad83490ac215741c78391054a095c3ce8cfb1a5635dc3cd8d448fb3297412289968f3706ec0da8a5d14a605ec4cb8087130d1386270869500e214dc2a483ea8dd3105c2a2853720f6233a270c1bb037213840218cad0f361f643bf84e10d92105c2a2835706920a943748d7714ba16ac2ae87b90c5a183c23c8d9b048a0d9c39946e9837606e437447d980e233ea374c6e91326006c4ef479b837606dc3a085490a7e0f4c13f44e186ae06ec1ad81b9100a0872038c357037606d41ad81b90f1213843cd80710fb20e3c40347d9837606d4270809706b608fc3cd83d50f120d5c0dc87d903ee085c006803d073e25740ef87210e321d4c3af8b21165236d24aecd7d12ba361a038c4e1037606d43c4841706ae0d6c0dc8a7d14ca1f640fb8217001a00f41cf8d2b00e2)) (q (ReplayFast.packedGroup 6 0x203e1d4825c87cf101c20a8098860b155c22885a906f60f9c1c041778cfe2bc418281768127102c04940eb84aa03aa403c51109a90b7616e85d28ffb01344be47fb800e13b62ae8479087610dc1ce887b0a2613b4181825c8fdb144c202825c848f09a41aa8347048d1fae28c83608fb7156c47847d994d2107a3ccc24d03d914ae00a855b0f32075413d81f701b603ec21e87d8829f05540a783050f69024e049852a8faf185c636865e8f7713044c447a98ac207ca05fc275017d1e9e30b85bb0f5215ca2bbc3a10aee1f9239ec1670e7a1e720f7c695056610140f7402598c600923cdc0970a7e027234dc14f0d36054a3c5c85b0ae508be62584cd02ce0b9c117815285e30f5c648854c82cb0bc40b241b58aa211f40da861a8eff11ec0db477587b21cfa3b3c7571e2a11ec7e8475788f211f478641b78aa206dc21d4687873a21ec145405f84d6017a19bc3370d0d05960968164848306c427380d104811d0e35583ad17a91c9e28983ea864f0ba419382248e131a3c33346f98aae16a45c2405b8df2033c02d805513391be64df897f00b22942374c04f09821972368c44d0d5e1b241c685c289bf3d7c7d28fab1f52096c1b2804f03f6137a364c37d06f6001c363c55108711abe21984350aa22d7a1d2c38314da0dea12cc32504b1056e2b283a502b51a3e188868e819f033c4f380d1165d033e06a80cf13d11a6e19481a88d0f148c0d240f381e6002233fc84321bd18ee27a8621881a0972307c4110325182e305860f13c6039c4ef460f81c2038c576460b950e272c0728a848beb17d456c45ff8aae0dea2f1c40507a51746290834a8b9708b41e485c98b2e168a2a4c597165216043c587a6874700542b081f103e600cc4e7832d07450bfe224825c85c706240dd82e305fd15161b1869b17fd03b6149846901d914fe20589ec833b06740cb80950452064417445378cfe07e40ff8f8a89ff3b040fe8eca89d707ec6fb44e183f638a225bc3650f79123676e827d1f8511162b0873910f6144c12e43c18a2613b4224833d04ba0a3458541078aa610da039c107021a12ac0394271832e041a108c3db04e20f02107c20f042206ea217c4ff06261fd220bce2b04fa37e21fbc51906fe10141b043c7886e174421d43bb8b52114401dc03b086d0ed60ef9051071500ee01d898a874700ec476436180761b1a1aec03b13ad0d6e01d89b686b300ec4c64357807628321a8c03b12cd0d2601d88f4867b00ec3fd43238076220a0e4c03b039109b601d826c847300ec11c42ff80761eea125c03b0495018601d806085fb00ec24641ef807607ba123c03b048d096601d825885db00ec25b429580760a52016c03b00590b4601d83c6857300ec1d142a580760d82147c03b06b90a3601d8358851700ec853426580760a3212ec03b051506ee01d825c8373013400241ab8076153c4db861303560b1c45441b78076153c1ce851310f610dc0978444836b153c15181f30c1e0b442e584a90c59064e036888a8277066c61b40a9832e2bcc03bc10700e70b1409340718076032400783ad08f60e5c1cd854f0aa6052c1c082f308b610142248984807701cc01d81bb036e004c03c83c3036a02a417e80770a9214dc2a280cb07ee12d40388363000a1dac09d40a9807606dc0dd8073002601e41e18077149600143b5813b05ce02a425a83bf1b2901ce03985490a7e0f4a09dc077027600ea0c5c39f070104ee4cb8d9480e700ec0dd81b5036e04ec3c4880f031601c425a815114f22a0c04c8097044201ca0c5c13b070a2a0a09dccfb007604ec0da81b71b2a062c03884b502a20b9c0c984bb1b55064e09d8d9a831700ec03b8365000a1d54526800702620f643ed41198aae046209dcd9500ee00ec0658a79096a01c41b18a2d0eca0f0401d8a79096a0f5c03840778e862a0c01d81b5036e1d9c0a7800702a206ec2a4853f0e86026404b8251101e088403b83d300e706e40dd878f0076032c003854506ae0d442a4853f06b608744e7828503260e340a0820680e301cc6c881b903761e3c22c877f082e0d5c0da834900e2038c0728265054a261c20b835706920a942a4835b043a42540c5813b00320eea132c739037614dc0da85490f120faa0d5c55d0c11052e2a7838f06fd01c6038814a83270d5c1ad821d031600cc1da414b88b214dc2a4814b0f360fac1ce414b88b200ec0dc81bb0f1e14dc2a4899302960fac39c414b807611643bf841706ae06d41ad834903720a9410e818b076a0054004814b13a6039c5004071837206ec3c7845900760d5c0da835b012e01c43c4880f13260874110818b076a02262ad8b7680e700ec0da8073036e0bf417380a90ece3444525877f06ae06ec1a881b90d32364435c878f0f36138465687b9073e28bc14480fb052207dc01981f30d9101ce0398a0701120d946ca4089867a17246ca803b019629e43b38a2d0eca06e40dd878f0ece0f041df83d5078632b43b3877f022228bc148808919f635dc368847914b902260dc81bb0f1e105c1ab835b14be1ce438482ed0f46087a039c03b067a032c3bf81bb036a06e453c876700e602243c78a6101320d944ae40898efe3454088904f196101ce6c8803b067a032c4038a79010204a42a28357037606d40d581b706a214fc0dc8099012e04f4039898f138a27444bb8a190cd2) (ReplayFast.packedGroup 6 0x108c2ef8772823b0474320866d04762ed45d88585174906c630c848c823b15442a786490a021d84343407b869a04a4066823f0aae154400385d300f201ec115822102de1fd4327852f09d61164080811d084631943b9411d9d4a3f047df82111f6104060798fc109823ec2079c4bd097e3ee2034c36b0a9e016c00388fb06420a5412480750252033402f80c3049e07cc14d81bb0a6a0c842a7805b000e23ec03a8129019a07cc080839d0e4e0f5407e80f306de0a5402f823f0ab6155c12185bf040606c42148069023a08840518edb01e23b62214cfbb097a3eca0d8c1b11f863b742468fbb135a39d20d8c06909c63b6c1b3881680d30c0c20b405f8a9e0eb40d8839880b7032403a8129052a093c2ad855704860c842a785bf0aa2125c1ce83991622297c2398431084e11ac1cf836b075a017c099868310da097402d870905d21404113822b085201a420b81ff10fe1f92034c54f092e04a42df85510192153c1cc83ad073a10c4436836b084e01a2214c0c90a9e16fc2ab848d00d1016e2a880c910da04a42ab80070c9219442178221085215e402585991dba123402d8e748b33028c76c857b86ca1a92051c0cf0b2e08b4051827d1ced15e675385091d12138e2cb80a2892f153c0a082b310f60dac1b787270d5d0fee2cb817b04fa2a8203ac295047e153c2df83fb092e138c13e8295047e156c2ab8243064215e474a859711c6171433a88170ee21dec1ed8075117515e614a823f0ab6155c1218578837306e44c04579819609f42a786ef0b8a19d440b90230ee21dec1ea81c500ea0e641d68e2689c7125c14a823f06423a2475f80cb09c63b6a272c8170f861862271c367102e0f6c76c4497852a08fc1fd8edd04fa3b742ad855704860c842a785bf0e8a3a9c24b804d1f65125e1b386a3000a1f1c3be807487f7155c7e183fb06ce0d9445d43fb8aae153c40b83d507320e7c1d6861903fe38aa189c1f50e1a1a7c1a382a8861f165c0bd8888860707fc4c642f787a20df20a0c38d028106c62a783ad10aa05060a08519069505062a7800706fa0e641598303084e08ec0a0416f86262732051cbab14aa03444fb40698ab610bc0518bab17722e844fb84e50d1215ec0d8849716620c3c03487f502de224c4cf80510da22ec41fd82f7174d028e2ad85510a9e1a342cd859909c615d40518b9d13e60c3c03484e50362125c3fa816f1126267402884330da22e7c4c88b9b0d26141487f8a9c89c71a342178bad174627e42bc84e30362125c59a830f0fea05bc44980510da22ecc5d482f78a0a1d6417b487191c6237c46d882b0aea0344473842f10a51bbe094836706ca238c2cb88ac8b7f104c377839880eb110c58f85bf08b20acc1b5836f00e91a7634e817b10e127ae11f829493d3012c532464d995e1c5c4c043418c9a0d024f3c3c91385278e221833a93bf0d944eec91d0f41276602784b693af12f41a049d5919e32ba4e9c459067503c61b380f0930f02c44c38329012d24c626b893081e3153c07849bf86ca013c3514999809a1a8a0e4c29d039126461ce87d10c0525d60fe8c8a803326444ba8999003227ba49ec355069a08f419382268df7013412286fa89e7101427987ea8c7713bc25c84d489e7146449e414389e6050a268c5130c761344277908c842b09a40f28214937715840078855075a23ec3f5839891f705fc58841c583fe0712120c497048106ae2a881aa8f770d8c52c4775809e1eea1ffc04d0ee9033e06789be84230134108415b87fa056a054c0c7015104ee299813a815b0ffc05647db809e23ea37cc4510df1178e00787da84e3031c138430789de178a12cc2c304b1073618381cc8ff716b43fd47ed89de1fb23bfc0c90efd18ee253863a925b148c49647dd8aba1f721e6c365079903d62a7839b001200f407a8a1e882b105401b893883a7074c0f84025874207f40128ab88fb30d9c3ec43e7800e027404c83e7137630d2243c48706b10f9e1f38c3693a308b458643f986ce0f2402483f88b0709ac2c149cf89de144c26780cb1361019e20883d300ce0e0224cc4a1082a09720adc49902b5272e238825c937710441bf4985887a0cea465c2b916b9069e28b83290292069a3b0c51b119513fe3b08682896312c44c284fe8b3b13bc288825c822b04542ce80e701ca26ea268c4ef0a2613424e3c55d08f20e524e2cb2b0ced26de47689a1899609724cdc3d715ee2c22150c4bd10950a76150829d037521ce2ae8872932f001c3f5839a93270d941e48a30931b165c1cf8413115618624c5c5ad08750b76058823505b9261e05887f88c1f183c4f6841506fd07c62b081f08e0b19841e943bb86c61c120e7c4bb039d0cce2ab83ba845f08bc00442b186660ac24c2c1f903fe3b524bfc1ff091913ae0858109018e069a258cdfd09d637d2169c4b105a618aa0e6c6430399121e2998541090d1f2613e8a8103f618dc3e4497986ca01243de497787c225ce1d4839692cf265431284490701257628985170139247e1b385c4920b130c2d687fb0c3603243bf83c105e5045e1b3811691eb11444d048f184862392373c3010ac2151c50486e691db10ec21c88a988e61966226825c8b8f171c5404139808e04e203dc0790cb201ea373c6e70375220e20683d2895b15642d484510f46063c2ea84ad0549216e2a785530bb5))) (q (q (ReplayFast.packedGroup 6 0x386345891b1062244443c885711d2143c15f80e10481033e7bb8e811dca08b4067468d92c22234485896f1282239443289170d1a059628781648d4f2f1c3b08b7c8d4b11fc4e5469d902a16dc2d9880b17862082347c38300c20e02344c00700620e02330c15910991906347866c89ff0d941b18fa4895b240448685b312150ab62ab85a70aaa0ab4300851b09fd0ab6156805f06ca0d8c2ab8451002620fc5c88381079e128412e84731f490ab602f85a70c82192402f84510aae169c32085d50bba0b3428884ad055a0c04142464188a21984331860b05fa0dce0e683728c171be444183048bfb180c0628c35068e30622f8c5971081168e11681fb0b45166e2cb815910c114d649a85348af319c430b862512dd09861bd89950c6a0e0c009839f0f460d9402c859104c20d940ff8fdd1e2209f40888579105516461b28e191c7a38ec71c827d0c2e23c202cc36500b2386471e8e3b0b2238e202cc36500b209867bc8f771de63dec30b8111108901661b2826100b23c4c78885918b3632ba02cc365022203ec41988250d7227b438787ff038632bc02c8e8284c30d941b187671fc6164407d40ad9dca05647a440199bd2391473482450031020e1b1884f10ae2194426885104c2020c05645ed82221ffa2dac36506ce39fc71b80a11d61166e30b878a8b33211c31888488af31e8c12145358ce22122135c61710c900ae86f89b3013209ac015452d887a09ec06a80d30bb6177429e89a91379140e19d8ac50a8901fe232827d088601fc58f4501801e00ea275c2f308f6154c1ce44e78cee0f7c64844e58526308460085f089c707f426944df981230141a785d2882f25fc20b4497839604b43ae444b83fa15c2218c209041606ea1a8c209041615641a88283037510be08089031e7612ec3f940bd8bae2b1405e44298efe15521fdc4610e9107a6018855103d10b0e027804d1c810ade7348e591ca23914742826385261bda12fc1bb0496085605b87f8842311943ec41f5838a029e0538ab883e707fc35341e586ca26620dec031134506be01881ae8363118433b877b0c0906be23c81b6834f1c54390845c834728ec58641a180260f3c1be416589ce06bc24980d50a5a1c0c0b2415f80da1b62016c2cb00590576161821481b70d1c06d41318c2e1f3c2f6411d87ae086a07ac44b08da10ca018c55b00623b0c018855b1ec200c42ad81311c2e155c7b3811d1e42032c7b184431eca03d42a7815d009a3a6c1908537043226345f3833a82bb00c42ad811d1e42032c5328f628263156c01885571ece047479080cb1ec6110c07a854f13a62152095c3ab08d60e6a08ec55b006227647b0410b86ce17f207ac0310ab62312078c1f303ea07dc11f84e4806300c40988ed7006204c407880f50216047477f80c91f4e04ac7c2832102833a841508fa482570d9c0fd89d4823b00c42ab81311f55042e018855702623eac08580f10062155c2ad813109be3e12085c0f50b2e09f406f80f1025200c42ab855b0262090c190826311c63a84025817b146e2a8411581a1044d03d601881311f5103c601881311f5204c4018855701e2032c7d58fa706ce2754098803101e2032c7d3836703f63e141908ea103723e92078c13100623cda06ec04b063d016e42a845900b5036e13a87f881af035c06d8b470b722d6206dc5b70b6a2d2206bcb35166616cc597408b8a721294005820680fb182c0ff81fb1c39014e029825f21f9016e221827d163e016c3b981f70db61af439d405b995e1f3458f4031806201f402d836713b9016e03e803100b6153c2df85570ab63b3c7c682430b2e110c13e8bab06760dbc5f3407d8aae3f0c7d980311dba03c404588eb009209f422183670a9e001c19c85c506761b74811845901ba036c3a3839b10aa055c115836b00fa37aa045ca65006101ee1d5850280eb013c1b289da806300c4034c74513b23eca018c06900b6153c2df855700623e247de8fb103f6165c2e58e731db6155c2ad800704fa090c5748219075a02c407a403180b6153c2df85570ab6032c12180311f1a3b3c7968f870b2e09f41b2804f0cae387442a847908d63e3c3128617176d00c62cb81fb0a9e24743d68b29073e0e6c1cc8431084e0f54364815f078608fc01885a280d3016c2a785bf0aae156c034875b02523a7c7528ea703f6032412185970a123a240518e8d1542238c4ed87250f0604ac36f80e101ad01a602d854f0b7e155c04587090aae156c2a780750196032412180a300f63f0c3a2848d1e0a01a47e3407b8aae156c03a82430192032c03d40a38d26068c290839c8117016c2a785bf0aae156c03a80cb0192090c15b808b00f701ec79f87d31f1a012c0bd8597111206f2045c5570ab601d412180c91f161d142468f05048a1a741ed8fb280f701ec7678f2d07f63be203dc55b000e07ec1228cbd0e421c6436690230ebe32bc75d8ebf02f6012c2cb8b291516022c1cf8219013e03d203acf891f7609140af83db1f6101a60bd86551545017e1b383651f61016e190854f00b60acc0a0839880b7153c02d800711f60c8414a824900ea04a4066805f01860574127855b0aae090c2df839f06d60eac1b7806903ee079410f82d9069a01ec101893d1136089c08e810b085212f40518ed8823b3eec0518eda8217153c2df8367036204740d3810b08b2) (ReplayFast.packedGroup 6 0x3b8406a80d110161ffc1648c268563021c0ad4241814220820adc36506c600647e980c308a23f3c32a844d0cca0b2c089c36506c63f3c7e8899505ed021e0d080c300320d941b185e108f211d423e846d0eae3f4c7578e7d0482114422682fd1f9e09743328ee1143e005c0078655075e211c48c811302b60dfc2798411126e20840428087056222420adc1f706ca0d8c2ad856d1eda25ac116880902b615fc388424186ca0d8c0d080c308f239f400c8fd308da16b4120800f066a3f3c2b68655072600c42ad84391eda1494116896b1286231c2db826f047a0c24473439386ca0d8c73e85ad07060e0401d8ee1081a0f4c06584fb09fa3d141aec15910cd0cd61b2836308f239f4757875708fa16b42ab8b91070200ec20683d31dc2032c27e8f450d2605ec330424186ca0d8c0d080c308f239f4757875708fa38c405f80a104823b820b1c36506c63f4c7e786551042149433284fb02c610e20d0c2eb03410c3e12e83b305690ac615888d885fb0d8c1b28e311fa63f3c32a844d143a199410b8ee085d7030c23c84fe856f004c2ab84511722049431083808343030c15b81a1017613fa170c36306ca3f4400c8fd31f9e1954175825d056a0b844ca84f105ef0ab47e642eb875e0b2a170c44d0d8e049205dc46b08f611cc1d682b504ba02ec50f878e8343030c1b283631c620b840d042b781860adc17581a183420ad6009844d05ed0686009846b08e6097415a81a085d7030c15b82e188e611ac00983a904ba05bc09242b7802e030c00c836506c63f4c7e88fcd00260a7c25083b30a760f3c5c881451f9e199415b429f86c60d947e680c3053e032419982cb86c60d947e68fd100323f4c0a28fcf0caa185c4b585250cca13dc27d86c8856f1954156c61712d50a7e1b283631e1a3f4400c8fd301863b8450f8111053e122c2a084a306c221142ab86171f9d0a7e00c852f0a22146c182883d10921994318884684ef19947e78ee104c7195410bc111108d0496226883e81870d941b183671f963f5409280c307221f840bac36706ca3f6400c82ad1fb5030e1b38365024a3f647ea80191fb6030c7eb81450caa185c4b5866509ee199c0c7834d042d030e092836506ce3f541b18fcb03ee155c14f82b70596287c0ba85190186122413b83e10a72127c668417586ce0d947718e371e1e04447ec83631f961a547cc8293055620b2061c36706ca38dc1b18fcb0a3209dc061817504c50b2e0fb836506ce3f54092829f056e3f641b18fcb00323f6c240839904ee0f5400980151cfe3dd4404870f0f6e165c51142b786ce0d940928fd91faa0d8c7e580191fb6158410c893517d20aa214fc55706ce0d947ec83631f9600647ed8459001e26ec3558f99053e12041b0840f055b24d4154c5970ce225a214fc36706ca3f64787867109c904961b2836306ce3f2c2ae847f024a0a7c1d6800f04ed0a7e1b2836306ce3f2c2418f0f0aba3f5471b8ee3143e16fc08885f0850f169427d85d50c2a15cc3d586bb01f63b8a13bc55711f60d82061c0bf04ea004c47d80c284c70d941b38f0f1dc6090650f85ec824b00641b2836306ce3f2c2ae848308e215b41208fdb1fae19547ea85bf0b2e25844b286650cce14ec186812511c5085e27d866710c60d3c10f412586ca0d8c1b38fcb0d4a00647ed86550b6e049410b856512ca13dc49f4217923213dc488412586ca0d8c1b38fcb09063c3c23f83ad024a38dc10b883906ba211a120c36506ce3f6c7eb86551e1e3f541b18fcb06aa0d341678667108e25ac0f589650aca24641d68e37042f04447714181a12a315413b81f082eb004c00785b482df00c400440198032017a070c0e112c2245c2b488ae81c3038444e8565115503862b585671229006627f84790b5e006429d84c501c213ec27b82d102c700c45c240e18c9e1d8432440d7903e16cc41040cf911a16cc448408387520aa41bd401989fe11cc23c85af055a1a9c21280190d060d0c1a2808305fa0a1a041c4ff00320a7c23984790d060cd417582ad068a17d41a383430b5e1a9c31f8425099a11ac12e847b06ca16841d482fd057e068410b907502ea08f406b80cf1ef23a0c116824080330ab42d784ff08e611e435380e10c960b842668425055a13fc23d846b08e6097417e845908f205141d481a102de060415f907502ea1a1416a84b506ca0b2c2a783930ac20dec10c84110c060adc13180d702c61a7400c8221015a020a131cf4b1e263f8c75a82631f390b2e15f83a903420d9458885bf067a102c20282cb00323d2c789830f1d6900660ba836501ae058c34e8221047a09bc30b808303e200647a681591dd10b2e1b28fdd1eee3b9413e8870857f0ea458988630a9e0aa62028b1082df0d941aa834d0b4208f40b780d705960b0416486e70e760aa47888fdf02ca3e6c14988b485530d9412082a91ef63d6c77984e31c310aa61168e511d0a136473442419182230c2b3889482df0d341aa823d0b420d947ee8f791d06165c11688c081af0d9406b816302ca185c7bd822d1d0905967bb822d1d01058e4a088e50b7225aa070c2ad0b5e13fc23984790d4e1334235825d08f62f0c3e2866d06860d3c1a681a505520ab427f847908d618a40e6816f084a0fc423d83650b420ea417e81a102c61a3434580cf01c2159449f896911122424471816510c1)) (q (ReplayFast.packedGroup 6 0x24401e42cb908221242c38828856325240718888853f166441e42878c2e211213bc671048225542f388fc84c7206c4088565103d023605081f9011909064b7894d0bd223da10bc36712b222244a488f3063a2182102c96f11ae161c4b041a193561b0c45f4181806215520bac17b1121021e0438964817702ec27f41139032044a05dc05906d20dac1b684a1007200641b28b13017611cc23c847b04ba13ec10389670c6a058c0ba8e3906123c4410b8ee482eb18d401c801906ca05d415681ff03fa046c1d18f8682eb0d9471d81ff03fa046c1d18f9c82c70d9445288b1115e20940aec5b3072502ee02c838d06d20dac589839f007200641b283670176130c35284fb1c6e3f547ed8f0f02b622c414386551fad056e0ff81fd1eea0e8c7cc40bb86ca0d9c7ea859f02e9016601c836506ce016424f837506b20ddc27a825d0fd602ec45486950d4a12047ea8f991fb23c3c149859f01c2317447988e90ad2226205dc36506ce0d8c7e5830508ea0b2a02cc0bb0d12063c1e1815b0d2a057442f80590872154c1cc405986ca0d9c7ba8fd51f32016473f415d8176056c0098bd50701056e344836506ce0d8c7e5815b00260e042a8855708720b2c236859c82b70d941b183671f960f4c42f845b089e16b416540bb8176017a093c5971fa902ee28c8689031e006405d84ef09fa13ec22d844f0aa20d8400782430b8611ec31a8105820a046e1b28f7d1de638647bc82631d8d04161b28fb506ca3b64061c27d10a6201446f40bb8a320974235846d194a0e042ab82ca8117127c32c408792e2161449b405780ae206a02cc5970b45015e02b8860807300e4061801906ca0d8c04380590a721504250849f08de11ac7188f0d011632942ff812681170d8c0438365018601642358e3108da128414f4059810e016406180bb089a0414045818f02b5022e04380bb0a76030c0ae812500b20414297808b071a046c1b690ab0bf9033e067887c81a70d94069411b818602ec226810508f2081c1c8839f02ba049429d808b010e07dc1b284590f46098410c8ee51d8e3ba47258ee71012046c387415d80b20414043855b02b7200410c4105818602ec226853b0a5e022c043803903ee00641b283631fa638c4786848b061e16b44f68e7d020a3db4404870f0d72056c018855708723f3c0b183b30a4a19541f8415b8b5a11341b283631dc203ec1cf868908b60dea082c3b3031d02ee0618059010e02ec08284fe824f0d941b182771fa50416239833d04ba2c441d48561031e086205dc08b010e00e402c80c303ee00641b2845908a2199405d847911520cf41d48695043215b413f8be908220b2418480bf01a2034e1c983651fc6006429a8fe481a319547f384d31f4102fe0c08f1281770d941b182fd1e19022e02c80c300320d941b1847b01923f4c0458451084a11347e786651dc219548178e7d02ee3d140b8835c8117030c064808b0a7640bc1b28363018611ec00c8fd3007202ec7e786650caa211c4a18ee101a2034c433830b11cd02ee02c80c308fa032423b847b010e00e400c82f711ea005426a8197020a05743cd408b86c6021c1b280c308f600647e980df0ece11f423b830f04ba412400a8ee10116081c7e7408b86ca0d8c0fb8e7d1eda2024389878d0caa09f42dd8fcc810f00e402c80bb010e003c250849f0115021e02c80390176030c04388a909fd021e04380c3056213fa05dc00f075e02e401e408780b200e4061800b05d602ec05884a1010e122c28c87d08073030c25282cf0072049c17580bb143e021e23b80c9056e0b8201cc2cf094a049c0618a1f08fa021c007815b00720bdc165408788f6287a02cc0c3040a11ac23d80591152287c043878f0822102c3a14087840a030c235805911520ea423d8a1f003211442268665010e06841b280bf01ae09041bc82ad07e2060408881450612211430b86551fcd0fc6423801b12310ab61b280191c7e195471e8145055a38e21bcc36510421ffc0c081110caa38fa0c0c6551e2d035e1b2837880b3030c102847308f611ac04381a106ca0ac405f818107520974103899500b213ec50f80d706f338ec741839306f21ffa06bc0d706ca38941b28e7106f30d940508ea281af035c40a424186ca3bac7258dfb1d1619541204059810e08140c080c308e611ac1d4825d040e26540d082b1073e11ec0fb801906ca1e8c50f893500b23bac7728ee90af23b9a103c5570b52191c27d84f10df1060604382050186068415880bf040e06041bd818f08e608641a586948303030c23d8a1f0d12063c00c854f0aa2155c1bc83990872051410c8525066a10240c0433586ca0b241848335108a20c42b28840866b0d941c98335124a15d44b043358b660cd21c9cf131c7604447734335927e159448843099fc219547ee42c986ca211c4b588211232259400d85651c71081e344818f05620e041be82190aa2116c34a8405040d0ac600783ad057e2c4c344837d040e154422d4205810e068406181f706ca0d8c7e882b1040a003c7e682c905ee3f3c16581450c2e0e7c01c8941108a1e9c0698ee085ef155c2d48b9100760e0425c80c917010b261b2836300323f4c32982c8840b0ac41b28363034239f475780191fa6021c0618e31017e02841028821059319547e785570b52191a102c81500320d941b182051006) (q (ReplayFast.packedGroup 6 0x2c02f401d8ab60bd200dc7350439002e00d84ff0016103405d80588017007427f800b06ca015400c803908f211ac05d83cf081e104407c80911d6a3a0c0a28084812314ec2ab84510342020a02ac01d0036032c4c78054810b3f7471d80a104c501561b28fb4803b13fc00d801d00720152035c6551f7101660658379081a0da41d589a1086900762d884ff06ca0074035801908f202ec206840f028a0162035c01b06ca307c7dc405981c23f8200ec4ff003618bc32a801d00ab01541b48059080a0e5a02cc4ff003601541b4844901960de437e89b680ab032c1bc8435086e132c2a9855101060974652882e803b16c427f847900aa02ec29d840d08220afc332891910420074156405589fe11ec235847909ea0da44548665081e104407c8145143a0b2200dc36506c63e9400d8055081a02ea02ac00b00aa006c349847908e600e400c836500b214ec20784d5060a051433280e11d663d24788830902e9006e0058085080a006c39385ad0aba1014057843300620da44cb401b810a1014005805506ca006c16983eb0a62048409183ad06aa0b3c5a180e11f65006e042800b00aa0d9400d8e8f06960d940058eb71d6614c4290851305c2189475a86170401006e04284050016015400d800f10aa0eb43c7873b0a9e154c2b0813f02fa0e044d2815f030a0f0421d83eb12ce0144035851f01ce0aac0898a6701d20ac4048811509361a2c1fe8945110222f417d872a82270d9478a801f0481006e042800b00aa0d9400d836b06d20db41c7828d086a028c170899501ce0e4c780810f86ca041c07480c38c2e030a074c0e91299041e71c81111dc9039e1b28367108a208c00f817b1e9a22b430b8f4a803f3c5478886171e25006e0428405001601541b2817d05660fac2e885310a3e1894155801b109220b4411883b0bd2039c78a401b82fa0d941c9801f00160d9478a8f111df638140fe8617122e22bc00d8939103d02160428396803f0d9400f80c39c7a0444774401f803e22041558090803f0d940bd80e31c1a3cc47a48913003e134a042c739001601541cf836907560eb41ce81210aa615742198543010a0aac05680b3052621d447780e3105902ce1b28f86815b0d94780409181ca038c43a408580160d9475b8fdf1e2a38f47cf8ee9061a0444042405588f6032402a90ad020e0e5a02ac0c908f6101402a836909a210d202ac39b0aa61c9c179400b8016030c202836506c602ec0488fcd07c6027c02a836d07560cf43f6827707a213ec27e82e121563a0418480ad10cd027e27a82fe8123030c005836506c6165c04884f508920cf47d240918186101405d800b06ca0d8c02a809107ca144c17081131f9d0246061800b080a02ec02a836d06d60d941f183ab075a0a9419e82e1086a10cc27d80c90b5a167c090896712ca258449f815d108101562028689086a10dc28987ed0aa604ac1f2400b818610141b2836706c63f2c1f1805500b20acc1cd8f991faa153c2ae8fd90016024412e80b3031e2c4c04f8f750432165430f80e10a7a2092059c36506ce0c8c25484ab050e3f5a04fc36506ce3f541b18fcb031e2c4c7ba82190c3e167c455409187860d941b383d109ea39fc0c785970b463dd2005c09106ca0d9c0618055080a01647718fd5021e09c47a3800b07a213f42cf859b1cfd002e1b2836706c63f2c061840500aa01647ea82b31f32043c0058e3703fa02441388f4707c63b8c12e809f0646313c0c78e7f02e208640ac884e813f043c048836506ce0d8c7e580550186101402c839b0aba3f5c04f8689096604241638626813f0d941b383631f96030c202805500b23f541cd855d1fb2185c1598f99021e002c71b81fd1dc610f425487c9122e22bc7ba801b103e14fc0c980b317ee26aa005c36506ce0244061840500aa01641388f4706c63f2c1f1839b0a9e3b8c2ae8fd91faa2c4c00584f5064639fc12e81711fae0564254826a81230d9c1b283631f960154061840500b20e6c2ae8fd90a9e3f541f18f0f013e003c58984f5064609747eb84ab0952185c0488201929a2114074c0e31119027e1b2836700aa0d8c7e580c3080a01641598f991e1e0e6c2ae8fd905263b8c7ea83d51c6e07f40888b970e421c7435d86eb16360084074809f02f2080404b405586ca0d9c06183631f9610141e183ab075a0cf471b8fd507a213f42cf8e7f0b2e218402a81f702b501562cb839f131a152429f80551035030e02f836506c6030c7d2427785720aea089c36506c616c421982bb0b5a3f4c32a811281870fc4154836512ee21cc1cb8739073a0e7c1d5836b06d20db41d682ab0aa642ac21b8433024213bc15282b90a2e14541f38099013a01b40358279047e068406780c31db106862a9812d0c560d3416687d4825b154c42d82f70ba9033e1b28fdd1c761e447ce40c386ca16c44ca8525019e030c7a682771e9d030e2d882eb025a12b419381a10602030c08d42eb90b20bac43043f18552032427f8397073a041e1b4810686f313bc27a8434855300641b283631f4a3ee443984731f6e02ec7d9840f0cf60aa21bac0e106e90dde088882486eb0c24164401d803a22c21aec00f21550c762c5858912d102164118085106d0c364ba81fd21650bf614b866b061a26aa17bc30d0cd50bae2c2886a85c311442d4843284f3302413c84de8123) (ReplayFast.packedGroup 6 0xfc001812100ae0d942cf801f011a005413f87a30ab6022401986c50fce0e7c226822104ce1f1444580cf05120d1412b839d001202642a9842b125a19440358086811b002c02f801b007e000c03b8121062a189404587390b3e023200fc05706ca225c46b88d51052007c2b38106811b021415580ad00fa24b4046894910820394479408d811a161449985671145023605988b28117006c005805f011a0c540018077007e048404586d109e211343d182430a760d4c15c8104811b022c005805f0da213c429d8077057211343d1801b007e000c090838d06f6155c312859f066a038404981f10109022e005805f00ee006c01f800302420d94045808d003211cc1c6866504ba102c204862506e90236005805f011601dc19e801b007e000c090862500e60974145872703d2148404685610746074c0f88133012602b40618aab0cd202444198841108a208c3ff8849053e20ec26e8401091e02aa048c365021e0e4a046c00b00be01dc312801b007e000c09080570556044c03e801500661b1460d8289068a095c468882901c621ba03ec365010a01f47b040738016017c03b801b007e04841d4840904fe0acc07080848007002c02f801b007e01dc02b8365000611ec01c83150c4a01541ea852100e6097419e8265081221ec13f82b301c21db471c8eb31f363a040468f7680e7017c0058077003600fc01c805508f60c5402b853b089a08ec36887a3012a0d4c12181f1112e2334464885101aa12c202ac0c908f642b41cb84eb0aa60ea428b8659086d00e623d80c900b1006e00d800b00be00e40868219025e024403b8055088a1abc1b8818300be10b400440558036002c01c810d0432158402a807301be0c4c39c825104750156005803900be01dc18a856d00aa028e22680e880e7002c01c810d0036024402f82190e720b641d48077015a032408488cb00b20674365401b80be002c03b8039062a15b413f87a307521134074801b021a0974039839f00ae0d940518efb1e221e4470240a3801609fc1cf8039021a017c18a801b00ae033c3d183a900ee113412e807305b2156c00a856d03ee028c60f85af0572091c10e834d0d8619b4327864904420cdc0878828814719941b282ab014602ec4a8884701ca23e205dc05703be1c643af836516520c2200dc0bb0016017c03b8039021a0c5413f855b07521e8c226801b04ba01cc16c856d06ca1584104873903d609b429080e901ae2aac33280bf021e21044238597061102fe1b2801f017e25aa061c885128a038c41e40bb801600e408680150f46017c03b827f0ab60ea422690cd003700e413a841513da0cf439c801a8167159c4b7408b8aae114418a828f06f5015e27f813f00ae08fc0f8800b06ca02cc03b803f01f2022c13f837f06f61fec22684510c4a03847cd8e391eee07e432088ab113e15d4458408b81f2002c02b80b3007e01dc11f81f106ca0e7c1d4808b062a039c05d8f9b1c72091475980c30d5e0dc4226800904ba0cf407480c9013a3f7c09082ab1e22148c149810713fd030e005836513fa0ae429280090612005445881f91eed02ee00580f90166015c11f839f007e0ea404580e7062a01dc0f880fb0aa616b42d780c30f460e0c35780070a4a0e7439380bb033a0162061c0b301f616bc2d6800b01f2015c11f839f007e0ea404580e7062a01dc0f8844d04ba01cc09082ab01861cdc33e40fb801603e4059813f00ae08fc1cf803f0752022c073831500ee07c45b18371089a0974039812101f610ec07480cb0556030c29181910452269c195867d0c5e165c10b40c3827e08fc1b282cb040a044c061839281f703e400580b300ee04fc1e0835b063a24ec2c3892e81f3002c02b80b3007e01dc11f81f10aa200c42ad85570efe048404280f907520dbc476843705a211e42928995017503e602b823f03e204fc00580b3007e156c3bf8077024202142ab80310aa2153c07086250c5a11e405782c70c2604f4114408586ca3e6c7728f771c723c440fc8376807f01dc00786ab0e860eb401f814b0aa200c4205808506f902ce09f805700160d941b380b301f23f52059c13f00ae0d941b380b31faa38dc0ad88aa81670d941b3812680af27ac02b40a39c3e3bec7cd8ed31652127407d4057801600e4086821904fe0ea42ad805704ea27b439a8a2080af002c01c810d02ba002411f805701360d9405982451d45015e0058039021a086413f83ab07521e8c2ad813f047e0d941b3838f00ae3e6418a80e7089a03240658f9d05b203a4136828b1df6028c08782ca80af0914005827f071e0eac1d48039027e0d941b3805704da09747598eb10a4203242cb888905b23a3c4a480e31081015e00587a3027e0d941b3844d09f23f543a085971cfe015c491415d802a08620a2c0970a420f9209fc5a104e63302097c031036d048e297853108ad0456003803106fd0436355854f10a903e635583ad0e76155c24a80e081d315742d686870c11039e18a8077132a18b42ae87fb0b5a0b1c1c18613089a1a1a039c0c900e6148428b84ea8177048408d8163096207fc2c8408b801601dc1b2803908e611e423d808b03e209743d1820704c205147728ee91dce12c430b833e812300e41598218810b113445488cb136e0f1c1ca407788920eac344812f06f5016603b810c80ab1fec0d783828017))))) (q (q (q (ReplayFast.packedGroup 6 0x3c8479e80e501fe158c2a9854f0005027e1d082f080073d044c0854d0e2e1d4c75f809f019203c479f827d0006071421e85011c1103c6228898f11ea03c4323864302e503fe2b08f2c81cb3cf479c89df1e4101f60ed85630a9e260438b86a904f201f40ba40a387860e7c08a409f81fe3d0203fc5530a9e01fc007803b087a09cc01a8e4711a6396a03fc5530a9e38447098df31bc609f40098163000501f62288b12806f263c15f88f480530f5c146401b81ca04f4014807f00fa006c79c402992c6223c16d82510546036c3fc869f005200dc05880b9001204545fe868880373a547a1801b109501fe072807d027a04ac04f807f1e71027e0518963111e094406d87f90d3e00a401b80b10172002408a809f0d1104ae2d6812f010604ac23c8a5f10f6002c11d828a827b01f479c813d1e863d0479b8f3d024e1edc2cb83d7144504f603e80e5025e3c8409f8e9504ca3ce2097c88f0642094409e869f068e0d3c13782e9044501fe74a804d056101f6072807d03a23ce403f86d5006203c679b8e9507fe0f248178e5680fb01fc0728f390f7203c479b8f411e7e3cec79e812700fa3ff414883fb05b63a52078caab00620c8474a8f37009a0f64146407f9e42039479c807f049215ea03fc0e51e420a543dc80f11e763d0479f8eed1e7a01fc75f40f18f722aac09784591e823cfc79e861704c60a440784295852a1ee47908f41053a3cea163c46103590afe22c84b513350ac63ef8f36813f12e404f42ad8fbe382a155c46518f90a7679f8f3d1d7e09f42218002814f029c3f242958b5e10a2124c6d5009a012414a8e9905860924078823705390aa63bc807284b30b6c128888f02e6096411240d18cba034452142a5836a04fa14fc4bb10950a365138b8f0cb90a2622c80ec820f03240834273806a3972132c04d0369098e3d8812682bb1ff433b413384c60472072cf2d04e604cc132827301ca106479489b502b903960728f2120f600c4143d04f02f6408c0938fef04f3117470442738d5a0392136c781024d05be007816e84d7165c4f242659e7609940998f2084cf1c5c0c2426581ca16b41e542639ffa049a07ac5ad0a7214c426a80f484c3020c23c85ad015e10dc224826118b10916122803284c3145400541a3845a068a12bc3a107ae196a120c53b09a9088618d8876843b03ec3904217824e111c0bd40038006171a0d1c0030345037600180dc8263000c09840f1800603c2104c0030cad06e600181b88273000c09c4205800629aa100c0030fad07d6001877683e7000c37841f18006205a0f7c003067107ae001861883d3000c1af41d3800617aa0dbc003146104de0018136836b000c18f41ab80061a620cec0030d2d064e0018a2c831b000c350418580061e820bdc0030b89056e0018a28827f000c33a41278006197a002c0030009043600186be81cb3cb40728f40821310f451a40e5827e3c840ad813300063ce42ab810901ca3d0c5158779024e0432072cf3d01ca3cda084c557027a38240018f3903f23d0c79e891f1456039c3af8779021231f41cf8bbe821b0434705415b9e42056c099c003026505d679e8f3f0cf23afa0adc15b1e7505c6228830502fa0dec28889b082c710f401d415d82c23af20adc55721b9052e228898f11ea081c403413f80063c843dc8132827b003c42a83ad07ee0e62099cf3f1e7a07ec3d086371d7d049e00780d71e6d046e00184e88107020c04941138ce20f5c31c858d0aea0ee2087c43d078904362308c7c82130e6c22c8c7c820f000c32f8ffd01fd0416024897c81ff3cdc08e8eec81f7000c35140f988c203b600186330cbd03a60fd82930155039e0fc80aa81cb0e842a240e383de09fa070c10903ee117a06bc4610a050356487875081a7217433b40d187aa173a067c1f703e21ea411f82910b1d02fe007855d075a02fa012c4630049030e2ae8007017f0e6c47d847f06c102ee0fe80aa81671194149892b15fe3082056c003119e2742055c0030805028e2af85ad036a155204cc1f30fee07d2012c1110049025608880ec81270b8418a812b0fda0e72041c47908e611ac2ab8451040e020c12e40918006260a046c33d072d022e27884d4810f156417a408596120f5c58c407d800611845124077898a113a039c003145501ae1eb8b8a80bf1f8c521403d8956129c01e40578132180c07f8008807f063401e403380061cca00fcb570ced006e25d84c11e75006600187bc801718243cb8612800713fc02f800b06ca01dc00d803f000611e448283150242006429983a912ee271c13f82b300e618b41638345035201f4780401980be000c2d68479001601dc00c8031015e06ac21b401980be000c3fd8479001601dc1c1837f01ce028a001c00b00be006c01f807706ca000c00f8473006622a412e87a300320dec10382611bf63b1c1818ee48033002c02f8077003e00cc45487a308e6097400c89350116006c01f800302420d942a880310aae23b406986250b3e13c41568163023607fc18480868067007c00c84590116002c02f8077003600fc001812106ca14ec1d4827f0d2a015c2ab803280af022c1d48695001609fc29d801f0032116402f8077003600fc001812106ca0dec228803381a619943128085055a046c05f81ff01a222c200fc08b12e6002c02f8077062a189404587390036) (ReplayFast.packedGroup 6 0xb5c1a2862c811306e404481ad00723a32044c0bb0aba06e40d680cf03b6106400c8049009e390c3ad8235006a020c04489ab18362fda05dc0bb026306e425b804f00de3a5205dc0cf037206b40388ead1d563aa47538671052604c2038c0150ab616a45c884510106092c41786470866424c0d04055852602ea01cc77f019211ec00a80710072154c21d8055007506b60d681d30aba11e404941d3835a06e47558e9b019e061435481d31d1a11ec064898e83a70a4c1f48ea6835b033c0c2871703723a9c74d81fb0a51058e38b8528807311ec43d90ad07d614c42908071007101561e0844900aa0162067c1ad019e06e475380e58746038c0fb80e4819f033c0c2806f02c5033e0d68561019e06be2d681af0aa9033e0d6856103720a540418eab1d5a3aa409387810f96056c58d86170ce2074c06784590a16304214cc67102610a560dc8ea6850f004c855426b802242aa134c0711c3908061cf81f70401094e810819c818700c406141718aae05c2096c54f0259055e0ab8496840f114410340db84d2036a125c4fb05f908c60de8230846f16b4276422f80920b0a03dc55d00f5084601889fc83c3157c4e0402d838200b20d6c1b91d3d037606e813e8347032c0d141a784ba032c263843509f21a6a0d1c4c7089d00be86f848307e609c401784af0151058e26b807e825707f44a740b787c22c42035c02d1ec200b40358ec9016e0bc437a40b7805a02dc0358ec90062037c06688b71d8a02fc589812b1d9900f6003803c80d702dc016806b02c60ef2035c06b016e00c4016807d03463a6c02680bf16263da421e821083473a6c0d68f5e80d702dc016807d00d6058e35a80310216058c7af410b85621ad2035c07d016e00c4016810b00fe01ac7af80bf16263da4095c43d0e46106a035c4630f3a08fc2cb806a821700c401684d702161df44eb812b02c728e4355412b825200c40038f7313860f0c1c1845507de279c73040b7816e00b476140b7816e00b470b40b7805a02dc35a82f1077902de0fe81db043200c401680df022201f40598f69004a3d7c2ae807b01860484209826a80fb00b47b1406f819608ba034c0b7012d00b603e802d00d201f4037828703c2032c03f812b009e0b3c065800701be0b3411b80b10496174c1a2822b0e621fe2010c111004101f60d1806f00fa058c17d87250d76187476c416380fa058c17d82ca80fb058c03e82c91f6608bc0d3807e82c701f40b1807d03463ecc02480288347068c12982950346058e117816300fd0a560d181e1805a0bec7d841a39f5201bc0168fbb1f6608bc004807f0ff6013c7e280fb05261c840f081f9209e38a2037c02d00de01d63d2881d00ea1b82037c06f1e0a0bec780406f80fa01bc0d1825385f60b420d1c28700a2058c03f84cd05a6312a037c07d00de08bc03f82951f6501f60168fb105f63eea037c02d00fa01bc40e804f02561e920bfd02f1bcd01be0bf807f045e0a1c0bf807f005a002478182e702ce065c0c3814d00de17620bfc17f00ea01f20bfc07d005a013c7dd8f051f5216bc23d82f3001210dc25a865d07aa0dc41cb407d9f6600b43708fb11e023e942d7842908f6157421b8fb7087a3b643e484511f6900b618682ff03460a1c03e817f00fe0b9c3ce816705f608ac129823f08c60e1406f803108323b741eb8b09010a294c1da8b650e9619bc02481f703f20a4414990231cea38a47e287470dfe16ac7e18299005a194430684870bb505fe186807d0bee0bfa0a2c17f028901f617f82fb061a068c01886d300fe3b74173879d1f5208fc15f8fc5083601f4221909d1f850c3617f81a305f60bc44754309809e00c40038303946a2b9c4c442ff842e3eca14ec46301a60a7419d42fb82561cf4027807e859339d401a8e288347413c81782fb034639d41648de48347413c81782fb14ae413c81782fb0092068c71442fb9f6639c417d8e2485931cf403f804f05910bee39e807f008e0b2201ec03d0c45028e00287550ed60f5c61980a316410bde7d380c91dfd0bc6018800705d71dbc21e8a390705042e23183cd02160a761cf829c85b324b432542d38cfe13e40bb402b832e00aa168d02f1ce1025604a8f00859f011c73841a7809e03ec0d342cd82363892165ce71006a3892164c027034d06b623181ac850f0a1c03f82c9050e01fc39e81b91f650b2639e8ea685130a2460f42bf80622482158c04f000a1dac156c3d7128d0a7621e8688852b013c014421d843a3082145c3c3162d09160fd8244850f05d413cc9d91d4509ce027804b0f29008e011819c84df085c79e426583f2091201ec0b1007901b603685830449098e0fd8b29123a1eb212fc047003101f6232807c8497097c12588b8849308b42e44091809602420bac04b0031058e023812a827b012432e40ff9e46158478f40e5873e07aa03fc07f000e000c00d80e501fe3cec09e8f2d0abe3d0209ec54f01ad03fe79b801b01ca03fa095c0fb0e49041e0248e5c80ff3ce403f8f3d1e6e027c8278e0880ff006c2b08f2d050e3c8203ec293160a1c7c2a987790dad000e00d80030abe039479640039e823ce400d807d01fe041c79c801b00063cf4790807d01fe05ec3b8814b025601fc024904f055904ae04f8f3680fb3c8479c807d003503c61338cae8007006c07280030abe3cb2001cf390036)) (q (ReplayFast.packedGroup 6 0x3d8400f80850016000c02783d7020e0422005c0850016032c2d6802b0051002e04283d701960e1482785ad01aa004c199813f0ea62c245908459073e262c21b84cb08920c3c05a83cf00261db403c800b0286149c11440d587ae032c0ce8108803f007c7b040cf83c61e242058316803f007c25b802b809a3a6a014c3d70246079c32e401f87ae021400f8003009e00a408a865d09823e0c10d8ef68053013c0648028803f0f5c01580d5019e116400f402b810a0d740658385205e00ac0ca818b08d2289c0cec0491cbd062e70d8e6303163e020cacef51bfe39340c5c049077503567ab8f6b1ed2035477841878196254c0c1d02f005505e674d81751e4104b6251812c81ef067c07b83e5080e010a085c3d502f2078a042c1870062001c7b18f6107ae042c23181830c221d3c3a887650ef20ab4761807f0f260b9c3ce8f67047e169c042866f0ca212d420e8ae70771061e7b0902f12f2397a06ac4690526035410d41839ed617bc7b0416f87ae000625d800115ce28d20b5c3170a19053e29c8531099d048e53a8a2707ae3a72015c32104a200ac3678197012e2574587408f92da023a070c2a301c2078208acffd035500a67b083d70cba00a42608f6a821316b432e81e7144d041e02780a28057031c1698197029e05dc1bd853b0b8600aa074c985070502fe0fa8f388173011c0fe83a10636229c38087ad0b12112a055c3a109cd027600983d102d501c625e89310a9e0c0a02fc05f0cb9009e027802680b70b7c649405785be088a01fc05b007a3ce401f800d00ae00c41d6811501721a2202bc9a3007f00e401e8fb100b63d84078802d1f72413c01887f3017e3ecc7db81fb0ce21194272403d807a156c1d6827f031e13d400780ab007a0eb413f83c301e2016c79e805700e23a5201ec03900b603c48278031017e03a41d68689087a04541e1807f007a02741e28049020d00f61d68689018e00f401f40e99ec620747dd80e91f7d041e72f802d1cf503c602d83ad001e03c42ad80e3031e09fc05c8f2c81e30eb402d803900fe413c0188689018e02fc4dd843d1df23e3c1988f88817701340248e42817313d4055c2f5015500fe0ed800f075a00e409f877b02de0e04355843d083e11641cb834b0a62048c0ca806d007d027604e873e807f003c1d68453007e104405d40ab87a615042088194811b0b9c3ce81671136061c33182d880b704a44ec808d1ec2016c02b8ea2813b2fd419d405b93b2016c055408d93b2016c7c3800f075a023401c802d1f72040404e854f02120e0204ec08d10aa116404e405b93b202342b085e31ec200e44dd85571f6a016c76c40ab83e63e1a04ec2a90c0902364ec80391f61015e2ad83ad031e09fc27a800f05ea0f4c25c83e112ee02e402b40718b2e1bea01cc0710192256c046803900e2032423d898f1ec23ed47d98e251db207fc07840398156076c0468107007201c4064823708f6065c86f827115e60b141538347065a0c9404e80970f3e0f84062410780e203244ad8088815701c4064895b00e2032423d80ab131e05ec81182690a6e3e347ab8caf1d9d033e1388af3058a1b8c15340ab900200e2044c9d9000501c6038855d035d020e0ac820480e300e4041880101563c2476f8fb7011a00547e280891c5a42ac73c8f41019e01c2055c083007220040468015011242ac08380ab1e0225e472740ab802a42ac0558e711f66389479c81fd008e0872055c293002a42ac0c080ab009203ec0d58193033a1c8435c86c10db62e5c76e8f3d079214ac1159006815739d472b81fd015506064bc8de4820f3b3c77c8f871cca3e2c70e8f2d009201c626b83c90b2e06ac0ce87b30b021ae436d8070815b00c417a40ab809e0872041c083015639e44bc8fb68157020c0098fb7215627647a0409183fa00ca041c091010602ac0468f611ce202b471240ab8106024404680ab1de23c147008e4f03fa172a055c08d0106024414980ab1eca385c72f8813172d02ae0488293011a02aa041c091010602347b081071e01020e048808d03023bc475d8f051c0200b40fe864d01063c1a0c0c1db0526004c8558003009e087407d85370e42385c1f48e28820f0a4c055c0ab01ce1382048c039011a041c0488e651c3a3e1c7ab83c91f1614dc12441078072041c0488f86820f023401c8013205e02447c590ab00623d5c7678e1d000607fc26b864d0f5a3e345948451031502261358011166e08d401881d50112076206dc00d05b9033e02781068127004447f40918ac2254a041c0830196069a046d04f006200e41d6904f1626113422484270119020e2ab8083034e05c4003839105c2424c0c0408981b62fda038c22b0a5500e601c80891d4500e6067808900723c04048809301123edc048808900e2060c1498fb91f6a0a647d9418380e202240678f871f6a3ecc1d1820101c501c60498071019d024604480cf0ab616bc0378aab1e72060c2ae8fb701223e1a0d6c1751e71033e04480cf1d45069e2ab808308a2263c103846b0341033e06780891ec106062ab808308a205f41d581a0819f033c065902f01bb252c15240cf81ba000a048c293012103060ba8002817703041aa8275180e1cea057c1a9065e0d0c1ab40938b5a1574049818104c1024e2ae8479012616b421480cb015e10dc2658449034e002c1d489c70d02) (ReplayFast.packedGroup 6 0x1d4c3b48b210f0e0e7c72182b50a12090c3328ba881bb02ac75140d381563a94047809b1bde247c09386b71ffa03bc75580dd01a60e247468459018e0382077c46115723a9a06ec3a11d4d03461c28fb10b26006408b894b01a23c02055c0ab02ba023a055ce25011e02ac7d940d18026437a022c0451cad026e03f809b04f1029e051803681371bcc047c0290136029c047803f1bde3a8c75680391d4a3a9c0ff80d1205e004c01883c5158a07aa068c0a7011e3ab475180391d4a12ec05d80d0814f00e405381b91f61029e05380dd007e03bc07b829f1f6503de0ff891f0ebe004c817803116520e7c15983f70d2903be14f8e24814f023c0dc8fb88047011401140a180260cca011c0a10045023e047809b9d4206e47d2408f811e00c42b0909d013603bc74d409b8052023c2b08031213a00e44dd817500fe059c11581010e2a07947d88ed91f6638947da86450fe5023e053808f1f4e026c7d58f5f01ee388c01a8e6f045a3d7c12d810c81ef3ea404d8fab1d4201e40258f5f04b60822047c0a71f4a3a840a08f370f3a0b9c11f808e814f00a42b087b9014e03be753803f1bde07fc06acea302c62602053c039007e029c7d885610f7200e47de80391f76389c0ff864d1db5029e01f85610f7227a403f8167205e08ac4a581290201023e026819320de212c1ed84b5011d026e19980130b5e155c47a898f08a20464323866306e5022613381c480f301bc03f406980de3a5a032c6d5003f010c0328029003e032c001804f0af50196032804300720944112822b00d201e40a58f5e80f3002c0328043205e01a412882250456002411482e5032201bc339823d02f61e243fc82470f32408c081898f020101a6128822905ca08940c88043001201bc01c820f03da19cc3c487f901ee026a032c01f00860194065808880cb413c07f80430012094401c81830626154c0b9822500d21e24032807880d300e40cd81490e5a10ea00fc043003e00e406a817b204623741288490803f3ed402180390832007c07780cb01aa3e947db86e108d20944112819102e63ecc11582e5014e01a471240ef803e010c228902f11ea3b646258e71096a000c383813881ab002c7b6401f8086007c2a785a908a2035421b843316c6032c27784d50a62068206ac4510a9e081c09681a0803f010c01c8953030e007a021c80104a203bc0b9822503221e74172814300d2010c042822b1f4e3ec41eb80d480d3083c0f68069130e04bc11e4069853603f403481ba828709441128191001219cc04d83d500860214115904f01ab3eec71385771f4d010e02180d501de09443ce86d500fe04fc3bd876902463eda06ac04301de09443ce80d500fe03a609f877b0ed2048c7d240d581de0944112822b0f3a0c8403f8461000e03540db83c301d1035623085f31f65010e0778251044a08ac0b982e50f3a064436a80090ce61e2404d87f9033e0f541f28541080e010c06a8fad02aa002a06ac25101de06440b982e5044a002433987890f3a1fe40cf809b07ca101c202816101aa09443ce8173044a08ac0048fa903220b9433987890ff2067c04d83e50a82101c021814281ab03bc128879d02e60b941128191001219cc3fc8789033e026c1f28407080a058406a4043841e010c17781ec82c31184190898506f505567e285771c59052e7d481439c46099c3f240d581aa03ba097c24d042904a60da8714824700c40038421097a0a2a08ec3d70f0d042e0fb81e08203070c20b81c681df200408080ef1f823e9c7d886d51f7e049c09f8ffd0ed20474091881c820320040808faf1f4a12ec36a810a820303bc0948101025e0c2436a81b11f6d04be7dc83d7055a2b743b18fc91ffa1ac43088f0a825303bc09781290062001c36a813b81ae3eda097c0ef053a240a094c031000e05ba091c0a51f6102160428f6e80f309440f18789081601e205ac5c301690456289813a81df200407f86d5030603bc7d38fb11f7e04cc78140ef81de03fa085c17305aa04dc7d640ff84a20024114819105d20d141a3831906521c6a077c6d501de03fc25d818302e60b542a681370ea63eb44438f0881ff03bc0c18faf116e3c2a077c18301fe157c16d82911f4a3c042318117030a1bb408580ee81ff060c8278fb3027e1d4c7d280ff02132ae471240ff9f6e119478040c587422712034c24d00d101e604b853f018a2cf40f640598a5e14e4242805880d70a4c519402b801e16bc2288b910d120ebc1d882b904ee11d430082b70e0a1922014c00b021200ac0358e9b1ec600a47b082a103ca0f6c79087bf057a1e72035c0791c2e00a44008f571ec23b0c7b18f6500d640bc72f804901f61c842be823f04521e7416a807f097a04e206ac1db04a209643ce80ff06423dbc7b684bd009e0354128822504563dc44c98e60821f003c1994029801600a4084c0391ebd00a603c803f005205e403c80291ed63d8c7b081691e4212fc70b8ec3021208640b085371ece155c17580131cbe080c0ac8a3e8213158409740d580260c0a015c03f00f100a603c8f611ed600a409488011eae3d8c1fc8e5f205e00ac35a85071ed100ae009810f005502d628984ce80b7016c0aa407980163d7a015c00900620e04417883f0fba203a014cf631ed60a7c74d400b801602147b0806f0006013c1eb81070519007e064814a8017))) (q (q (ReplayFast.packedGroup 6 0x747c34037806e1fbc1068281023d00760508015005601a401c801d1f0900ae2288557001e0e041d783b104ee043c06480390056122c01d851d0a320fb200ec4510aae00540078381073e2e441e1856e802b007400a8130803b00540348451189606b200ac015003a026a00fc1570396291409a8a48802b114462585a90aae00e407f8007002a23d421b807700fe12d42648067051e1264301861b003e3e1c0958a7b1cce3b440688f5880cf155c01c80ff000e0054228837b00ee019c47a830718961324301861b01c7007c09240a1804a041401c8faf1f72114408183d701c60e7c1828689096a043c050813d1bd9038e0128b21114e1d5402780e3050e000a097c0cb0c760842081c017004a16a42ab84510206116409941038b52155c228803902fa263c1708b63019613bc206810281c704bc02a81371bda038c71f41378e2e274473d41339c5e3f1c04c8f6a825f043c065831b1e86011c0278e868077003c2ab8451007500167c3835d000a000c097818e800b16b40278004825f0e7c4e240058a9600141cf876b0d12308c1df40d9822203640c64083808e020a06dc0db1d3d04b600e825f1cd504ae027890680bb0f0c02e408f82a6023c0a6412987be0f6c7c9412580c6002c7ac4123888a0d6434740e38092029a070c0ef000e009474f8281046101a607080391d5e276403440e181c600dc75183d7002a156c09f80ed0ea61da422c8b21183e0e7c1bf83c318660bd407040e380d63a7a069c2f500c9010601c80e300850046008855905020d44069400d841a06f4118800d03ae0104160825103d9047e0af811e822b032c0504113804a002a082c02d0051040600c80551d5a01341228fe0814b07ec05240d1809e16f205fc2f51cc902960fc8e32813700a4031c063014a1b5404d40a5812200fc70e80a51f1a3e2c044827d1d9d0296031808d01233e147c380911c3a07047c5853704ad02467c28f8701223e241eb8677022e1da477c82ad21c63cb2013c027042502461ae904f020e3cb2046c55d0d5900ae3dc802b021d01e62d68c4080c7070400f8f871f1e018c01f80391f12387403c8f91130207bc09f87170ef21da47c381c11f1614dc3f28809045639940b3902f024601fa03cc0391f1212ec48f813720460b54113822b0fca3e2a031c1c1003e3e1c7c280631df2070400f81331f1d018e06f81c1003e3e1c7c283d71f1e3b3c03180791f1211841638add0cee278c74f8213011a3e3203cc3d70382032403c804f0519018e1eb81c1003e3e3c7c881ef0cee049c0f4870b0ed21ff43db823f014a1e1c74f81131e5a399486f84b51372018c4214059818e0162046c76907ae40bc82780910b4e02344df807e8123016403f892716e101be3a98bcb131d01660cb805902ee0454267406b805a01560148025804a3b6403780d1004b005408080250072015401f80910ab2076c05f81dd00d607dc86f80dd1f6202cc78040bf802a009402a8101007203747d88fb303fa02cc780813f21be02fa080c0551f6e0404012406b8022156411a809303ba0a0c5fb82750ba501560378055096e013c024897b1cad0156012803f007204040c0810500aa39d47828fc5009201aa02ac4b70092393c02a8e78820b3eec0fe8e731e063efc024821c8203119c04840b18162051480e40b995ce2032043c3331722114409280cb079e040c1c04025804a01be0438090804b04b4082806f002a02442ac802502023ec44138047209e01cc3f94025820a01bc00a89791f623ecc7128025001202e43f9410580de005473781291ce1024600e810501223b62082c09101a325e472440c1808e094c8234091803a04ac0828091002a3e947388fb1007e03747d981fd0032011c0048f39018e0304068412b820a024400a855b1ce23ec441380471e72437c0398f00812302444bc8e76812325e409580150ab604147378e73007a110c6f28e75078a0bac0488e7b0e46395a095c105002a04a600c804f0092395c73990df116e393a082c01d0209040600a855b0201041601c806f80de3e9401c812a80df04a40378105017e04fa082c12900de04fc082812f104d04a601c812d0832256c065813f0ed204a405f8979014a1fc2097c04f1cad00ee2d7803907020e0c01d84b9081a217c06483d3135e0aea05fc0bf1ce104b67d2812b92f239ba094ce7b03ea3d0a060c1eb073e0302069c01101a504660bb85390151025e0cc8096821b1d343da838280bb0e7c02e410180920402081c0f7076504061eb8221078627c207fc45117220e0420683d30a720eca07bc5310942135417040ef802a0cca070c273045e3ce206ec03f1c49034e11c81d481a33edc7da8f011f6604ac71240bd84da15c205bc7dd0aba01ec05b825c80e7049c05e807281870f243ba40bd8ef23ff405e409d8a760272060c0390185010602080368157010c7ae406580ca00da00fc01f006d026e0e080368087010c01b40538366014a02fc4bb00bd023e28b81a8806f023c00580ab01363a940478037070a19dc0c287691d461acc3c38e4315c2135c74a409b8156023c01b809b001e438c004829d1d1901160258044815702ac01b808f06ba057406840ab8182023c0ae8fb113d201fa013c027027d00de04d80d301960374055808f070a1acc17c828901c200dc05080ba81c33ab4754813f0caa) (ReplayFast.packedGroup 6 0x160328005004e00e403280cb003e00ec7a081071f6d00ee0008469024e03b47fe810880731f7c0188745008e034c73a4037819600e47c28f37006204fc0fa80d31cdd009e013802b80163d8a013c027004a3e22013c0010086007c013802b08d23efa015c043000a009c71380c51f75009e0118fa6803f001c0188189003e07642f281890abe0722011c0430002037c06683a3041600f200fc55f0075003600580cb0072003479b813f01f6013c7d2400d8072003410b8745020e3eca00ac48d0bbe05ea006c1c100ca0242005c1c100863e2410b8fba8003005400580010192007c00680250109003600f800b001a000406380c91e6604b4055401f801a000406381c100fe007c7c3804f0016003400080c9002a028c7ca401f801601d200ac00b000203247dd801f0002009401481fb0016001c064800d002a031c018859703d60e7c1bf803f043205a4394842f1639007e005800d005500460318f568017002c0068f8700160034013400b804a002c00080c7003e01fc0278010803f00940058f6102360372008c00700e1002e005800d00463e1a005c011004a002c00f8023005a03cc51a843d0d120e7c1318fb280470044158801f803e0094014801f0002085c470401f801a084a008c001018e03a479b400d800203240218005001a158402083a3073e07dc008803701ca3a9c71480231ce9003600682f7001a03a40068001018e3cdc00080c90086031c2b083a30022007c0728e98803f031c064801f008500de06480ad008500460648043000a00c412882db01d603f421880cf01260c044e4400d801a0004008803713b20324021800700623f847ed80051c7e165c1d080d7017a042c7f340378002032402180050002032401b8011008601147ea8e37074207ac00c81f7008e1f9c73f4045800e004425f8385006228d421e83830d1210341d985390062034c1e9403793b2004600080c90086031c79c80050002031c0648043001a01140038031002205bc70740118002031c0648043001a011401b88a1039e3a641c386b1002100de00080c70192010c0068045074200c400383d7006e2c8425d874f0ea21d943bc80b9077101167aa8005013e385201bc09f020e2282008c001018e24a404f8e12801b00040648007018e00c401b8011001a38241758e26806f00dc008c6e10022001c018813a806f004400080c707ae00dc02282b11e79011600083d7006e031c1d08b210e9e1d9415680f91e8100de00080c701923eec79d83a1009e1eea008c03103a1003600080c900860016018803700190006780800113b23bb2000c0cb1e063c0400880010f3a01ac00282511df90016002815d1d210006008800507ae00c400380011e39004600283d701960e140188007013e04fc0f8815d00021da411f811d0f3a394c70380b11d25001677f8045004a3be41d18039019a00142a382df0861001601f83a3007203340028057041615840188007002214bc04e823b0e7202bc0a8816d0219004602b83a3041601041d483ab0062001c12e806102a20044119823502190046018800703b2088c0a3830b049e0042030c5210a3a1ce202bc04107520eac01880072126048a002c20b031200c4003825100ae10c41a48005046a183a02bc23300ad01160148eff00ca00fc77c811b1c0100f6176823305c500ee11981c8806f08340ee4033842e0152015c0391f11007e2ad82f5008a006200ecf611c2e00f47af4015804a01f2002c255012d000e00a862f0b52155c2288039003a000c0be898f05c22d8c1b680cb09de018c07b802900760012001c01f003a000c00a862f0b52155c22880630052092c323401f803a000c22880390f46038a00ec1db000b000c2d485570072158c2aa400388a2155c00180cb01de00a42d48437021e068c08a861b003a20d42ea85dd050a21a42fc830b06860d3c180821f011e088c447823f0009007622880150c5e000c06580ef005201e408a861b135227ec0e683430622023c111823f04a200160318039021e03bc0148005003a32f40ef85371c5100760878721003a01bc712401d8e32408c39080ef005216a4228843708b2155c586809900de0592002c0a50065000e228861b002a18bc07a81710aae16a401c801d08b211d415b802b106a17542ee85f90bf6019c1e18061081a182c1d984fd006e0b6c002802900060a14434806306860c040d28223003e08fc034877500db00e47d24069802a16a42ab8451055e1d3c3aa87650d521f6c65e8164800b114401c8025000a3e1201bc039002a18bc0b880f5003a11d4033840d07660db41e185a908a2155c15b802b0bba20d41cf861b006e170414280251f0e0384094856f0dd23cba033c0150c5e155c22880390df209041d2402b802a18bc0b8802b01161be2015c06109f6182a00ec0150c5e155c228861b0b5200e44c782e116c6001c4e79093025e021c3038037003a19ac0e68690803b20d42ee872f00da0bd44348784802b007400a80ef00c9005600e80150b52114401c80070d122e440158065007710342ab82810766178c3f7855f052e1f042ea402b88a21a2406580150a7203da00ec0a11f0e028400a80391f2e16a4228801d000e004c47a84371cda12d422c804913350076050801500723e5c19980cb1e6a013c05340158142155c00a800f021e2e44064802b006e)) (q (ReplayFast.packedGroup 5 0x3c02004d0e3002200e40048e2504ca3a8a004c0110006001c01b803a800b065c01480b50b8600c2001c0010072000c01f8016800700fc01c800500260054008803f00720034002802503b6086400980030aba155c004803300be0f1475380bb087a26346264015837200442e680d48027010401c4005807e00e401e8979000600e4008803f004a157400d802f00f604840028013001e02dc01681db1bca39ec72781f9097604441a08e770b4a155c22a82191cea278429680888007000c7db800500260052001c00300020044012802a802f00d47134003802200e4016800f002e007400384610022049c09f88271ffa1b943bd838b08460f5435983b7005202540014017802200e4012807f0082004409f877b007e00b40f28043004e37bc63e82ab000a11647008013002d010e008815b20d204fc3bd81850e2e049c7f7802d01ce06fc5388b0d009208fc115822305aa010c0118e7a808731f425d87e8808300d406e403b804e073c6f74033809a017a014c001003e008c0b5853b0a66133c0bb4017800202a40a78118800f0044014803880070004001801f1c4d000e00b8007004a007c7188cb9196a386409f82170005001e00b80f9000d009e0128e17005a38ba00ec02503b6158c00d4007803e000400b801d000e38d46f384bb0092281470180590186382a003c051000e009a00ec025005a007200bc01f1c5900564bc8e78800711843a9877b17fe0e2c4ab842309260fd428284db074d000601d8019009200cc00180170001000e0088033000600e40068014807700ec0c28011123a3eca01ec0351c4900ee0368113002100e602a80108053085c7d4400f802200940148005001e00d46fc403780220094014803582360042019c0330021000600082c88063000402d4027800205fa011c001205d007e000904e8023026c000895a801301ac0804007800200d2002c009000300440008027007e3ea2000c011000a00040188007003e004400280231f163b7401b8f65001a000471481110c7a3f0c059808d1f8900de011802500223e2a011c011000a000401880070046007e0398fa88023001420c80010062001c00880370086007c0138fad02f611943af87af067610f4344805d070500de0088033000a000414e8f84802300cc0118011004600cc7c3803300463b3c0788e1d000200cc00c813f00921aec36f8e65046a14aa011c0050832008a013c001053a0012006c1f909c100160028025001a00a2002c02700c600dc06580051d9e3cb47ab80391c3a00c405f80010062001c023808302b209ec06c81d9087a08ac5f280c080731f7c0658f2d0062012c02380db1cc9) (q (ReplayFast.packedGroup 2 0x39c2000c0010072002c008803904de00040018011007200b4004800700460012003c0110072002400f80810006001c0078127030a00647fe86b90e2e00347128d971e0207e4586811712be175c01083f507ba110421f8052801b000c003801f116e380404f8f048013000c00380090d66045c00c8e8d009a) (ReplayFast.packedGroup 0 0x32000402780470046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32556 : (runProg 6 (evenMask 217) (s32556,get4 s32556 0) p32556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h50 h51 h54 h55 h57 h67 h69 h74 h85 h89 h98 h101 h116 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s32556 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3977,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1008,Z4997,Z1008,Z1008⟩,⟨(R u48 Z2050 48),Z5731,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3042,(R (R Z6768 u25 25) u89 89),Z3042,Z3042⟩⟩,⟨⟨Z300,Z4231,Z300,Z300⟩,⟨Z1348,Z5189,Z1348,Z1348⟩,⟨Z2233,Z5861,Z2233,Z2233⟩,⟨(R Z3261 u119 119),(R (R Z7010 u101 101) u116 116),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z554,Z4527,Z554,Z554⟩,⟨(R u96 Z1546 96),Z5374,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2399,(R Z6138 u101 101),Z2399,Z2399⟩,⟨Z3456,(R (R (R Z7345 u25 25) u89 89) u101 101),Z3456,Z3456⟩⟩,⟨⟨Z738,Z4757,Z738,Z738⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5573,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),(R Z6418 u101 101),(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩,⟨Z3710,(R Z7555 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4043,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1070 85),Z5054,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5767,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3077,Z6811,Z3077,Z3077⟩⟩,⟨⟨Z354,Z4281,Z354,Z354⟩,⟨Z1404,Z5243,Z1404,Z1404⟩,⟨(R u112 Z2273 112),Z5956,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3323,(R (R Z7119 u25 25) u89 89),Z3323,Z3323⟩⟩,⟨⟨(R Z613 u74 74),Z4605,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1581 32),Z5411,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2436 112),(R Z6224 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3505,(R (R Z7400 u25 25) u89 89),Z3505,Z3505⟩⟩,⟨⟨Z771,Z4839,Z771,Z771⟩,⟨Z1828,Z5621,Z1828,Z1828⟩,⟨(R (R (R Z2888 u116 116) u118 118) u119 119),(R (R (R Z6512 u25 25) u89 89) u116 116),(R (R (R Z2888 u116 116) u118 118) u119 119),(R (R (R Z2888 u116 116) u118 118) u119 119)⟩,⟨Z3774,(R Z7611 u101 101),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4107,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u55 Z1155 55),Z5084,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z2143,Z5809,Z2143,Z2143⟩,⟨Z3135,Z6886,Z3135,Z3135⟩⟩,⟨⟨Z403,Z4355,Z403,Z403⟩,⟨(R u96 Z1440 96),Z5280,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2315,(R Z6008 u116 116),Z2315,Z2315⟩,⟨Z3375,(R Z7202 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z651,Z4663,Z651,Z651⟩,⟨(R u32 Z1642 32),Z5478,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2481 112),Z6298,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3616,(R (R Z7442 u25 25) u89 89),Z3616,Z3616⟩⟩,⟨⟨Z883,Z4909,Z883,Z883⟩,⟨(R Z1897 u53 53),Z5658,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2978,(R Z6604 u101 101),Z2978,Z2978⟩,⟨Z3830,(R (R Z7717 u25 25) u89 89),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4175,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1218 32),Z5141,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2203,Z5833,Z2203,Z2203⟩,⟨Z3190,Z6950,Z3190,Z3190⟩⟩,⟨⟨Z518,Z4445,Z518,Z518⟩,⟨(R u85 Z1501 85),Z5323,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2352 48),Z6074,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3420,(R (R Z7257 u74 74) u101 101),Z3420,Z3420⟩⟩,⟨⟨Z680,Z4711,Z680,Z680⟩,⟨(R u96 Z1658 96),Z5524,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2617 113),(R (R Z6360 u25 25) u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3661,(R (R (R Z7514 u25 25) u89 89) u101 101),Z3661,Z3661⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4945,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z2010,Z5695,Z2010,Z2010⟩,⟨Z2999,Z6712,Z2999,Z2999⟩,⟨Z3866,(R (R Z7807 u101 101) u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3993,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1016,Z5007,Z1016,Z1016⟩,⟨(R u112 Z2064 112),Z5742,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3046,(R (R Z6782 u25 25) u89 89),Z3046,Z3046⟩⟩,⟨⟨Z320,Z4239,Z320,Z320⟩,⟨(R (R Z1356 u74 74) u89 89),Z5203,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2238,Z5865,Z2238,Z2238⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7042 u25 25) u74 74) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z562 u67 67),Z4539,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1556 96),Z5391,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2405 48),Z6160,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3465,(R (R Z7351 u25 25) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z742,Z4774,Z742,Z742⟩,⟨(R (R Z1789 u3 3) u51 51),Z5581,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u55 Z2797 55),(R Z6428 u116 116),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3758,(R (R Z7581 u25 25) u89 89),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z179,Z4067,Z179,Z179⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5060,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2115,Z5779,Z2115,Z2115⟩,⟨Z3101,(R (R (R Z6833 u25 25) u89 89) u116 116),Z3101,Z3101⟩⟩,⟨⟨Z374,Z4297,Z374,Z374⟩,⟨(R Z1409 u89 89),Z5253,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2280 112),Z5974,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3328,(R (R Z7125 u25 25) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z618,Z4625,Z618,Z618⟩,⟨(R u96 Z1601 96),Z5416,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2466 48),Z6244,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3515,Z7408,Z3515,Z3515⟩⟩,⟨⟨Z775,Z4879,Z775,Z775⟩,⟨(R u98 Z1845 98),Z5630,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2927 113),(R (R Z6528 u25 25) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3797,(R (R (R Z7699 u25 25) u89 89) u116 116),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4119,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u85 Z1175 85),Z5097,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u98 Z2164 98),Z5814,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3152 u117 117),(R (R (R Z6906 u25 25) u74 74) u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u65 Z447 65),Z4371,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1450 96),Z5291,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2333,Z6028,Z2333,Z2333⟩,⟨Z3385,(R Z7208 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z660,Z4679,Z660,Z660⟩,⟨(R u96 Z1646 96),Z5492,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2485 112),(R Z6318 u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3620,(R (R Z7462 u101 101) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z920,Z4920,Z920,Z920⟩,⟨(R u54 Z1934 54),Z5669,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2985,(R Z6628 u101 101),Z2985,Z2985⟩,⟨Z3849,(R (R Z7732 u25 25) u89 89),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z287,Z4185,Z287,Z287⟩,⟨(R u96 Z1232 96),Z5145,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2209,Z5846,Z2209,Z2209⟩,⟨Z3207,(R Z6963 u101 101),Z3207,Z3207⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4475,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1515 u89 89),Z5348,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2363 48),Z6090,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3427,(R (R Z7270 u74 74) u101 101),Z3427,Z3427⟩⟩,⟨⟨Z697,Z4719,Z697,Z697⟩,⟨(R u98 Z1749 98),Z5537,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2647,Z6390,Z2647,Z2647⟩,⟨Z3668,(R (R Z7520 u25 25) u89 89),Z3668,Z3668⟩⟩,⟨⟨Z971,Z4959,Z971,Z971⟩,⟨(R (R Z2026 u101 101) u119 119),Z5701,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨Z3018,(R Z6723 u101 101),Z3018,Z3018⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4011,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z5042,Z1023,Z1023⟩,⟨(R u112 Z2071 112),Z5746,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3050,Z6790,Z3050,Z3050⟩⟩,⟨⟨Z335,Z4247,Z335,Z335⟩,⟨Z1360,Z5221,Z1360,Z1360⟩,⟨(R u48 Z2249 48),Z5870,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7062 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z567,Z4563,Z567,Z567⟩,⟨(R u96 Z1560 96),Z5395,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z6190 u25 25) u74 74) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3491,(R (R Z7371 u101 101) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z747,Z4785,Z747,Z747⟩,⟨Z1799,Z5586,Z1799,Z1799⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R (R Z6498 u25 25) u89 89),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,⟨Z3762,(R (R Z7587 u25 25) u89 89),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z183,Z4083,Z183,Z183⟩,⟨(R u85 Z1122 85),Z5067,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2122,Z5785,Z2122,Z2122⟩,⟨Z3108,(R Z6848 u101 101),Z3108,Z3108⟩⟩,⟨⟨Z380,Z4307,Z380,Z380⟩,⟨Z1413,Z5263,Z1413,Z1413⟩,⟨(R u112 Z2287 112),Z5994,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3337,(R Z7145 u101 101),Z3337,Z3337⟩⟩,⟨⟨Z627,Z4637,Z627,Z627⟩,⟨(R u96 Z1605 96),Z5439,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2473 112),(R Z6264 u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3566,(R Z7415 u101 101),Z3566,Z3566⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4898,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 Z1859 98),Z5643,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2946,(R Z6572 u101 101),Z2946,Z2946⟩,⟨Z3813,(R (R (R Z7705 u25 25) u89 89) u101 101),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z247,Z4135,Z247,Z247⟩,⟨(R u85 Z1186 85),Z5118,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u98 Z2170 98),Z5825,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3157 u117 117),(R Z6924 u101 101),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z472,Z4399,Z472,Z472⟩,⟨(R u96 Z1457 96),Z5299,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2343 u101 101),Z6040,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3393,(R Z7218 u74 74),Z3393,Z3393⟩⟩,⟨⟨(R Z668 u69 69),Z4687,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1650 96),Z5501,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2508 113),Z6338,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3647,(R Z7468 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R Z930 u81 81),Z4931,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u98 Z1968 98),Z5681,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2990,(R Z6662 u116 116),Z2990,Z2990⟩,⟨Z3856,(R Z7774 u101 101),Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z291,Z4203,Z291,Z291⟩,⟨(R u96 Z1241 96),Z5160,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2223,Z5853,Z2223,Z2223⟩,⟨(R u55 Z3222 55),(R (R (R Z6984 u25 25) u89 89) u101 101),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z539,Z4497,Z539,Z539⟩,⟨(R u32 Z1522 32),Z5359,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2377 112),Z6100,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3434,(R (R Z7309 u25 25) u89 89),Z3434,Z3434⟩⟩,⟨⟨(R Z719 u74 74),Z4731,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u98 Z1753 98),Z5547,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6398,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3694,(R Z7533 u116 116),Z3694,Z3694⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4971,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z2030,Z5706,Z2030,Z2030⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6742 u116 116),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨Z158,Z4033,Z158,Z158⟩,⟨(R Z1038 u116 116),Z5046,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2083,Z5752,Z2083,Z2083⟩,⟨Z3068,(R Z6798 u101 101),Z3068,Z3068⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4267,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1385,Z5230,Z1385,Z1385⟩,⟨(R u48 Z2259 48),Z5918,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3319,(R Z7076 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z588,Z4583,Z588,Z588⟩,⟨(R u32 Z1575 32),Z5405,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2432 112),(R (R Z6202 u74 74) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3498,(R Z7377 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z764,Z4816,Z764,Z764⟩,⟨(R (R Z1814 u67 67) u97 97),Z5603,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u55 (R u54 Z2843 54) 55),(R (R (R Z6504 u25 25) u89 89) u101 101),(R u55 (R u54 Z2843 54) 55),(R u55 (R u54 Z2843 54) 55)⟩,⟨Z3767,(R Z7605 u101 101),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z187,Z4095,Z187,Z187⟩,⟨Z1133,Z5071,Z1133,Z1133⟩,⟨(R Z2134 u97 97),Z5794,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z6857 u101 101) u116 116),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z386,Z4337,Z386,Z386⟩,⟨(R u32 Z1426 32),Z5269,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2308,(R Z5999 u101 101),Z2308,Z2308⟩,⟨Z3352,(R Z7174 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R Z643 u9 9),Z4645,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1628 32),Z5459,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2477 112),Z6288,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3593,(R (R (R Z7436 u25 25) u89 89) u101 101),Z3593,Z3593⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4903,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1892 u53 53),Z5648,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨Z2965,Z6592,Z2965,Z2965⟩,⟨Z3821,(R (R (R Z7711 u25 25) u89 89) u101 101),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z263,Z4159,Z263,Z263⟩,⟨Z1201,Z5127,Z1201,Z1201⟩,⟨Z2189,Z5829,Z2189,Z2189⟩,⟨(R u54 Z3167 54),(R Z6938 u101 101),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4415,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5306,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R Z2347 u101 101),Z6050,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3399,(R (R (R (R Z7240 u25 25) u74 74) u89 89) u101 101),Z3399,Z3399⟩⟩,⟨⟨Z676,Z4695,Z676,Z676⟩,⟨(R u96 Z1654 96),Z5506,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2557 113),Z6352,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3654,Z7492,Z3654,Z3654⟩⟩,⟨⟨(R Z934 u81 81),Z4937,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1990,Z5690,Z1990,Z1990⟩,⟨Z2995,(R Z6672 u116 116),Z2995,Z2995⟩,⟨Z3861,(R Z7801 u101 101),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4215,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1247 96),Z5183,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2229,Z5857,Z2229,Z2229⟩,⟨Z3234,(R (R Z6990 u25 25) u89 89),Z3234,Z3234⟩⟩,⟨⟨Z545,Z4507,Z545,Z545⟩,⟨(R u32 Z1532 32),Z5365,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2387 112),Z6116,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3445,(R (R Z7321 u25 25) u89 89),Z3445,Z3445⟩⟩,⟨⟨Z724,Z4746,Z724,Z724⟩,⟨(R u98 Z1757 98),Z5562,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u54 Z2750 54),(R (R Z6407 u25 25) u89 89),(R u54 Z2750 54),(R u54 Z2750 54)⟩,⟨Z3703,(R Z7543 u101 101),Z3703,Z3703⟩⟩,⟨⟨Z992,Z4989,Z992,Z992⟩,⟨(R u48 Z2044 48),Z5720,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3033,(R (R (R Z6753 u25 25) u74 74) u89 89),Z3033,Z3033⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3979,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1010,Z4998,Z1010,Z1010⟩,⟨Z2053,Z5733,Z2053,Z2053⟩,⟨Z3043,Z6770,Z3043,Z3043⟩⟩,⟨⟨Z308,Z4233,Z308,Z308⟩,⟨Z1351,Z5192,Z1351,Z1351⟩,⟨Z2235,Z5862,Z2235,Z2235⟩,⟨(R Z3262 u119 119),(R Z7013 u101 101),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z557,Z4529,Z557,Z557⟩,⟨(R u96 Z1547 96),Z5376,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2402 48),(R Z6140 u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3458,(R (R Z7346 u25 25) u89 89),Z3458,Z3458⟩⟩,⟨⟨Z739,Z4763,Z739,Z739⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5574,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),(R Z6420 u101 101),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,⟨Z3715,Z7566,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4055,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5055,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5775,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3078,(R (R Z6830 u25 25) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z356,Z4283,Z356,Z356⟩,⟨Z1406,Z5245,Z1406,Z1406⟩,⟨(R u112 Z2274 112),Z5960,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3325,(R (R (R Z7120 u25 25) u89 89) u101 101),Z3325,Z3325⟩⟩,⟨⟨(R Z614 u74 74),Z4607,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1582 32),Z5412,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2437 112),(R Z6228 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3506,Z7402,Z3506,Z3506⟩⟩,⟨⟨Z772,Z4848,Z772,Z772⟩,⟨(R Z1839 u34 34),Z5623,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R (R Z2892 u116 116) u118 118),(R (R Z6522 u25 25) u89 89),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,⟨Z3793,Z7617,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4109,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u55 Z1166 55),Z5089,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨Z2146,Z5811,Z2146,Z2146⟩,⟨Z3141,(R (R Z6890 u25 25) u89 89),Z3141,Z3141⟩⟩,⟨⟨Z404,Z4359,Z404,Z404⟩,⟨(R u96 Z1444 96),Z5286,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2318,Z6018,Z2318,Z2318⟩,⟨Z3380,(R (R (R Z7204 u25 25) u74 74) u89 89),Z3380,Z3380⟩⟩,⟨⟨Z654,Z4667,Z654,Z654⟩,⟨(R u96 Z1643 96),Z5482,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2482 112),Z6300,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3617,(R (R Z7443 u25 25) u89 89),Z3617,Z3617⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4910,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1924,Z5661,Z1924,Z1924⟩,⟨Z2982,(R (R Z6608 u101 101) u116 116),Z2982,Z2982⟩,⟨Z3842,(R (R (R Z7720 u25 25) u89 89) u116 116),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z284,Z4177,Z284,Z284⟩,⟨(R u32 Z1219 32),Z5142,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2204,Z5836,Z2204,Z2204⟩,⟨Z3191,Z6957,Z3191,Z3191⟩⟩,⟨⟨Z519,Z4455,Z519,Z519⟩,⟨(R u85 Z1506 85),Z5330,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2359 48),Z6076,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3422,(R (R Z7265 u74 74) u101 101),Z3422,Z3422⟩⟩,⟨⟨Z690,Z4713,Z690,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5526,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2626 u116 116) u119 119),(R Z6372 u101 101),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩,⟨Z3663,(R (R Z7515 u25 25) u89 89),Z3663,Z3663⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4946,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z2021,Z5696,Z2021,Z2021⟩,⟨Z3005,Z6716,Z3005,Z3005⟩,⟨Z3868,(R Z7815 u101 101),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3999,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1017,Z5016,Z1017,Z1017⟩,⟨(R u112 Z2065 112),Z5743,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3047,Z6784,Z3047,Z3047⟩⟩,⟨⟨(R Z321 u3 3),Z4241,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5204,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2240,Z5867,Z2240,Z2240⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7045 u74 74) u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z563 u67 67),Z4543,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1557 96),Z5392,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2407 48),Z6164,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3467,(R (R Z7352 u25 25) u89 89),Z3467,Z3467⟩⟩,⟨⟨Z743,Z4778,Z743,Z743⟩,⟨(R (R Z1791 u3 3) u51 51),Z5583,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u55 Z2807 55),Z6440,(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3759,(R (R (R Z7582 u25 25) u89 89) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z180,Z4071,Z180,Z180⟩,⟨Z1095,Z5061,Z1095,Z1095⟩,⟨Z2116,Z5780,Z2116,Z2116⟩,⟨(R Z3103 u116 116),(R (R Z6836 u25 25) u89 89),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z377,Z4299,Z377,Z377⟩,⟨(R Z1410 u89 89),Z5254,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2281 112),Z5978,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3331,(R (R Z7126 u25 25) u89 89),Z3331,Z3331⟩⟩,⟨⟨Z620,Z4629,Z620,Z620⟩,⟨(R u96 Z1602 96),Z5417,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2467 48),(R (R Z6250 u25 25) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3528,Z7410,Z3528,Z3528⟩⟩,⟨⟨Z777,Z4880,Z777,Z777⟩,⟨(R u98 Z1846 98),Z5634,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2930 113),(R (R Z6530 u25 25) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3799,(R (R Z7702 u25 25) u89 89),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4121,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1177 85),Z5101,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2165,Z5816,Z2165,Z2165⟩,⟨(R Z3153 u117 117),(R (R Z6909 u74 74) u101 101),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u65 Z450 65),Z4389,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1451 96),Z5293,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2334,Z6032,Z2334,Z2334⟩,⟨Z3386,(R (R Z7209 u74 74) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z663,Z4681,Z663,Z663⟩,⟨(R u96 Z1647 96),Z5493,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2487 112),(R Z6320 u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3642,(R Z7465 u101 101),Z3642,Z3642⟩⟩,⟨⟨Z921,Z4921,Z921,Z921⟩,⟨(R u54 Z1940 54),Z5671,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2986,(R Z6632 u116 116),Z2986,Z2986⟩,⟨Z3852,(R Z7769 u101 101),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z288,Z4187,Z288,Z288⟩,⟨(R u96 Z1235 96),Z5146,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2217,Z5848,Z2217,Z2217⟩,⟨(R Z3208 u118 118),Z6964,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4481,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1519,Z5353,Z1519,Z1519⟩,⟨(R u48 Z2364 48),Z6092,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3428,(R (R Z7271 u74 74) u101 101),Z3428,Z3428⟩⟩,⟨⟨Z706,Z4723,Z706,Z706⟩,⟨(R u98 Z1750 98),Z5540,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2648,Z6392,Z2648,Z2648⟩,⟨Z3670,(R (R Z7521 u25 25) u89 89),Z3670,Z3670⟩⟩,⟨⟨Z980,Z4961,Z980,Z980⟩,⟨(R (R Z2027 u101 101) u119 119),Z5702,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6725 u116 116),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4017,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1029,Z5043,Z1029,Z1029⟩,⟨(R u112 Z2073 112),Z5747,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3051,Z6791,Z3051,Z3051⟩⟩,⟨⟨Z336,Z4249,Z336,Z336⟩,⟨Z1380,Z5223,Z1380,Z1380⟩,⟨(R u48 Z2253 48),Z5871,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7067,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z568,Z4567,Z568,Z568⟩,⟨(R u96 Z1561 96),Z5396,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z6192 u25 25) u74 74) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3493,(R Z7374 u101 101),Z3493,Z3493⟩⟩,⟨⟨Z748,Z4787,Z748,Z748⟩,⟨Z1808,Z5592,Z1808,Z1808⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R (R Z6500 u25 25) u89 89),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,⟨Z3763,(R Z7597 u101 101),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z184,Z4087,Z184,Z184⟩,⟨(R u85 Z1126 85),Z5068,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2130 u97 97),Z5787,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3109,(R Z6850 u116 116),Z3109,Z3109⟩⟩,⟨⟨Z382,Z4311,Z382,Z382⟩,⟨(R u32 Z1419 32),Z5265,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2292,Z5996,Z2292,Z2292⟩,⟨Z3339,(R (R Z7146 u101 101) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z628,Z4639,Z628,Z628⟩,⟨(R u96 Z1606 96),Z5440,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2474 112),Z6268,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3572,Z7416,Z3572,Z3572⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4900,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1869 u116 116),Z5645,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2958,Z6576,Z2958,Z2958⟩,⟨Z3817,(R (R (R (R Z7706 u25 25) u89 89) u101 101) u116 116),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z250,Z4139,Z250,Z250⟩,⟨(R u85 Z1188 85),Z5122,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u98 Z2176 98),Z5826,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3158,Z6931,Z3158,Z3158⟩⟩,⟨⟨Z475,Z4405,Z475,Z475⟩,⟨(R u96 Z1458 96),Z5303,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2344,Z6044,Z2344,Z2344⟩,⟨Z3394,(R (R Z7219 u74 74) u101 101),Z3394,Z3394⟩⟩,⟨⟨(R Z669 u69 69),Z4689,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1651 96),Z5503,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2512 113),Z6344,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3649,(R Z7477 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R Z931 u81 81),Z4932,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1974 u101 101) u118 118),Z5683,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z2991,(R Z6664 u116 116),Z2991,Z2991⟩,⟨Z3858,(R Z7775 u101 101),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z292,Z4205,Z292,Z292⟩,⟨(R u96 Z1242 96),Z5173,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2226,Z5854,Z2226,Z2226⟩,⟨(R u55 Z3225 55),(R (R Z6985 u25 25) u89 89),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z541,Z4499,Z541,Z541⟩,⟨(R u32 Z1523 32),Z5360,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2378 112),(R Z6102 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3436,(R Z7312 u101 101),Z3436,Z3436⟩⟩,⟨⟨(R Z720 u74 74),Z4735,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u98 Z1754 98),Z5548,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6400,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3697,Z7536,Z3697,Z3697⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4982,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u48 Z2032 48),Z5707,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3026,(R Z6749 u74 74),Z3026,Z3026⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨Z159,Z4035,Z159,Z159⟩,⟨(R Z1039 u116 116),Z5050,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2084,Z5764,Z2084,Z2084⟩,⟨Z3073,Z6804,Z3073,Z3073⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4269,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1394,Z5236,Z1394,Z1394⟩,⟨(R u48 Z2260 48),Z5946,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3320,(R (R Z7084 u25 25) u89 89),Z3320,Z3320⟩⟩,⟨⟨Z590,Z4587,Z590,Z590⟩,⟨(R u32 Z1576 32),Z5407,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2433 112),(R (R Z6204 u74 74) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3500,(R Z7386 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z765,Z4818,Z765,Z765⟩,⟨(R (R Z1815 u67 67) u97 97),Z5617,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u55 (R u54 Z2844 54) 55),(R (R Z6506 u25 25) u89 89),(R u55 (R u54 Z2844 54) 55),(R u55 (R u54 Z2844 54) 55)⟩,⟨Z3769,(R (R Z7606 u101 101) u116 116),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4099,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1138,Z5072,Z1138,Z1138⟩,⟨(R Z2135 u97 97),Z5798,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6860 u101 101),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z392,Z4345,Z392,Z392⟩,⟨(R u32 Z1430 32),Z5271,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2312,(R Z6000 u101 101),Z2312,Z2312⟩,⟨Z3357,(R (R (R Z7177 u25 25) u74 74) u89 89),Z3357,Z3357⟩⟩,⟨⟨(R Z644 u9 9),Z4647,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1629 32),Z5472,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2478 112),Z6290,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3613,(R (R Z7437 u25 25) u89 89),Z3613,Z3613⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4904,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1893,Z5649,Z1893,Z1893⟩,⟨(R (R Z2968 u50 50) u57 57),Z6596,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3822,(R (R (R Z7712 u25 25) u89 89) u116 116),Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z267,Z4165,Z267,Z267⟩,⟨(R u32 Z1203 32),Z5132,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2193,Z5830,Z2193,Z2193⟩,⟨(R u54 Z3175 54),Z6943,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4435,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1490 u21 21),Z5307,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2349 48),(R (R Z6058 u25 25) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3412,(R (R (R Z7241 u25 25) u74 74) u89 89),Z3412,Z3412⟩⟩,⟨⟨Z677,Z4701,Z677,Z677⟩,⟨(R u96 Z1655 96),Z5507,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R Z6357 u25 25) u89 89),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3656,(R Z7493 u101 101),Z3656,Z3656⟩⟩,⟨⟨Z936,Z4938,Z936,Z936⟩,⟨(R u55 Z1993 55),Z5692,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2996,Z6704,Z2996,Z2996⟩,⟨Z3862,(R Z7802 u101 101),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4221,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1307,Z5184,Z1307,Z1307⟩,⟨Z2230,Z5858,Z2230,Z2230⟩,⟨(R Z3258 u119 119),(R (R Z6991 u25 25) u89 89),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z548,Z4509,Z548,Z548⟩,⟨(R u32 Z1533 32),Z5368,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2388 112),(R (R Z6126 u25 25) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3451,(R Z7324 u101 101),Z3451,Z3451⟩⟩,⟨⟨Z735,Z4750,Z735,Z735⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5563,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u54 Z2754 54),(R (R Z6408 u25 25) u89 89),(R u54 Z2754 54),(R u54 Z2754 54)⟩,⟨Z3704,(R Z7544 u101 101),Z3704,Z3704⟩⟩,⟨⟨Z993,Z4992,Z993,Z993⟩,⟨(R u48 Z2045 48),Z5727,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3035,(R (R Z6756 u74 74) u101 101),Z3035,Z3035⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3981,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1014,Z4999,Z1014,Z1014⟩,⟨(R u112 Z2058 112),Z5738,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3044,(R Z6771 u101 101),Z3044,Z3044⟩⟩,⟨⟨Z309,Z4235,Z309,Z309⟩,⟨(R (R Z1354 u74 74) u89 89),Z5196,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2236,Z5863,Z2236,Z2236⟩,⟨Z3264,(R Z7014 u101 101),Z3264,Z3264⟩⟩,⟨⟨(R Z559 u67 67),Z4535,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1548 96),Z5381,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2403 48),Z6142,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3460,(R (R (R Z7347 u25 25) u89 89) u116 116),Z3460,Z3460⟩⟩,⟨⟨Z740,Z4767,Z740,Z740⟩,⟨Z1765,Z5576,Z1765,Z1765⟩,⟨(R u55 Z2795 55),Z6424,(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3741,(R (R Z7579 u25 25) u89 89),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4059,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5056,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2110,Z5776,Z2110,Z2110⟩,⟨(R Z3099 u116 116),(R (R (R Z6831 u25 25) u89 89) u101 101),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z357,Z4287,Z357,Z357⟩,⟨(R Z1407 u89 89),Z5248,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2275 112),(R Z5964 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3326,(R (R Z7121 u25 25) u89 89),Z3326,Z3326⟩⟩,⟨⟨Z616,Z4611,Z616,Z616⟩,⟨(R u96 Z1599 96),Z5413,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2457 48),(R Z6232 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3510,(R Z7403 u101 101),Z3510,Z3510⟩⟩,⟨⟨Z773,Z4854,Z773,Z773⟩,⟨Z1843,Z5627,Z1843,Z1843⟩,⟨(R u113 Z2921 113),(R (R Z6524 u25 25) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3794,(R (R (R Z7697 u25 25) u89 89) u101 101),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4111,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u55 Z1167 55),Z5091,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2159,Z5812,Z2159,Z2159⟩,⟨Z3147,(R Z6893 u101 101),Z3147,Z3147⟩⟩,⟨⟨Z405,Z4361,Z405,Z405⟩,⟨(R u96 Z1445 96),Z5288,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2327,Z6020,Z2327,Z2327⟩,⟨Z3382,(R Z7206 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z656,Z4675,Z656,Z656⟩,⟨(R u96 Z1644 96),Z5487,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2483 112),(R (R Z6306 u25 25) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3618,(R Z7453 u101 101),Z3618,Z3618⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4915,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u54 Z1927 54),Z5666,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2983,(R Z6620 u101 101),Z2983,Z2983⟩,⟨Z3847,(R (R (R Z7721 u25 25) u89 89) u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z285,Z4179,Z285,Z285⟩,⟨(R u32 Z1221 32),Z5143,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2205,Z5837,Z2205,Z2205⟩,⟨(R Z3205 u118 118),(R (R Z6960 u25 25) u89 89),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z522,Z4459,Z522,Z522⟩,⟨(R u85 Z1507 85),Z5332,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2360 48),(R Z6078 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3424,(R (R (R Z7266 u74 74) u101 101) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z694,Z4715,Z694,Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5529,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,(R Z6378 u116 116),Z2645,Z2645⟩,⟨Z3665,(R (R (R Z7516 u25 25) u89 89) u116 116),Z3665,Z3665⟩⟩,⟨⟨Z967,Z4948,Z967,Z967⟩,⟨(R (R Z2024 u101 101) u119 119),Z5699,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z3006,(R (R Z6720 u25 25) u89 89),Z3006,Z3006⟩,⟨Z3869,(R Z7816 u101 101),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4001,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,Z5030,Z1018,Z1018⟩,⟨(R u112 Z2067 112),Z5744,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3048,(R Z6785 u101 101),Z3048,Z3048⟩⟩,⟨⟨(R Z323 u3 3),Z4243,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5211,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2247 48),Z5868,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7057 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z564 u67 67),Z4547,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1558 96),Z5393,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2408 48),Z6168,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3488,(R Z7362 u101 101),Z3488,Z3488⟩⟩,⟨⟨Z745,Z4779,Z745,Z745⟩,⟨Z1796,Z5584,Z1796,Z1796⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z6444,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,⟨Z3760,(R (R Z7585 u25 25) u89 89),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z181,Z4075,Z181,Z181⟩,⟨(R u54 Z1114 54),Z5062,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2119,Z5783,Z2119,Z2119⟩,⟨(R Z3104 u116 116),(R (R Z6837 u25 25) u89 89),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z378,Z4301,Z378,Z378⟩,⟨Z1411,Z5255,Z1411,Z1411⟩,⟨(R u112 Z2285 112),(R (R Z5986 u25 25) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3333,(R (R Z7127 u25 25) u89 89),Z3333,Z3333⟩⟩,⟨⟨Z621,Z4633,Z621,Z621⟩,⟨(R u96 Z1603 96),Z5434,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2471 48),(R (R Z6252 u25 25) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3539,(R (R Z7412 u25 25) u89 89),Z3539,Z3539⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4888,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1848 98),Z5636,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2933 113),(R (R Z6532 u25 25) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3800,(R (R Z7703 u25 25) u89 89),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4123,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1180,Z5104,Z1180,Z1180⟩,⟨(R u98 Z2167 98),Z5823,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3155 u117 117),Z6918,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4395,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1452 96),Z5297,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2340,(R Z6034 u74 74),Z2340,Z2340⟩,⟨Z3388,(R Z7213 u74 74),Z3388,Z3388⟩⟩,⟨⟨(R Z665 u69 69),Z4683,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1648 96),Z5498,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z6324,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3644,(R Z7466 u101 101),Z3644,Z3644⟩⟩,⟨⟨Z922,Z4926,Z922,Z922⟩,⟨(R Z1946 u34 34),Z5677,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2988,Z6648,Z2988,Z2988⟩,⟨Z3854,(R (R Z7770 u101 101) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z289,Z4197,Z289,Z289⟩,⟨(R u96 Z1236 96),Z5147,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2218,Z5849,Z2218,Z2218⟩,⟨(R Z3210 u118 118),Z6970,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4489,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5357,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2375 112),Z6096,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3430,(R (R Z7296 u25 25) u89 89),Z3430,Z3430⟩⟩,⟨⟨Z707,Z4725,Z707,Z707⟩,⟨(R u98 Z1751 98),Z5541,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6394,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3672,(R Z7531 u101 101),Z3672,Z3672⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4965,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R Z2028 u119 119),Z5704,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6730,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4023,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1036,Z5044,Z1036,Z1036⟩,⟨(R u112 Z2074 112),Z5748,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3052,Z6792,Z3052,Z3052⟩⟩,⟨⟨Z346,Z4255,Z346,Z346⟩,⟨(R Z1381 u25 25),Z5225,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2254 48),Z5872,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7071 u25 25) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z573,Z4575,Z573,Z573⟩,⟨(R u32 Z1573 32),Z5399,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2430 112),(R Z6198 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3495,(R Z7375 u101 101),Z3495,Z3495⟩⟩,⟨⟨Z749,Z4812,Z749,Z749⟩,⟨(R Z1812 u97 97),Z5595,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2840,(R (R (R Z6502 u25 25) u89 89) u101 101),Z2840,Z2840⟩,⟨Z3764,Z7598,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z185,Z4089,Z185,Z185⟩,⟨(R u85 Z1127 85),Z5069,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2131 u97 97),Z5788,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3115,Z6855,Z3115,Z3115⟩⟩,⟨⟨Z383,Z4323,Z383,Z383⟩,⟨(R u32 Z1420 32),Z5266,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2295,(R Z5997 u101 101),Z2295,Z2295⟩,⟨Z3341,(R Z7149 u101 101),Z3341,Z3341⟩⟩,⟨⟨Z634,Z4641,Z634,Z634⟩,⟨(R u96 Z1607 96),Z5441,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2475 112),(R Z6270 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3575,Z7422,Z3575,Z3575⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4901,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1873,Z5646,Z1873,Z1873⟩,⟨Z2959,(R Z6578 u116 116),Z2959,Z2959⟩,⟨Z3818,(R (R (R Z7709 u25 25) u89 89) u101 101),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z261,Z4141,Z261,Z261⟩,⟨Z1191,Z5123,Z1191,Z1191⟩,⟨(R u98 Z2179 98),Z5827,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u54 Z3163 54),Z6933,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z478,Z4407,Z478,Z478⟩,⟨Z1466,Z5304,Z1466,Z1466⟩,⟨(R Z2345 u101 101),Z6046,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3395,(R (R Z7221 u74 74) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R Z670 u69 69),Z4691,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1652 96),Z5504,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6348,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3651,(R Z7478 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R Z932 u81 81),Z4933,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1977,Z5684,Z1977,Z1977⟩,⟨Z2993,(R Z6668 u116 116),Z2993,Z2993⟩,⟨Z3859,(R (R Z7797 u101 101) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z293,Z4207,Z293,Z293⟩,⟨(R u96 Z1244 96),Z5177,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2227,Z5855,Z2227,Z2227⟩,⟨(R u55 Z3226 55),(R (R (R Z6986 u25 25) u89 89) u116 116),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z542,Z4501,Z542,Z542⟩,⟨(R u32 Z1530 32),Z5362,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2385 112),(R Z6104 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3437,(R Z7314 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z721,Z4737,Z721,Z721⟩,⟨(R u98 Z1755 98),Z5560,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u54 Z2748 54),(R (R Z6405 u25 25) u89 89),(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z3699,(R Z7539 u101 101),Z3699,Z3699⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4985,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u48 Z2035 48),Z5713,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3031,(R Z6750 u74 74),Z3031,Z3031⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨Z160,Z4037,Z160,Z160⟩,⟨(R Z1040 u116 116),Z5051,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z2105 u9 9),Z5765,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3074,(R (R Z6807 u25 25) u89 89),Z3074,Z3074⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4275,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1395,Z5238,Z1395,Z1395⟩,⟨(R u48 Z2261 48),Z5950,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3321,(R Z7087 u101 101),Z3321,Z3321⟩⟩,⟨⟨Z591,Z4589,Z591,Z591⟩,⟨(R u32 Z1578 32),Z5408,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2434 112),(R Z6208 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3501,(R Z7387 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z767,Z4829,Z767,Z767⟩,⟨(R (R Z1817 u67 67) u97 97),Z5618,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u54 Z2856 54),(R (R Z6508 u25 25) u89 89),(R u54 Z2856 54),(R u54 Z2856 54)⟩,⟨Z3771,(R Z7609 u101 101),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4103,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1147 u118 118),Z5077,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2136,Z5807,Z2136,Z2136⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6861 u101 101),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z398,Z4347,Z398,Z398⟩,⟨(R u32 Z1431 32),Z5272,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2313,Z6004,Z2313,Z2313⟩,⟨Z3359,(R Z7188 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z645,Z4653,Z645,Z645⟩,⟨(R u32 Z1633 32),Z5473,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2479 112),Z6292,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3614,(R (R (R Z7438 u25 25) u89 89) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4905,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1894 u53 53),Z5652,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6600,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3823,(R (R Z7715 u25 25) u89 89),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4171,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1209 32),Z5133,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2201,Z5831,Z2201,Z2201⟩,⟨(R u54 Z3176 54),Z6944,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4437,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1492 u21 21) u25 25),Z5309,(R (R Z1492 u21 21) u25 25),(R (R Z1492 u21 21) u25 25)⟩,⟨(R u48 Z2350 48),(R (R Z6060 u25 25) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3417,(R (R (R (R Z7242 u25 25) u74 74) u89 89) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z678,Z4705,Z678,Z678⟩,⟨(R u96 Z1656 96),Z5508,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2615 113),(R (R Z6358 u25 25) u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3658,Z7494,Z3658,Z3658⟩⟩,⟨⟨Z941,Z4939,Z941,Z941⟩,⟨(R u55 Z1994 55),Z5693,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z2997,Z6708,Z2997,Z2997⟩,⟨Z3863,(R (R Z7805 u101 101) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4227,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1327,Z5185,Z1327,Z1327⟩,⟨Z2231,Z5859,Z2231,Z2231⟩,⟨(R Z3259 u119 119),(R Z7001 u101 101),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z550,Z4511,Z550,Z550⟩,⟨(R u32 Z1534 32),Z5369,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2389 112),(R (R Z6128 u25 25) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3452,(R Z7326 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z736,Z4751,Z736,Z736⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5564,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z6414,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩,⟨Z3706,(R Z7545 u101 101),Z3706,Z3706⟩⟩,⟨⟨Z999,Z4994,Z999,Z999⟩,⟨(R u48 Z2047 48),Z5729,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3037,(R (R Z6758 u74 74) u116 116),Z3037,Z3037⟩,Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3985,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1015,Z5001,Z1015,Z1015⟩,⟨(R u112 Z2061 112),Z5741,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3045,Z6778,Z3045,Z3045⟩⟩,⟨⟨Z310,Z4237,Z310,Z310⟩,⟨(R Z1355 u89 89),Z5202,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2237,Z5864,Z2237,Z2237⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7015 u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z560 u67 67),Z4537,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1549 96),Z5386,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2404 48),(R Z6148 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3462,(R (R Z7350 u25 25) u89 89),Z3462,Z3462⟩⟩,⟨⟨Z741,Z4772,Z741,Z741⟩,⟨(R (R Z1788 u3 3) u51 51),Z5577,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u55 Z2796 55),(R Z6426 u116 116),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3756,(R (R (R Z7580 u25 25) u89 89) u101 101),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z178,Z4065,Z178,Z178⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5058,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2113,Z5778,Z2113,Z2113⟩,⟨(R Z3100 u116 116),(R (R Z6832 u25 25) u89 89),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z359,Z4289,Z359,Z359⟩,⟨(R Z1408 u89 89),Z5250,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2279 112),Z5968,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3327,(R (R (R Z7122 u25 25) u89 89) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R Z617 u74 74),Z4613,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1600 96),Z5414,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2461 48),Z6240,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3512,Z7404,Z3512,Z3512⟩⟩,⟨⟨Z774,Z4860,Z774,Z774⟩,⟨(R Z1844 u34 34),Z5628,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2924 113),(R (R Z6526 u25 25) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3795,(R (R Z7698 u25 25) u89 89),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4115,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1169 u21 21),Z5095,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2162 u34 34),Z5813,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3150,(R Z6902 u74 74),Z3150,Z3150⟩⟩,⟨⟨(R u65 Z443 65),Z4363,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1446 96),Z5289,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2328,Z6024,Z2328,Z2328⟩,⟨Z3384,(R (R Z7207 u74 74) u101 101),Z3384,Z3384⟩⟩,⟨⟨Z657,Z4677,Z657,Z657⟩,⟨(R u96 Z1645 96),Z5491,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2484 112),(R (R Z6308 u25 25) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3619,(R Z7461 u101 101),Z3619,Z3619⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4916,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u54 Z1932 54),Z5668,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2984,(R Z6624 u101 101),Z2984,Z2984⟩,⟨Z3848,(R (R (R Z7722 u25 25) u89 89) u116 116),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z286,Z4183,Z286,Z286⟩,⟨(R u96 Z1229 96),Z5144,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2208,Z5843,Z2208,Z2208⟩,⟨(R Z3206 u118 118),Z6962,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z531,Z4463,Z531,Z531⟩,⟨(R u85 Z1512 85),Z5336,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2361 48),(R Z6080 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3425,(R (R Z7269 u74 74) u101 101),Z3425,Z3425⟩⟩,⟨⟨Z695,Z4717,Z695,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5531,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2646,(R Z6380 u116 116),Z2646,Z2646⟩,⟨Z3666,(R (R Z7519 u25 25) u89 89),Z3666,Z3666⟩⟩,⟨⟨Z969,Z4953,Z969,Z969⟩,⟨(R Z2025 u101 101),Z5700,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z3009,Z6722,Z3009,Z3009⟩,⟨Z3870,(R Z7817 u101 101),Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4009,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1021,Z5031,Z1021,Z1021⟩,⟨(R u112 Z2070 112),Z5745,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3049,Z6786,Z3049,Z3049⟩⟩,⟨⟨(R Z326 u3 3),Z4245,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1359 u74 74),Z5217,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2248 48),Z5869,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7060 u101 101),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z565,Z4557,Z565,Z565⟩,⟨(R u96 Z1559 96),Z5394,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2411 48),(R Z6184 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3489,(R Z7370 u101 101),Z3489,Z3489⟩⟩,⟨⟨Z746,Z4783,Z746,Z746⟩,⟨Z1797,Z5585,Z1797,Z1797⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6448,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,⟨Z3761,(R (R Z7586 u25 25) u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z182,Z4077,Z182,Z182⟩,⟨(R Z1116 u21 21),Z5066,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2121,Z5784,Z2121,Z2121⟩,⟨Z3105,(R (R Z6838 u25 25) u89 89),Z3105,Z3105⟩⟩,⟨⟨Z379,Z4303,Z379,Z379⟩,⟨(R Z1412 u89 89),Z5257,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2286 112),(R (R Z5988 u25 25) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3335,(R Z7137 u101 101),Z3335,Z3335⟩⟩,⟨⟨Z622,Z4635,Z622,Z622⟩,⟨(R u96 Z1604 96),Z5436,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2472 112),Z6260,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3564,Z7414,Z3564,Z3564⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4893,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1857 98),Z5638,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2936 113),(R Z6570 u101 101),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3810,(R (R Z7704 u25 25) u89 89),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4127,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u85 Z1185 85),Z5116,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2168,Z5824,Z2168,Z2168⟩,⟨(R Z3156 u117 117),(R (R Z6921 u25 25) u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z471,Z4397,Z471,Z471⟩,⟨(R u96 Z1456 96),Z5298,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2342 u101 101),(R Z6036 u74 74),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3392,(R (R (R Z7216 u25 25) u74 74) u89 89),Z3392,Z3392⟩⟩,⟨⟨(R Z666 u69 69),Z4685,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1649 96),Z5499,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2506 113),(R Z6328 u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3645,(R Z7467 u101 101),Z3645,Z3645⟩⟩,⟨⟨Z925,Z4929,Z925,Z925⟩,⟨(R u98 Z1963 98),Z5679,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2989,Z6652,Z2989,Z2989⟩,⟨Z3855,(R Z7773 u101 101),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z290,Z4199,Z290,Z290⟩,⟨(R u96 Z1238 96),Z5156,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2219,Z5852,Z2219,Z2219⟩,⟨Z3211,(R (R Z6983 u25 25) u89 89),Z3211,Z3211⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4491,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z5358,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2376 112),Z6098,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3433,(R Z7301 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R Z718 u74 74),Z4727,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u98 Z1752 98),Z5543,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6396,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3675,Z7532,Z3675,Z3675⟩⟩,⟨⟨(R Z984 u81 81),Z4969,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z2029 u101 101) u119 119),Z5705,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6737 u25 25) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨Z141,Z4025,Z141,Z141⟩,⟨(R Z1037 u116 116),Z5045,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u112 Z2076 112),Z5749,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3054,(R (R Z6795 u25 25) u89 89),Z3054,Z3054⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4259,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1384 u25 25),Z5227,(R Z1384 u25 25),(R Z1384 u25 25)⟩,⟨(R u48 Z2255 48),(R Z5887 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3317,Z7073,Z3317,Z3317⟩⟩,⟨⟨Z574,Z4579,Z574,Z574⟩,⟨(R u32 Z1574 32),Z5404,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2431 112),(R Z6200 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3496,(R Z7376 u101 101),Z3496,Z3496⟩⟩,⟨⟨Z761,Z4814,Z761,Z761⟩,⟨(R (R Z1813 u67 67) u97 97),Z5597,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u55 (R u54 Z2841 54) 55),(R (R (R Z6503 u25 25) u89 89) u101 101),(R u55 (R u54 Z2841 54) 55),(R u55 (R u54 Z2841 54) 55)⟩,⟨Z3765,Z7604,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z186,Z4091,Z186,Z186⟩,⟨(R u85 Z1129 85),Z5070,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2133 u97 97),Z5792,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3121,(R Z6856 u101 101),Z3121,Z3121⟩⟩,⟨⟨Z385,Z4333,Z385,Z385⟩,⟨(R u32 Z1425 32),Z5267,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2306,(R Z5998 u101 101),Z2306,Z2306⟩,⟨Z3351,(R Z7150 u101 101),Z3351,Z3351⟩⟩,⟨⟨Z638,Z4643,Z638,Z638⟩,⟨(R u96 Z1608 96),Z5453,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2476 112),(R Z6272 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3591,(R (R Z7435 u25 25) u89 89),Z3591,Z3591⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4902,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1886,Z5647,Z1886,Z1886⟩,⟨Z2962,(R Z6580 u116 116),Z2962,Z2962⟩,⟨Z3820,(R (R (R Z7710 u25 25) u89 89) u101 101),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z262,Z4151,Z262,Z262⟩,⟨(R Z1199 u119 119),Z5126,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2185 u74 74),Z5828,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u54 Z3166 54),(R (R Z6935 u25 25) u89 89),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4411,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5305,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R Z2346 u101 101),Z6048,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3397,(R (R (R Z7239 u25 25) u74 74) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z671,Z4693,Z671,Z671⟩,⟨(R u96 Z1653 96),Z5505,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6350,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3652,(R (R Z7490 u25 25) u89 89),Z3652,Z3652⟩⟩,⟨⟨(R Z933 u81 81),Z4936,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u55 Z1989 55),Z5686,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2994,(R Z6670 u116 116),Z2994,Z2994⟩,⟨Z3860,(R Z7800 u101 101),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4211,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1245 96),Z5178,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2228,Z5856,Z2228,Z2228⟩,⟨(R u55 Z3228 55),(R (R Z6989 u25 25) u89 89),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z544,Z4503,Z544,Z544⟩,⟨(R u32 Z1531 32),Z5363,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2386 112),Z6108,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3443,Z7319,Z3443,Z3443⟩⟩,⟨⟨(R Z723 u74 74),Z4745,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u98 Z1756 98),Z5561,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u54 Z2749 54),(R (R Z6406 u25 25) u89 89),(R u54 Z2749 54),(R u54 Z2749 54)⟩,⟨Z3701,(R (R Z7540 u101 101) u116 116),Z3701,Z3701⟩⟩,⟨⟨Z989,Z4987,Z989,Z989⟩,⟨(R u48 Z2041 48),Z5714,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3032,(R Z6751 u74 74),Z3032,Z3032⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨Z161,Z4039,Z161,Z161⟩,⟨(R Z1041 u116 116),Z5053,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5766,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3075,(R Z6810 u101 101),Z3075,Z3075⟩⟩,⟨⟨Z353,Z4279,Z353,Z353⟩,⟨Z1403,Z5242,Z1403,Z1403⟩,⟨(R u112 Z2269 112),Z5954,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3322,(R (R Z7096 u25 25) u89 89),Z3322,Z3322⟩⟩,⟨⟨(R Z612 u74 74),Z4601,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1580 32),Z5409,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2435 112),(R (R Z6212 u74 74) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3503,Z7398,Z3503,Z3503⟩⟩,⟨⟨Z768,Z4834,Z768,Z768⟩,⟨Z1818,Z5620,Z1818,Z1818⟩,⟨(R (R (R Z2887 u116 116) u118 118) u119 119),(R (R (R Z6510 u25 25) u89 89) u116 116),(R (R (R Z2887 u116 116) u118 118) u119 119),(R (R (R Z2887 u116 116) u118 118) u119 119)⟩,⟨Z3773,(R Z7610 u101 101),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4105,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1148,Z5083,Z1148,Z1148⟩,⟨Z2140,Z5808,Z2140,Z2140⟩,⟨Z3134,(R Z6862 u101 101),Z3134,Z3134⟩⟩,⟨⟨Z400,Z4353,Z400,Z400⟩,⟨(R u32 Z1432 32),Z5276,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2314,(R Z6006 u116 116),Z2314,Z2314⟩,⟨Z3372,(R (R (R Z7191 u25 25) u74 74) u89 89),Z3372,Z3372⟩⟩,⟨⟨Z650,Z4659,Z650,Z650⟩,⟨(R u32 Z1636 32),Z5476,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2480 112),Z6294,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3615,(R (R Z7441 u25 25) u89 89),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4906,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1896 u53 53),Z5657,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6602 u101 101),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3824,(R (R Z7716 u25 25) u89 89),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4173,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1215 32),Z5137,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2202,Z5832,Z2202,Z2202⟩,⟨Z3181,(R (R Z6948 u25 25) u89 89),Z3181,Z3181⟩⟩,⟨⟨Z512,Z4443,Z512,Z512⟩,⟨(R u85 Z1500 85),Z5312,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2351 48),(R Z6070 u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3418,(R (R (R Z7246 u25 25) u74 74) u89 89),Z3418,Z3418⟩⟩,⟨⟨Z679,Z4709,Z679,Z679⟩,⟨(R u96 Z1657 96),Z5513,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2616 113),(R (R Z6359 u25 25) u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3660,(R (R Z7513 u25 25) u89 89),Z3660,Z3660⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4940,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u55 Z1996 55),Z5694,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2998,Z6710,Z2998,Z2998⟩,⟨Z3864,(R (R Z7806 u101 101) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z299,Z4229,Z299,Z299⟩,⟨Z1333,Z5186,Z1333,Z1333⟩,⟨Z2232,Z5860,Z2232,Z2232⟩,⟨Z3260,(R Z7009 u101 101),Z3260,Z3260⟩⟩,⟨⟨Z551,Z4521,Z551,Z551⟩,⟨(R u32 Z1535 32),Z5370,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2390 112),Z6134,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3455,(R (R Z7344 u25 25) u89 89),Z3455,Z3455⟩⟩,⟨⟨Z737,Z4755,Z737,Z737⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5565,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z6416,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩,⟨Z3708,Z7551,Z3708,Z3708⟩⟩,⟨⟨Z1005,Z4996,Z1005,Z1005⟩,⟨(R u48 Z2048 48),Z5730,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3041,Z6765,Z3041,Z3041⟩,Z3975⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32556 ok32556)
