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
private def s26908 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 702640709056036880) (lf 286731) (lf 286731)) (node (lf 11342766217) (lf 9371909846634584522782) (lf 11342766217) (lf 11342766217)) (node (lf 7583965257) (lf 7453223270889304653832) (lf 7583965257) (lf 7583965257)) (lf 69826975031351)) (node (node (lf 1171471) (lf 981871586225709086) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 9150666024534118629430) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 9076689875064563744782) (lf 135804116164807) (lf 135804116164807)) (lf 1153061709118619870)) (node (node (lf 118208171532435) (lf 1135020364117164067) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091061) (lf 1125988426656464904) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 9224119719063502241818) (lf 8389369941) (lf 8389369941)) (lf 3162395)) (node (node (lf 52228882915343) (lf 9372080980121890029592) (lf 52228882915343) (lf 52228882915343)) (node (lf 126458200129735) (lf 1157562553523453978) (lf 126458200129735) (lf 126458200129735)) (lf 15503794345) (lf 3424597))) (node (node (node (lf 1188972293469110281) (lf 981863889644052496) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879686309) (lf 9371873825534146887724) (lf 11879686309) (lf 11879686309)) (node (lf 1522263958689046594) (lf 78074720927756) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 9372063017957968363702)) (node (node (lf 113261375897743) (lf 918828887084392492) (lf 113261375897743) (lf 113261375897743)) (node (lf 1107986675685179542) (lf 9298140900131284402234) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8120901717) (lf 13556596756) (lf 8120901717) (lf 8120901717)) (lf 3219847)) (node (node (lf 972878685320454294) (lf 1144052852273938467) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819292319) (lf 1125988426924900364) (lf 12819292319) (lf 12819292319)) (node (lf 8523604059) (lf 111061680865316) (lf 8523604059) (lf 8523604059)) (lf 3309861)) (node (node (lf 8191210140627843104910) (lf 6862963500321660567580) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646729) (lf 1157559255793827878) (lf 1646729) (lf 1646729)) (lf 200119438671916) (lf 3260771))) (node (node (node (lf 900812294652559497) (lf 1143997876691820568) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 105015105872015) (lf 9371909855430677545006) (lf 105015105872015) (lf 105015105872015)) (node (lf 1744981) (lf 9224119711366920847372) (lf 1744981) (lf 1744981)) (lf 69827377979483)) (node (node (lf 114910844559497) (lf 954862082686738484) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416622761) (lf 9150548944137946316878) (lf 12416622761) (lf 12416622761)) (node (lf 67626206978131) (lf 7453223278585886048278) (lf 67626206978131) (lf 67626206978131)) (lf 3211529)) (node (node (lf 120407194837147) (lf 7896026197850478526480) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548449) (lf 1157562552718147598) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 137450094542886) (lf 778329) (lf 778329)) (lf 3424567)) (node (node (lf 1315079681447600162) (lf 8855274910680699322396) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 14027432139) (lf 17248993398) (lf 14027432139) (lf 14027432139)) (lf 16577896691) (lf 3277173))) (node (node (node (lf 9887797112474236461066) (lf 981870486714081308) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16174686381) (lf 8043618185729653817398) (lf 16174686381) (lf 16174686381)) (node (lf 48934106587207) (lf 82472901722126) (lf 48934106587207) (lf 48934106587207)) (lf 1144052310303523002)) (node (node (lf 1243039680132481045) (lf 1135009369000796218) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1548349) (lf 9372081016405773746266) (lf 1548349) (lf 1548349)) (node (lf 138003676356819) (lf 9076689879462610255894) (lf 138003676356819) (lf 138003676356819)) (lf 3457297)) (node (node (lf 33537051025421) (lf 6420223625954293252120) (lf 33537051025421) (lf 33537051025421)) (node (lf 14228750536) (lf 1157540563022135318) (lf 14228750536) (lf 14228750536)) (node (lf 1777825) (lf 135253487173706) (lf 1777825) (lf 1777825)) (lf 3342663)) (node (node (lf 126456052383911) (lf 6862963501421172195358) (lf 126456052383911) (lf 126456052383911)) (node (lf 114912858267791) (lf 1157562557281550418) (lf 114912858267791) (lf 114912858267791)) (lf 136905641320661) (lf 3219847)))) (node (node (node (node (lf 1196164) (lf 756683906732064784) (lf 1196164) (lf 1196164)) (node (lf 12416524425) (lf 9371927861033094037534) (lf 12416524425) (lf 12416524425)) (node (lf 14027448521) (lf 108860778528776) (lf 14027448521) (lf 14027448521)) (lf 140204444672243)) (node (node (lf 25840603750411) (lf 1134993975838007326) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424633159703) (lf 8043681238323460374586) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 10066509844) (lf 122609976533143) (lf 122609976533143)) (lf 1153061708849987774)) (node (node (lf 963857191877664914) (lf 1135023662652096579) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228341815) (lf 725162012774154252) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 134150754304026) (lf 14832853205) (lf 14832853205)) (lf 3375389)) (node (node (lf 86441664369572614550798358) (lf 6715326497336932417564) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14027399367) (lf 11006910500) (lf 14027399367) (lf 14027399367)) (lf 16711753897) (lf 3490139))) (node (node (node (lf 92918464454789) (lf 1134986279256350736) (lf 92918464454789) (lf 92918464454789)) (node (lf 12684992653) (lf 7896026214343152943150) (lf 12684992653) (lf 12684992653)) (node (lf 133605092925651) (lf 9395404812) (lf 133605092925651) (lf 133605092925651)) (lf 9372058511608756486326)) (node (node (lf 44531361898509) (lf 1080958476085649452) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825655861) (lf 9371864833728054919240) (lf 3825655861) (lf 3825655861)) (node (lf 8120901657) (lf 16778215444) (lf 8120901657) (lf 8120901657)) (lf 3285391)) (node (node (lf 32437673631771) (lf 6715299469142098378768) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325151) (lf 1157516373229092878) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 137449960325156) (lf 8523604047) (lf 8523604047)) (lf 3227943)) (node (node (lf 270365) (lf 7600842270470639566876) (lf 270365) (lf 270365)) (node (lf 12175202411205714526218) (lf 1157562554328760358) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 8523751471) (lf 3244397))) (node (node (node (lf 1812062219) (lf 756690503801831452) (lf 1812062219) (lf 1812062219)) (node (lf 3288702993) (lf 9372062977818008420398) (lf 3288702993) (lf 3288702993)) (node (lf 12544200349672429731860) (lf 134149814779916) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1702429936701104218)) (node (node (lf 7674638256168252850312) (lf 1144013269854748707) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622825) (lf 9371927887421373104206) (lf 16711622825) (lf 16711622825)) (node (lf 67626072694859) (lf 7305658333195195957270) (lf 67626072694859) (lf 67626072694859)) (lf 3244301)) (node (node (lf 120407194820755) (lf 9371927853336512643088) (lf 120407194820755) (lf 120407194820755)) (node (lf 2105529) (lf 2105364) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 9224263840848648126502) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3350935)) (node (node (lf 98967590600869) (lf 8043681221830785957916) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027432077) (lf 1157536168196784198) (lf 14027432077) (lf 14027432077)) (lf 16577880275) (lf 3277175))) (node (node (node (lf 95117487743109) (lf 1134992876326117404) (lf 95117487743109) (lf 95117487743109)) (node (lf 1482805) (lf 7896134305132256542774) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 90169483231246) (lf 65426781003799) (lf 65426781003799)) (lf 8389566525)) (node (node (lf 47830836387863) (lf 1135017065582231587) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074925) (lf 141303619682337) (lf 4094074925) (lf 4094074925)) (node (lf 138003407855819) (lf 6125057707475405668378) (lf 138003407855819) (lf 138003407855819)) (lf 3277077)) (node (node (lf 85837127663781805736230924) (lf 7600878297068635340824) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14228750468) (lf 1157562553255018518) (lf 14228750468) (lf 14228750468)) (node (lf 23757078562) (lf 137453047332946) (lf 23757078562) (lf 23757078562)) (lf 3195211)) (node (node (lf 31338833174565) (lf 8043600158137004769310) (lf 31338833174565) (lf 31338833174565)) (node (lf 122609439662223) (lf 76974940848136) (lf 122609439662223) (lf 122609439662223)) (lf 139104933028021) (lf 3391869)))) (node (node (node (node (lf 11074117765) (lf 819734300642795536) (lf 11074117765) (lf 11074117765)) (node (lf 1425580) (lf 9371765736944066543656) (lf 1425580) (lf 1425580)) (node (lf 16174948557) (lf 135249057988616) (lf 16174948557) (lf 16174948557)) (lf 136905775308983)) (node (node (lf 9961593105864873598986) (lf 837761893560287267) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 101717107859607) (lf 9298086856935755857978) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 891797393312530452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1056889)) (node (node (lf 1253401) (lf 1135024762163740707) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 747686058225090572) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 7748524308352129875994) (lf 14832804045) (lf 14832804045)) (lf 3359007)) (node (node (lf 122606218076311) (lf 8043492070646436053020) (lf 122606218076311) (lf 122606218076311)) (node (lf 14027399367) (lf 11141390374) (lf 14027399367) (lf 14027399367)) (lf 136354878521512) (lf 3440993))) (node (node (node (lf 92919001391241) (lf 702645109250031640) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 9297996778346138517550) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 84671790792716) (lf 133605361377491) (lf 133605361377491)) (lf 13872528070710125068344)) (node (node (lf 82208726765350394861289480) (lf 927837185984806947) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639541) (lf 9371909871923351961676) (lf 8120639541) (lf 8120639541)) (node (lf 14564384921) (lf 1107994367903711252) (lf 14564384921) (lf 14564384921)) (lf 3350935)) (node (node (lf 50031738724379) (lf 6420169578360718196752) (lf 50031738724379) (lf 50031738724379)) (node (lf 96718788214909369626001440) (lf 891801246435426318) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 9002920925262728740900) (lf 17114587355) (lf 17114587355)) (lf 3424553)) (node (node (lf 1319069) (lf 7896026204447548293148) (lf 1319069) (lf 1319069)) (node (lf 119860593524939) (lf 17248600134) (lf 119860593524939) (lf 119860593524939)) (lf 201219084517422) (lf 3211631))) (node (node (node (lf 15944059559947) (lf 819740897712562204) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583703057) (lf 8043618184630142189620) (lf 7583703057) (lf 7583703057)) (node (lf 134704738771155) (lf 7748524300655548481548) (lf 134704738771155) (lf 134704738771155)) (lf 139105067229371)) (node (node (lf 14161240211) (lf 1116992771199516707) (lf 14161240211) (lf 14161240211)) (node (lf 1414197357364871227) (lf 9372026969911710318676) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 104576584825608357357961290) (lf 111060741341206) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162383)) (node (node (lf 981871590655615122) (lf 6346382606463792283672) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9445588753034933305504) (lf 135250735710228) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 9224317884044176670758) (lf 2105567) (lf 2105567)) (lf 3473729)) (node (node (lf 1368103) (lf 8855419025868775440412) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 1107994370789785670) (lf 44535523139655) (lf 44535523139655)) (lf 68727597867093) (lf 3408249))) (node (node (node (lf 95118293049477) (lf 783713201077731358) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025317) (lf 9371873831031705026614) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 111060204470286) (lf 119311441748167) (lf 119311441748167)) (lf 1153060609606975708)) (node (node (lf 1252047979033067543) (lf 1080976068271767619) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8389107757) (lf 1157516372826439688) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675210) (lf 9076536759274302636058) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277079)) (node (node (lf 990895282853224602) (lf 8043681219631762702360) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1468216364308684866) (lf 17248239642) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1892551) (lf 9002920943954426413126) (lf 1892551) (lf 1892551)) (lf 3342667)) (node (node (lf 10920724719606218129416) (lf 9150422816960100646942) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 999913480378728590) (lf 78074452492296) (lf 999913480378728590) (lf 999913480378728590)) (lf 1135043461982863540) (lf 3539325)))) (node (node (node (node (lf 22541666230281) (lf 918813493921603600) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288702989) (lf 9372080988917983051816) (lf 3288702989) (lf 3288702989)) (node (lf 16174948497) (lf 9224263824355973709832) (lf 16174948497) (lf 16174948497)) (lf 140204310323383)) (node (node (lf 95668115996815) (lf 1116985074618007587) (lf 95668115996815) (lf 95668115996815)) (node (lf 135801968320663) (lf 9298122885732774887482) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 11140382740) (lf 5973401673) (lf 5973401673)) (lf 2105593)) (node (node (lf 84628054252200188107210760) (lf 1135039055815114819) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325103) (lf 909815644810723340) (lf 12819325103) (lf 12819325103)) (node (lf 16980353181) (lf 91270471270436) (lf 16980353181) (lf 16980353181)) (lf 3178789)) (node (node (lf 105014031999119) (lf 9371657643955939688476) (lf 105014031999119) (lf 105014031999119)) (node (lf 1712329) (lf 1157533967026012198) (lf 1712329) (lf 1712329)) (lf 8389533741) (lf 3539297))) (node (node (node (lf 756688309946753156) (lf 837753098071392280) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879702671) (lf 9150512897748741242926) (lf 11879702671) (lf 11879702671)) (node (lf 981902380739747986) (lf 9076536751577721241612) (lf 981902380739747986) (lf 981902380739747986)) (lf 16712114393)) (node (node (lf 82209907429036952849055752) (lf 1144009971319816227) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 9150539936938691559502) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 6125012669280108625942) (lf 16711885001) (lf 16711885001)) (lf 3514795)) (node (node (lf 10404368998033204142090) (lf 7895918111459421437968) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1564833) (lf 1157540562485264398) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 111061815083046) (lf 14967038111) (lf 14967038111)) (lf 3178801)) (node (node (lf 319523) (lf 7379535384781250838556) (lf 319523) (lf 319523)) (node (lf 1679437) (lf 14094180434) (lf 1679437) (lf 1679437)) (lf 925745) (lf 3309935))) (node (node (node (lf 42333143965709) (lf 927827290380328988) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702673) (lf 9298086853637220974644) (lf 11879702673) (lf 11879702673)) (node (lf 16443449557) (lf 9224281840953506480140) (lf 16443449557) (lf 16443449557)) (lf 1144052860663513306)) (node (node (lf 46732801155093) (lf 954865381221621818) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325083) (lf 9372026971011221946454) (lf 12819325083) (lf 12819325083)) (node (lf 121510733439131) (lf 137449020801046) (lf 121510733439131) (lf 121510733439131)) (lf 3293455)) (node (node (lf 1286173) (lf 6862900447727854010392) (lf 1286173) (lf 1286173)) (node (lf 14295867593) (lf 10805755926) (lf 14295867593) (lf 14295867593)) (node (lf 2105565) (lf 135253218738246) (lf 2105565) (lf 2105565)) (lf 3211591)) (node (node (lf 100617059377319) (lf 9372026939125384740892) (lf 100617059377319) (lf 100617059377319)) (node (lf 6375989319) (lf 945866983227408458) (lf 6375989319) (lf 6375989319)) (lf 1675407239156768852) (lf 3506553))) (node (node (node (lf 774704907479523460) (lf 927828389891956766) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 134153036562613) (lf 9371909859828724056118) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311441649815) (lf 137448483930126) (lf 119311441649815) (lf 119311441649815)) (lf 2089087)) (node (node (lf 118207768879251) (lf 963883575726948387) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685107357) (lf 909801896485855240) (lf 12685107357) (lf 12685107357)) (node (lf 9224362949183415074970) (lf 7453232287984164061210) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3408153)) (node (node (lf 17044242358287) (lf 8043744270026546003992) (lf 17044242358287) (lf 17044242358287)) (node (lf 127008023109831) (lf 1157540563290570778) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 9224317901636362715206) (lf 15503777959) (lf 15503777959)) (lf 3277139)) (node (node (lf 11342766245) (lf 8043699237328807100446) (lf 11342766245) (lf 11342766245)) (node (lf 5436465225) (lf 7305586267904576503816) (lf 5436465225) (lf 5436465225)) (lf 2023543) (lf 3506559))))) (node (node (node (node (node (lf 548875) (lf 702640711203520528) (lf 548875) (lf 548875)) (node (lf 11879653541) (lf 8855419026968287068190) (lf 11879653541) (lf 11879653541)) (node (lf 5436416017) (lf 7748371176069194350600) (lf 5436416017) (lf 5436416017)) (lf 1684415537923154006)) (node (node (lf 25840603766799) (lf 1116979577059827742) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772698647) (lf 9372026953419035902006) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 9224263827654508593166) (lf 118211661586583) (lf 118211661586583)) (lf 1153061709118619838)) (node (node (lf 118209782145171) (lf 1135020364117164099) (lf 118209782145171) (lf 118209782145171)) (node (lf 12684992669) (lf 1157562552315494408) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 108861986488346) (lf 6241820701) (lf 6241820701)) (lf 3195163)) (node (node (lf 52231030431771) (lf 6346391615862070296604) (lf 52231030431771) (lf 52231030431771)) (node (lf 126458200178887) (lf 1157516374705487908) (lf 126458200178887) (lf 126458200178887)) (lf 16712081609) (lf 3539285))) (node (node (node (lf 1188989886728896521) (lf 981863889644314640) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879686285) (lf 9372026947921477763116) (lf 11879686285) (lf 11879686285)) (node (lf 1522266157712302146) (lf 7305550241306580729868) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 9372063017957968232630)) (node (node (lf 1187857) (lf 927836086473162787) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 9371927876426256826426) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 14093533204) (lf 5973385241) (lf 5973385241)) (lf 3227907)) (node (node (lf 7969822190145161576584) (lf 1144052852273938499) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325175) (lf 1157562552583929868) (lf 17114325175) (lf 17114325175)) (node (lf 6376087583) (lf 115459727441956) (lf 6376087583) (lf 6376087583)) (lf 3326245)) (node (node (lf 8191210140627843072142) (lf 7895981168451274506268) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1663051) (lf 1107976778603741222) (lf 1663051) (lf 1663051)) (lf 200118633070636) (lf 3309923))) (node (node (node (lf 1006739467) (lf 1143997876692082712) (lf 1006739467) (lf 1006739467)) (node (lf 855780697969049742) (lf 8855419035764380090414) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 48933972369429) (lf 108861046964236) (lf 48933972369429) (lf 48933972369429)) (lf 69827377979451)) (node (node (lf 6493974569610265067656) (lf 963869282075574307) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416622745) (lf 9298122896727891165262) (lf 12416622745) (lf 12416622745)) (node (lf 67626206978123) (lf 7748371183765775745046) (lf 67626206978123) (lf 67626206978123)) (lf 3293449)) (node (node (lf 102814874558611) (lf 9371765723749927010320) (lf 102814874558611) (lf 102814874558611)) (node (lf 2105533) (lf 141297579147284) (lf 2105533) (lf 2105533)) (node (lf 761945) (lf 7453376409769309945894) (lf 761945) (lf 761945)) (lf 3359035)) (node (node (lf 99517413531813) (lf 9150422815860589019164) (lf 99517413531813) (lf 99517413531813)) (node (lf 14832738507) (lf 16778535034) (lf 14832738507) (lf 14832738507)) (lf 16846332147) (lf 3211639))) (node (node (node (lf 9887797121270329483274) (lf 1080949679992627228) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879653521) (lf 9297996782744185028662) (lf 11879653521) (lf 11879653521)) (node (lf 65426915254343) (lf 6051225688587089690638) (lf 65426915254343) (lf 65426915254343)) (lf 2072701)) (node (node (lf 1243039680132513813) (lf 1144016568389681187) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4094124085) (lf 9372063014101892137072) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066907) (lf 9224263832052555104278) (lf 122610245066907) (lf 122610245066907)) (lf 3490065)) (node (node (lf 51129237069837) (lf 8043555118842196099096) (lf 51129237069837) (lf 51129237069837)) (node (lf 116561924391044) (lf 1098966829831716886) (lf 116561924391044) (lf 116561924391044)) (node (lf 2105553) (lf 137452510462026) (lf 2105553) (lf 2105553)) (lf 3457353)) (node (node (lf 126456052433063) (lf 8043555122140730982430) (lf 126456052433063) (lf 126456052433063)) (node (lf 122609439695047) (lf 1108019659557224564) (lf 122609439695047) (lf 122609439695047)) (lf 139104664576213) (lf 3244411)))) (node (node (node (node (lf 9463472261) (lf 774698305241579536) (lf 9463472261) (lf 9463472261)) (node (lf 6789194545579406164104) (lf 9372026940224896368670) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16174948559) (lf 111059801817096) (lf 16174948559) (lf 16174948559)) (lf 136905775538391)) (node (node (lf 9961448981879765196810) (lf 1144001175226703902) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 11437260579666835849238) (lf 8043699252721969889338) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 135804116066455) (lf 891795194289242132) (lf 135804116066455) (lf 135804116066455)) (lf 2105473)) (node (node (lf 963870386017198226) (lf 1144030862041055299) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228341791) (lf 1157507577001721868) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 135250265948186) (lf 14832853197) (lf 14832853197)) (lf 3391773)) (node (node (lf 86441664369572614550798350) (lf 6862900449926877265948) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14564270279) (lf 17248321572) (lf 14564270279) (lf 14564270279)) (lf 136355549855944) (lf 3318163))) (node (node (node (lf 110510650499205) (lf 1134986279256612880) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390243469) (lf 9150404811357684154414) (lf 97318390243469) (lf 97318390243469)) (node (lf 118211795902611) (lf 891789696731086860) (lf 118211795902611) (lf 118211795902611)) (lf 2039929)) (node (node (lf 26939175854089) (lf 1135001672419401772) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655833) (lf 9372026963314640552008) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 909835981346619412) (lf 14564384981) (lf 14564384981)) (lf 3293443)) (node (node (lf 50029859676187) (lf 7895891089861657165840) (lf 50029859676187) (lf 50029859676187)) (node (lf 516153) (lf 9529729038) (lf 516153) (lf 516153)) (node (lf 8523603999) (lf 7453376408669798318116) (lf 8523603999) (lf 8523603999)) (lf 3260711)) (node (node (lf 270361) (lf 8043591149838238384156) (lf 270361) (lf 270361)) (node (lf 12175256454401242972170) (lf 13288128545) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 7583948847) (lf 3260781))) (node (node (node (lf 5033287691) (lf 774704902311346204) (lf 5033287691) (lf 5033287691)) (node (lf 7583703085) (lf 9372080992216517935150) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400632852) (lf 135249326424076) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1702429936701104186)) (node (node (lf 7674638256168252833928) (lf 1144013269854871604) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622809) (lf 9372026966613175435342) (lf 16711622809) (lf 16711622809)) (node (lf 50033349713947) (lf 7748380190965030502422) (lf 50033349713947) (lf 50033349713947)) (lf 3260685)) (node (node (lf 120409073901723) (lf 9372026932528314974224) (lf 120409073901723) (lf 120409073901723)) (node (lf 1450145) (lf 108862456250388) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 7748542329347709157414) (lf 1827037) (lf 1827037)) (lf 3375425)) (node (node (lf 94569275629700) (lf 8043699236229295472668) (lf 94569275629700) (lf 94569275629700)) (node (lf 14832738445) (lf 945864784204152902) (lf 14832738445) (lf 14832738445)) (lf 16846315731) (lf 3309943))) (node (node (node (lf 112709673787525) (lf 1134992876326379548) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987297813) (lf 8043708257722201391158) (lf 64324987297813) (lf 64324987297813)) (node (lf 65427317907479) (lf 7748371179367729233934) (lf 65427317907479) (lf 65427317907479)) (lf 114852675792889672658288700)) (node (node (lf 47832447000599) (lf 1144024264971190307) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074909) (lf 1157502079175065608) (lf 4094074909) (lf 4094074909)) (node (lf 120410684874907) (lf 90170288537626) (lf 120410684874907) (lf 120410684874907)) (lf 3293461)) (node (node (lf 121506572230797) (lf 7896026202248525037592) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 747686059164614682) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 135256305746036) (lf 1990887) (lf 1990887)) (lf 3244363)) (node (node (lf 22542605918217) (lf 9150404802561591132190) (lf 22542605918217) (lf 22542605918217)) (node (lf 999913480378728646) (lf 7305541231908302716936) (lf 999913480378728646) (lf 999913480378728646)) (lf 136905641074869) (lf 3416479)))) (node (node (node (node (lf 1155205) (lf 819734301515366416) (lf 1155205) (lf 1155205)) (node (lf 1523884) (lf 8043618178033072422952) (lf 1523884) (lf 1523884)) (node (lf 14027432081) (lf 137448081276936) (lf 14027432081) (lf 14027432081)) (lf 140204310421719)) (node (node (lf 96217938927759) (lf 918826688061136936) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802102669479) (lf 9371873833230728282170) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 11006148628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1056881)) (node (node (lf 13745439023113) (lf 1144031961552699427) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243487) (lf 10805673996) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 9002902905366661087258) (lf 14832803997) (lf 14832803997)) (lf 3408159)) (node (node (lf 105014032031887) (lf 8855148809891132719132) (lf 105014032031887) (lf 105014032031887)) (node (lf 14564270279) (lf 11141128230) (lf 14564270279) (lf 14564270279)) (lf 1117024664419893416) (lf 3473761))) (node (node (node (lf 110511187435657) (lf 783709901133471768) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154436111) (lf 9371783754641110941742) (lf 3154436111) (lf 3154436111)) (node (lf 120410953375891) (lf 90169349013516) (lf 120410953375891) (lf 120410953375891)) (lf 16712130805)) (node (node (lf 82209907356971112272592904) (lf 963865983540641827) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825541145) (lf 9372026965513663807564) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 1126008766681628692) (lf 14564368585) (lf 14564368585)) (lf 3416479)) (node (node (lf 50031738740763) (lf 6862891436130552741904) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564861) (lf 909815644944941070) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 9224281854147646013476) (lf 14967070879) (lf 14967070879)) (lf 3457321)) (node (node (lf 1319065) (lf 8043600157037493141532) (lf 1319065) (lf 1319065)) (node (lf 13826097355) (lf 13557309514) (lf 13826097355) (lf 13826097355)) (lf 201218144714798) (lf 3244399))) (node (node (node (lf 24740152582155) (lf 819740898585133084) (lf 24740152582155) (lf 24740152582155)) (node (lf 91882494582086001678942224) (lf 9371864822732938641460) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832804051) (lf 9076689873965052117004) (lf 14832804051) (lf 14832804051)) (lf 139105067032763)) (node (node (lf 115459056910483) (lf 1135007169977434147) (lf 115459056910483) (lf 115459056910483)) (node (lf 1414197357364863002) (lf 9372081013107238862932) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 104575551798932480008470554) (lf 115458787917846) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3211535)) (node (node (lf 981886983952629915) (lf 6715317487938654404632) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 581699) (lf 725164212468531222) (lf 581699) (lf 581699)) (node (lf 1826977) (lf 111063962566726) (lf 1826977) (lf 1826977)) (lf 3506497)) (node (node (lf 1324083581899038754) (lf 9150566931048665137180) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 5302214727) (lf 1157560357452955718) (lf 5302214727) (lf 5302214727)) (lf 68727597867061) (lf 3424633))) (node (node (node (lf 112710479093893) (lf 819741997224189982) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702859460773) (lf 9371900852629469298742) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415315) (lf 115458251046926) (lf 135804250415315) (lf 135804250415315)) (lf 1153060609606975676)) (node (node (lf 1252047979033116695) (lf 1135019264605519939) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107741) (lf 9127075848) (lf 8389107741) (lf 8389107741)) (node (lf 8191345281055680184474) (lf 9224110711864247484442) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293463)) (node (node (lf 8117414157133615939724) (lf 9371864807339775852568) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1468220762355195970) (lf 891801247240732698) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1892519) (lf 9224281872839343685702) (lf 1892519) (lf 1892519)) (lf 3391821)) (node (node (lf 97318121824421) (lf 9297996769550045495326) (lf 97318121824421) (lf 97318121824421)) (node (lf 999913480378695822) (lf 9126969352) (lf 999913480378695822) (lf 999913480378695822)) (lf 1117027414004367540) (lf 3359103)))) (node (node (node (node (lf 40133852274697) (lf 927820693310300176) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094009381) (lf 9371765739143089799212) (lf 4094009381) (lf 4094009381)) (node (lf 1728595) (lf 7748542312855034740744) (lf 1728595) (lf 1728595)) (lf 140204310192311)) (node (node (lf 113260302041231) (lf 783720897659125804) (lf 113260302041231) (lf 113260302041231)) (node (lf 855785096552431766) (lf 9371909862027747311674) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8120901719) (lf 891803990382395412) (lf 8120901719) (lf 8120901719)) (lf 2105585)) (node (node (lf 84628054252200188107194376) (lf 1144046255204073507) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325087) (lf 945844441829752844) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 7305658340891777351716) (lf 1826911) (lf 1826911)) (lf 3195173)) (node (node (lf 122606218043535) (lf 6862945485923151052828) (lf 122606218043535) (lf 122606218043535)) (node (lf 14027399305) (lf 1157536166049300518) (lf 14027399305) (lf 14027399305)) (lf 7583932461) (lf 3162467))) (node (node (node (lf 900803498022609028) (lf 927825091356811288) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12819226791) (lf 9298086850338686091310) (lf 12819226791) (lf 12819226791)) (node (lf 1089988771796639890) (lf 91268860657676) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16712114361)) (node (node (lf 79724190736521) (lf 837768491234181172) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 9298113889528636407886) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 84672461881366) (lf 14564270233) (lf 14564270233)) (lf 3547567)) (node (node (lf 10404369013426366930954) (lf 8043492064049366286352) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 2105535) (lf 1098966829294845966) (lf 2105535) (lf 2105535)) (node (lf 17114587343) (lf 115459861659686) (lf 17114587343) (lf 17114587343)) (lf 3391797)) (node (node (lf 1351717) (lf 7822257242551085383708) (lf 1351717) (lf 1351717)) (node (lf 5167996941) (lf 17248698450) (lf 5167996941) (lf 5167996941)) (lf 16174948529) (lf 3342703))) (node (node (node (lf 42334217707533) (lf 954848888547205148) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686383) (lf 8043744285419708792884) (lf 16174686383) (lf 16174686383)) (node (lf 16443482325) (lf 9529622542) (lf 16443482325) (lf 16443482325)) (lf 1144052860663513274)) (node (node (lf 46732801187861) (lf 963872580610506787) (lf 46732801187861) (lf 46732801187861)) (node (lf 16845889723) (lf 9372081014206750490710) (lf 16845889723) (lf 16845889723)) (node (lf 138003542139083) (lf 7453376400973216923670) (lf 138003542139083) (lf 138003542139083)) (lf 3375377)) (node (node (lf 15944730714125) (lf 7600770210677578252312) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758963845) (lf 17248206870) (lf 13758963845) (lf 13758963845)) (node (lf 1810593) (lf 137452242026566) (lf 1810593) (lf 1810593)) (lf 3227975)) (node (node (lf 127005875314855) (lf 9372062967922403770396) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302181903) (lf 1157560357721391178) (lf 5302181903) (lf 5302181903)) (lf 1675407239156768820) (lf 3539321))) (node (node (node (lf 918820095555379332) (lf 954849988058832926) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134152768102564) (lf 9150566945342316298294) (lf 134152768102564) (lf 134152768102564)) (node (lf 122609976631495) (lf 7453376396575170412558) (lf 122609976631495) (lf 122609976631495)) (lf 8523833463)) (node (node (lf 118208171548823) (lf 981897974504865827) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091067) (lf 909801900177178632) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 7748380193164053757978) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424537)) (node (node (lf 34636696870935) (lf 9371909843336049639448) (lf 34636696870935) (lf 34636696870935)) (node (lf 1035945575865450695) (lf 1107974029354909722) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16175128777) (lf 9002956974950468698186) (lf 16175128777) (lf 16175128777)) (lf 3293523)) (node (node (lf 97318121824393) (lf 7896134291938117009438) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465169) (lf 84671522357256) (lf 5436465169) (lf 5436465169)) (lf 69827109511255) (lf 3539327))))) (node (node (node (node (node (lf 141841429446666) (lf 711647908310794256) (lf 141841429446666) (lf 141841429446666)) (node (lf 12416524453) (lf 9150566932148176764958) (lf 12416524453) (lf 12416524453)) (node (lf 7583965201) (lf 91268592222216) (lf 7583965201) (lf 7583965201)) (lf 1684412239320891446)) (node (node (lf 43432789811215) (lf 1116979577060089886) (lf 43432789811215) (lf 43432789811215)) (node (lf 34638307581975) (lf 9372062982216054931510) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116164759) (lf 7748542316153569624078) (lf 135804116164759) (lf 135804116164759)) (lf 9445881521099733975230)) (node (node (lf 118209782210711) (lf 1144027563506122787) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091053) (lf 725157614727577612) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 111061009776666) (lf 6241755165) (lf 6241755165)) (lf 3244315)) (node (node (lf 34636696838159) (lf 6420178592157042720796) (lf 34636696838159) (lf 34636696838159)) (node (lf 1646665) (lf 11006148641) (lf 1646665) (lf 1646665)) (lf 16712081577) (lf 3424599))) (node (node (node (lf 1188989886728962057) (lf 1080943082922860560) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12684992677) (lf 9372080991117006307372) (lf 12684992677) (lf 12684992677)) (node (lf 1522266157846519874) (lf 7453124193896525578252) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 9150697582724241866934)) (node (node (lf 9346855575561) (lf 954857684640227372) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974220062870) (lf 9372026955618059157562) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901705) (lf 16375513108) (lf 8120901705) (lf 8120901705)) (lf 3252619)) (node (node (lf 972878685320454280) (lf 5829855753602429288464) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819226783) (lf 88520215658510) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 134151425392676) (lf 8523604055) (lf 8523604055)) (lf 3162407)) (node (node (lf 1318945) (lf 8043555121041219354652) (lf 1318945) (lf 1318945)) (node (lf 50033081278475) (lf 1157560355305472038) (lf 50033081278475) (lf 50033081278475)) (lf 200119438377004) (lf 3342691))) (node (node (node (lf 1812045835) (lf 711654505380560924) (lf 1812045835) (lf 1812045835)) (node (lf 3288719405) (lf 9371927869829187059758) (lf 3288719405) (lf 3288719405)) (node (lf 51132995624981) (lf 111060070252556) (lf 51132995624981) (lf 51132995624981)) (lf 68727731871803)) (node (node (lf 7674566190327676371080) (lf 1080962874132160564) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622837) (lf 9371909873022863589454) (lf 16711622837) (lf 16711622837)) (node (lf 52232909905995) (lf 9224110709665224228886) (lf 52232909905995) (lf 52232909905995)) (lf 3178765)) (node (node (lf 120407060603027) (lf 8043618164838932889616) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515697) (lf 141298384551956) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 7748524314949199642662) (lf 1056857) (lf 1056857)) (lf 3391803)) (node (node (lf 95119098552453) (lf 9297996768450533867548) (lf 95119098552453) (lf 95119098552453)) (node (lf 13758980237) (lf 17249026170) (lf 13758980237) (lf 13758980237)) (lf 16443662547) (lf 3228023))) (node (node (node (lf 9887797121271134789642) (lf 1116978477548199964) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16174686377) (lf 9371846809433940754486) (lf 16174686377) (lf 16174686377)) (node (lf 65426781003847) (lf 84671925010446) (lf 65426781003847) (lf 65426781003847)) (lf 8389615733)) (node (node (lf 1237015) (lf 927851479636181027) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 9372081028500401651824) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356811) (lf 7748542320551616135190) (lf 138003676356811) (lf 138003676356811)) (lf 3522833)) (node (node (lf 85837127663781805736280084) (lf 7379481339386699038744) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13691846788) (lf 1157560354231730198) (lf 13691846788) (lf 13691846788)) (node (lf 1712289) (lf 134154512400466) (lf 1712289) (lf 1712289)) (lf 3539273)) (node (node (lf 1384489) (lf 8043591150937750011934) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 1126035157578367094) (lf 113813078204559) (lf 113813078204559)) (lf 134706483601589) (lf 3277179)))) (node (node (node (node (lf 11074084997) (lf 783705504496336912) (lf 11074084997) (lf 11074084997)) (node (lf 12550791341) (lf 9372062969021915398174) (lf 12550791341) (lf 12550791341)) (node (lf 14027448465) (lf 115457848393736) (lf 14027448465) (lf 14027448465)) (lf 140204444672215)) (node (node (lf 9961593097067841052682) (lf 1144001175226966046) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 11437512781245968597014) (lf 7896134307331279798330) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9076798002144061571270) (lf 747682203089190932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1056895)) (node (node (lf 963870386419859607) (lf 1080981565829988387) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341883) (lf 725164211797442572) (lf 8523341883) (lf 8523341883)) (node (lf 16980353243) (lf 137449289236506) (lf 16980353243) (lf 16980353243)) (lf 3440925)) (node (node (lf 86441664369572614550765582) (lf 7822131141761518780444) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646791) (lf 945846092506480676) (lf 1646791) (lf 1646791)) (lf 136355549855912) (lf 3375457))) (node (node (node (lf 92919001325701) (lf 1143993478645309456) (lf 92919001325701) (lf 92919001325701)) (node (lf 103915460010125) (lf 9371765740242601426990) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410819158163) (lf 82472767504396) (lf 120410819158163) (lf 120410819158163)) (lf 113643749955258445950812216)) (node (node (lf 26939175837705) (lf 1144008871808360492) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639543) (lf 9372081006510169096264) (lf 8120639543) (lf 8120639543)) (node (lf 14564384969) (lf 945864778902454292) (lf 14564384969) (lf 14564384969)) (lf 3318163)) (node (node (lf 32437539397643) (lf 8043465042451602014224) (lf 32437539397643) (lf 32437539397643)) (node (lf 516145) (lf 10805690382) (lf 516145) (lf 516145)) (node (lf 14967070935) (lf 7748524313849688014884) (lf 14967070935) (lf 14967070935)) (lf 3309863)) (node (node (lf 270353) (lf 9371756723147742019612) (lf 270353) (lf 270353)) (node (lf 12175256455500754599946) (lf 13288874054) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8523472943) (lf 3309933))) (node (node (node (lf 5033385995) (lf 783712101566103580) (lf 5033385995) (lf 5033385995)) (node (lf 3288670225) (lf 7896026217641687826484) (lf 3288670225) (lf 3288670225)) (node (lf 12544308438262711230484) (lf 137448349712396) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 1702428837122097210)) (node (node (lf 10403111059) (lf 927841584031383587) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 9298276019115222040654) (lf 1531963) (lf 1531963)) (node (lf 67626072694811) (lf 9076545764274534137878) (lf 67626072694811) (lf 67626072694811)) (lf 3293453)) (node (node (lf 120409073868947) (lf 9372080975723843518480) (lf 120409073868947) (lf 120409073868947)) (node (lf 2105521) (lf 115459526115348) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 9224281855247157641254) (lf 1827033) (lf 1827033)) (lf 3408193)) (node (node (lf 98967322140804) (lf 9371864809538799108124) (lf 98967322140804) (lf 98967322140804)) (node (lf 990906280989769868) (lf 1157540566243360838) (lf 990906280989769868) (lf 990906280989769868)) (lf 1126035163149394130) (lf 3342711))) (node (node (node (lf 112710479126669) (lf 1144000075715076124) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363716799950966136868) (lf 9150512902146787754038) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65426780905495) (lf 91268994875406) (lf 65426780905495) (lf 65426780905495)) (lf 139105067245789)) (node (node (lf 47832447049751) (lf 1144024264971190339) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 141296371138568) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855771) (lf 7305649328194964455450) (lf 138003407855771) (lf 138003407855771)) (lf 3211543)) (node (node (lf 121508719730843) (lf 9371765728147973521432) (lf 121508719730843) (lf 121508719730843)) (node (lf 47834058006599) (lf 1157516374034399258) (lf 47834058006599) (lf 47834058006599)) (node (lf 1982694) (lf 137455329034356) (lf 1982694) (lf 1982694)) (lf 3260747)) (node (node (lf 89462576903014139050622984) (lf 9371765731446508404766) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8191291231262545068174) (lf 7748263089678137262088) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104664330421) (lf 3441021)))) (node (node (node (node (lf 1351813) (lf 837748699420712976) (lf 1351813) (lf 1351813)) (node (lf 1523886) (lf 9371864816135868874792) (lf 1523886) (lf 1523886)) (node (lf 16174948553) (lf 7453376393276635529224) (lf 16174948553) (lf 16174948553)) (lf 135805995245751)) (node (node (lf 113811198713999) (lf 927833887449874467) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015642742935) (lf 8043735281518988918842) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 909817289648668692) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105599)) (node (node (lf 31337759301641) (lf 1135026961187029027) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523341855) (lf 17248124940) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 9076689881661633511450) (lf 16980353229) (lf 16980353229)) (lf 3490079)) (node (node (lf 122606218076303) (lf 9150296715071022415900) (lf 122606218076303) (lf 122606218076303)) (node (lf 119310502125705) (lf 17248337958) (lf 119310502125705) (lf 119310502125705)) (lf 136355549610152) (lf 3490145))) (node (node (node (lf 110512261177481) (lf 810731500307120152) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228243471) (lf 9371864819434403758126) (lf 4228243471) (lf 4228243471)) (node (lf 133605361344659) (lf 7748371178268217606156) (lf 133605361344659) (lf 133605361344659)) (lf 16712130777)) (node (node (lf 82209907429036952849072140) (lf 1080959575597277230) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 9372062994310682837068) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 945866977925742612) (lf 16711885013) (lf 16711885013)) (lf 3449251)) (node (node (lf 50031738707979) (lf 8043483056850111528976) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564857) (lf 1157536164438687758) (lf 1564857) (lf 1564857)) (node (lf 14967038159) (lf 9224480012531250675748) (lf 14967038159) (lf 14967038159)) (lf 3522857)) (node (node (lf 1319057) (lf 9150404801462079504412) (lf 1319057) (lf 1319057)) (node (lf 14631403723) (lf 13557047370) (lf 14631403723) (lf 14631403723)) (lf 201219084238894) (lf 3260783))) (node (node (node (lf 24740957888523) (lf 837755297094647836) (lf 24740957888523) (lf 24740957888523)) (node (lf 11879702701) (lf 7822347327737772490804) (lf 11879702701) (lf 11879702701)) (node (lf 134705007206611) (lf 9224263826554996965388) (lf 134705007206611) (lf 134705007206611)) (lf 140204578660539)) (node (node (lf 29139004497941) (lf 1144014369366392867) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107355) (lf 9298140915524447191126) (lf 12685107355) (lf 12685107355)) (node (lf 121510733439179) (lf 134150485868566) (lf 121510733439179) (lf 121510733439179)) (lf 3244303)) (node (node (lf 981886983818403986) (lf 6862891440528599253016) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 614467) (lf 1157515274254319638) (lf 614467) (lf 614467)) (node (lf 1810649) (lf 115462009143366) (lf 1810649) (lf 1810649)) (lf 3522881)) (node (node (lf 1324087979945549858) (lf 9298140883638609985564) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 43435743043599) (lf 1126008769299300422) (lf 43435743043599) (lf 43435743043599)) (lf 66528305913909) (lf 3449251))) (node (node (node (lf 112711552835717) (lf 837756396606275614) (lf 112711552835717) (lf 112711552835717)) (node (lf 103366442524836) (lf 8043744286519220420662) (lf 103366442524836) (lf 103366442524836)) (node (lf 119311441748119) (lf 134149948997646) (lf 119311441748119) (lf 119311441748119)) (lf 1153060609606779068)) (node (node (lf 87421443301523) (lf 1144026463994478627) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685107381) (lf 10805641224) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675162) (lf 91269800181786) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326231)) (node (node (lf 990895282853224588) (lf 7896134288639582126104) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1468220762757849154) (lf 1157536165243994138) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 16577781959) (lf 9002956972751445442630) (lf 16577781959) (lf 16577781959)) (lf 3195219)) (node (node (lf 101716168335525) (lf 9371783745845017919518) (lf 101716168335525) (lf 101716168335525)) (node (lf 999912930287337614) (lf 891787497707831304) (lf 999912930287337614) (lf 999912930287337614)) (lf 1135041812513849524) (lf 3383707)))) (node (node (node (node (lf 40134926016521) (lf 954842291477438480) (lf 40134926016521) (lf 40134926016521)) (node (lf 3020201997) (lf 8043618180232095678508) (lf 3020201997) (lf 3020201997)) (node (lf 50033618231379) (lf 9224281838754483224584) (lf 50033618231379) (lf 50033618231379)) (lf 135805189939383)) (node (node (lf 113261375783055) (lf 810742495423397932) (lf 113261375783055) (lf 113261375783055)) (node (lf 1107989974287311014) (lf 8855419042361449857082) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401625) (lf 945847186716147732) (lf 5973401625) (lf 5973401625)) (lf 3162371)) (node (node (lf 101715094462601) (lf 1144046255204073539) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325179) (lf 1157540562351046668) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 7748380198661611896868) (lf 6376087639) (lf 6376087639)) (lf 3227941)) (node (node (lf 8191075032088930599054) (lf 8043537106642709839900) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1777865) (lf 1157540564095877158) (lf 1777865) (lf 1777865)) (lf 8389238829) (lf 3195235))) (node (node (node (lf 900812294115631236) (lf 981868287690825752) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11745419407) (lf 9371873826633658515502) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970819895442) (lf 7305658327697637818380) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 9445854497302812229816)) (node (node (lf 114908697059469) (lf 918833285130903604) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639129) (lf 8043744299713359953998) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 7305604289999667413014) (lf 16711884953) (lf 16711884953)) (lf 3383707)) (node (node (lf 10404369013426501148682) (lf 6420223621556246741008) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548473) (lf 1107974028549603342) (lf 1548473) (lf 1548473)) (node (lf 14966972575) (lf 134151559610406) (lf 14966972575) (lf 14966972575)) (lf 3359031)) (node (node (lf 1315075283132653602) (lf 7896044218846057807900) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 5436448781) (lf 17248977012) (lf 5436448781) (lf 5436448781)) (lf 140753663295664) (lf 3482023))) (node (node (node (lf 42334217805837) (lf 963856087935901724) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686313) (lf 9372026952319524274228) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854716114) (lf 891790796242714638) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1144052860663316666)) (node (node (lf 1243022086335823893) (lf 981886979388497978) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16845856923) (lf 9372026973210245202010) (lf 16845856923) (lf 16845856923)) (node (lf 121510733373595) (lf 7748524306153106620438) (lf 121510733373595) (lf 121510733373595)) (lf 3408145)) (node (node (lf 33537051025429) (lf 7895918115857467949080) (lf 33537051025429) (lf 33537051025429)) (node (lf 14295834757) (lf 1157533965952270358) (lf 14295834757) (lf 14295834757)) (node (lf 1777873) (lf 115462277578826) (lf 1777873) (lf 1777873)) (lf 3260743)) (node (node (lf 100067236446375) (lf 9372080982320913285148) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912858300615) (lf 1157562556744679498) (lf 114912858300615) (lf 114912858300615)) (lf 1675405039931916340) (lf 3187075))) (node (node (node (lf 918828891648401540) (lf 963857187447529502) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134153036538020) (lf 9298140897932261146678) (lf 134153036538020) (lf 134153036538020)) (node (lf 135804653068499) (lf 7748524301755060109326) (lf 135804653068499) (lf 135804653068499)) (lf 8523800671)) (node (node (lf 118209782161559) (lf 1080977167783411747) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058221) (lf 945844441561317384) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 9002758790178584969242) (lf 6241869909) (lf 6241869909)) (lf 3473689)) (node (node (lf 52228882915351) (lf 9371927857734559154200) (lf 52228882915351) (lf 52228882915351)) (node (lf 117661570236615) (lf 1157560354500165658) (lf 117661570236615) (lf 117661570236615)) (node (lf 16711999689) (lf 9076743951245441122378) (lf 16711999689) (lf 16711999689)) (lf 3342675)) (node (node (lf 11879653543) (lf 8043735266125826129950) (lf 11879653543) (lf 11879653543)) (node (lf 5436448841) (lf 7305604282303086018568) (lf 5436448841) (lf 5436448841)) (lf 69827109511223) (lf 684626310546522128))))) (node (node (node (node (node (lf 1204357) (lf 711647910458277904) (lf 1204357) (lf 1204357)) (node (lf 11342749833) (lf 9298140884738121613342) (lf 11342749833) (lf 11342749833)) (node (lf 14027448525) (lf 7305658325498614562824) (lf 14027448525) (lf 14027448525)) (lf 1684415537855774774)) (node (node (lf 43433863553039) (lf 1134993975837745182) (lf 43433863553039) (lf 43433863553039)) (node (lf 65425170161687) (lf 9372080996614564446262) (lf 65425170161687) (lf 65425170161687)) (node (lf 135804653068487) (lf 747680004065902612) (lf 135804653068487) (lf 135804653068487)) (lf 1153061709118423230)) (node (node (lf 819742003801809042) (lf 1135023662652096547) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091037) (lf 141296639574028) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 115459056353306) (lf 8389369885) (lf 8389369885)) (lf 3277083)) (node (node (lf 52231030431767) (lf 6641539521041959993372) (lf 52231030431767) (lf 52231030431767)) (node (lf 1477229061658451976) (lf 11007172644) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 16174882985) (lf 3359067))) (node (node (node (lf 84122371432581) (lf 1116971880478695440) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611185293) (lf 7600878309163263246382) (lf 11611185293) (lf 11611185293)) (node (lf 120410953392339) (lf 738667307118788620) (lf 120410953392339) (lf 120410953392339)) (lf 9372063017957162926262)) (node (node (lf 26939175854093) (lf 963864884028997667) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515577) (lf 9372062984415078187066) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 16509747220) (lf 5973286937) (lf 5973286937)) (lf 3260675)) (node (node (lf 1269787) (lf 6420151563962208682000) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 725164211931660302) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 135250937036836) (lf 6376054815) (lf 6376054815)) (lf 3211559)) (node (node (lf 270367) (lf 6862972507520915324956) (lf 270367) (lf 270367)) (node (lf 12175256455500821782594) (lf 1125991177113255974) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 8523751503) (lf 3178861))) (node (node (node (lf 5033271307) (lf 711654507528044572) (lf 5033271307) (lf 5033271307)) (node (lf 3288719377) (lf 9372026949020989390894) (lf 3288719377) (lf 3288719377)) (node (lf 64327135158293) (lf 115458116829196) (lf 64327135158293) (lf 64327135158293)) (lf 69827243499579)) (node (node (lf 7674638256168252850316) (lf 1135006070465912884) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416524441) (lf 9298140911126400680014) (lf 12416524441) (lf 12416524441)) (node (lf 52232909840411) (lf 91269531746326) (lf 52232909840411) (lf 52232909840411)) (lf 3195149)) (node (node (lf 102815008776339) (lf 9371864802941729341456) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515681) (lf 1318932) (lf 1515681) (lf 1515681)) (node (lf 729121) (lf 9076689888258703278118) (lf 729121) (lf 729121)) (lf 3440955)) (node (node (lf 99517145063557) (lf 9371783744745506291740) (lf 99517145063557) (lf 99517145063557)) (node (lf 121509793849485) (lf 909835987185123398) (lf 121509793849485) (lf 121509793849485)) (lf 16846348531) (lf 3252619))) (node (node (node (lf 86321394720901) (lf 1116978477548462108) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174686353) (lf 9371864823832450269238) (lf 16174686353) (lf 16174686353)) (node (lf 47834326425623) (lf 7305604285601620901902) (lf 47834326425623) (lf 47834326425623)) (lf 8389615677)) (node (node (lf 30238650343447) (lf 981894675969933379) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107771) (lf 9372081032898448162936) (lf 8389107771) (lf 8389107771)) (node (lf 122610245001371) (lf 9224480004834669281302) (lf 122610245001371) (lf 122610245001371)) (lf 3178773)) (node (node (lf 85837127663781805736280076) (lf 7600869289869380583448) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14228717700) (lf 1125988427595989014) (lf 14228717700) (lf 14228717700)) (node (lf 9445732885817342951584) (lf 135254024044626) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162443)) (node (node (lf 26940786663461) (lf 7600878300367170224158) (lf 26940786663461) (lf 26940786663461)) (node (lf 122609439694991) (lf 1157562559697469558) (lf 122609439694991) (lf 122609439694991)) (lf 139104933028053) (lf 3375485)))) (node (node (node (node (lf 1122437) (lf 810727102260609040) (lf 1122437) (lf 1122437)) (node (lf 12483674284) (lf 7379481348182792060968) (lf 12483674284) (lf 12483674284)) (node (lf 14027432137) (lf 134149546344456) (lf 14027432137) (lf 14027432137)) (lf 140204444672183)) (node (node (lf 9961593105863934074890) (lf 774711499381112872) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 93696104730989123407757334) (lf 8043708259921224646714) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 10334978068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1056893)) (node (node (lf 963870386419851410) (lf 1117010363385823267) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228309039) (lf 1157509776025010188) (lf 4228309039) (lf 4228309039)) (node (lf 14832853149) (lf 7453376403172240179226) (lf 14832853149) (lf 14832853149)) (lf 3490077)) (node (node (lf 87421577519247) (lf 7895918118056491204636) (lf 87421577519247) (lf 87421577519247)) (node (lf 13490512009) (lf 11140382753) (lf 13490512009) (lf 13490512009)) (lf 131956832010408) (lf 3408225))) (node (node (node (lf 110511187370117) (lf 1143993478645571600) (lf 110511187370117) (lf 110511187370117)) (node (lf 846773498580074636) (lf 8043618181331607306286) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 133604958691475) (lf 7305586270103599759372) (lf 133604958691475) (lf 133604958691475)) (lf 13872528070710259286072)) (node (node (lf 44531361882121) (lf 918829986596020270) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639449) (lf 9371900864724097204300) (lf 3825639449) (lf 3825639449)) (node (lf 16711885015) (lf 1098987168514752532) (lf 16711885015) (lf 16711885015)) (lf 3326211)) (node (node (lf 50029725442059) (lf 5829873768000938803216) (lf 50029725442059) (lf 50029725442059)) (node (lf 499761) (lf 17248141326) (lf 499761) (lf 499761)) (node (lf 14967070927) (lf 7748542328248197529636) (lf 14967070927) (lf 14967070927)) (lf 3326247)) (node (node (lf 1319071) (lf 6863008536317934354460) (lf 1319071) (lf 1319071)) (node (lf 120410416455883) (lf 13288611910) (lf 120410416455883) (lf 120410416455883)) (lf 201219084517454) (lf 3342701))) (node (node (node (lf 1155085) (lf 810733699330375708) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 9371765743541136310324) (lf 7583703081) (lf 7583703081)) (node (lf 14564368595) (lf 7453376395475658784780) (lf 14564368595) (lf 14564368595)) (lf 1702429936633724986)) (node (node (lf 14161207443) (lf 963870381587218467) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371881811994) (lf 9372062995410194464846) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 67626072629275) (lf 108861718052886) (lf 67626072629275) (lf 67626072629275)) (lf 3326221)) (node (node (lf 837756402579759250) (lf 5829873772398985314328) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2105505) (lf 141303619682324) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 9076743931454231822374) (lf 1827025) (lf 1827025)) (lf 3440961)) (node (node (lf 98967590576260) (lf 8043744272225569259548) (lf 98967590576260) (lf 98967590576260)) (node (lf 1695823) (lf 1157559257941311558) (lf 1695823) (lf 1695823)) (lf 2007157) (lf 3375481))) (node (node (node (lf 112711552868493) (lf 1144000075715338268) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593222676) (lf 9298086854736732602422) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038389123694614) (lf 108861181181966) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 139105067245757)) (node (node (lf 1252047977422454807) (lf 927853678659469347) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094009373) (lf 1157507576733286408) (lf 4094009373) (lf 4094009373)) (node (lf 138003407790235) (lf 7748371185964799000602) (lf 138003407790235) (lf 138003407790235)) (lf 3227927)) (node (node (lf 990879889489084556) (lf 8043618169236979400728) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027664488512367419458) (lf 10805788698) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2023655) (lf 7748542346939895201862) (lf 2023655) (lf 2023655)) (lf 3293515)) (node (node (lf 10920724719606218145800) (lf 8043618172535514284062) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 936862535504150670) (lf 9224002615577585745928) (lf 936862535504150670) (lf 936862535504150670)) (lf 1135043461982863572) (lf 3506557)))) (node (node (node (node (lf 1122313) (lf 837748700024881168) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 9372026945722454507560) (lf 1417261) (lf 1417261)) (node (lf 14027399313) (lf 7748524298456525225992) (lf 14027399313) (lf 14027399313)) (lf 140204310323415)) (node (node (lf 113811198828687) (lf 963862685005709347) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802505322663) (lf 8043744288718243676218) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 945846087204503572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105597)) (node (node (lf 84628054252200188107210772) (lf 1144034160575987747) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325111) (lf 891801246301208588) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 9224263834251578359834) (lf 14832738461) (lf 14832738461)) (lf 3522847)) (node (node (lf 122608365592731) (lf 9297870667660967264284) (lf 122608365592731) (lf 122608365592731)) (node (lf 13490512009) (lf 891803996489564198) (lf 13490512009) (lf 13490512009)) (lf 8389533773) (lf 3514795))) (node (node (node (lf 110512261243017) (lf 837753097467224088) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702695) (lf 7896134300734210031662) (lf 11879702695) (lf 11879702695)) (node (lf 1089990970954121427) (lf 9002749775282748817420) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 16712130745)) (node (node (lf 82209907429036952849072136) (lf 1135002771931029550) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 9372081008709192351820) (lf 8120639513) (lf 8120639513)) (node (lf 14564368537) (lf 6051225692985136201750) (lf 14564368537) (lf 14564368537)) (lf 3482023)) (node (node (lf 10404224882845128286218) (lf 6346391609265000529936) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564849) (lf 945844441963970574) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 108862791794726) (lf 17114587351) (lf 17114587351)) (lf 3391789)) (node (node (lf 303139) (lf 9371765730346996776988) (lf 303139) (lf 303139)) (node (lf 14631420107) (lf 17248632906) (lf 14631420107) (lf 14631420107)) (lf 1974385) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 918820090991370268) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702697) (lf 9150512901047276126260) (lf 11879702697) (lf 11879702697)) (node (lf 16443416787) (lf 7748542315054057996300) (lf 16443416787) (lf 16443416787)) (lf 138005018534075)) (node (node (lf 46731190542357) (lf 927843783054671907) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845873339) (lf 9371927891819419615318) (lf 16845873339) (lf 16845873339)) (node (lf 138003542139091) (lf 135249997512726) (lf 138003542139091) (lf 138003542139091)) (lf 3260687)) (node (node (lf 981886983952621714) (lf 8043483061248158040088) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 680003) (lf 1157516373765963798) (lf 680003) (lf 680003)) (node (lf 1810641) (lf 134153707094086) (lf 1810641) (lf 1810641)) (lf 3547567)) (node (node (lf 1324087980348203042) (lf 9371927859933582409756) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 5302214671) (lf 1157562556476244038) (lf 5302214671) (lf 5302214671)) (lf 68727329169461) (lf 3473785))) (node (node (node (lf 112711552966797) (lf 927828389891694622) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098981675520925860) (lf 8855401025763917086774) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804250415303) (lf 135249460641806) (lf 135804250415303) (lf 135804250415303)) (lf 1153060609204125884)) (node (node (lf 100615582834835) (lf 1144026463994478659) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685107373) (lf 9127862280) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029609626) (lf 7305658335394219212826) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375385)) (node (node (lf 1302559) (lf 8043708241229526974488) (lf 1302559) (lf 1302559)) (node (lf 118211393167559) (lf 945844442769276954) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781927) (lf 9076743949046417866822) (lf 16577781927) (lf 16577781927)) (lf 3227987)) (node (node (lf 92919941079177) (lf 8043681222930297585694) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 82472499068936) (lf 1712209) (lf 1712209)) (lf 1135043461982617780) (lf 3441023)))) (node (node (node (node (lf 40134926082057) (lf 963849490866135056) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068316686594672459788) (lf 9371864818334892130348) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12470404365078758056002) (lf 5682236762817187397644) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 9372063017957968363734)) (node (node (lf 927837191354318991) (lf 837764093187670060) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1107989974287310998) (lf 9150566947541339553850) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973385289) (lf 13288128532) (lf 5973385289) (lf 5973385289)) (lf 3195139)) (node (node (lf 972865490711134344) (lf 1144050653250650147) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819292335) (lf 1107974028415385612) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 108862657576996) (lf 6376087631) (lf 6376087631)) (lf 3260709)) (node (node (lf 8191210140627843104918) (lf 6715389547731715719196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14564270217) (lf 1098969579348983846) (lf 14564270217) (lf 14564270217)) (lf 200119438671948) (lf 3228003))) (node (node (node (lf 900812294652502148) (lf 1134990677303123992) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12819226767) (lf 9150548926545760272430) (lf 12819226767) (lf 12819226767)) (node (lf 1089990970954113170) (lf 7748380185467472363532) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 2056315)) (node (node (lf 114908697059465) (lf 927840484519739427) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622839) (lf 8855401038958056620110) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 90170020102166) (lf 1794139) (lf 1794139)) (lf 3178761)) (node (node (lf 87421711769747) (lf 7379481334988652527632) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548465) (lf 1157560353694859278) (lf 1548465) (lf 1548465)) (node (lf 17114587295) (lf 135251071254566) (lf 17114587295) (lf 17114587295)) (lf 3408183)) (node (node (lf 1315079681179164706) (lf 8043618171436002656284) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 12249052440094493458444) (lf 16510099574) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 138005287182579) (lf 3178869))) (node (node (node (lf 9887652997286160605194) (lf 963856087936163868) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11879686289) (lf 9372080995515052818484) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 6124994650483552600078) (lf 1761367) (lf 1761367)) (lf 1135045111048782010)) (node (node (lf 1243039678521868309) (lf 1116994970222878778) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1126004373065261210) (lf 9372063002007264231514) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245066955) (lf 9002902903167637831702) (lf 122610245066955) (lf 122610245066955)) (lf 3440913)) (node (node (lf 51129237069845) (lf 8043492068447412797464) (lf 51129237069845) (lf 51129237069845)) (node (lf 14295867525) (lf 1157536164975558678) (lf 14295867525) (lf 14295867525)) (node (lf 2105561) (lf 134153975529546) (lf 2105561) (lf 2105561)) (lf 3293511)) (node (node (lf 126455515512999) (lf 8043537107742221467678) (lf 126455515512999) (lf 126455515512999)) (node (lf 114912858300559) (lf 1157560358258262098) (lf 114912858300559) (lf 114912858300559)) (lf 1675407238955171892) (lf 3195259))) (node (node (node (lf 918828892453707908) (lf 981871586225446942) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1098981675520925860) (lf 9371927874227233570870) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122609976631447) (lf 9002902898769591320590) (lf 122609976631447) (lf 122609976631447)) (lf 115457138711704186634616894)) (node (node (lf 100615985488019) (lf 1117005965339246627) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058205) (lf 1157559253780561928) (lf 12685058205) (lf 12685058205)) (node (lf 8389369947) (lf 9076545766473557393434) (lf 8389369947) (lf 8389369947)) (lf 3490073)) (node (node (lf 34636696870927) (lf 9372026936926361485336) (lf 34636696870927) (lf 34636696870927)) (node (lf 126457663258823) (lf 1125988427864424474) (lf 126457663258823) (lf 126457663258823)) (node (lf 16711999657) (lf 9224317903835385970762) (lf 16711999657) (lf 16711999657)) (lf 3391829)) (node (node (lf 12416524455) (lf 8043744273325080887326) (lf 12416524455) (lf 12416524455)) (node (lf 7583965261) (lf 90169080578056) (lf 7583965261) (lf 7583965261)) (lf 66528440148023) (lf 684626312694005776))))))
set_option maxRecDepth 524288 in
private def p26908 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x140453284a508021a5c543868b0c62165c3eb8a670d6e1d8c1c38e378d2a2bfc4b6850114ca005c00d8e3b12852bfe71b8e4715fe157c2ac834f069211740908ddb14f5391e34a869b15061a5c6e88a869c83081c0e54e378d2a1a6c5418697150e374434c86970d3614042c5856b0be216541a483431c6d38f60668a7e95ff1a5434d8a830a021a5c54383671bb63742280c6950d362a0c34b8a870a023912539c6990d2e0d241a185f706d2005413a4a1b819a0022280c6950d362a0c34b8a870b32286c71e8aff002e1a64542868b0abe15641a7834906860d6453985d10942140431887d10d661dfc226812512da035c72049ed838608ba0c3c0e50d2e1a54543868b0aa20d3c19d850705e615240b38331030e049c0cf89ec95ff38f47238afe9c7b1a5434c8a850abe0d3c1a482b71c9238f257fc6950d322a1453984a10d2e2a1c2e8869b1506165c533859914361a2c1a683430c621f4c35a86df074238ec57f894304a217dc2f78e430ad608bc0e1858c9c87013c0378943035a390a724c2b5056e284401b896c9c8f1a5434d8a830d2e2a1c1ac8e458b2e299a721c405017139064db807702e938fe3f587e89c7b04944b64e3b8ac60d3c1a6806f019538e62e98bbc9c6f070c13a4de79bce1f4271ac7dd0f3538ce1a1833b02760b7a6e9c5cb1ba538c61aa804b075138be1e98bd69c5b063c0a846bf8fba1afa715cdb703ad374e34b86950cb213b409d472f8e5e374c1b94e2981a20022713c26b0381389634a853b0acd388e12e81c30415388624d8691055a0c3c2ff83310c5e38043a741438286002270fc1b102e138762a4867f0fe61e3270bc1b10a1e385a70dc1b105f20c5c1a84e0b9c1613ca70cc5c30ad9385e29785669c2b12cc22e4e07881214bc7078e070ace0ebc709c4b306d138462e3829e9c1f142428583689c1b1d341984e078812381c2b34e0b887210ec2e584f69c1317043104e0787160fb2311c6230ad6189a702c6bb0f31380e0ec829a9c031ad43e94dff8662087c3a687eb0e6d37f60d8851700ee05ca3cac6b90f2a15223f9c7f50fe51bb63f086ec9bf71fac39d47058f8e1c126fcc1b31bda157c1a84df78b1217ba6fac5c70ad937ce0e182fd04ed37c62b9856c9bdf145433b4ded8366048a369c6d30fc21da24dac9b50e4d37ae3b587769bd31f1c36a47438fea1d0a6f3c7eb0e1537963bb8de38f8e1f8a6f0c22700f11e9e3ee87a69bbf36dc0e945bf9abe358c2df8d609bbb1cac378c7b70de105262ac8551069e0cec0a484f5019e067a51ac69b0d2e1a545258a470b2e28d26edc34d06860054009822e9bb31e2c3af4dd7875a36641b846b18d621cba6eac72f06ea374e35887609b7b0d5c516470382f204f404887031b731f843694d9186a60f546d14adf86a606e46c84a8186a606e434d86990b1616341c281e506e2074c3af878b0e591a9e353800494ff003c0044a7186ae29c253dc0cf001129c62328a2d86ea10944f5c759136b1f843ba476b8f8e1daa09dc6970d2a04ec32e86590ad6170c2e385cb13691a7634e8004936b2eec1ab81b91b8a26d45de83570d321a545e08a2d13d610942ff860115bd28b61ab81b9076e0f3c2b4879d0d421ec4516860108ca16d45d8823307ca2cba516c357145a10824dac357067607441a4829d178226d42108bbd145b111c5a449eb976e132c5b849b5868607442ac834f145a0ed41db83c502e627ac4da8b7093d71a6434a8a7b0bf629fa4dac69b0d320d3419d841d14e217ec54089b50b5204ac51589eb012e090a538c6950abe156422e8a72945b1a6c34b86951b7236f42fd8a8314e22a1c2d58a2d041a37462cc8a1a9b73117c2b1855107d636c61c683808e471ac4391413b8ab215446d884f302762eec1ab84bf03a206e41a6833b0ada171c32b8bc1042a090c2b487a10d521de4212845f08ca36e45d84dcf80260f141b4442386ae108a09dcdb1097e04ec0dc8bbb177a0d5c5a484471b8d365e0228d949b030d241a18278827736c425f813a8e0300146cb81c0827715ac34b86990be209a42f784410d2a196c1a18b7117760b341a48b4904ea36041188211044e2c54022815b0276038c38086e78fba1b9a6c0c56b0d2e1a642f7844116e20d5c21180150ef21aa435387750d421c9c0dc8d8103a637360f281ca9b9701140ad813a9b6b06e46da477b8f161dea6e4c27914bd37166e285689b8f15a42118dc58f42370e3db87789b831d643508dbf8f3a15a26dec69b0d321a545428a810b4e29b26ddc38d0b1536e61f283829b6f15a439387e10f3936d611981d69b67004c0044db189d22dc45db804d097e06e46d88da50772004c1b4842d001136c65db804d06aa2c541dd8da09b5f03645a74dad82b6038a6d5c7a10ad136a63ee87189b4f09d42f846c58fba1b126d2c3551b411a8e3e386a2949318045244acf8bfe2b3a6d1cd9d07591dbe3c5876e9b430eac3b586a51b3f1a8c0024d9d9b161daa6cdc3751b3336343b4402f805e0492522c5690f461aae35686ab0009290e1aa869b0d2a290c52285a70759365e38c87dd0d3936560ad80649b270dd46c8c7590d421a7e34f80049b1f15a41ba879d1b1b1f843ac4d8b8d4a1e7e3cf85689b131f1c3cf4d878fc21c9a6c2c35306aa2f226c1c1b903ad36061138b15008a001220fc357083d) (q (ReplayFast.packedGroup 6 0x2b8c2af855906920d0c13c845d07f5040608081868d73276428380d5146a1d9408b410182022d22352c74f0661040634d8695020200241a18349002209d452e8a8312fe03544ec807100e60a3e13b823482031a5434c869b15c6157c2a8834f06760a3c2ff8ad902021244068819e851f1a5434d8a8312fe157c2a8828f019a03445b284910d490a3e2a8834f06760a3c0cf413f8ab20d3c1a1813f02e10a3e07280b103a21a5434c869b15c62a0c4bf82b709521a5c572868b0ab20d3c1a1833b0d7205c42e789d90c5a141c17987cf0fa21af4359873d0fd20a3c33583090c7e1b7616f8aa481631a6c34a869915c6004c05880090dba282c07f810115091b7634a869b0162004c0048a8312fe1ae42e7869915c60adc254868b0dba1acc394c7d10c611b7634b86950d362b941a180b1002600240668559069e05c44ec82f30a0e2a0c4bf86b90b9e033c0d5804f0d16154438587e902ce19ac095863f09ea2b7235cc6970d2a1a6c572869915c6157c2ac834f06920d0c06780cd04f211740b88a5d15a21b742e98b4e8163004c34a869b150625fc1a483430162002435c82790d5b1a6c34c86970d2a157c2a8834906761ab414d85ef030e03ac56c842b091e25cc24846b98d361a6434b869514ba1ae434b86950d362b9434c8e3915c51ae62f886ad8d361a542af855106920cec2e085c50546124455746a581d62b621fdcad111ea2972123c397007502c605880b38d361a642b88dba81631a5434c869b15c62a0c4bf82b7095206ac34b8ae50d160d241a180b1002e046437f86b90fb218c42e785d304f22972058c33b01620d341218ab481632d5c5ae869b0d2a246c058823101662acc0088227039607940e987290d4a1ecc2d840b381021a5434c869b15c62a0c4bf82b7095206ac027891d1236005c00580bb0232252c01c803b0df607941c286b503a61b7c39680b30d5a0fec3af837081631a5434d8a47156a020434a86990d362b8c541897f056e12a40d5804f002e02ec08c894b0df6091c35a86df01612ad6559822704212ace5778b570d361a541a6834904162d540f58a16956306ac08d80b90df61f5436f4aaf95b203ac0c34a8394ca2a0c554c69b0d2a1a6457180f901ee2a1656c81870c4617fc5e04a838012299e2af834f0692002c0924a65869e0d242af812094a70adc316811b149f1f64525c7970dfd28d61798168943f152405a86b70f251b8637d87d50f211ade35b86e0942b1fd438847c38fc21f0a508c1b7171525ce34c86950aea188213bc69b0d2e1a5413b897315c92736065894a936f17fc56c49ad8d321a5c34a8ae70bfe2b6a4b9c59b144909de34d869504ed1d8e34d86990b2909de2cb859d144508d613b82350d361a5c34c834906861d8c2c6896d8ad6369a47bc5ff16c91d8e3b1800911ee09dc2e782350d2a1a5c1a1834d0ec61a6455a868b0abe15441a7834904ea17c42e085c30b8a0d941c683a1091a082c0928ab103a225cc24d86310f9e1af439e8947030e03ac2ff828c928f0d241a1833b053e0764066894385be085247bc2350d2a1a6455a834906860ac413a8a5291eb174c6d742778d2a1a5c55b82350d322ad41a4834304ee38e452947d787420d923d0c69b0d3215cc100858c8dcb1aec372476380261aa61a682350d2a1a5c55b869b15660d0c11786a8846b1a5434b8ab70d362acc354822704690dbe6e0836e8b03158c1a7834d006a032a11ac5810ec61a8434a8699156a1a5c55b869b0ac6157c2ac834f069a0d2450a8595046a1744557845d0742032c092894712e600645788dd30cca2c0a3bcc6970d2a2e543328bc50cb60b7409d42358d361a6434a8ab5142a0ad42ca86a1037608d23b1c6a10d2a06ec34c8ab50d36173c2c08a150b2a0ad411ac6950d2e2adc1a18559069e05d44e682f30352157c1a48779128e08d400b8762846b1a6c34a8ab3080a093c345834d067607c439886b50dbe1d3c05b8331010208d41218a348ef31a6c34a8ab3049e1a6455a868b0ac60d3c1a680cb002e00cc0f889730e6612a435b87d70c61160634a858114a61a5c55b869b1566070c354c599143d1a8634d86990ae607e42c645818d321a5434b826911ea23dc34d8349067616042f8856b0b8217142c681f9053a061c2b482690d2e1a642fb869511ee2ad43d086a90ef211045e089431775160634a8697156e1a6455a82b105da174c13481bb11ea23dc345826d0e761acc3e88631094a2aa400a8569039a16043ce86a10eb21c9c34c8695156a1a5c55b85d315d20bb447a88f70d362acc2b1834f069a16342c581e5040e07e41c280cb1742251c0e981d504a238841b9838d179d250e2ff84208f371e6c2b4476380321d8a3b2c70b0fd61be23b1c12512e51d46005822e8e6b1ef43b146dd81b2035c4d640938126292a0c3c69b0d2e1a545438a83030e3742280c1bb04fd061e34a869b15061a5c54381871c89100634d8699038616520c3c6950d322a1457f896d056e06ac2808a65094a1a6c54184011c6e1cd4027807700de26dc4a182511c861b7436f86e10d661ad435b870b0df61d443c9818702311cd671b86950d322a1434b8a8714ce174c5278aff12da0adc34d8a830a0229942528401069a0d0c11781bb03860e1c5088765049e07c435d873494cf1a5434c8a8515fe25b415b869b1506) (ReplayFast.packedGroup 6 0x25fa056c6950d360cec2a8803101ca0d3c0cf8a0b0abe03a40738ad9030e109c248861d014d02ae34a869b0676154401880e5069e067c5058129154a0d0c16f84e901a500ce34a869b0676154401880e5069e067c505817b03521a5c572869915c61a2c2af8349002a02ac56885d109420484019897f002e039c06b8a53030e17e414f40ab8d2a1a6c19d855101ca0d3c0cf8a0b0d321a5c2af855906920d0c090897f01d22b6421384f5092211742e38da680671a5434c869b15c60d3c1a4803101ca157c090897f056e158c1a680b10196252c34b8ae505e606a434580ab00661acc5838aed0e9a02b419840f58d361a54007835b06be2aac568803301e9029e30a856c806303ec01886b30d361a540a180f914fe02ac0538ad106b22aaa07cc6970d2a1a6c57280310d661c2c0588b0b01f20d241a18aa912fe09d43998a5c82871a5434d80b106860d3407c822f1446158c1a78057043a252c5aa80c7019629fc1088213019a08f47198b8281f703e4058834d068608d4117827681f303e41d080f9001a1a5434d80fb0ec6050c52e80d512fe00241a783490abe2aa4090414381f200340dd80310d661fa439b86970d2a1a6c57282f30a0e02c434585630abe15641a7834906860cec0e18a23028636042e7866b0c7e09dc35483cd0012084410982df019a053409083b7012a00ea0a1c6970d2a1a6c57282f30162158c1a7834d018e252c02b8249043d03ee34a869b0d2e2b9401886b30d322b8c179873b037603ec52e84010d2e1a5434d8ae505e600c4359850701f206a43858165024e00340e581f7168a38cc10940fb8ba60ac413740f98d361a5401886b301562b442b1834d069e02c4065894b0e16157c1a480f9024a25fc06a8a5d01f60d6411a805904ee2bac0e18019142d03ee34a869b069e0d242af812512fe035452e8563069a02c4065894b15561d8c05381c300ae288a07cc6950d36158c1a6834f0162032c4a5869715ca141c0d48a3500b21aa41ac8aab01eb1a5434d8563069a0d3c05880cb1296157c1a4812515da006c4bf40ab8d2a1a6c3bf869715ca141c34c8ae30ba2128422680338d361a542af834f0692035c01940a78d2a1a6c2b1834d069e02c4065894b0abe0d24575801b006704944bf40318d2e1a5434d8ae5035202c434c8ae30ac60d3c1a686f90fa2029c52e803112fe12a415b8119022e005c06b80cb15a2252c00c801b142e2aac01981c314460d642ce823480671a2c1a4834301f500c62af834f0692048405886950d321a6c2b1834f069a02ac4a580cb006200cc2ca40ab8d2a1a6434d8ae301562b6407c82b501ea285a07cc6950d36029c52e80ab15b21a5434d868b0fa21a64571849b0abe0d3c1a48343024a03e400680fb84fe173c31840f986921a5434c869b15c6126c34583430012050c13c85cf0c5903d61a783490abe049434a86990d362b8c24d878f0d2e2b9428381a90d1600dc0168aab080615242938a0b01ea0022055c6950d361d3434b8ae505e606a434c8ae30d1603ec07c80fd1416061c156831106621a5434d86990abe0d3c1a48125015605144a580310b29051634d8695049a285c016800881571a6c34a8033006e252c1268a16814f1d3438986f90d2e1a5434d8ae505e606a4058869915c61a2c2b1834f069a0ac4080897f028a150424d84a515b22aac53280fb01fa282c0c383110662063404080c7129602ac34d86950abe0d24196824d014e285c0c68037141603ec6f640ab8d2a1a6c34c8ae3028a1294555849b15b2150437c810112fe0ac43a687130d2e2b9417981a901621a2c58580fb01fa282c0c383110662063412680ab142e00dc57541438d2a1a6434d814315c5051634a86990d362b8c158869715ca174c3458728828703e407b8ad90bfe061a080c2b1035212a406a811681631a5c34a869b15ca1a64571804f150625fc0d584a9056e02c452e82f10d720bc400986950d3604045058a8312fe06ac2ac834f068605c4093814305da002455287e7028a0c2c35e8add0e22148c0c442ed8d2e1a5434d8ae50d322b8c0588a5d0ba60bb4009868b02860024552814515ba13fc322866a85e31a5c34a869b15ca1a6457180b114ba174c009810114162a0c4bf82b70952013c34583490676039407480e715b2061c14f85f90c2a18b43e886b30e161ccc4ec82f1001203442f883fa8e6706ac28380d514690bc62ac834f068605c2122c7bd0e6502c6058801306920d0c13a8227039502c600986950d36040450580b1150625fc2b18559069e0d341a4834304ea09e40dd81f70386288c122818701ce0bc40f186fb0ebe1cf408380cd02e201e411e80c88ebf1a6434a8e088e7b1a5434c869b15c6157c2a88b65092226da37dc6990d2e115c2e285ee85e31a5434d810114162a0c4bf818701ce02c434c8ae30d2e157c2a8856b0af215dc2f78457091a2b6408688f6848b1a5c34a869b15ca0bc40808a0b01621a645718a8312fe0adc0d5804f0d1607645238313048a37fa09fc7d50df504061a4833b020204fc14f80ff1b6504fe6d986950d360cec2a8834f020202c414c819f024e17e434c8ae3150625fc15b84a90356013c34b8ae50d1604fc06889d907f6141c17985cf02ce379c316410181621a5434d8a8312fe1a6408085770c4217042e483fb8d2e1a5434d8ae50d32))) (q (ReplayFast.packedGroup 6 0x196a049c10101261a5c34a869915ce0d3c2b1855f0ab20d341a48343001e004c00a8175019609fc09289dd129a297c4c080d5169e2bb42ea801b15a60d745564101820200220a1c72f03a9040608080930d2e1a5434c8ae7069e157c1a48343051e2d3c1d081251302050c0b841018d2e1a541a7855f06920a3c1d081251302050c56980d7020227720a1c0930abe156422e842f0856033c0a28142851f024c34b86950d361a641a7855f0ab20d241b3858b08ba15bc21580cf028604844c04277879a0d8a11ac23d0429071e15a81f082e32b4c2ea8dc882330f1403d410181261a5c34a834f0abe15641a48343024a05c44c0800901a2385413c8ad301b2297a056c7970dc502ae12884050169024e04983a106860d24049869b0d321654103869712da162a049c6970d2a1a64573834f0692157c092898109520adc2e7868b0c621f643cb86ff035602b4072811901261f4c3ea87910fa21fac3b985630ab20d341a186fb038e08d41ac8ab704ee05d406589dd129a040400c8a5f143202ac147427780620ffc34b86950d160d3c2ac85510686013c50d817113ba14142a483bf074613cc57084c5098e2de211ac6970d2a024c0e3868b0b9e0d3c1a4855f024a260434c8ae7015a039411a855906862b4c1b480d713ba05c406682ac838f0d6c1ae8a72815b024c1c686970d2a0d3c1a4855f024a260437d80ac828b1a6434a856f0c3d02b62af8551091e1a6434a80ad0286170430f41438d2e1a541a4833b061d024e34b86950d322b9c2e7834f0692157c0928981056e1a2c25486310fb21e5c37f87d30faa1d3c34d8551069a0cec55685950b1615ac2b785710ae617c41058e23038e289414e8a8704ee2adc04984950285024e34b8695150e00c4125869915ce260425482b703561a2c1a785630abe15441a680e50232006c4a680cb019201b400489dd019e0bbc246814501260432196c00b00110c3e14f830e815b1a6434b86950abe154424780ad150e188c0a1430f82862a1a178c5c105db15bc2b642b189060422156c6990d2e0d241a1800906be005413a85f684df003c1c7836482871a5c34a89ad02862b6a11ac1ab056e12a408b8a4f0c61087e3cb870e82cb0e3c01f414381d62d9207dc5c301f315c42b640a7814e275c4e381331331029e05389f502562a8a07ac5c30cb502c61f283b6815f1aec38b40a7826204a45044033899e2b22018c69b0d2a15641a78343016200c40ba89d8806302c434a869b0ac60d3c1a6834906860cec01880e5014e032c6fc894b12fe00cc11a805915d6044c58340ab869a0d0c4f640338ac602c401985590799029e01980b10ac6156407d80f903521a5c34a869b15ca141c179801701562b4405780f502ce050c4bf869915c612a415b80a701aa297401880e50162158c1a7834d0686016402e894b1446031c117800d03860024356823d03be02b40ee40f98d2e1a5434d8ae50a0e0bcc00b80ab15a202bc0a1897f0d322b8c25482b701f2029a07dc3cd0d5103d634b86950d362b9428382f3002e02ac56880af028625fc34c8ae309520adc05380f50b9e03e606a8d8114b903d638586b30fa21e3c34a869b028625fc34c8ae309520adc058868b0c5a2c5405880330d361a5400b80ab15a202bc2ac8563079a08d407a8343069a09dc117800d0bf21a64571814312fe12a401880e50d2e2b9428381a90d16157c2a883bd00121524068846b09222b6207acb7507762c3a053c1a9014d02be01880e50d361a542af8551069e0d2419d8127033e282c09580fb15b902ae019803101ca1a5c34a869b15ca0bcc283869915c61a2c2af85590aa20d3c1a4833b0ba212840558127033e282c0958add09ee13cc31f841b0cd61fb435a87810896035c07c40ab8d2a1a6434d8ae30d2e2b9401880e505e6141c2af834f069203e425081a9056e035c053c11b0eca0592019c0af00661a6c34a80ab15ba00c453f84ef01ca1a6c34a855f069e0d2419d81490242282c053897e815f00cc34d869501562b74277803101ca0d341a48343067637e44bf80af0292282c053c0e701d2061c56c829f015a029a057c69b0d2a00cc09380f5015e2b4207ac6950d321a6c571834d06760d0c1a4803101ca37e44bf84a90d2e2b9417985070352174406b81650e1a1ad43c0844c815f002434a869b069a0cec1a18349006203946fc897f0ac60d3c05880cb12960d74555801b15d6016407a86a881571a6c34a80ab0a3a2b6401880e50abe154428f8acb06760d3c2918a0b03460f942478033097e034405740ab897e02aa057c3b501ea0022055c033024e0edc05780aa828b0ab41878330815700c407280b10d361a542af834f0692048458380ab12fd02be01880e50d361a542af8551069e0d241a1812112fe035406b8a5d15a209e42f2856d08ae02b40c380eb15b20de424740ad86920cec14d8577053d00ce01880e50d361a5c34a8551069e0d2419d819f141600cc56e812b028625fc0738187015a2e047088658815b1a5c34a869b15ca0d0c19d863f0c8a1b72055c6950d321a6c57182b709521a5c57282f30a0e06a4058868b0ac60d3c1a681650e161acc37c878f0236152400b80af139900ce01880e50d2a1a6c2af834f069203e434a869b006602b456880d7168500ce05580330011050e01880e514c903ee05680f98242) (q (ReplayFast.packedGroup 6 0x15441f5863f06860cec3c886bb119e16b41e982df166a2f6c11e867b0dc128362ac85510c7e13c42af848d11ea2e6c1e98790941708f40f1473d85ba085209dc13b0e791be633d86f8941308c436a47d786760d2414e87090fad075e066818f03ad1c9e1ed8b2e8d5b06e42b4879d0fc21c9c1198b2e83af002404d81d70c2b041c30a8108820304ec16e86970d2a0402354c5590aa218fc278856307d627d4345c68b0d5a1aa24fac3d3176d1aa634b86950d5127b64f68bc0936f00b434c86950abe15441a4833b0536123c31347278d321a543ac872706ea26dc6c149ed88ca2eea4eec02d1501276e140845f0f49275e71986990d2a18042ff8b7113b62a9c0948a0c8db31e2c36c497f869a0d2447b8a7f04151c660db871892e711b41ba48f7805a1a6c34c858c8e5f0d4c1ab8bcc805b15c42b9802c89370344397402d893600b404085630aa20d3419d83f3048608544b988cf11ee26b47194973805a020419d834d048608444bf849b069225cc0688009038a275a4b9c33b069215bc14e802d01020d3412182150aa2158c1f98e3317322e941a98973139a366a4ecc2331749275e007820a8be301242f849cd8d321a544e68acf030d27362fd860114d925fe2b9897e938f0f141d9497f805a02041a6833b048625fa4ccc6650bb125fe2b8899912fe15bc5d2497f92fe266410a849b005a020434d86990d2e1a542b185511ba638cc1f989ad1b0a233c51e8a3b0ade16545e98be717b60e14320804b1bad26de22f82810c4526662b8897f0bf200b404085630aa20d2419d89b707e623dc14e8998936f25fc2fc8215093600b404085630aa20d2419d829d1c660fcc4cc88cf135b13ac1db4999944e1a6434a8a3d0bfa28e24bfc97f172925ce016856b0d2e1a541a1833b05be2db432c8973009212fc1d68b9a9303033c087497f846600b24b9c49b0ad61a5c34a84e90cb125b627482de929b0d4c1ba86050eba1f263db87c8838306dc0e047e58f6e1f924a5c4ef0275126e2b8857309351d363a68ac4893715bc016808106760d34121855106920a742af848d123a23d4119849b17812476040833b069a090c2a8856307e6157c2468bb107b61b6a3f4cbd70fd22f9a47ac8f5174923de1ed8b9891eb2e642328b9c919f0f5c1ed8bc88fdb19945e747e988ca2f823f3c7e10eb20dc61a983708fc704240eb8098805b15cc0164719838215a471a8718805b15c401646e3831e1b8c04d47d38ab2154427b80d109e11ace35986ad0fa51f5e0c3867b17811f4e34b81870d66190c53e402d8ad61a5c34a802d0cb61f4616e87bd82762e523c4c35306ea16cc3bf875a89a3134433f87890f2e1fe23d8c01503951e961a98dd51b051e4634b869515862b143208abc8d771a5c34a86bb0d5a2a6c3208a988f030d4c3b283748ec71d8c3ad477f8f8e1eca39ec73d1c5e2f7239ecbe717c22e045ee8737899629c2385cb81164601145d481b917ce1a6c1a4833b05462da423682890e22061c2d38a768d771a5c34a86bb152d1be63278d8b0fc500b62b7802c83af299c1a78563069a1c2a019c3531b1d00be0ad805e805b2cbc34d855f0aa20d2419d829d17620d4c016848d005e1ca43848737030e29dc5e088cf0cf6169c2d481d7175100be2af8551091a2ec45e085510ab213d434a8bc516e22eec33d8465099a2b5a016c33b06920a7401980d1005a1c2439e402d869e157c1a4818f0012041c017802d024900be34d8699069e157c1a4802f0b2900ce37c823117620cec1a4829d069e157c0198bc10efe1c24067810b0012003c092477f86a6061c33d8ba90ef306e4715403388be1be41188bc100660f3c3b9c35306ea2f143b2c75b0cf61d8e3e387b30b6900ce34a8bc516e219ec0498763076e2edc1e980328ec715ac34c8697084e17bc3bc8bbc8ebf0cec1a4829d0e7b061c5e0867b17891be619d8349053a15ac2b1855f0aa20d0c10a82df01a21be424a872f087e0fac0a580a08e771cdc39e8bd28e6f1cec39b46db8d361a5436d8a368e9b29a42fe8ac08e7b2f342348b5c8e7711942368b608e131c245ca473797be119c5b247338c9e3794212472f8ad613ac21f46f9831e1be404c4729819a063c0874717819a063c0ab471186a6364a387c4650e1b3714212470b804e032a384cbc105122d6a37fcdb703a91be600486e3869e157c1a48107004e0492370cbdb17921a542af85510daa2d7c24a846d14811b7633d85b489371a6434a849a8db72b142d48abe8937126c36d85fd0bf628a236dc6950d32126c0c385ff14811b560c780a08d7b1f843d841d79baa075a35dcad50c862b5a35cc7a50ad11ad6300864e8d671a5c0c38a610c82298a356c6470c8a024a354c68b1592190c56346a380260d92345c6970d2a2a3c5498641152116b62d685ab006118760dc8dde8bef24142b445f182f2024400286a30da9178e0d480d70566046a293c5e30ad914161818174898f097c06344a58a621a2224dca2b149228fa235c41904ce0322197c3070ce902d60c587110fea1b6c38480b5065e059a225c40f0a16159a200c697058a17a431e4175836205d21ffc5c705d90fee00787d6877f152c2a783cc877b12b429a84090acd0c3e0d680590a0a05a2156c1a905de015c0b4428f84d6327a0b8c2b7095215243708116828b12c409041018b8e) (ReplayFast.packedGroup 6 0x28441a985510ac600ac1f9834f0abe0cec24a81a3144e1d345f38b3f17b62d9450c804b00d612fc6d1406b869e157c1a4806b01d603b43d0812312b504062a8856300560fcc018855f06860cec06780d10fa6125416f8a270e9a0402015c069006200b41a4833b14160a7c0678009005a282c11e87e3020a00aa034cbb10062158c2a8834d06860cec034814907e6090c4d68942829301a40188343067605344d683b3076e0b7c109814911ee00240e2897e82930cec1a4829d019e10cc0a4809b0e1201bc0c38bc10cf61c2a0a6c33b06920a740348031005a0d0c0a684eb05be085404b84350b02156408745818e121d7a21ac02d06df10d42b6414d80d200c4016869b0d32157c2a883b5029a12540678726829b01a401883b5005a1a6c34c83430676053416f80d108720d642c5414d86760d2414e8031042a025c4c0833b06920a7438486b3178901a62b1855107d600c4016834d067601a41218b2f119e2f140a6836f0ab310c42b6436f8ac615441f5833b069201a414e8b2f119e28d20a6c33b06920a741a986970d2a053422f83750eb21f843b4879d06de2f6c4ec804b147a290c3208a3a86df1a5433d85f6829b00b43a68ba513b22a02035c697030e29bc3208a6a80d3158c2a883eb0abe15641a4833b053a01ac27b87d300d20cec1a4829d0e522f04384874d030e0f4c33d8bdc80d7158c2a883eb00d504065f38bdb07a61a2a035c33b06920a741a18bc517822edc33d83d3030e273434587090ee6282416f4069892a1b8c0044031805a1a6434a855f0aa200c403485c7020228fa034cbb100d21a84508872f0ac61544035814d07e60edc25f836f07b62ce43878b3e86df01ac2a88563029a0fcc1db84bf178229c45dd414d80d600c4034802d047a08d4108814d0cae15b20a6c6a1069a0d0c1da813b878a08ba035c0690abe15442468031005a1a6c34c85630ab20fac5118a2700d613cc16e82150b1a076451a406b80d200c45118a270ac615441f5855f091a00b434d86990d2e1a541a7833b0cba0b740d08a2b0b1a1e8403581d913da1b6a035c34f0abe0d24092810c80d32ec4018833b06920a742af8551091a158c034806b07e60edc4a58ba516520f6c3a6406b80d600c419d8349053a157c2a8848d0e521ef2035c06900620cec1a4829d0abe1544246869b0e761c240c38a7700d612fc4a58ba5173a169c538406b8d2e1a543e8865c80d300c419d8349053a157c2a8848d0c7e1cbc016869b0d320d345ca81b902760b7410a82430b161634394838503ca1cec384814280632ec4016869b0d32158c2ac8551006201a403583f3029a0ecc1db84f50e661a84016869b0d321a542af8551069a0d241a1833b091e188c2c68e03078a075e1178210829b00b434c869b00621a54034814d0532162c1c286a10c4e117c0358a110e5e289c1b7414d8aa200c4034806b005a1a6c34c86950abe0d2419d848f0c461634701855f0aa2123c2b183f3144e1b6c5dd846716b501ae350802d0d361a642b18551069a0d0c19d823d046a084416f858b00d60fac11783c51b6605341da406b805a08f40ef8a41013a051c6d9858080d300c4397806911ee079403583db0b5a1874594406b8d5a2e52034c1d7006226dc03583cf0d7603340c780090d5200ae016869b0d320d3c2b1834d0422026403480cb005200ac2c946bb806226dc0eb806b079e0d0c19d82df042a1aa611889dd172901ae1a785630ab215441a683b3076e13d4066818f001223dc04d806b128d075e0eb86a917522d0451387908d53075c2ac855109e2158c1f58031144e0bc451c41d78ac615441f58031136e0d0c19d81d717522f7471789dd0462085436a82de83af00c44db85630aa20fac1a1833b0d520b7c0eb802d0ad900c62b185590aa21aec1f987d700620ecc1db84f50fd21b845e247e9805a1a6c34c8733819a1c9e004835b0b151b862a8856307e6157c246873b0e661c9c51240318d42284451380310fd22f745148b408063289c2ac855109e2158c1f9855f091a0d0c19d86e10d161cec16f80cd00122f0434a867b012600c42cc8ddb14411f5e35d8b2f123a0f6c47a87918466277235dc55f0aa212343f18bc506760d2414e855f0aa212343c8855906861f5c39484f505be0ed410a82130d7637f447a83b70d661aec394809713ae2f023c8c5630aa20d0c19d83eb0f2208d450b82de8f2315642a884f10ac60fac5e2833b06920a7450689f50abe154424687910d161cec3948e32948308f40504a3f8c42187c2478299172928e634b8bbb177a2edc2648665158d28b62648a2c946f0f6c53847e3847a08541a1833b0fc60b7a51ac74d178128ae2a8855909e6157c246834906760a7c39d874d157a2f7c5ed84cb16f9288e2b1855107d600b41a7834d06920cec11e8a0b014202740ef829f01fe288c108474d939a1a6434a874c9453012c3884a198d2a2b1433d8bdb167e012c50c4a27919e0f4c59a4a258d2e1a545618a8d0c862b1250cc3530f220dd425f8a18942f00b41a4833b1416285c14f4a23801201a44a3c02901951cce2af8551091a18fc1a9856306860cec16682df0fc60fcc1db84bf0e6619ec5ef8b3f07b628b2399c3530d2a2b141ed873316711f8e0168349067608f450581df053e251c0c787e3001128666cc83ac942f08f436a46e18ac6)))) (q (q (ReplayFast.packedGroup 6 0xac70b45678056386a1a8c02b0acd09f6015835084f709f419e827a95330bfc13c4a93878a0ed2548ca7d140d28ce09589c49463010c3554a2f946228cc3208a2e951b1b3c2114a8b878a0fea4fcc2170421278e29583151c39254e4c480e912a5272e4e589f902522a2a4f0c0d109da05424c1c98313c604c44f04a87817600ea059c2dd042500ae059802a8dff06e437f4a85837211b4144814295070e141b84a8189160a7253ecaa10252275253bcdb9011d29ce02683ac94e336741d3403180621b72537c3571b8d29b610983b5059a12fc3264a6b84620842533c1b91b6e36d2386c4690e1929961a98a448e0701243814a6389d60ed23f3c3d50fce38c252ec2270022072a529c361149f004c1e646038cf6180a3dbc7b70b49292613581be948f117c14083cf0f491c2638483748e4f1c9c1db4a4382ea054251fcdd906e128f610b81bc947708cc0e940ff81fe067a282ce3f0a0928e63588d82946b13240d346f380861bca364c0430d9128b638d8d8703a91f9e3f38768945715542a684b70962382a514c50909ed289e04b8a22944b00541b2425b84b6157a511c3250341288601b82c70249286622c838b00260d9a50bc5cb09da034421e4a11870a163a506c0a10136282612c80ca93eb0f4c1d449ed8d321dc24f5c4b1024927763358e3f1c19276614481d493af13b4068879c939b0cfc1a28278936f067c05048f588da23d24bfc2fd04aa0d424a5cb1d16360d424a3c4b70241250e130855e923b1f2439547f58ae61fd247bc66909fe061a3b9c4690ee523d61448606919f11941b947f583f2077a3f6c20504e207323f5c441097e108a3f4c3b906d11f8e1d4859b0b651f862b8837e8fbb117c3a5475387421d4a3ebc65f0cb60c8c25247d58cc2196417d85588fa70c042ac46e9857e11aa152c43d086e001c22f86e885430a9419a82a08fa308c46c147c7871a0d923e0c45706d11cd625f845f0f390e1e1c387350bed1efe3d0843c8f7b12b424a44e189ae13842b347b78f4e1e6a3d9cda90ea91ea622b87a388761e8600383688f3b172c21f47938ae61e4a3cccdd90e951e5e6ec83748f2707fc14881e08f2310442af478f8816157a3c6cdd906e51e2e0a881b102d6159a3c3c44708411b8626586e08f0b0da422084228ee70a24079475f801e0e3c1b3475987120dfa3abc571071a0dfa3aac1eb03791d4e00783668e9f15c46d8474d80260da23a5c3d306e91d261448d828e8b1a8419841a98f9206a23a0cd9907591cee1dc873988820da2399c01306ce0d9425585110acd1cc6164872f895e11aa393c4bf034d1c563418e0c8e1f0e1422083668e1707ac30e46bb8d7615a2384c9eb08411c1e0c780988df709c40fa81cc860f146418381748deb0f2c1b446f3814a018a375c3d50e211ba61b3838506e51b8e68f81ab18d11b861d68deb0d511b6e0f281de8dab1dac1d646cf8ef61c82366c3050ab11b260528d9f0cae018a361c01506d11b061ab80048d771dec21046b3802a073a357c69f1b1a0dca356c3bb07511aa626581a683570f541ba41a98c0e069c33c84bf0cc102d60d480b482e306ac0b845e38946178a0b2c00f02c918c634886308c5f1a4431741678352059a0b4c1a902d119fe346867e8c5b1a4431641bd836e06f21b9c35306e506fe0db81be817306b405c411b8356046a08bc1ab022d19ae347866a87530d541d443ab86aa0eaa1d3c355074d0eb61aa83ac8d431e5c38a40058e92001234dc7490de91a663a486ce8d2f1e2c37946958f161baa345c78b0d991a263c586c28d0f1f543c246858faa1d02341c7eb0e891a063fa87868cef1edc3e046758f6e1c1a339c7b70dd119c63e387a88caf1f1c364463d8fc21b02129c7dd04a5189e3ee87be8ad31e8c2b445498f3215222fbc7930a9114163c7854889a31e342a443318ea60cc2129c73904a500163578004884b1a3c290864109fe1342210c3570841069e1ab84248313069c0c4418b834e062a05bc1ad016d07560dc81d483a706e40e9437586a60dd20c6c1a7031901c60388504894b1a54252432f8d2e0cba263c1b5098d04660098118828b06cc0a245f1802a0d9a055c1ad015516f60db8e268b5b0b047114593802237822c0c6971bdd158e1608df2819706d406540c5836a0312061c1b5018503260da80c8818f06d4063416f836205ba0b9c1b102e5068e0d781a2833f06bc0cf455f8d3616f2092c1b30249047e0d9811e824306cc09045598d2e19da2a8c6950d1111ae34c863c833b06bc0ce41a1835e068221ac6950d0d10ce34a868487eb1a5434143ef8d2a1a021a7c6970ce90d3634b867286931a5c3384343836a11aa19dc3031bf907be0f781d786621d3c0e2c7d50e61061e19885491c0a1d520a6c74b0661052619887570ea9048e0c7809a82030d4c2328a2c806315a46c487b2805b0fd42a783ee805700ac0168031012717242b6406b84660f6c2f8402b806200b401580698b9615b2019c04b1b2100ae018802b17ae2f4c33d80930df61fb2015c069006600c42a8856300560fcc1d9834d0d420d0c19d89ad05be04ec109403380d20d2419d8033053e00c406780090d4200b434d8699069a0d0c2c681d90026075a019c02d00d201ac0f0820102021a84508802b0246117c513803282470d3c2af8349024a042a035c0690d42) (q (ReplayFast.packedGroup 6 0xc840db81b91a322c0c10c81a10346033414c81051a4e154447c8465120a348c323879d1a5108660a5814111ae053425f81b70a7214fc47c89050c8e34a433085cb0b8e348c2328d26829b05dc0db8b0318d20534690826d04620862154c67b1a510a9e190853d005a0fc40d18579081204141c0414d8296053403a853d11f5053600081b7160631a40bb814b0282085411880910db21ee40dc8d19046e00a4190853303422ab42778d270dba34a20a5c1b70ffa06e468c8b0318d20f3c1eb83db1a42347c1db83b315b215e4299844b095a0e0a014c1b70ffa06e468c8b0318d205dc0a6814b097e0864118823b1446068c066826d1a4200a41e783db0766347c56c8ab5089500a60db81b91a322c0c0a682191446052c0bb8c69097e08c41368d2109de34a40a0800101221b643dc86dd1a4e15dc01481e084db00041eb83ad0da6024210cc1410429052e0a68141036e2c0c63480751a420f5c0a588d711f6233410a8309036e1ff40dc8d19160631a403a8d2107ae05040bb8001046208dc11d8a230122068c09386d901ca1ee42da86790c8e34a4169865d0e8e084c182868504fa0a9c145414b836e06e468c8b0318d2053403a8d2107ae05dc000802d07e215e40f18407081208c411d83810122068c22f84830dae348c6e1842108820d8203ac141036e2c0c6348177037234640008213042a0ed41db8217046208ec51183b9079e02440d180cd0da200240aa86c500ea05640328c32828306dc3fe81b91a322c0c634817700020c6c0a0814d0342068c0a5814705aa0b7469482191a420ed41db8407079e0fcc2bc81e303c208c411b809104fa1b6416387b902161b742458d26843306dc18d8b03028205340d082dd1a52052c0dc8d1918d205dc00083a307ae086469184c9075a23ec3b4802d1b7215e40f18231012108660db87fd037234645818c6907ae0e8c0a0814d0636068416e84351a520b540a3814b0346086424284831a4e00b4129c67b12090866085843f0ad6078c0f08237058e09f20a6c1b7037234645818c690a7a14e4299853f076e34841eb890511f623e446686011a4e15dc31485c70b9234a42648d22828306dc3fe81b91a322c0c634817700020504118820d029a14f429983b71a420f5c04888a31b721b643b487b90fc5053611b831b1446068c16a829104f905060db8b0318d208440a0854f0a7a14cc29f83b71a420f5c48288b10b52250c47e4141863606dc3fe81b91a322c0c0d18291160e2bfa014c141036e06e468c820117fe07f40f28b0318d205dc5c48b85000209b461980c3014a0aa417085a10462076404588110da21b6418486bf0052008431f82ab05a21d0c0a685b90432094a2d0c333160606dc1078305060620a440085a10e7a33ac0d081310a6620822d0c1b71a5219143218821105a14cc21a42a9836e06e468c81fd03fe1ff413e822f0476083a136c1b7037234640fe81ff0ffa09b20a0c1b70372346410081fd03fe2c0c3fe814104db09b413e8229042509b611d8214828306dc5ff8c691866030c0528814805306dc3dc87ad037234640fe81ff16061ff41368213042e16842d283b905520ed410a85330476288c0d1827d028203340148305045221a4414805918650aa61dc81b7160631a40dc8d190ffa34841eb83bb1866004c1b28229071a09f4016823b065222c42d4890484db084c0db8d290cca34943218667037234640ff8b89170a1ff410a82f1046208ec0ec802b07ea16c446a88c90b720aa45618dfb04d92c0e0db81b91a3208d40db81b91a322c0c0ff831b036e1ff40dc8d19160608f4585c211160f097417b827c960706dc0dc8d19047a2bfe2b981de95e307e42b9859095df0774575c31704292b6e11082108ffb06e40d881af036a2e4456d859303ee2c4c57a87fd014a2b9c59647fd95d606e45c88adb03ee2bd45a381b503661ff40898b59019a2bb600a800895d706e45c88adb03ee2bd40d881b50b262c4c5a38b6f02b62ba440080a5165907de0da81b3001a07dc01c4ae9836a06bc573c23d01312abe2ba8aae95bb2b74572cb2d036a06c40258bb3008604645894add836a06bc04c81b5035e026c10681b5035e06c41e78add0b262c4c022804716de2ecc0a7815309d60f9406684bf17722eb45ac8ae388ce36f256ec1b5035e2b74570c3cf01351ece0f581d30f661c9256ecb87036a06cc56e8231047a2e44570871b1b1a361c0e981e503d62bd40208385072e0dc45d64ae1842e2e440da81b3037a07940f58af50742010256ec1b5035e026256dc1b7170d25d60da81af036625d4495808512b92a161a98a8495b315e41bf4ad78d361d8256ac4ab15a714d41a84ad1863614cc0a5819e959f133c1d64acb86aa368a564c3031c3d2b1e06589dd84b208422a3c5430a8a151c321830d13b92b1606784850b9210ea561c30905523832560c5370646186c2194abf842a084417b825f045d12f6182834e859712f41658124957b099c0654ab7897a12c43114ab5895a12ec0854ab3869e15ec70c8558805308a4004802901852abe2458382955b068c14c824295570e742c84aa989d20ed2553c2110632084a552c50b0a2210f203fc07f00f6097c064497f83fe0a4c0f0402b805625fa399c02b0e651e2e015878a89c300ac270444b8056112a1dec02b07792a8e0158e069537) (ReplayFast.packedGroup 6 0x1e7210cc1b71a4e00a469483f50cf6222c436812911c507ee19f81b70206347c63483db037234640608cbf0532349c148829500520b3416a856705ae33ac69483f5043219ec3ef888b10da04ac32741ed842a0bdc108418984fa08dc10a807503be15ac24d896d087d030607e81b70206347c01481b91a321ff4060887d08da349c14b85770526062413e82371001075e11b8261042106260db8d1f18d20f6c0148877036e347c43e84671a4631a40c48ceb03ae0b3416b82fb05ee34a444381ed0c82222c29d843483db29ac38141d7805206dc1098229060630cc422815b1925062601480d1030b0b540f6814e8183039407e81b70206347c6348029000205e4675818501820ccc19e82d5053e062469081d7075a12fc0a981ed8606084a0ebc1b71a3e31a40bc8ceb030a062469082d500521da43b38d8d0dce1b8c23380e91a4603442e4843b029e11040ac80df192506260db82d50052084c1818153097e13ac5718d22830b06dc15a40c1836e31a40bc8ceb01ca03f40818d1f050206e468c87fd000206140c4846708da348c69380d10b9210ec14b8577052610fc284827d097e138c27584ed1a4234a41d6876d0fca030411b8833096e37b40fd81de81831ff41188083042a0b3432786790c3e12d41a8802d1076206c0608dec83130dd456b80f0830b06dc634818501fa040c68f8281037234643fe80e911f20dd43ae87c9031208c4041881f081a1b8448685a91226181c1918d27052609f412f8210831306dc0818d1f06ea1d6c6f480fd18d22e245c281b91a321ff400088b3011e08dc11d81d904fa225c15c8789049e062446182e905c6229c10688da81fb06dc0818d1f18d20a040dc8d190ffa000422f87e306ea1d6c3ae8de90efe1bc43e4861b068608c411b823b03b2024404787890b6a09442958315055233ac07e80e501e2075c16a82dd04fa34a4149862883af06dc675845f005206e468c87fd03ae09f41498d270cf634a4322865d0b7214640a941d7836e2e245c282e1067a0a7c30881891122226416782b70e2906260db81b900320acc0eb81ec81fb06dc6758b89170a06e468c87fd197e062414880fd0e261a8413e868305c20b54167833111220acc41b42a9800206dc63481031a3e117c3f183750eb637a41a1823101220aa40bc8cbe86870a040db81031a3e117c3f183750eba1f2430d83430a6a370c01683f3042a101c1088317076a0bdc25f81a71a4613ac4b64343836e31a401481b91a3221dc45889050106206c3da85a91a4e23f42bb83430402077a30dc45f050206dc33c861b0c0e349a3f1c1b70206347c15ac3db18d10aa622f81b70206347c14081b91a320a6469382b50fc60f3c1ba875d0f92181c33382a8900301d40ef47e3836e347c3dac1b718d200a41ed8375116221dc3ae80830f92206c30385a911fa1bbe20c86e184ce157a15ac1b70372346414c8d2705220a5422f81031a3e31a41408b89170a1ff40008231046e076413e82e107b60dd43c4894d0eb637a43bf8091011e1b740bf82511a520b5c33388d7112a0b4415a87148ccf00b429a83f30aba101c554848c820706dc6348281037234643fe874f08be16c40818ceb0cce34840a082310dae0f3c1ee87b50dde32fc37083c307691bbe000817901e602446f486ee8f6b06dc3338d210ffa06e468c85b10dae0f7422f84bf0f6a1dd40d38d2308e213541a847b5836e199c69087fd037234642d886d707ba0f3c0a08231020633ac0008db904320244694817909b632fc370c47906a11b5e36b83b68ccf0f5c0db810319d6117c0dc8d190af20a0400086e11a46120c2408cbf1a4e05e407986ef0d2e37a43b587cb012229cc5678607046212fc694867903be172c15d8661062e0a7a081c45f036e0a040008103097e19146948667034e348c27584811a42349c1eb83ad0ed21f0c3a3c67b0c0d199e3bb876b0eea1af40db845f0206191469484bf0b6206e468c87fd028208c43338d2109ba1b5c1e783dd0dba0d4423b8d268daf0ecc56c86d5895a112a333c00107ae0eb2322c4bf036e000427784ed1a42348c0d3877707ae1b52081c1b70b6200a40dc8d190ffa1914694873d05ba08dc11d821302a6055c181810301a209f41498551092215542dc4645836e16c401481b91a321ff433385550c8a34841da81410a2e08dc11d815302a20b5408180d104fa0a4c24846d3875a37ac0d346678b6206dc33386451a41199e22f8281036e06e468c87fd076e0f740a083cf06a208c423b86671a4d191631f8ac1036e117c0dc8d190af20a0401486450992348c06884830902055c6938317053e0aec0ef823107ae199e33d86dd0c0e1f243da464588be06dc000891707ae0eb43b68dc3034e348c24086298cf6349a2d8c029036e152c296848708f614d424485371a4e348c1db8cbf1a4216c467585b91a52132433d89168b730b7432e86610426170c36645b1899605e443f45a182ea054a169c2d7042500de0f28385036e044401b802517fd0a9e1da826d87860e2c1a84219836e06e468c80011b721af404886dd02f2349c14c8cbe828315e40ef82bb042a0c5c03acb0b042900a60db81b91a322c0c014814b00ea050468f814d8af20e0a03ac14d097e00a40db81b91a322c0c29e8075054d052e19081050a72068a0a0c14b0282235c0a684bf0052))) (q (q (ReplayFast.packedGroup 6 0x17246a08d3d1a7610742f88a250a220ebc1a486651222245423384cd0933331c0668cf4883b06e469e8d41079e056469c8027070a0dc43ae8dc309320d641e183af069219944888907083a245224cc01506d21fac1da42a7802a15d41fb83e507c60f7424c838115460a9a24cc37708ee17c41488a2487ef0ecc1db837f07060b8629686d4856b14e45114159837205641e783d30eae34da0acc0270ffa05640edc227154e08441098011044e297415a849b039d070e17a827c82b317940dc8027000230ec00a85b507760ea43b3876d0d8a1e9c6e181c302b2085c0e782e10b46092c13c4159877606e400080650b4a056433181db1a7a19946a083f71a7632640ad8cf501a213b42d843f78372108c25f84cb19ea1cf416e865f02a619742e383250a7a15420edc1b908ae326469d815b084633d425f84c91a82170c2c941c3800206e461d83bb07521db46e187670c4e1e9c36285e50b6a009c00a83a3171e2e4c47783590a2223941e683f70aba10440ed821700ca169428382f30386173c22b8d3b0842108c24c84c9098a1416282866a838706e40138d3d0cca35040e188bf039a174c47f82c908d615fc6fa41c3804e09a40e185dd0c5616520edc1b918760eec47783a30b6a14441e6841100020ea40138015039e076c2d187d28acf084c10881cb039e0b8417a85668bcb11042da449b85ea126a2dac1b9004e000400a85f106d20e141dc83a90ed236341b8838d1a6d16c616e81548b4711043b68dc30ece1b9c13481b908ae17942f68c991a7636b42118cf5097e13246a0859385ba197a2b3c3190937095c13e43438a2e05d2174c51302e90b860e782c103950b5e2d186990f5d0ad6113801114ba0b040e742a98cca3502148c51106a10a360fc857303c1094e17d821284970bd410941fb880e0fc20edc8a311fa16644804037844a164c00882ff039d00a60dc8d410cf634fa013c1b70372346401380370aee0784014820117fd00a60fd83b9036e06e468c8027006e15dc5058c6903c608c414881e103ca00a40ed80a518661ff41e483c51a421f9c68f838d0e9e1d5c29a873283f706dc0dc8d19004e00dc2bb8a0b18d2078c118829103c2079401481db014a30cc05181fb002601f20fdc1b70372346401380370aee078c11d82370ffa08a44bf827c83b7000404780230d7e1b42014c017036e06e468c80370aee009c0f081e503c60a4411b8231141631a40148001070a076c1b28007002630cc06180a5100a204404786d10d7e008408880e7020e32fa0edc1b7070a06e468c8027006e15dc0f18291141631a41dc81db07920f14009825b1a4238c43b3862706ce11046fa858b1a5218ac31989991a49076e00b81b70372346401380370aee078c0f081e5052208dc1188a0b18d217e40148b89170a000461980c3014a2014408808f06221b4436c86bf0d8a1ee4010806300c216cc07382ab04960bbc081c28d0d0a1a9201bc103036e06e468c823d18d208ec11b8d27004e1ff40fd81db043200dc33d85731a52078410081ff17fe09f416b8213045230cc06180a51022180440f42198a76154201bc1db02060a4412981b7037234641188d27004e00a446a85b512261ee410c80ed0d12347c65f85790702043401b81e0852b23444878601123d076e0fd8103036e06e468c8237004e0a542bc8377055234a40ed878f0b150aa60db81b91a32009c0fd82950af207841bb8103047614d42a88291047a31a41188d27000219ec36e88eb0f721b64047820103fe2ffc00d89eb10810a5622f8103052206dc0dc8d19047a08c46938d1f0cce0dd43b28d2883f7040c14881b70372346411d82311a4e009c46681fb052a347c10c837511f21d6c3bf85b50bfa23fc2b981db895e076a14ac1030522009c46681b70372346411e8c690476349c2bc8ad903c20e0c2d88551120a17f42c488fe852306dc0dc8d19047a31a43fe83cf07ae0f6c6908d1f0af20e0c2d886d684a700a40138873036e06e468c8103047a31a41188d27000221dc04886d90f7216d436e85fd0c0234a4441887d095e199c2bc81db83c20b2470c846a820706dc6938103036e06e468c80270312347c10c81db06ea1d6c6f1876b00521ff400081dd042a084403a82cd05b20c7416d8ceb1a5219ec567888b0c9e348425f812b076a0cec4364219804e00a40db845f08da119465f89811a45076e0db81b91a32009c0c48d1f00520f3c52082b4831315e40f1402582260092081c027036e06e468c81ff03b903f626486d2818312ec5104027836e1ff40dc8d19004e00a411e8ae7018203f40ef8075062e08d207ec1db042207b4577825f04f903060db81b91a32009c11e82bb15fd009e0db81031a3e31a41ed81b91a32030465f82991a4e0a4414a80fd00521ff40c488f908ca348c0fd85cb004e1f5c10a8213046e0c1413e41fb836e349c69483f504a5009e0678009021221dc3fe879d05ae0b74274827d145608dc09288b1004e020c40d4189836e040c68f8c6907b606e468c80c1197e0a64693829101fa0a04014802d0312348c232887d06ea36f43ae84bf0f920ed430384070cf219ec1f98d290a9616e4675812b0266217446d833b0ace08dc1084189836e040c01681b91a32030465f829905220a5407e80290ffa033c0c481ed046207ec1098303029e33ac10c824f89d2) (ReplayFast.packedGroup 6 0xd2c2af8a9d04a206bc4f781b1137e2a84179852b062a06cc4b788dd0d1a1ff42a981a50f760fcc040823d0e8a199435c8a39173d1d1607382ab0e8a06323ddc34b06720f941218665035e06cc5f18b3b02f22d8c24582990219191e0d781b10c8e190c54847b9835e06c432087b7946627ca3dac3c50026271c1da84b515460d923d7c4650f0d1eb63b4876106e11eae19382430aee15423d3c255045d143e2878ac88f131c1409c477f847a077a082c1050a72067a3bac0770685097e12f80ca8edb0124002445b88b2116c1a8476983720012373c04b0dcd1d9e1c0840907051d960db85688e2b0bf413a4713876a101c1db47038a160f3237ac38f07011b9e1aa83d71b451b8e0038e2c8dc3142c2f8840f0afd1b7611f823904f91b6600986f48daf17bc16285f48dab0f141d846d387160d9a365c4070b962a942e5879d15aa10f235fc44f06cd193626484231bca1932351c33305b60cec2b346818ae20e342c745fd800e01ea2f2c5fd0bc9186e30d804300962c6230dcb33008e2c122fec5fd097e1a041e783af0c361a8c22086bf08461dd46c686c795060d92351c6810c360f3c2fe84bf0d461a041d78368837b08740de46bf897e17f4340861b079e1a8e00381af036636f422f846702122d6230dcbad0d020ebc25a861b0c9d1a861a381af067206cc0838a8102111a6634c804300922c3234ccb05008a2c9a344c1af036629e450080e712f51a160d781b312b603ac4fd4681836a06c408c86290c9f2c4c0218b2c8bfb17f42b7856d0b922ee2322c56f012518a60da81af013517f631485e5068e06d40d7834106960ce42fe8049008a2c144a5866715ce13a45908b11162e2c7c0da81af0366000c04c809b04620f3c36e87b90f76376435889731b062c2414080cf020d17f631485e5036a06bc0d985fd008619143338ae7177213ac5b98b6b0c9e02640678107013608c452381088c9f2dac5b98b7b0ac2154c1a381b503620ce4151849516a60a243274667836a06bc32ac3e50135193e236894100a226c2322cb3709d62c9a314c5e50c3706d40d881188bfb0d1c1a0834b0672252c2758b0c8bcb2ecc2f2804b165917962f28bb3008e2c4c0da81b1002601ea2f2cbb3036a06bc04d83cf077212fc00042b1835e06cc06782b0800300040018a708bb319943db45b5827e1a920c5c52b062a062a2d5c2bd03c10256206809485730b0415c81e0892f143c0ba4397872e0dfa249c4970a9a124a189c4ad0919020e04183130319168e15b862c8b270f1435145818af213e427b852f08f60e0a116c54b0aae0fc2115c22b045a09f225ac3e5076512961bb84c5144a14442f8449b8aee37d2153c46708410a360f0831f057200aa0ebc2a703870f5c1ed8d5282b314341a74029802a0732013c029004e1ff40fc857303ae1634146849b02b2070c1084159846e08340ac449b842608541128221064708ec13e42a798de0f4c63841d7804e00a43fe81d702b208940e18215047609f4146825b082a2bc2146c57303f20afc0f041c3841a1fd20acc1f90422084c14681c904760ae40e14029804e1ff40dc81591a7200a41dc836c84e30cec21a42598a2a0c8a04ac259012a031a054c5310caa10ca014c1b902b234e401387fd002a0db41e083c3078a0a9c20e8225044202a41db857f04e200a419dc327063a0852014c1b9004e1ff40ac8d39083a08841b683c1002a0f1411283b7078615fc138855f0676083416d8029120a246c2d588b8867706e40ac8d39004e00543fe836d07820f1420e822504420edc1e1857f04e20854192823f18da131c19d8029120a222c042882c867706e401387fd02b234e420e822106da0f042af8225078613941a882a9073a17c42c584590ad6160432d42a9897212d42f84295863e2baa138c1b91a7e30ec0ac8d39004e1ff413e833b039a09c415c82c51a7a16041a184a509360a5467a84ef055224442ff88d28677081401340a9804e06e43fe81591a721074112821706da0a9c69f83c518760f0c1e08015075e1314054833b042a159c19382188acf1974269c6610b86156219dc1b9004e088411287fd05b60b7413e8cf50676126c10281cc893706e415c82c51932056c428885d0bfe219220ec0150acd02a60dc81591a721ff4013836d07860c8c6a083cf054e34fc1e080a90d8e1b2c3458d8d1b861eb42d286651a7a10742f8838506e234dc1f1826c864712f4129834e815300040dc81591a721ff4013836d078a30ec032806307860f0426283af054e34fc5c78b9306460d44712851b07c60f9c29e80291a6e31b4490888b122e244c23180a90a0e04ac23284d10d02134a191c1b91a821ff401381591a720db41e183c1098a0a9c69f839d0be2110422c8d3d0cca169448887ab0cee17642ff85fb11a6248429d83230865107622081b902b234e43fe802706da0f0c1e0845708b234ec1a8842107c6119469b436d89360eca153c7fd004e06e40ac8d39083a0edc1d983c1078615fc1538d3705e215bc69e856d1bea17246a083491a761994488890106da23a41ac8907088e32622bfc52d06a212b425585f0883b06e43fe802702b234e424d83c1078613142b7841c898b0ef429a85f109560d4224dc01506d20ed451284b30a5e14242048350883b06e43fe802702b234e41538d37002a00242b68df50b82)) (q (ReplayFast.packedGroup 6 0x6941a0855b0366158c09f89af021a26f407382ab093a18cc2ac8b6311ee17da056c1b10682156c27f84fd138a26ec2938558815706c40d783150899005e0818565069604540d9810312de02e454f84a9056e04b40d889bf036a25140d789ef034a0d042ad8251080a05a453e834f0ab2170c05680ab05d60bbc0ae816114a2287455880170032284c6f885ac815b06bc4f781b1062a1adc05340ab82e2101412881870662057c0b180ad149602ac0bc811682e309440b8416984a212a415b82f302d205c60c1818102fa0cc40568a4b03dd05a61798507080a094425482b7030e15240bf817b0dca02ac0ad8170817304b408181b312de06c44df81b5128a06bc4f780b70ac20d1c0d283410ab6087c05c82b305560abc5098a6114a216142b18a9d014e101429581690ab211ac2c48a7d0bf22a2428384a713c505a60d9896f036226fc0d789ef034a173c2f585e9152a29f428184a30a0904b6081856506961a4c08ac55f153902e60818245043e04540d9896f036226fc0da8945035e27bc05b81a50682156c1a583311c1a1a940568a4b02d238fc0e28a89038e284c00c85e3152a04b42ac8a7d0b0607c454e81bb080a166405c8a1d009e08ba0e3c103048a087c08a81c6848b06bc4f781b1062a0c44053856314c1087e0d88103137e06bc4f783410ab60bac1798a510c1e29f20e3c1b312de06c44df81b5128a069419881690b122a220b4ca4b015a129c156412d8b9e179c53e85070cd504560da8945049a094450985851539040e05b81b5035e06940d88103061604a4172893b022a15042a285430946127425384a913fa27fc4fb8a05025a04fc0538169038e0524126825113be161c50141c7835e0acc2c489de82d315841a381af0ff61fc433f85f908d6173c2f3830e827f154c19c860d0aa104b60d781b106120c344f48563014d04560d7830b025206d449d82e502060d1c0d281b1068204544ef8019049a0acc09680a70e8a280c3498405027e0c244f48563140a05a455880b901aa1b7c4f28e01038a18c40e385cf0a0105a6159824d003206bc0d883410696013c02b815b1306046c11786fd037609140e3413f8566093400c83310b6a02b410f412d82060acc0da81af025224ec126801905ca06942b2834b0d1a0c342da833102b602b405c8405027d04560d7830b025206d449d8103016e06940d883410ab605a4096832b05560adc15789e9140a27942c28a03080a158c05385ed0bf218444ff85250cfe1fe43ca81150c1f17a42ac45ed835e06c40948563014e06d449d840505ca15840d284010dd20454503865d0b9e2f9433587ef0cfa1e522b1c5530672183c2a8412d835e06c4096830d089b029c22684498aa60ce4224444d8682156c35b8558889315443a88434825b0c2c09481b5035e24ec2b2834b025a094409fc55f140504b6185812902d206d40d7893b05ca040c0d286a5066204fc05682ad13ee04b42c48a04861f19ac503412d861604a40d7812d13ca040c0da893b034a05a417286a5027e0cc405682ad13ee161c50181490f061fc41a0855b061e15642e785ed13fa140c224412d834a0c2c094816905ca1a9409f810301aa04b408d444981ae1132187c30b05ca04a405b81af03620454503866b0ba616642e789e50ac6260a156c01b0806046c10fc15b017105a60d786930d22280c2c28a04825b06bc1858129036a24ec08183410ab6006c4fb812d0d261a3c5018ab3140d04b618581af025222043fe8103036a24ec09680050efa006c4fb80d505ca06940d881490d4a0cc43c1813f043e045c18789cb02d20d644fe4169861e1ff40da81af0aca156c28182ad02d2013c36483cd164a19542248b4b08ce069a2dac019049a16d408d430b83620c2c3db89d489a7134c1a747b98b8619823dbc55b06820d3c2ac85c30cc21ade2a983390c130bc42a8430b835e06c44c8830b036a24d4081856505ce18244e986b709520adc34781b1068e06941a081490fb618c42e785d304f226aa3a8c5c70cbd1d162b2834b0abd1ade1248251134a250c4e846098cc6040c304865d016e06c40da89350d6e27442cc89a500822c0400d8019139216244ce4041874206d41a0834b0366010401d82070ea11ade0d881b5126a06cc2c28583133a010400c8b008c13198c2b08553068e0ce4304843308d6170c32f46098cc606bc0d88991020602dc0d986090c1e18344d9810d01ce197c5b340b78aa60ce431f8435016d191e0d781b113e204ac4e145f7835e06c43db45a9835e06c40d98955025625620f7c0ab02b6045a08ac1290a0e281a081c1af036206cc4af812912ad02de2ad83410c7e0d3c0d781b1014e191c3dc89bf1542141c17989ef0a560c540d9896f036a25143468553034a15941a5855f153a16a412884050b4e28bc547810307d60fc404081ef0bee13440c386b7142a02dc08a818c83df12742538a9706ee2a22081c55b068218fc1a786470f7215941a5855f153a169c0da894504a216a433d81af13de06c44df8aa105e614ac18a81b312de1a340d283390f761d1412181d103de284c0ec8a6101ce0aac08141ef84a2006415981ee8e8b06d44a285650696157c54e8251036226fc17981b312de06bc4f788dd0ffa0694040823d0e8a1ae43588d8305e22e8a3ddc55b068218fc1a786470f722a3c0da89450aca) (ReplayFast.packedGroup 6 0x32f40688cdc8fdf2abc06080970229030614c848b05a60784060810c8fd731cc0688c64849709d438a824a87d30fa41f083508707121c1f483828287050c01e47e7804e00123f1c02714891f7e27783b48fb7011461247d9800e2c4c56e8526827b19d409e47cb8ef61f2a1cac477072a0e023ebc3e50cce0fda3e9c3b707660ebc56c82e102991f4623b83808f9f087436444a9809a12a23ddc44708451ede66a80cf1ac91eae66880cf1ab91e6e66880cd1a09067e18d819e8223044401d46e58dca03440678cba8f2b328c0678c888f070f543a081aa8ad3119c2b447758ef61d923b6cd5d01a234123b4c76901a2033c65b476999de0334661456986a615a46ec877b0b5a069c1d28a448ea3132c5374745990e033c64e46af8d5e321a393c77113e91bf66ec83728b5316a404e46eb83722992372ccd3019a341a36fcc47019e30b236dc53d033d1b2e61880d1188d1afe02286bb804e299235bc21d0b791abe0668c8c8d27111c153469184ba08ba347c4e9076d01ae1a9806a8cfb13bc1db466b83d60bbe51681be82cf0bbc0b3466986a61db2191c353004e012452242ab88ce009c1a9832282370a4c0f140ef81de03cc155811a8cbf0014323c7610efa0c42316c62d19d518c6535808e81c30444070462d819a32fa30cc0271b81184e1a98611804e15a2307c0271b7d167e338859e8c1b07bc1da84e507e50e5e0f883968c131b3c52445f78e4629222f6c4b1023d17a66c6874a8bc702ec003818d027f04fc01e45b58a96155c1f545ad88ce0dd22d4c09b064a067a2d1c467099616161e98dbc86e7119c1b9458380f201f428b8e1e8acf14d41db45638446084a2a3c52f1451099e130826700f915161db83b30a5a142c27a45438e4616f22a0c3f30765149e0d881b500f1149633b85de8a47189c290c0270f35141617e824a8a0707042d286710e3914066c387d1042113fe3b0837283130c5c18c818889f71c8c11886db037d13e61db871315a5048615e812089a70c940d144bd897a31d2268c6770bb912f61358c5a8953132c1d544a3840200fa24ec1b70d721c8c0f58755061a1872226c4650499112626d83b4880b0e4c23c8380872f1c840df43318a1214441da432f809a0012195cdd90ef60c42191cdab0ad2370c6ec831186ea0f3c393430f83d61d540e9830d842e29aa185c4e915521b2c1db42f3936a1082175c4cb009a3682173c77107550b4e2458380856f013435742b3899229ba156c22905a509b627a801684a30b841db424d86ae1aea122c04b0dd5087e1c4826c843306dc6d541f1836e1aaa0f7c407026104be2e2812e838f0d4c3b441c584be2b1a0a0c1410311069611b8ada831b002c543418786a625ca053c56f014d060e1ce86be830301345674105864204120bec3030ee905c62b8839682d315e41c0416388322af2054c31d0151058628a84bc80e3144c038415f8a320cba0aec4bf08be10fa0a4c1e103c607d40f983228287002401d80cd027f0b1c090413188120d92097c457087604b60038366825713ec2a584f8822f111c53741158aee0a640f1410388120eca05cc1d1035e06c41a58339010208cc1218984816f15dc2b640ad8cbe19742e38218815703a40738940814f18cc2c540018002369200bc1af0362054c00b8b6e810719ec3328922808308c404c40178aa60ce40568609015a173c05580830362005c0208133036a06bc098892f0e8a264c20282510d2606cc4a78847016e1ff40d283410ab6029c2b3830d069e265c27f82e70cd61fbc3f885730ae21e540a48ba717aa127425382b30556050a056c0ab010606c400b8041026606d40d78131125e1d144c9840504a21a4c0d9894f016e15841a383410ab615640568997014e13fc173830d017212a42b7846b132902ae04181b1002e010409981b5035e04c449787451326101412886930366253c05b8561068e0d042ad80ab0ab2265c27f82e7015a029c18680b9093a12a44c7899508d6182c2b640b9835e06cc0d8894f0ac2069426881870fe60aac15b867f131226542fc86e8815b156c1a08559089102ae04181b1002e010409981b5035e04c449787451326101412886930366253c05b81a50b9e02ac4cb84ff05ce19ac3f7879509461274254898d131e26542f5813f130e029c15785468157156c1a08e19069d020e00b8041026606c40d781310aa60ce428e8521131e029c2a886130c2e15b2020c017035e06c4020898b025e21d43fe8a448083020c2ad834109a606d40d88017025624cc3a289c1080a09440d78083014e1a3405585230b5202dc0d285f70cba13fc2cc89a10082191c15b84a9030e1e5433487d90c6101060da81b112660104580801b003226e42c4899a810706c400b812b0aca0d2c041855f1381020e00b812b036204544d380ab036a24cc29185a90aa60d042ad83390aa210d405c85f90b8e191c254810309fe27142ac85cf015a168c30b86190f9e26f44d78a1501da020a08ac0ab002e148c09585a90aa606c41a0855b06960ce42a884350bf2171c05c86470952040c27f89c50ab2173c05685a30c2e1eac30c87cf137a02044d78a1501da0632081c0170b5212a415b81b5036204ac49984050d26148c0d283410ab61e543ec862d0b9e156432f40b98aa60ce42a881b5036204ac499840504a21a4c29185a9035e))))) (q (q (q (ReplayFast.packedGroup 6 0xd543bb8b130a4e2cb402582eb175a0f5448d807b0772244c718491b80262c4a175cbb30a4e2cb402581af03660ac45dc82eb0212243422f898316dd0bae1588bb90eee2c4c5d98355019a17f45b783b905d5149e3bb8b130aa606d40d7855b15ce026431482b10d42001c066852709e624d23bbcbb306aa154c2ad80470eee03340678b4716de2ee427984cb002e0b344ad4777836a06bc3bb8b2d15ce1a8431447778eee12fc5d981af036625d45b7891b121925d63bb84bf1766154c0d7855b0366049c279891b92ea04223bbcbb3036a06bc0d9895916de261c5c88ae702122cb422f891b05622ee435487770ed60f5c410491b836606bc4c38b910212117c0da8ae7165a2ecc023891b1759261e4c38bb28c53154c2b283eb0c51261e0e8895916de0ce41a0801705be0b340238355068e06bc0d98b4712b6132c5dc879d090a261614e81069307132c4b940b9817226065b989619696056c58b493d941e24f400d896092ff1aac396497b966e25ce1ab897292eb117c15881b9175925ce49081a692df1234086495b9b961c1447c4955835e06c41a083390b9610c44aa801692b306bc0d8815092ab054416f44ff86a613fa4a7c35f08790e5e0f58396929b37d41364945808a1f8a49dc1eb03a524d61068016926715842a98347035e0ce40d9848d053a0432498c5731c3102e65cb8553036a06c42b2834b06722cc41f98243046602e449880851351249e1c6836692431f9c3be426d8aa609b227fc7e709fd0b9e3f382e687530d541dd89130751247e1dd88ee92370f5438843ed8aa615941f681af122225d453480e713f5245e1448bbe92230f6c4888bc6803b007c00e8926922b0dc43f3876092271dac47c47ad86ca0e143d64685835e1a144f345fd836a06c42fe491187a60f5c598490f87aa0dc2486c553035e06c42ad8151029e0b74278490786ae0d545ec49058d561c8209dc341069604ea480c3b911ff0d5c1754027804e28c2468c02711a11136013844c800b009c0024811804e2042159c02705651e0e01387828e1b009c38646f1804e1bc2380c0270e0119a60138668910f009c44342eb804e0baa197c027065d0ade01382b6822f009c08b45d9804e1762122c02704891b9e01386e691fb009c53748fb804e2b2a018c02700611be601386f88d3f009c34f469d804e1a7247cc0271b3d1a9e01386a68d73009c35c48f7804e36aa3cfc0270f3d1c4601387108067009c01948ef804e3692475cb13168e36545b7413d804e04f2364c0270d911aae01386aa91d312fc16680168003009c0004145858e0512472c4b7023d238e288845c8e7f14d424846838d061cfa0f1c8e303c60c9413e48e383c2095c0f148dd869a056422a834e824312dc09048db84c6032a0cec3210216067246bc5c50be923562ab817480db104c03685170799234e17f817488ab115445948d186ae1aaa466c29903c123261cc858e903f207c6a88cfb099e352a40fc81f099a132467c481f903e3402461c40b04b522fe28583af09ed22e628584f6825722e409544f59c1e13d245cc4f50a160eca36dc0990db602720b9c51902e5144e2898e1e9167171421e48b18b8a115c21d48a78ad60ed421e843f0a2212ac27c45098a1212ac2968350912f225c1b348a38e2638941db489985c20f0c1de83b6912f0da4170843c912b14d41f8429186ce0d94255829091230f141b2488384aa220a445c41704bd1f3e03983428ee715bc3b941b7836e1f3a42ec01110b91e0e1aa86b88373012c3c1406b837201aa443c3530d550cbe1aa832e8f5b0d4c3d648158ae22052370c6e10d851b060dc86c0872b15d41ca4247801e091a3d4c5c50f5110162b884048deb15c437a42d38aea0b4a01ec00b017600f2441c157064a090a440c17702ad21fe25f81568f9719cc06f411b8aee08f4574811b0f9521f62ba856c83b700440ed4877882a250a100c57304020782436c57310d92146103800d03991f2e3bf823d10a201d22d9c5b30f9521d624d8d6090e70f3c38447cb9b1a361c1b887cb03a521b6574823d046a1dfc10882db03fe2c1a2b4c0270ad1197e013865e849b009c12648698c561642432cd03019a333a42ec1cd039e07d41154851852e09040f14845804e119c1264841882220da002c69b0d62001241dc591106f09942af483388ca1082146c573051920b62e086330bdd02de2e080b68b0b119c264858482030f4c08043f586760fd2324c67b0c911d4601387508e8f11a43a348298096010c6224821899629ca064c26301910fbe29b83ee8e8f0a243a347cb83ca2842194c3290aa116ce2db85b28e8f13243a387cb034d09b619c855b06820b7c13640c18aea0334060481f8996353240dca3d041d1bc602481790de21a9a40ac3930c72162a09ec04902f204f435347738c66029c2c882650f1d0bce3a4846905e5022668580cd19ad00163b9874901120012378c6f101e520466d588058f921d1a400c2df002d1fee2e087fa8ffb33640668d0c8ff718cc2f942518cce0f9412884b48fe731943f98d0a82d70114610407f82d601fa30fc6330c3d1fe61c8855e8feb09f436e82d9041d0a363fa81f9039a0a340e542b9857200aa18ec31d0aa1076e0ed82270a4d1fbe574823d0281030606081150fde2abc29e8a228fe708cc3a447f18fe203340678d108fe3) (q (ReplayFast.packedGroup 6 0x39c04d809907ca083403c83cd01d3001c3e340e795ba179403281af036205440688007001615842a981b50aca0d2c03c861b0422157c48b8579071a1d3c2b6858b0c16124206ac06501a2149c5a6811315f9023e0478bad0173117c3a7408f80ca02e43bc8bad011e23a205cc0b90eee2eb205ccbad016a1d3c03280d112b210c407c40b580ca049c00585610aa60d1c0da81af03620d042b2855b06960ce40d984f1002e0b3405c848f01aa257c4ab892d01ce02044ac809b0132001c1bb820d086a25c403c896312fa100c13b8057062a14ac05a844116322c844a585070c99039e06a85530ab613c403281af0362039c599897b008e1f640a840e7836a06cc49681af12be154c2b2808507e225da06ac1b3036a002c2a985610172123c1238527168e044c57a40b98aa6156c278852700160d1c0d781b106820ce40d9897913fe273c0738a7505362d1c08980d514b62bd40fb827480cb154c1a0855b067203bc34280b9036206d408c80e9163e2dec022826d17a20d4c1f681af15ce0192074c1b1036a046409e813701721584005855304da125429381af036206cc4c08831108e03a442f4137826e09b40d881b5023204f44a28b16827b1aec0778341067217944004137836206d408c8553067202e407784330ac2002c13684950a4e0d1c0d78b7f16e60bac09b869915ce0a8c33a413784da1aec5b940ef817209b40da81b1053e046447580ef16e60bac09b864f0d1d04de14f80b901de09b45b982eb06a606c40da811911d6197c5bb40ef83aa06c40da829f023223ac05c85610016154c13684950a4e06bc4a68179129e03bc09b8961108d04de05c85610016154c1368495053e06c40da811911d625344a7866701df149c0bc83a30c7e06bc0d983530cd211b409b869f0efa1c4427f86f112ba1bb41e782870d1e0edc25f813d01de056c06b8421030103be17281af036a24e40d9895d0036129c29380ef0dee1d0c168494f836206d414f811911d602e41368bd106a60fb24a6c527036206d414f811911d602e41368b31167a0d4c23687e70e220f3c3478647166d25061ea8e3087db2c7c59e8b5102b604da14fc0b90ac2002c2a9826d092a0d1c19c81d5053e0fb2488c5cb086d199e1368b73130204dc598426d84da0054009833906821ddc16f84f3842a1e9c109426d86820ce413680170eee0b7a136c5530ab609b427b84f306df172c07c426d84da13a400580d3001109b619c834105be09b4333834b042a090c2bc836f001123ae0ea86988e0b18642d64181868e06d40d8834106960ce45ec8119129504e61e98180817302e44a0891110fa23ac5d68065836206d408c83410672075416f8017042612fc2f2821716262dbc005834706720a6c032815b168d01961a988f90e0a195c29381af036206cc09c806507720ecc1e7871101da254a475c8eb175921f62e4887c91d70d2c19c82430aa60d042b2836b07e608544b683b68173250413685c7036206d408c83391222154c2b2834b0ada07542ba83f30766090c1dc8211042e02e434c835311f2195c475494180160d1c19c8911053615842a9864504da07546fa8575091e0fb249ac007129d0fb61f68b2c922315dc049894c8d0b13dc40043ed9222154c2b283f10a4e06cc34283ed01da03a44b4493388820a9a474c9731771037608986a70ce60372344c00d1c8119d633d8688826f149c3538675026d1e262338710826f05e409b88e90f110b9e26482e6926311a44b9491b97961de45b9491786960ce433382428f1305e43c488f892272f0c1d581af036212fc264815101a22ee23bcc0d109d62562356c0d7106907560ea81b50366003c1d0803a83ab06d40d78ae703aa199c04c82310a4e1ab45c847778ae2002c2b085530e9e0ffc03484908d5b2ecc1ff8355122e1de2350c0470d5907561ff81d48c2b06d40d78ae700160d1c19c829a83ab2bd45d681b5035e2b9c00585610aa6125430a872d0a4e075448b8b908c9f0f3c38841d58a4e06d40d78ae7068e0ce400582a3177e06d40d9846d128225ac5c8801903a918560da81af1bb2185457083748c2b149c2368bbe8a4f002c5ac42eb80162d4c2368b7a82770114355400b836a06c4175800b175a0d4c09d80cd019e2dbc1368bb902322c4c022869f1b1a149c46783ff177d149e09d80cf019a09b400580070ac2156c1c2836708ba24c41ff8932827704ec2b0800b0aa6149c24681af036618541764527868e06bc19c81b3090a25546f8898485630d7c004413b835e06cc084408f8cce2b92005c2b1177206cc0d786a10212117c17580090a4e0f3c0058af50cce2cb41ab81b50362046400a8b130c9e029434f89731b7212fc04783b5046204ec10846a18a4e0f3c0058af505d6199c59682b117720d5c0da81b1019a2d1c5b780490d3e1a7408c8db90d8a2c4c052815b011e0c36186805e8a4f002c57a82eb0cce2cb41588bb906ae06d40d883b7076617941dc81191626029429380cd168e1a745b786c502b60182293c2eb07660024350835b15b1002e175800b042208c42b08553036a06bc0d881b30232091c0078b13175a002401c80cd019e07945b7826d008a149c5c8849b03b225ba293c35312fe074a005c1b50366002c5c3800d040e00e2005c2eb06820d2c0dd813b045e06d40d8800b00f50bae0da81b11766) (ReplayFast.packedGroup 6 0x1f662b8838d0b16205431a82c88fa719b41e647d1832a0da23e7c2130cba145436646c7871a1b1a346c4c9006501c603880088ca708741dd86f28a9309ac66a45298d1a14a42a441c9939a07220acc65302b10bfe17f87ce8f9b12b4207847d105a145407547c7802a0a323dfc54f0aba123a3dac355008e1f8a09bc013026d1e861e080ea8cab271c4488dcf081219523c5c3570a411c161ab87048ef3115c45940d587ba03523bbc43f087a1dd623d850f88a603aa03ec3c307820f8c0ca85750fa203aa03dc07b0a1e01f23a1c40f07991cfe2e284570d8617c42f784b901ed1cce00a89268be715ac2f946f7871203aa37ac409082e026a378c367014e104413646e18c220f6c3cb46dd87be0eca363c38106960dfa34dc3810e7e0dfa269c53d012e134a17cc4570b8a0d8449a836682eb131438b82f902e91a6634d87cc837312fc0dc4037806e160a079c28901e51a1e02588868d0b088419d80e88ceb12e4235458d8ae216443fc858c8cd3095c1a2833700e9199e29a829082e3003c37a875304de05c425585110a6a07bc075461f8ade187a210c9210841197e24483e306f91956136835909ca0ed2055c3a1001e1d4c05580088c9f0d544904423888e1dd4211464d8b9210f421d84d508e603aa318c4eb078a0f041e1844f01d6186c314c53d1359186e0ab815105f20d0a30cc4cf11dd030e13180c28c2b1a8c25245fd8d0e1fda0eacad902d2101c0ea45e5813210740504155843a140a038ca1709da02cc16e807102a908de109821105b20b5411b45b189de16c211bc23701d1148e29185dc8aff13a421e4565858e082a2b0c38d0eae1d3c202853507ba09b407583c306c1156e16f831904210d36129834c8aa717143df4547809a133c47d454188a614ac1b08377076a16d2295c7a108710b266dd86810592149e397874e8a1312b407541b5862e06d2283c2f709f30b6c07444e1873a0d9a263c04b11f5094e1828252898b1b8c50d431f881e03aa037c41300dd0ae62e4847d087d078617a831901d1077e00a857903be078401481cb063e0ae2253c44f01d5129633e84ef05ba02b2251cdcf05c21b5222dc3b301db03b41da444b878a04f221ac3530c32233a219c28908da03c220ec40d11b506660cc818f0807025c10a81ed05bd0fde20480ea87db33246668465199506861aa87e2833b06740d043e984d630a2084c579029a1d9c29780ea802f042408784b7002d0ef60c7810881e7360c6ee80f28757373c4e3844110e50db6607826b17e50d461cc8364869714d41b2840705210d1e21d8547087d0d062e28457001504de1b283c9026d0ce6255848c862b132447d400b8876002c44b42b980160ae2148c00b05210c2e00588a285d7002c27c42e58016229a170c00b0a110b46005889883c7002c0f142a380162172146c00b05190a7e00587f48537002c3e9428780160fa213ec00b061509b6005845a8293002c0a4424780161ed2115c00b0455087e00586dc8403002c17041f780161b820eac00b094901d60058074836b002c58341b3801615fa0d8c00b098906be005841c832b002c10f418180160fda0a0c00b028104f6005836c8057002c015413780161cca090c00b09c103de005844a81df002c1de40ed80162a8a075c00b06a103a6005827c81cf012c3f340d587820eca05ac00b06fa14241db40ab8402128c07b812080df01bc12f408f832a283203cc0c7098e2772032c18f0e5201460848017857a0492005c05100ca06d40d8801300f60ee408c81af002e278400585650aa61584068878b097e023c1a987e70ee202aa00bc065036206d40288119002601ec1dc800b120e1f9c3b880ab05ba005c25f83ab1765014602885650ab601e41e640ab801602d4032407980ca1de45dc807900a215942ad80ab079902d64898bb2815701940d781b1011e12fc0a880d1000e2c4c02883b90016049c0da81b30156246c123865515fa035459b80a50ffe1a7c36481b70c7a085c5c68dcd004102ae0d7808f097e2c4c02883b9001606d40d9835711f2195c6f483b7079e2eb4123865515ea2cb437980a5042e18c203cc3570a4e002c233865e80a3019403c8051011e12fc4ac80e90169014603c805106d602d425f80aa816b0ed43144079965a019402881af036201e405a808f097e054c16e80e709922f0a073c051177102d6032800b06aa1f9c3b083a3121a001c1ea86c680f30194005852700f20b743ef801717b212fc4b98467011d01e603c808f097e0ed45d9407980ca002c29381af03620d4c3f3877d00f212fc0a883b5000e2f64499836880f30dac2a985650a8201e2055c00b0a4e2ee423388e880f3149c5ec84670169014603287791766002c03280d112b212fc047835311f21dac1d6806512b212fc1e9808e801706bc0d880650bca054400585fd00f20ed4314861a8017002c2a98065035e06c42f2815101a2158403c848f02a6149c0da8ae50132083430a80e701da02ac0298051134603ac4cf40e795ca039c1e28b12815703b4005855300ca06bc0d885e502a203442b08079091e149c0da80ab036a06bc0d8892f00aa24da076c00b0aa601940d781b10bca0544068856100f2123c29381b5036603bc495892901da2492077c1b10366014c028895081cf18a403cc065035e06c42f28151000e054c0da85650ab6))) (q (ReplayFast.packedGroup 6 0x122c0b88c1b1252030c1aa835719ca32d40a2892a81eb155c2ae8476815303d4054891488ef11741284339904e1744415431d910a1744444408782f221e4403808710e109461c48361080e1d62054c5cb01f202a2065c0d501620f9425a8251016a14b427789c70baa1d7c06540f5815203d40bd80d5033d0c4e2438476833f15c41c6801c82f7035425780eb0a5a0baa07ac3c3089102a605485670b9603d426b817b0cb21454554417b81ea159c2e584d70aaa152c054835506ae0d4c6558453142e10f46878007019e1b641b48cdb092a313c28a85170bf2056c32e886f10c221ac0cf842502f6211a07ac5670b9602a407a87d50ace13a417a41f786d208041b340a981ea0d5c1a9853709e602a419c8d75091a0c4c249855506a60d5c2f88d2d06aa35bc0018dcf06ce0d84628800f077208746568c170d6e1c843458d950de6344463e84ef02e902a627985370152001c067842b092a12b41b340a989e614dc0548a1709da12ac22980eb0cda0c742a8832906661682054c27d09e614dc05484ab084e114c075866d03ee0ca432a41f786a60d546878cab09e6313c0b7815b10c204cc18e8854815309f41a983551a1e172c65580f51ae213cc21e800b09ae02a40fb80131a56313c0b7821d04d6056c427884b05fa1d0a32ac4ab08a603ac32a866d80260d461e483508cab0d4c1aa8d0f1956313c0b7861782b6211a1fbc7a108a621cc1fb83648acf0d5c1a98d5489e7185c6fa433b84a6156217ac35506a6354a162c8d911c2174446f4275819e12520aac38d05f103d62e1856d01ea185c29b833a81eb03d40aa835506a6115c00985670db21f041b383c9095a03ac23d8d5281eb05542e1865509e619640aa84570b86195427985ef0bea0b14296873f01ea0bd413a44f388ae19b4337866303ee056427947438f4e0852331c5530e860be232ac15509d216a62a982d105f105561aa835706a616a46b781550acf004c32a41558b8616a41aa835306ae35bc70c8c5102aa159c49282f10919159e1aa835306ae35bc3d0852d0acd05561a98357095a12bc25583610bde17cc2f883b90cc609a40aa8d2c8b53170c497855d095a12bc25585a9143217bc3e983608b5324bc50c85a906f238622d4c4ab095e12b42e185f10bde0edc0ac82151236084a065c5a90196282419b89b6925f24bc29a852d06aa0d5c1db8d5c925f24bc48a87a187861e82497c91511230ecc44883b4925b0ecc1da83dd064124ae08987fe80af24ac02b8059114124ae42b805b109524a61aa835718ae306c0528c84924b14b448ec5350761040e081836091c7242c06c80d71196234c43747678cf6056c4374699907e190442140f181e21a643024607896a142c05845d587ca197c1e085d506f910d6126870f0869175623c80ea8703184c1ed8a3e854715c43b382a307010c8626f83208ba722641db439385121d2448e860685470e4c07541f383e607d4074427383e607d4151827301d10a9e1538a5514ae174452c42a78ba60a9c55c45d38baa175c56642a78ba62aea11fc36711c60d9211cc3730e1e0a9a0d5c4650355078619884b301d500ae11c823f00560782490c04d0096307a149c355052505ce0af87df02e5191e2328646837322c43bc845f03712416390872d061d222e4828754806b00d4445491b860a1e9a0ecc2bb03b1245e4e383df08a1123e256848e88e70f4c0c344519b9e164c4e38331096609de1f380ea8493373c1e2842d0769028e2288473086d00be051802f188506362aa84b1031a09da029c0530492287a367ca490d9e1e1a48ac35706aa35722d5c2c70b551e0e26584cd1ac5039e073878286c70f2c1b14701808a1c02489ce010c5d07860f082128f77010c35346098c121eea47fc3bb11fd2436223824c908301340d04701843a1c023fbc0bb0fee0c6c04c483b86aa0134355429380961aaa0a4c2930291162e2c888410b15007641d858a803324f400e893f0032259219ec345067a08bc2ad82128643135407540ff864203fa483c50b077e13da0ecc25703b2082a475c215055a087a45fc299021d229e28685588ff70d4c48a46e186a61b82211c3570845186602686188d0b089434247f98ae20b22032c0cd00c902d61f280b4811f153c04746f5888e1fe2318c0d10c61187e2e0861e8aa7115c2a9457f8b9615fa1dec0cd077914fe29788be836b0aec0da415985f60562194c53f06510e0e2ba8382856f0d5415b46f18c6617042f783010ff5105e31285370c41032620b8035019110861ab84208d8f001c184c5710d8d029e1b2856f0de2029c319854f1075026e050809b0612229c5044683895e03aa184c6f514190b9e1e081c485c708743aa42cf86ae0eec02382e685170c24171828b0d060b3a474c40b07e111de23b80ea851f355c1478d1e87d331241f48c32916735642338d66914f104c1b243ed87da229c6a384671a9d229e234846d1a8915262a48c88863b14dc18e48a389ca0eda19dc33b0aa12266285852d01d51c361ab870c912f17c413a48918a5e136c1ee80ea8f1b1e3430941b38eee138c07541b1827a0f041e181b303620eda3a0c3d30e821d2a14bc4cb0dcd0a4e14b829301d121ce27483b090bb001c3338380902b10444a148018b9210fa3fcca8d0b7900de05d8227006d1fde05d86da8feb01bc46d841706c9) (q (ReplayFast.packedGroup 6 0x32bc5fa8c5d014a0ce2129cc5502b6345a0fec69910790766471884282a3021c3a740f1889e04b421c40c990be21bc2fd886681531994444408787820f0c00d80ef04020eda036c3c501a2186a02fc35319be344c0438c7e8037017c28884ab01d614dc1af866705c20ee401180a908be01b43ba8ad902e215c43408313091216442db86ef0c560edc1aa83571afe352c60d8d7d19ca0a240788605003603243e286410b3d01b602f8511095603ac29c835f0cce0b8401180a906aa0d5c1a981d9078a35bc6b982f9085611fc0a283491ae2336c01e866518f6240c444808502f220ac687806d02a1076602f851106be199c17083b7079904a617d834e80bf0ee4054835506ae0d4c2f8812d00be07641b38013149e1d5c3818c4f1956145c28a8d6f1a5635cc10e812908aa19946b841d9878607640fe832105d507f601184af0b2a096c4a1821083b3017c1ab83530eae355202fc5f106ae0d4c29a805f03b21e8425781fd033e34b20fec5350f420f14257802301520d5c1a98aab0b2a0de42b788151af231446bb83ef043a19ec45641d980be2452094c86b1212036c281405f8a6a04b42f880a900be0f0c28585170a2a1154148800f04f616d424185ed0187030c1aa8d331982300469884d71929030e1aa8d5f06aa3284135884f0d5a230202fc05f149e0d2a02fc53501d612bc0968023075e0b9455540238046017c06185350252074c0ec83c3075e1e8407784af025a0b9400e41d980be030c29a812903a6008c1b084ad01de0c842a041d38956143a094c0c30812101c1b080c3080e008c02f8427076901d603a821103da0cdc11740c3818612ac011805f0aba12b41db81f7086213ac251800f0be202a46f8833d04160cdc12b80748187008c06183c10ba5006e411801b11cd032620e88ec81870ecc011408b8b2e22a203ec47108f61e8403e847b08e21e841ee83770eea0d8203ec0d506420ec202fc0230ace035441b805f07660edc3ec889880bf008c2b380d5106e017c29a807d0fb2124203ec37701aa0c4c03e833106c1017e2b3805f004611e424483e50f420eca02fc35706a6094c064808b00be3512045c35306ae008c0d88c5103ca34b40de871b1b0e074c118821103da1a4202fc25306a60d5c0648c5118fa03940f2800303a202ac3e381fd182e030c69680a5037a0874405871b0e4208bc31e8db90d1614140f682f70042017c407823103b2205c157808b102604a414540c98046004c1e280a91436164c064828700f62472143c013078a13d41da42538046094c24585711b761584398425384ca161c3c787e082bf1e3c3c883b2804b14342f74023804615542ae84ad0956294c01184ab09c1008e129815f0aae114c0118481004a04b41b08837154a17143fc418d863a21ea012c38d0047094c0af84530aae152c011818d03ca0d541a98c1519b612542798c4f050e34ac0de871b0c7a1724229835506a632ac0128385025a2a941b0428786aa0d4c0548d73002a17c436185a10cca1f346b8415f82be0bd41438756828b0d541a9848719b5008e0af825301520d541a98483019e35cc0118457084e114c6b88349195619946d98c4f02ea343c0b785508047094c06780230aae36cc1aa835304a6120c0548d73028a0b1c6b883490cca20fc4848cab01ae036443588d3118d0b1e0af8253090a033c23f8483031a051405482ff0ef2005427b818f020e07642f2402386a606341aa8253090630540548d73019e11fc27980eb14f6005465580231ae217143bc8aa50a1a37dc1b0402386aa0d4c0f28c4f1a5606f438e86710e3618f410e866504d616941dc8361070a008c163825d045e0c142e842c780ae1464455418d828a057c163837f001e12b4255818c86ff057c0a282c704a60dfc3ba82f486ff1d7c17a42c7801e0e6c05f803a828b094c25882c706fe04940a2847f07910dfe16384b1024a094c1aa835306fe313c2ea875286ff120c0a2415f82be094c1bf842901f10dfe0af838d06fd0ce619c881c86ff057c129836108f607ec3ab415f8c2e1d4c0af42ff8b8a1f040058367077e033c3de415f8c2e0d541a9837f189e31ec0548d7304a6305406180a5103a057c41586651ae217142fa85ef19560b2c2c487ff06ce0d8406b82ff1005057e40e80a906aa0d4c0af88031956036c06b880f0ffe0b044f5461786aa0d4c1bf8c4f18f602a46b9825308ae114c6b883490cca175460a80c3014a20aa2eac3a1001e0d541a980a91ae6094c22b8d710cca32ac1b28207077234ac10e826b0a05174617e88c68b430d541a98c4f0b920da41b3800b1956103c1e680d10a2a145c687855182b621aa249c1790c2d121e1a98355182a35cc6b8866508a623941a4849319550c7e00984570f82121c18f8366879313cc1e483fa86c7004c229836289e7121c075437f86fe0bd226bc6650927044c41f448788a61b621bfc25308f60dfa20ec01b105d0dfe1c6813684a702a41aa835706a635fc6b781711836094c6be83ef0cf60dfc20e847780260c2220ec929018620ba1bfc38d11da05c436385711b660dfc20e83e1105e067c00d82cb1085094e1ab835506a635bc0b88c1b071a15c40548d7f0916339465a8145022611dc1bf83090ee60f8400a8d7b033e34bc332826b0c6e20fc129827f106911de1aa835306ae35bc1c68487026e) (ReplayFast.packedGroup 6 0x8c02e8c51115e0164426830311aa250c45a859702e622da02dc07504bd008e0118013000604c44e3402380060ed400c8003004611441f989c6804714bc1d94019800612d406a810f0032091c062401980060ecc3a7810f000603541ab80ef00ba008c12383770d02067c4618943059622bc40680191136016c5f6410f800609ba086c48b021d03be00180ef021904a619f82428233172432684df087904360868003076a0ecc08c840b06420e7404183608117000c04581290b3216744784129800623cc2cd89188233000c09e8003076a13541a9827b03b101d620683b280bb04a4001817f0f82058c099807504620ecc1da81ed0422298c26a83690106144c02e840d023205e40b0405d800604a40bf87c1026601741a9828e82ff06340bf805d0252058c099807500060d4c06c81d9851e05820c6c163025204360018457021a0d820bfc013026608c4108817985fa09fc1a2822e82c3000c0b0416380ba0bd20b0c8bd118a165c19d88c6826701741aa83530266354a0a2c3df04ed04ce001813c825301742b3408b800622ac04588a080bb01d406b868080af015c40c880300ba202a077c0c91259035e011874e80eb035c011874f00ea08c41aa835301de350c1198c7b0252102c20c809c825320dc06b40ef8006035c2c380f1144a0994011807506ae0d4c1d983b507f6102c29783610aca082c136808305760b046ba8c171a5a32b4085826b19ba044c41a40d780ea000c0998013001e00540b18129082a0d740a2816101ae05fc06c817901de137c295417f86ae0d4c60b8d2d1a8a0d4c1ab8c510462000c0f583b5112620240f68059092e21220bcc0750266003c0098163028a04a420a8161000603640b7c39d01d50586118835506a6350c1198c7b013a058404c4145871a04a60948757028a1e3a094c133001e004c0b1807504620d541a981291a8608cc63d809d0132102c0b0c53d07d504a6094878f01ad04a60018361026600540078013000e01d41a282610b7604a422b8453089e020c07582e5057211ac00e4133800604cc1b2414584c229aa099c38d0af6000c1b484b3082a01d41aa835706a604cc6b78d4308a603ac03483fb06aa0d4c1198c7b06ae35bc22b814502a3033c23f819b002d04ce0018369082a01d443b855f07f61ec4133812901060ed2094c35706a635146288c171a5a08740f5888e80eb01d41188afe80eb000c2c38a25046207fc1b2801300e9043600180d90f5203bc1d940f1800e0d9206dc45b06c9036626a85410761035e00183b28193113c1c5836080a30144087401b885a04b2001c00306aa0d4c00d8d528137033c00b401b8136101c1c6801b0e9d02a628884a6810b15ac2f980850bdd026e001835506a61d5c6a9408795a20eda041c44f0641017e0588533013500d60b0834f06021aca001c151000500a60ca837c80070f0c1e083c50106021c1dc83530ace26b434780c902de0edc12c84df0642113c01482cd042604cc64f800304e221bc0ec8923121612ec06c85f10252232a001c353193e000c33c803510d6190c68b8c5501520b5c6ca403586a6327c12980350c86141413c89090586035c41f403586a6094c321890901b6231a014c44f0d1e26b41a98029114a212c44f88ab0ab6141444e88d701b100a622783b709be1a3c4d6813301e2083417b82df066a0cdc18d831704f208bc2f882a900520e7c25d8035021a027c02f40f181e22152099c73f0b8a17d4094c33d0e2903c646c88e106a6036445d850504f609e415482c3058a20e406b8cae81b3036c2eb8cae810b0c041a7405f84ae017c1638339031a021415340c9842e0f141a981af18860d4c10e8d1e815321642d3886e81070f1407883e70a7a14ec2a6851b0a9605441d7808706ae0d4c041861b02de02a46288c7d195a34440ad884710de217c430817902fe04cc42a81290c7e0a2c17d855903fa17e406486010802179c429884f10b60afc06c8753024a20c20fec35706a60bfa094c15b108e2184099885510de0d5c1a98d790cf604a417540a9810e0ebc04182b10871020e1e280f107ce14f429d854d0a36152c0a883af080e021c1ab8353010631f40548127019a1fc42dc807904b235e415783590ea60d5c1a98cad182e047c0fe42af86a60d5c09387f1019a32b4003812d0286305c47281fd822607f2054c35706a632b46288d1102de056c423886f10be21840bc817f02662154054863f05160bec32885590ada0abc17fc46f0bfa19fa157c0070192179c2be83668517056c42f886f0cb20bac2e385c301921804374885281530d5c1a98d1102b621bc6bc867b04b20baa041c3c501e20f9c29e853b0a9605441d7808706a601b4067816f011a0a2c21787d50692020c6598caf18ba0abc054408381060d4c1638c431a060bae0ad835506ae211c437886110d605fc21242c786a6320c6118c6718fe056c332886a81070d4c0418c83058e308a145c16f06a6244421b83490b920a2c6418c2319020b1e62e876718cd0a2e1a9808318a632c468a849319c1020e1a9828b055e0b1c68b80831a250b1e1a98179185e1d9c67142af991605e4648428b86a62234423867b04a632ca046c4570b8a10da031c00306ae0d4c052808d0da21b140318217043a06bc696428782b632b2078c151010e0ebc3d08567073a03c212bc3531856)))) (q (q (ReplayFast.packedGroup 6 0x3b40b7c013078a05ba133c045003105be36e816e84cb00640228c4282df0ed4224836509ca05ba0d4c255035103b62c98013078a03b44e341d584a630220d4c24306661d0a0cdc3e3114505ce2d4808c823f2aa438983c300ea043609682d1086d041602480188203087413240c583d60b7c51d40a1808e23ea049c2890e921cac2b58dc30351016e17a8a48804b0ee41c280f08047008c012856f1a1615c46818d05050e37643a584651a0d009601185710ade15cc682805b0142024c67f8cf71a020f4c153828700621c8c6ec823108e632e40678025191a33f44fc85bc812702840118d050ae215bc0628d0b03aa09fc6c382870ede37641508da9083615ac1e984730e96117c21f84bf01260eb2062c5711a05028602d841b004615c42b785730ad634146748cf319e233b41e9828700623764118823308e61d2c6318cb70ed2117c1a3843b087e02840cd8a2880b7008c2b98cf50046016c2b78d0a80b734140118ceb0ae2016c68140c1916204343bc405b87a60a841438da91bb21dbc239874b06e2117c1c2812f0836323c68486e514921e740f584bf075a011c02d4093808e0c3c02dc6e502e500962b5845704c21de445883990afa009402d406987a60bfa011c09300d2341401180c11a1a32ec68385851a0503063a783090eae117c00983cf1a1a341c13380fc80471914011409380d2341408f80230532282c06080931a0e075c6868c650992131a011c11f00d2008c68280c518ca012c18540c5823e01a40118d0519d603146868d0b1a06040468340c594160a04682877f03ca08f4011841b1a1a342c68183d30586031415d8c8f08da09ac25f86e50ef23422011c0ab1a0a1d3c18487570a6a004c1f78d0d1a162fec618867b020a0c5411683f118ca05542c0840d014a008c4a441058efe282c1f088db020a2b9a034c11f09360c5c08f8d0500d2340c6858d0708ca21b41228c64862f0ffc08f8e190fde0c56164874f0eae102c44a431388ca0912086c45f097e1d02060c11505320304557810d0a7a289a185c6bb1a050c1618281a6860f11a451a43059b86022a0daca0b047a1dfc11a81b504210c0e0f8828685770aec15082cd1b52206a180c4c90dcd0bfe388873511f50bf622f817883ab033c0ea42fb8d0e184a175c2eb08e50bde1e9831485eb1c8c15342eb9b1a09fa051c5c90aaa153427b80a280b308cc02c4003843a000a08fc2eb023e34146fa82f1083634340118d09022e323a175c11f0c8a341a172c1c70e4d0b7e0ce872c8007000c44542d780061eea169c0030e150b1e001870081cf000c07340dd80060372162c00314cd04ee001813a804f000c013400580060012161c003102106de00181b68583000c2ec42bf80061d9210cc003043100c600180308577000c37c41f1800607c215cc0030d3d0ad6001869c8563000c47c42af80061a9a153c0030d710a8600185208517000c3cf42878006184213fc0030c1d09e600187e684ef000c364426580061c6201cc2090071095e35e85b2823f33d4685811f04ae341413c8d0d00061324681846504ee004c47b8dc304c909de264827684f334342648279002607bc49342798e9e117c13bc97304cf011c618426588ca1e34387841e84bf0ee41fd425799d6097c13283a104ad099600188f70cee1ae439182570ea611046848c8f04d629242ee81e510d1097e12f8d0684c3115c17c812f06c214b445c425797f6000c0f582571a1105561c6845702aa1d5c29f836084bf17142b642578d7217dc647411f823e342a106c003072d047e675820d04ae047c007814f1a05095e0b8811f9c32342408f8bfa84a7000c24e411f83d6047c647420d80d2341a0ffc67b07a619242d78597074d07f622f864f146907be22082b283ab000c3078d8d03a90766023888683ab340c2398cba833b000c355418d819e0a820bfc46502f3000c2f4860e82e72fec1968c3082c707ac07b4107820e0ad4085416183aa28920a7c465086904fe402875c82671bf430941318006176433283b90e72177a090c38d05a5047e223826b14921b3c177871f0bfe1342087c125021503de00186fe812715dc04940ef811a04bc3d4861f0a6203da06bc0030a4503260898432818b000c01884fb0d71030e28684f6812b1d2c1e987628117000c47b40758b960f3422b844f06161f5201dc13f0075018e220842080bb14b4341405b8a5a142202cc0030c39015e3cb8612804713242678d06802f067400b40198fc6000e001801905e9000e3ab80030046016c3d4805700320324137811f00b2150428684530d8609ec2ab8a9b0242030a02dc0590006008c229837706c1016600180230192035c3a7847b01d6102c34040578046120c3a74023922a006602b80590046083400c80ef06a60d5c02d825518a2000c1d983b5027a0f3c29788c3012a08bc181805d1a22137403a8007001e053c60b8177012e31f405280631056165c4124075800607bc07580091c2603c202ec05b003203bc1a9835700b2000c1d988c300ae0954011813d045e0c0c02e828718a10176001885710c6165c435405b80b2015c12a802300060c1409e822e80af03bc00c835306ae008c628805b00ae0c1c02c80030116230c1d940578006015a02dc0590046000c04a83b280b3084400183fb00ba008c02d880d000603bc1a983570032) (q (ReplayFast.packedGroup 6 0x941b840939aaa033c667403d8072005c01e8093015e119c2d180230e7a02cc118821703161d4c22083d30e1102be049803d00060ffc01c8017015e008c39e82310d8e327c6ac8d57088e0bca057c0e501e5024e01e800307fe00e4003809303520de4049c0930d8e2192049c4cb009a1b1c6ab8c9f04d6083419e403d87fe00e400280170b9e38640c680bf08ce168c01182dd0e7a02cc1188217012602bc1d0803d07a6312c0238788817f063400180fb1c320ffc01c80170286008c6ac82dd017e1cf20a1c0070285063600180fb07fe00e4003818d06f206a60a78088831b001c43281438ea211044808368823f0e141ae403987fe005c6b08003002e00e408f87ab1942357c13583ff03a21b1c6a9828908da19ac6ae827b031a302c526842b0ea5047e1ff8d610d8e354c2328d5f19421e1c3bd82be817f11a405f40398006005c01c8ca107fe03ec6a9811f18161eac6b0890502260b7a08fc01700721d4c22b8d5c8073005c001803903520ffc6058007120a37643bd8354817f08c404940398006001c002801707f61d4c1d0851108b200e406681430bc602fc1e640398352106c0018007000a005c01180bb01a60d5c01c811f04f106a600180170d8e354a0b7c3290cb5000e0018071002e29fc0b78a7f0166085c39e82310317062c12982a70a86303a0c5c2d317e505be05982170e7a08c42e780fb03aa0e5405787b3181902be3d9817f067100f647582090079000e00b802314fe02bc1b7816f06a6005c00140c9819233420b7cd53009a06744828c08815f29fc057801700463574026819d02dd047e0228c44823b099401140f3899601341ff80b9199e24c46ac40bb8742003c05340af802e008c057804d01720ddc05d40b9809a02e205dcdb311fe310a057c0170046000e6d98a7f188a302c022800280730ab405d8583044602bc08e8038815f0ab427c88ea800b001400b811f004606a40688c730352001400b811f004603340038c6118b631c459583090e7a31bc1ff823108ce31dc079839305120bcc0c587a50886111405783d10a51001600b811f004606a400280d10eda1b94149872d03571cf41ff82310575001600b811f004606a400381ab00961e6c18483ff045200146b041ab8d8e067439682790ec20334068873d07fe08c411482430356091445980888487333c3a48d5884530d5c6a941a9864a005c08f802303a206a41b581d70e7a02cc1bf823104aa12fc2768243064e08a46398c5b084605fc63a8c770b860d1a114c4bf098d06a61928017023e008c0e882dd0e7a02cc0d4837f04aa08a425f8243066a0c9c1bd8c6f03ae131a1bdc571065a03ec453820b0cb6171c2c686750e5e163c461837a872f0bf44eb437f85ba1cf444180b2864b005c08f802300e2005c638837f002e047c0118d5d0e7a02cc12a823105ba0dac31f81d10486075c192832702ae12fc6508423146e16fc6af8d61068f15bc1a3437f802e0dfc6ae43958f66302a1bfc017023e008c0e88d530ae2328470c82dd0e7a02cc6af82550486085c192887f0de90dde0e3837686f3013413c83778ee20d7e1e9882086bb110409643578efa1d840038355863a35821a9c04d00d10d1e319861f13b6188219ecc0907f60ee447742d187721e12132c04d0dd5066e1ed823304ad05be4828c0c823f041400b810d908231c205cc64f01721aa2054c04d00921f6a00bc01709d22a4c00b807584fa009e2e584e9023d005e03a816f002e009c0e8807505a2066c6774075804e005c0628cef04ce30d2013c02700ea01de27787df0cfa01dc0624075804e01d404bc4e90b9609f455483b70e260f9c054810c80eb099400b8d06804f009c03a83c5155101d600b8265004e07441688d06804f031413280171862341c013807500861fac13e4075802e01d46834027812e099400b8c311a0e32ec6818c6510fa009c39687f2812f0314132801701ca1b9413e8d0680ef0b7439e80b3012e01dc0a94073943601cc26242d18fbe0f1c27782dd0e7a1a8c2b1824281e31f7c2d880770165005e00b8029922e03b200bc0c5067a33ac062833d002e0ffc1888d0a802f0cf400b80291a05005e062833d1862031400b833d18ca010c13c83ff0c8e342a00bc017018b1f7c1e184ef0e7a02cc3518346802f005c078833d197630c46328043004e1cb406287f305a20e545fd40f1867a340a00bc33d1a06005c1db83b507c610143d0401781aa136c27280eb08f20e2c1be83af06c209bc07884b7002d0d2e021801880b307ac02c43479236129219ec41b033506a610a81a90425066e0cd891704ca099c61943118c261dec6ec846506210cee2b887d68337066c1328d2318d201241ff8d27038e191a0cdc2651a3e032e0cd817b01950b7e34b843284cb0b7c48b82df04ca0dac00983c50c1a271a16fc2df04ce0cec1a38007188e13a4554818306790d1e13e8c46867b0f0c0a283b68677099c13283ff1896191c39186b1061e2fa4007814e867330441788c0e80eb2b7c03a433798960cc61788c48854b37643bd831c80eb13a42e58aa900ea0a9218ec8330e1e233a03ac3c10a2213a403a430b8a6e1f5216fc019008a012461042bb8e92359a132c2bb04ca0b460cd80ca857709940bdc55d0aaa067c0bd874e81971e8444840298162139430383e5096a032c014426584ca) (ReplayFast.packedGroup 6 0x34a4691805f1a4233ac02680b480bf0f9405884b50a8a04ac1be83591b9e0d6c02f40df81be05c408340df820e03cc69480df024e1fbc68c8d23059e30cc6d980ff0c5a1d1c69340ff802607bc07f410b8db220b4378834e81e7041c0858d231a422ffc63480f31a32091c1198c3300860a741e7817b0591045629784f0822307540ab40f38af20354123814103020f8c08884d3022a12fc26e80eb071603cc0b4411587c603541da861b032a2172088c57903020f8c06a8111076a1374075838b08f205a2088c20908f21e82085c1071a4634841f280b1059212fc1c580f306f9041e02b8d1e81ff0d9c36986d907061bda06fcd231a520c0463440b583fa1d3a052c38f0ebe035405a409581aa1d5c2b08121080a062a043c047075101ce2e2801b00e5015e02b8041010e00f403c8023009a0f4c15182fe810f0104690807984fa0924013401b88ae05cc2b680d90206046403c801a80e702540434057814a015a005c5c900260344005844f00e62004271835109e501ce23e81d3026d015e03980570342012c6344069809609140ae88fa80af0f4c1d1804100ae008c0268069057623ec2678d35030e3312034c04d0746033c034405787a6018406f814308be015a06fcd191a52349c0838cbe817f31a40828cea80e701cc052c645008101ce0398d2106d601040368c69064633aa043c36b08ae17140b980a501b204b4081856d00f3137c11180ea80db13ac4d68a630e260fcc314806c80e7010403c8d211a52349c33d807319d602fc65f810708da0e4c1e78231138e085455f8087013d02fe0678db30d7e30ca039c0d100e626b465f83cf020d029622b85c50ef222c406c856d09be12542578084812b033c22b87791162036408184df08ea03aa03cc0611a3101de23286e080c315cc0da40418082001c69180611a420f4c05f846701fe16b43ad875d0ed6370c1af8c9300461a4c16e873d1a4a08c42e180950cf2198425f841f0e760e9a030cd23000a001c649862d00ee31a406d83db00920ee41e283c1186601e40ad82d70ff60ac433983850cae04b40308441014a037c0888bfe80ef245c085801700ee3462085cc330c5a01140a386eb1a310106020810b1a4236cc3da8c3282170ffc0788ceb002e0b4c68c40418082348a083c46d051204fc0c3403788da00da07fcd290b0a3482020c0411a52348426483d31b66028461940418082119c0ee82f11a4a2434649404183ba041c2b78cbf1a3229fc13f819b18d236cc08a819907be03fc0e2804104ad041e0ee8cbf0236041c0858c6883bb0c4469340ff879e0f6c08a8c68813b1ee43e74077922e01dc11e8211157e07b404c809d045e0f9c33480ff03b9051e11e8235157e026404e81470636100a000c4c900021cec47e4191838a048a092c5550a9a13c208acdb314fe04541db8545025615342998050822b0ecc1738122820f046c53f85770532045408385ab024a15341388ab6821729fc05b82991b660b6c22f88bf0216064416582710c450b6e1ed83750e221d740218dc3186e1e1c61342d394fe36cc1698c03186a325c022815b0562195c4368c6b07b60294186829c85a70c4435f8c3881e303c406242959be215cc14a85cc85930ecc1db84e70f410b0e1e9854680e701cc16142c591020242161c4eb031e186c531407389d601cc53142bf88ca09520e9c39903a50af624288008577363415c40699a420f4c47d8069099e34a215ac5c911f6057438842a3809a009214ec0a514ee0ae214ac55d073a18e400e426581a213ac3bc42638ade003c1d083fb0176162c31a823e84ab0f6c1198780829f001c0a742518efa0c72127c13b1a09090e1dc82c08233115c081811880ff004c1e5807e8453013446841d585aa290a0c2c57110da126c07d831482df0b5410740c78096011c610403b801e0e3c22c803b0826031a0aac21f042902ce16e873d01661e9c0c2866f02dd050e1de8729057a0a5414e407d90fa01f206ec15b01b900de14482c2801b003401b407d86de01f40ea857101c20e343a7822902aa050c21882f882ab0554114c07d03aa15c4070818b0ead088e25c8084841b2ffc5f98a49181d04a61088213063204a42ad420982d205341f1819483c7009c12741a387ba0e4456c416585120b12063c0c7068a098c4a381648297068c0a5833303c501f603e874e83ab15542a68471054506ce00a830883571b1415a411f889e0fda03ec07d023d040e1e08102806b145401a406d89d601b206cc3c301b106a60238920831b15dc46640038376000a0a1c0d10285047e43e8571023e0b2423d818c823f15c408f418d91d21d5a0c5c5710592067c3c7834508d5050e0d984d90eed04ce06884d908a9047e3a7875708ae11ec12883f081e7117c18240e187c21d6205fc3790c5901c622080e0807b034403840218226008201ccdb317d500be621832d181100162338133023e0932001c0390006005c01e83ff000a00bc01186e501a206ac6b3872d08da1e62017c039009a1aec002402584f21d843b88024800b00f401c8003000a005c01780230dca034405981ab1aaa328c10b872501f636a42de8d64805f0ffc093804d017e172c06780f9193e024c6ac828905720ad46c386c51b06276411881eb04220854604821705b61fdc01786da817f1b1c6aa40af8742178a012c3d313ea))) (q (q (ReplayFast.packedGroup 6 0x1d409e81af0772085c0418c49030206bc09e83c30d9a085c1dc841b023e34240c28d6d0f22031463a80cb04ee03661318c0e810701d406c8082818b06bc112813d020603143d0820505520e742ca40d9807a04f41dc81af042e060422382c101b234341ff844d1a15036601e813d077206bc10b82c103020f0c3668015030a0aac3fe8008810700f422381af042e04f41dc82c1189a113406c407580ea359401e8c49036204f40d783b902d2085c0c08d0880eb01d401e8c47027a06bc1e183b9042e1b341608d69050e04ec0c28d0680eb00f403a803d036204f40d783b902d2085c1608083050d06162778614830301140d58d9682d303442758631087103661ff8c4a807b076c01e80d90366354a01ec03d01b200546228d5d0dd601146828a1b01da334206cc7b501b206cc62140d9807a005400c804d008e30c46238a1b0ad230b205ec04d02d100f60ed807d007a354c03e80bc807b036401e818503020a1a0c2c0d9007a0a1c0ec81850dd5036603e80d908362bb406882870ede020c0c087b502721b2a0c2c04d186106061278c4481b3354c05ec7b51885020e626813b1a1901ee00a80bf071a08fa031cdcf089e018c06c83c5028a1b5404180bd00f504c6008813082f71efc247829082ef05d42aa80648133064c04c417385d20d0c1b4416b8cca149404540778cbe09b2013c0270682172c01380770afd05a61e982e507721eb20aec5c308ae0d043e08367019e009c1df840f0e060f343e9808d0aaa17bc319849482af00541a04155800e09f2091c1910826048a054c0a903523412062c21f018a084209bc171181504c611581ca8257141c0aa409d8a0e1a14272809c823f088410181c8821f19ec47a41038a9a0f9c16440ff808a1baa015c02b042101b6021806c81db09fc076808a81eb0eec30c40ed9b86363411c40cb9aae0afc6b540c7839a072c13482170261031610a822105b203a2060c047123d02fe2b780ca8037172400d40b980fa03d203fc55700fd02de0308d1c815b06ec00e406180c20072029c1ad00a502ae305874e80bb171422b81730ada040c06c8321010a12e402e812e803f115c085401d803a015c055801e80ef114c27481e30616047a036c279015900b61148286803f04ac03b80d100da007c00e83a306d6075c0168397016e030407080c6816f31e463a82870cca37643b783710d420e146108363097a09ec1a48a5880ef007c639806d003a0e8c1b581d7025601dc63c84c90b0a31840668db3018e23ea03bc06d003e00740bf83ff18ed01b600f8c71025600741b5806d003e31cc00e812b026e31e43c5827f00ee36a46c687c3079e02dc63b857701960b2205bc8cf01720e1431585730b22164c0f281bd184101de382827f18c23634066837508be119463b8577021d007e00e82fb003e007409580c5003e01dc00e40ad8ec2094203bc0b70032010c0568d5d00ee3582056c0ed188e0c44625401f803e0bec00e401f815a03fc09580bf1abe00741b5801e81ff04ac05f8c0a815b039c05640df89c21e82056c01d025602b407f8d651aba35a40768381188e0e1406f821d04860572087c2990f26032c08740ff815a0074095815706d603fc6af801f838600b41c082a70e4609ec00f40ff81da0e0430982a705560e1434587230ae6037c6f885cd01fe05741dc858b0c6e08dc10b82c10de631220aec3b506c2137422e40ff989a336407f81bc82af303437082a708ca119c3918c1117ee06340f2820c815b04ac00e80ad1aba1b84232887480d30f5403441418c6617142f786f111b9031606888b108be1b82056c0c50fbe0f1c33e84ef055a0b743518559015904de3ef83c5018904ae095801d0046319435d804301da30c2095c01d025604dc0a08c71009a0de46398147804a03020a0c137003a01cc63980b718ee119432383ab02d609e209bc10d01da12f41638c20803f0e14650857304d629240f2801f0b220b2c4b3407380f201ca095c323003b0074637812b003a03f663780ed0696310a078c6a113da194a06dc4571b9d018e1e28a62803b018c06d801d18e201f46398c790e9e1d5c23b845f079e031c07e406381e201f409b847701e220a41c6874f0eae117c29a81fb00c60d82078c0db003b068c2bc838d0e9e03c4176860b003904de0738d5c81e315e403e838d012a037c34d40e180260d0206dc0e101e2347c63780db0257039c6a940db98de001c07680db18860ee40db80ab181103c636380e181c203c40958d5481e303840788d5318de0504681873d05ba08c409b414198de0a5c6a940f181c231bc0788d0300920c0c68f413f8af2001c06a829b07c621740f087d0826f012c1588de90dce0f5c25f82c48257172c6f84121807a09f40114119807a319a08ac2870ef61dbc6a980070952132c168408787a6021a07fc1e5031901060208d2c81f716d408a408f8a5e023a06fc573052a032e2ae8635073a007205cc4650c0501462a58555091a014202fc05701be017a048c0cf0579017e05c8c691a46041c02f80cb1a420a5c373804b07ae33ac25f82b905ba1cf46dc8231012205dc363815681c3032c0c240b9820e017c3f78d19002e348469183a30ae203ec07c80b901c2171c18b87f904b61cf2079c00f0681017e02b805f01bf01f468f40bf80fa01b202fc10702e2037c05f810701be) (ReplayFast.packedGroup 6 0x1ee0188073807a017c00b8029185a01cc20d80150dca1524163407399123364669802705e2335202ec0a7047d00d6014803a803f2ffc0b88d1e8037090404c4015802a18fc2e2845700ba028400d812f116202343d180d10062017c01a807b120d006e039805d002a18fc2e28457003e006c2a5854f0a5a0be4018805f006a0f3403dcdf714b9007e00a863f095a11d400f82608037171400d8073010a017400a863f00fa125418f80eb019e29fc203877902ae241c091806100f631b469c81b9015a30f40788c06810b01f42aa8275154901ce02e845700fa1b0c04d405d807a171422b8073019e10ec070847f0142021402e86d70171021603985c508ae033c21d847508fe00f400a863f0266028c0758085073218ec1b082590173092c2fa40a383a201cc2e28457019e10ec23a847f0ef229fc01e813301d60e641b084110b16232431d820b04ba0cfc05188970be901ce00d845700fa1d4c05c84570ea6007c01e805f0036005431f807304c2008c1c280c3018a0b0c6b040c5950a11b40f582b71815030e1618cd0817300f402f80ab999e30246ac828902c5028e0ac8212803f006c2e2845700fa0344099826506821de421d852d092a15742568a528037115c00a863f003603440a0401b802a18fc00d8457014603bc416847d003e0172054c07d1aa5017600a863f04c20174061855280bb080428a8662802b00543e38060802b017400a807d1a9202a40398d388153017400a807d1a92171422b80a9000e004c3bc843b188212fc22f80470e8102a602e801500fa35241a080d11a0201340a3401580ba00540ed8066802b01f40ae801501370184054405d807a026c03e8d5b007a115c02e80ab002638a43e0836700460ee41c280b908be023425f8d63009a23ba05cc4ff009a358a055c2a7017201bc0628bef00e602ac60e40c58e460b8c62640b981e603440e38d0d008a01340398c58816b044c3e582ae8167011406e400d801a31b2058c1db04ce30fa015c015005502b61ed83d71a8502a6018807b80ae346a03bc10905c207da013c44700ed0076086802718ea02a400e8c6d01fe009c63a80db1841009e056801d00be009c1508da9024e316c03d85bc815b009c63c82a10c4e00f463681f9002a031a055c047028d02a601e8c6d02ae001c14640a583d20a0c1774027814a01f40138c7b10820462052c0a5003a02ac01383d3002a0a1c0bc8dd90ede117c1b889d7070a0d941dc89f503b602a2055cc71004f009c052c07518d9028603c805c813f076c030409782c20182013c027012e0072013c1550896009a008c0110df609cc0984017807a005a04ec03d00ad026e001805e812309ac08040878ae202e404387f9033e157c1a28526811f076c61d4083835e04f410b83b90301019e02f80318062019c08d80ac80cf024469c80671876011c018802d00fa34ec04780b51a81019e23b802d806234dc0488d3907a6019c69d837919ea00b461d80470142009417b8789097e35040418cc6805b019c69d80130ade37d46a0802d0011019e1e9809b00ce30ea04dc00b108233d2016c585005a1262048c03105e234f41538723193200a435b8c3a811f15d46fa408781aa03e4055819e80cf011c01282b4806306ec0308087006234e400c804708ee30ea018c1bb00c2021c69c8d370062331c0dd806105d634fa018c0e5037601840438d391a6e0f4c69f8c990062019c69d846506261cdc309890d18da12640478d3c80cf0f4c0dd80cf0242013417f403187a606ec0308d3f1a820864309827f00621f943b786870d7a08c409c86a118da07fc67a8c3b143612fc38380670dc501460668050811f1dbc1e98db314fe023c2e180b31076008a047c0510046207c53940878376018469f808f048e30ec0438095198d023e0dd80611a7e34dc04783111a75023e0dd80611a6e326469f807900e6350469e827b069a19ec135866507ea297a043c07d1a760a1c38681f1097e010c0588c6c80f7085c0944051831e01440ba808f09e101de135816a80eb000c037c03d00bd01b656284850122054404d818f145100f60ed8077013a00f4036807500f6021c03a803d193e32a46518ca700de119412a8c5a813b0bc403a407b835e088409e80150fda027404f406d80da01de03a803d01aa01ea01dc0d504de1d7c1c780a500ee00ea03dc0f90e6617840cf406d807a01d400a813d035e1fb41e18221044a03a404f806d09ca1a8a036c075007a06bc09e817d044a088400a87ed01d2027c0658217077201bc03680c5188501b603a803d010e0054178807b0302341c685806d18c9027e1e0826d01bd01ee03a85cf066e308462382bf189901be0d78225044200543f680e9027a0f0c1e0821f00f60854037831b013e0f9c0a2826d09c1032e273819705b2054a043c015004e017203dc689040e21443a983a1128601ea041c2dd0e2e0dfa015c7ed005501ee2f58594805700ac1108669039500ae0158225025500ae01581ce80eb01d403d81db010d01d60ed808300ea329409e83b9035e085c16083c30d9a01d46148ca9030a099c6474087810e01d4650408780ea1ed4614408380ea328464f8087185101d60ed803d00ea01ee08f815f00fa01ec3fc407580ea355c01e81af027a0f0c3668217077201d404182c11ab60614062c1811a05020e6218075807a)) (q (ReplayFast.packedGroup 6 0x9600d82a11b52022c33b800b005e17e401d800300fa02940df81c103ce00941428d5b175e2eac1788d57043619940b586a50bb612844894025854236a401d81c1042e006c280827e8017010400c8047005e17240bc845f004a110400d803d00820e8c153832f00460054017801b0076000c01e800b189231341f4816a805f006c01e80410032011c01d807d002a003c024828900aa0a3c335802e80ab0bac024cd6b1896016c00681eb1821010600b80410036000c6b180151942357c135805b02d607ac22087531815010e01b8c0a8083010404e801a8083005c054403f806e302201dc06f0035005e00b803f01fa00fc043801b007a017c1508da904fe361c18782f1048e00ec04a8c1117e205945fb403f802e006c01e805f0676009e01b80291811005e00b8015004e006c01e80570023006c0148010802f006c01e8057001e005c048801b04a6010200bc01b007a015c01f800f04d6006c00b825305420a2c0248da91bc619940b581c10882085c53683c50ea62fa201fc01b007a015c00d825318922a2c6074027801e006c01e8057002e106c01f80430622094c024802701b235aa024cc4d1516304a021c03f001e006c01e805704a60a846d486b7008300a4607403f807e006c01e831105561bac14380ff00860cac22f82f11a16335c0048c76807f00ac2e78311066d003e00d803d00be001c007803717e500e600d803d00be00de129801a806b0bd42de4001800201a2018c001022100be000802e805b000401c402b800236ca014c00114fd0096000843a803b000421e401b80ce0004576400d80020cb2004c0610285001e0008008800b01540b3400180f600340008007061200740008007001a03b400d8003000203940038309000a003420d8c09193e356c0f58027015603dc6ab82810049006e00383090052041a002c007061200a403d800d0ea61104002801b1a6e347c6a980030566356a002c00d00020014006841b0ea611040038309005201ec0008d371a3e005c64f8d5b049a009c23488b30176355a014c001001a01ec01e8007061203b469b401d800a34da00dc001000a003600e8645001a00f402f801b003a003403e8029002e000464f8ca9006e329a014c00d007a017c0068003007a0074068802300fa006c64f8ca1058632a2006c01d006200a4068807b193233d468c800d180a023c0008007008a02cc0ad8269016a073c22082170fd20602006c6bb01a233d40248045001a30ea014c0d100fa34dc68182870276027c621401d803a00ac691401d80f600f469d401b80560054068807d0376006c681828f058e0a1c621819d005201346a9401b806a001c0c1807d01a2005401681eb03ca06ec00080e5043219cc01f806b054603fc00e8041015e0fa400d4041800e2fa40318c0a807f34245fd826b003500d603e80d1002a00b401a803f00b6342201fc007030600540dd800101ca01ac00e82a101fe36a40df836d015e0fa201ac07d04a600b60dd8061005900ae0dd80611a76000c6b480010d8e355410c87c9021e359c1318010804b15bc363800101ca001c2e08633082e05ec312401b800e0e843a98071007d00461298c0c800300040678025002200ac05b807b0036033467d8745035e04f401482170772060461f402b80f60094363802c804b006c014803d0002033c00886e50f2a348c36f813b043a24140c0825f1819006e36380110002033c00d8025007a0102012c01b002201ec00080cd019e33ec05880b6803701ec00080cd0376008c00d8d39009a004403d8001019e1b1c0128d448037004400080cd019e06ec01186c7000e355405e87aa80231b1c00880310022006c03d8c991a3200ac69c81af027a00a410b83b9030230ea008c011007a015c00d8011005600d4650802901fe30a201ac003006a12fc2668783076a0f1407f8c4c806b000c08b814f01fe09fc47e8d8d088204b41c28371079e0cdc4e38d5f02163582015c01106f2006e008801b007a0004015805f0622006c0008089019a033c129826317f500ae01e80cd0045006e03d8498802300040668d0300f60454008803d193606bc11380831879004602f803100be041408a8017000e327c6378d5b122e1334621878b043a23f4362873b1b2d000601a8cd10002210465d400181a2334c01a8cd100220344093836b00021cf403a803100ae006c11e86af07fe00ac1f6890d1a79006e00882fb000e0a3462f400180220f4c06880070c2600046ec817f06e2339c1c280bf00b900466678073007a331c01a81df00fa034c008818905aa07ca008c17103be01f4069801b00ee07d42bc80070022152c03f822d029a052c0a9816d02e5004603b81df03ea025c1c4838b000e03ac03c81530022089411381728023001c0e7820f1532234c11d801080f314f429c814c80ef025c1c4838b000e383c03b401b83ea0694003823d00f207cc14f801b044e1fd203cc22502dd01ce02f8ccf00c205c4663825317ed00d60398079006a106c03e807b010a022c3f28cd90dca024c66b8cc70cca19ec324864b026a1baa042c035083600543db403580e601e40038cd919a6335c03d8cc7007a017c644802704a60a1c66a8bf7054a00d4667407b800e0a34030407980e601e400b8cc719a6335c09f8311199d01ce03d805f00e6331c2bb8073198e06940d782250291) (ReplayFast.packedGroup 5 0x19002e0004026804500563112000c00100760044003800d003600ec00180090016323c686800505e23422005c001000e006c01d80030026005c007802b0015003e00d803b0026005c0148081000e0034007827f054e00646c6863d0e4600546058bb519a207ac3aa8705108a0dcc01083f907b211142218052802b001c006801b00760a9c3918019000600242b48025008e336466a8c2d056611040854013800e0034009801703ae1c1400c8c6100963342009ce3d003600ec00b80131816016463840138036001c00680390059002e0c7802701f616d40184007800200ec00381710029001e00b81710076010c3da80090076006c0b880070026003c0018be9189a07ac26486090661002600480171ac2001c009800a80130024000801b007a00446914015806e3032004c017003600ec001800f002a00740068465003609fc14386eb1b1a1bb43bd8375034e0f3c0eb83a5004e03240044015803600ec01e8023005e006c143877b02e2000c1498033003e2fc451a8307000e117c5fb8013002900ce00d828b1bc60a1c3bd82a70e4609fc6c3800302c61b0449d8755008e08c410b820f059a00cc0158c4c806728d426486b4805f00dc09b40058dd60a9c39182870ef61a5413580351492045c22387af0f0e07a426080d701c611843178de7000900b600f868d17e1009e0008029005606442ab854f09e205d200ac00100ca04940bb400d804e00ea004c001001200a46064009802e00540068029182a2bec57c8009050d003600a817f0019007e01e8bff0006304a00ec03d004500360148001002a005c00e800d18322fac264804712622fe402880f517f90036027800d0059007601e8003003d00560148c1080171ed4625400988ca37643bd88cf06ea20cc0d3849f07f2147c27e83868003010407380090002005463a4009802a006c01e8041074600bc01180010016335400d801d0076000c02083a3007a00a403682fd001100be42080408003010400e801b007a0e8c08e802f0b9200ec00e800b0036000c02083a3054200dc0008da9004a00a40368bf0805f00ec00d801d0016010401e827f054236346d48025005200dc01787dd001100be00182870ede09fc6c68af318262bdc6088bf10066091448789410a3a130c23183fd070d00966448a4903d600a45fb401d803a171401d807d0036000c6ad8041074600f40128441005e008c07a861918860ee43a6402f807601f40058ccf006e38f4604401d802a00ec03e801b00820094220801d097e0304621800d007d00966ab80031ab600f4147816a8017009400d803d001600bc03e82f1051d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26908 : (runProg 6 (evenMask 217) (s26908,get4 s26908 0) p26908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 1 [57, 58, 60] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h50 h51 h54 h55 h57 h67 h69 h74 h85 h89 h98 h116 h117 h118 h119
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
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u114 := (R u116 (R u113 (R u98 Z2551 98) 113) 116)
  have u52 := (R u116 Z2628 116)
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s26908 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3977,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 Z1025 116),Z5302,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u48 Z2047 48),Z6798,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3018⟩,⟨⟨Z300,Z4235,Z300,Z300⟩,⟨Z1360,Z5702,Z1360,Z1360⟩,⟨Z2229,Z7143,Z2229,Z2229⟩,(R Z3258 u119 119)⟩,⟨⟨Z551,Z4641,Z551,Z551⟩,⟨(R u96 Z1558 96),Z6026,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),Z7422,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3441⟩,⟨⟨Z739,Z5056,Z739,Z739⟩,⟨(R (R Z1815 u67 67) u97 97),Z6348,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R u116 Z2664 116),Z3710⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4029,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1122 85),Z5487,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6890 u25 25) u89 89),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3047⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4335,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1410 u89 89),Z5745,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2254 48),(R (R (R Z7240 u25 25) u74 74) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3320⟩,⟨⟨(R Z614 u74 74),Z4729,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1604 96),Z6098,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2404 48),(R (R Z7514 u25 25) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3495⟩,⟨⟨Z774,Z5091,Z774,Z774⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6440,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,(R u54 (R (R Z2756 u50 50) u53 53) 54),Z3771⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4117,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1191,Z5576,Z1191,Z1191⟩,⟨Z2136,Z6970,Z2136,Z2136⟩,Z3108⟩,⟨⟨Z398,Z4443,Z398,Z398⟩,⟨(R u96 Z1450 96),Z5825,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2301,Z7312,Z2301,Z2301⟩,Z3352⟩,⟨⟨Z648,Z4843,Z648,Z648⟩,⟨(R u96 Z1650 96),Z6168,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),(R (R Z7587 u25 25) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3575⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5144,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u98 Z1951 98),(R (R Z6528 u25 25) u89 89),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u113 Z2921 113),Z3847⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4171,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1242 96),Z5658,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2191,(R (R Z7057 u25 25) u89 89),Z2191,Z2191⟩,(R Z3157 u117 117)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4547,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1519,Z5868,Z1519,Z1519⟩,⟨Z2333,Z7368,Z2333,Z2333⟩,Z3395⟩,⟨⟨Z679,Z4938,Z679,Z679⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6268,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2483 112),(R (R Z7710 u25 25) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3651⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5211,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z2010,Z6652,Z2010,Z2010⟩,Z2975,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3987,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R u116 Z1035 116),Z5306,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u112 Z2061 112),(R (R Z6830 u25 25) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3026⟩,⟨⟨Z314,Z4247,Z314,Z314⟩,⟨Z1380,Z5712,Z1380,Z1380⟩,⟨Z2233,(R (R (R Z7177 u25 25) u74 74) u89 89),Z2233,Z2233⟩,(R Z3262 u119 119)⟩,⟨⟨(R Z560 u67 67),Z4667,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1573 32),Z6038,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),(R (R Z7441 u25 25) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3451⟩,⟨⟨Z747,Z5061,Z747,Z747⟩,⟨(R u98 Z1845 98),(R (R Z6359 u25 25) u89 89),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u116 Z2674 116),Z3739⟩⟩,⟨⟨⟨Z179,Z4041,Z179,Z179⟩,⟨(R u85 Z1129 85),Z5526,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2112,(R (R (R Z6906 u25 25) u74 74) u89 89),Z2112,Z2112⟩,Z3051⟩,⟨⟨Z357,Z4355,Z357,Z357⟩,⟨(R u32 Z1414 32),Z5760,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2261 48),(R (R (R Z7247 u25 25) u74 74) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3324⟩,⟨⟨Z621,Z4739,Z621,Z621⟩,⟨(R u96 Z1608 96),Z6120,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2409 48),(R (R Z7521 u25 25) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3501⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5107,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1894 u53 53),Z6448,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u55 Z2796 55),Z3813⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4127,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1215 32),Z5585,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2158 u34 34),(R (R Z6989 u25 25) u89 89),(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨Z404,Z4465,Z404,Z404⟩,⟨(R u96 Z1457 96),Z5831,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2312,Z7323,Z2312,Z2312⟩,Z3375⟩,⟨⟨Z657,Z4897,Z657,Z657⟩,⟨(R u96 Z1654 96),(R (R (R Z6192 u25 25) u74 74) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),Z7604,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3613⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5152,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u98 Z1963 98),Z6572,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u113 Z2933 113),Z3855⟩⟩,⟨⟨⟨Z285,Z4181,Z285,Z285⟩,⟨Z1307,Z5681,Z1307,Z1307⟩,⟨Z2205,(R (R Z7084 u25 25) u89 89),Z2205,Z2205⟩,(R u54 Z3176 54)⟩,⟨⟨Z519,Z4581,Z519,Z519⟩,⟨(R u32 Z1530 32),Z5942,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2338,Z7398,Z2338,Z2338⟩,Z3417⟩,⟨⟨Z697,Z4994,Z697,Z697⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),Z6292,(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R Z7717 u25 25) u89 89),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3663⟩,⟨⟨Z991,Z5253,Z991,Z991⟩,⟨Z2021,(R (R Z6720 u25 25) u89 89),Z2021,Z2021⟩,Z2985,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4001,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5362,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2070 112),(R (R Z6837 u25 25) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3035⟩,⟨⟨(R Z326 u3 3),Z4269,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1394,Z5730,Z1394,Z1394⟩,⟨Z2238,(R Z7193 u74 74),Z2238,Z2238⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z565,Z4685,Z565,Z565⟩,⟨(R u32 Z1578 32),Z6050,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2385 112),Z7454,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3460⟩,⟨⟨Z763,Z5068,Z763,Z763⟩,⟨(R u116 Z1850 116),(R (R Z6406 u25 25) u89 89),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u116 (R Z2678 u114 114) 116),Z3760⟩⟩,⟨⟨⟨Z184,Z4051,Z184,Z184⟩,⟨Z1148,Z5540,Z1148,Z1148⟩,⟨Z2121,(R (R Z6935 u25 25) u89 89),Z2121,Z2121⟩,(R Z3078 u52 52)⟩,⟨⟨Z374,Z4389,Z374,Z374⟩,⟨(R u32 Z1426 32),Z5806,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2275 112),(R Z7263 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3328⟩,⟨⟨Z628,Z4754,Z628,Z628⟩,⟨(R u32 Z1642 32),Z6134,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),Z7543,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3510⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5132,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6500 u25 25) u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u55 (R (R Z2809 u51 51) u53 53) 55),Z3820⟩⟩,⟨⟨⟨Z249,Z4141,Z249,Z249⟩,⟨(R u32 Z1221 32),Z5603,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2165,Z7002,Z2165,Z2165⟩,Z3138⟩,⟨⟨(R u65 Z450 65),Z4501,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5849,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2316,(R (R Z7345 u25 25) u89 89),Z2316,Z2316⟩,Z3382⟩,⟨⟨(R Z666 u69 69),Z4906,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1658 96),(R Z6226 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),Z7617,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3617⟩,⟨⟨Z936,Z5183,Z936,Z936⟩,⟨Z1978,Z6594,Z1978,Z1978⟩,Z2958,Z3859⟩⟩,⟨⟨⟨Z290,Z4199,Z290,Z290⟩,⟨Z1348,Z5686,Z1348,Z1348⟩,⟨Z2217,(R (R Z7120 u25 25) u89 89),Z2217,Z2217⟩,(R Z3205 u118 118)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4607,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z5980,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2342,Z7409,Z2342,Z2342⟩,Z3427⟩,⟨⟨(R Z720 u74 74),Z5016,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z6308 u25 25) u89 89),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7773,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3670⟩,⟨⟨(R Z1015 u52 52),Z5265,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z2027 u119 119),(R (R Z6737 u25 25) u89 89),(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R Z2994 u114 114),Z3879⟩⟩⟩,⟨⟨⟨⟨Z158,Z4015,Z158,Z158⟩,⟨(R u54 Z1111 54),Z5417,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u112 Z2076 112),Z6855,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3043⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4301,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1406,Z5741,Z1406,Z1406⟩,⟨(R u48 Z2247 48),(R (R (R Z7216 u25 25) u74 74) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z590,Z4715,Z590,Z590⟩,⟨(R u96 Z1600 96),Z6070,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2390 112),(R (R Z7490 u25 25) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3488⟩,⟨⟨Z767,Z5072,Z767,Z767⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6416,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,(R u54 Z2749 54),Z3764⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4079,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u85 Z1177 85),Z5563,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2131 u97 97),Z6957,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u116 Z3092 116)⟩,⟨⟨Z379,Z4417,Z379,Z379⟩,⟨(R u96 Z1440 96),Z5820,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2285 112),Z7294,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3337⟩,⟨⟨(R Z640 u9 9),Z4778,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1646 96),Z6144,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),(R (R Z7580 u25 25) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3545⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5138,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1924,(R (R Z6506 u25 25) u89 89),Z1924,Z1924⟩,(R u55 (R u54 Z2844 54) 55),Z3824⟩⟩,⟨⟨⟨Z262,Z4159,Z262,Z262⟩,⟨(R u96 Z1235 96),Z5630,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u98 Z2176 98),Z7015,(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R Z3152 u117 117)⟩,⟨⟨Z475,Z4527,Z475,Z475⟩,⟨(R u85 Z1506 85),Z5859,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2328,(R (R Z7352 u25 25) u89 89),Z2328,Z2328⟩,Z3388⟩,⟨⟨Z671,Z4926,Z671,Z671⟩,⟨(R u98 Z1749 98),(R (R Z6250 u25 25) u89 89),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2479 112),(R (R Z7703 u25 25) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3644⟩,⟨⟨Z967,Z5189,Z967,Z967⟩,⟨(R u55 Z1994 55),Z6602,(R u55 Z1994 55),(R u55 Z1994 55)⟩,(R (R Z2967 u50 50) u57 57),Z3863⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4223,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5697,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2224,(R (R Z7127 u25 25) u89 89),Z2224,Z2224⟩,Z3211⟩,⟨⟨Z542,Z4625,Z542,Z542⟩,⟨(R u96 Z1548 96),Z5997,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2346,Z7415,Z2346,Z2346⟩,Z3433⟩,⟨⟨Z735,Z5042,Z735,Z735⟩,⟨Z1808,Z6324,Z1808,Z1808⟩,⟨(R u113 Z2617 113),Z7781,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3703⟩,⟨⟨(R u116 Z1019 116),Z5280,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u48 Z2035 48),Z6770,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2999,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3979,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u116 Z1028 116),Z5303,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u48 Z2048 48),Z6799,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z308,Z4241,Z308,Z308⟩,⟨Z1368,Z5704,Z1368,Z1368⟩,⟨Z2230,Z7144,Z2230,Z2230⟩,(R Z3259 u119 119)⟩,⟨⟨Z554,Z4643,Z554,Z554⟩,⟨(R u96 Z1559 96),Z6028,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),(R (R Z7435 u25 25) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3443⟩,⟨⟨Z740,Z5058,Z740,Z740⟩,⟨(R (R Z1817 u67 67) u97 97),Z6352,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R u116 Z2671 116),Z3715⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4031,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1124 85),Z5505,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6892,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3048⟩,⟨⟨Z353,Z4337,Z353,Z353⟩,⟨Z1411,Z5746,Z1411,Z1411⟩,⟨(R u48 Z2255 48),(R (R (R Z7241 u25 25) u74 74) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3321⟩,⟨⟨Z616,Z4731,Z616,Z616⟩,⟨(R u96 Z1605 96),Z6100,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2405 48),(R (R Z7515 u25 25) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3496⟩,⟨⟨Z775,Z5096,Z775,Z775⟩,⟨Z1871,Z6442,Z1871,Z1871⟩,(R u54 (R (R Z2757 u50 50) u53 53) 54),Z3773⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4119,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1199 u119 119),Z5577,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2140,(R (R Z6983 u25 25) u89 89),Z2140,Z2140⟩,Z3109⟩,⟨⟨Z400,Z4445,Z400,Z400⟩,⟨(R u96 Z1451 96),Z5826,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2303,Z7313,Z2303,Z2303⟩,Z3357⟩,⟨⟨Z650,Z4848,Z650,Z650⟩,⟨(R u96 Z1651 96),(R Z6176 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2461 48),Z7597,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3589⟩,⟨⟨Z920,Z5145,Z920,Z920⟩,⟨(R u98 Z1955 98),(R (R Z6530 u25 25) u89 89),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u113 Z2924 113),Z3852⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4175,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1244 96),Z5661,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2197,Z7068,Z2197,Z2197⟩,Z3158⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4549,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1520 32),Z5870,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2334,Z7369,Z2334,Z2334⟩,Z3397⟩,⟨⟨Z680,Z4961,Z680,Z680⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6282,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u112 Z2484 112),(R (R Z7711 u25 25) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3656⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5217,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z2014,Z6702,Z2014,Z2014⟩,Z2978,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3991,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1036,Z5309,Z1036,Z1036⟩,⟨(R u112 Z2064 112),(R (R Z6831 u25 25) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3028⟩,⟨⟨(R Z321 u3 3),Z4249,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R Z1381 u25 25),Z5720,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2235,(R Z7179 u74 74),Z2235,Z2235⟩,Z3264⟩,⟨⟨(R Z562 u67 67),Z4671,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1575 32),Z6040,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2376 112),(R (R Z7442 u25 25) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3452⟩,⟨⟨Z748,Z5062,Z748,Z748⟩,⟨(R u98 Z1846 98),(R (R Z6360 u25 25) u89 89),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u116 (R Z2675 u114 114) 116),Z3756⟩⟩,⟨⟨⟨Z180,Z4043,Z180,Z180⟩,⟨Z1133,Z5529,Z1133,Z1133⟩,⟨Z2113,(R Z6908 u74 74),Z2113,Z2113⟩,Z3052⟩,⟨⟨Z359,Z4363,Z359,Z359⟩,⟨(R u32 Z1419 32),Z5785,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),(R Z7257 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3325⟩,⟨⟨Z622,Z4745,Z622,Z622⟩,⟨(R u32 Z1628 32),(R (R Z6125 u25 25) u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2411 48),Z7531,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3503⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5122,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1896 u53 53),(R (R Z6497 u25 25) u89 89),(R Z1896 u53 53),(R Z1896 u53 53)⟩,(R u55 Z2797 55),Z3814⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4131,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1216 32),Z5586,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2159,(R (R Z6990 u25 25) u89 89),Z2159,Z2159⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨Z405,Z4467,Z405,Z405⟩,⟨(R u96 Z1458 96),Z5834,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2313,Z7325,Z2313,Z2313⟩,Z3376⟩,⟨⟨Z660,Z4900,Z660,Z660⟩,⟨(R u96 Z1655 96),(R Z6198 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),Z7605,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3614⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5160,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u98 Z1968 98),Z6574,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u113 Z2936 113),Z3856⟩⟩,⟨⟨⟨Z286,Z4183,Z286,Z286⟩,⟨Z1327,Z5682,Z1327,Z1327⟩,⟨Z2208,Z7088,Z2208,Z2208⟩,Z3181⟩,⟨⟨Z522,Z4585,Z522,Z522⟩,⟨(R u32 Z1531 32),Z5956,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2339,(R (R Z7400 u25 25) u89 89),Z2339,Z2339⟩,Z3418⟩,⟨⟨Z706,Z4996,Z706,Z706⟩,⟨Z1765,Z6298,Z1765,Z1765⟩,⟨(R u113 Z2512 113),(R (R Z7730 u25 25) u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3665⟩,⟨⟨Z992,Z5255,Z992,Z992⟩,⟨(R Z2024 u119 119),Z6722,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z2988,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4003,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5368,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2071 112),(R (R Z6838 u25 25) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3037⟩,⟨⟨Z334,Z4279,Z334,Z334⟩,⟨Z1395,Z5731,Z1395,Z1395⟩,⟨Z2239,(R (R (R Z7204 u25 25) u74 74) u89 89),Z2239,Z2239⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z567,Z4689,Z567,Z567⟩,⟨(R u32 Z1580 32),(R (R Z6058 u25 25) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2387 112),Z7458,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3462⟩,⟨⟨Z764,Z5069,Z764,Z764⟩,⟨(R u116 Z1852 116),(R (R Z6407 u25 25) u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u116 Z2679 116),Z3761⟩⟩,⟨⟨⟨Z185,Z4065,Z185,Z185⟩,⟨(R u55 Z1167 55),Z5541,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2122,(R (R Z6948 u25 25) u89 89),Z2122,Z2122⟩,(R u116 Z3080 116)⟩,⟨⟨Z375,Z4397,Z375,Z375⟩,⟨(R u32 Z1430 32),Z5813,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2279 112),(R Z7264 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3331⟩,⟨⟨Z634,Z4757,Z634,Z634⟩,⟨(R u96 Z1643 96),Z6138,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),Z7545,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3512⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5133,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z6502 u25 25) u89 89),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,(R u55 (R (R Z2810 u51 51) u53 53) 55),Z3821⟩⟩,⟨⟨⟨Z250,Z4143,Z250,Z250⟩,⟨Z1224,Z5624,Z1224,Z1224⟩,⟨(R u98 Z2167 98),Z7007,(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3141⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4505,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1492 u21 21) u25 25),Z5852,(R (R Z1492 u21 21) u25 25),(R (R Z1492 u21 21) u25 25)⟩,⟨Z2317,(R (R Z7346 u25 25) u89 89),Z2317,Z2317⟩,Z3384⟩,⟨⟨(R Z668 u69 69),Z4909,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6234,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2476 112),(R (R Z7697 u25 25) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3618⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5184,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u55 Z1989 55),Z6596,(R u55 Z1989 55),(R u55 Z1989 55)⟩,Z2959,Z3860⟩⟩,⟨⟨⟨Z291,Z4205,Z291,Z291⟩,⟨Z1351,Z5692,Z1351,Z1351⟩,⟨Z2218,(R (R Z7121 u25 25) u89 89),Z2218,Z2218⟩,(R Z3206 u118 118)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4615,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),(R (R Z5985 u25 25) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2343,Z7410,Z2343,Z2343⟩,Z3428⟩,⟨⟨Z721,Z5028,Z721,Z721⟩,⟨(R (R Z1789 u3 3) u51 51),Z6314,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7775,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3672⟩,⟨⟨Z1016,Z5266,Z1016,Z1016⟩,⟨(R Z2028 u119 119),(R (R (R Z6753 u25 25) u74 74) u89 89),(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R Z2996 u114 114),Z3880⟩⟩⟩,⟨⟨⟨⟨Z159,Z4017,Z159,Z159⟩,⟨(R u54 Z1113 54),Z5453,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z2083,Z6856,Z2083,Z2083⟩,Z3044⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4315,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1407 u89 89),Z5742,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2248 48),(R Z7218 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z591,Z4717,Z591,Z591⟩,⟨(R u96 Z1601 96),Z6074,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2401,Z7492,Z2401,Z2401⟩,Z3489⟩,⟨⟨Z768,Z5077,Z768,Z768⟩,⟨(R u98 Z1857 98),Z6420,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u54 Z2750 54),Z3765⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4089,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u85 Z1185 85),Z5564,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2133 u97 97),(R (R Z6960 u25 25) u89 89),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u116 Z3093 116)⟩,⟨⟨Z380,Z4427,Z380,Z380⟩,⟨(R u96 Z1444 96),Z5821,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),(R (R Z7296 u25 25) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3339⟩,⟨⟨(R Z643 u9 9),Z4779,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1647 96),Z6158,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2435 112),(R (R Z7581 u25 25) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3564⟩,⟨⟨Z883,Z5141,Z883,Z883⟩,⟨(R u54 Z1934 54),(R (R Z6508 u25 25) u89 89),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u116 Z2885 116),Z3825⟩⟩,⟨⟨⟨Z263,Z4163,Z263,Z263⟩,⟨(R u96 Z1236 96),Z5638,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u98 Z2179 98),(R (R (R Z7042 u25 25) u74 74) u89 89),(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R Z3153 u117 117)⟩,⟨⟨Z478,Z4529,Z478,Z478⟩,⟨(R u85 Z1507 85),Z5862,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2329,Z7362,Z2329,Z2329⟩,Z3392⟩,⟨⟨Z676,Z4929,Z676,Z676⟩,⟨(R u98 Z1751 98),(R (R Z6252 u25 25) u89 89),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u112 Z2480 112),(R (R Z7704 u25 25) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3645⟩,⟨⟨Z971,Z5191,Z971,Z971⟩,⟨(R u55 Z1996 55),Z6624,(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R (R Z2968 u50 50) u57 57),Z3864⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4227,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5699,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2226,Z7137,Z2226,Z2226⟩,(R u55 Z3222 55)⟩,⟨⟨Z545,Z4629,Z545,Z545⟩,⟨(R u96 Z1549 96),Z5999,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2347,Z7416,Z2347,Z2347⟩,Z3434⟩,⟨⟨Z736,Z5046,Z736,Z736⟩,⟨(R Z1812 u97 97),Z6342,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u116 Z2660 116),Z7800,(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3704⟩,⟨⟨Z1021,Z5286,Z1021,Z1021⟩,⟨(R u48 Z2039 48),(R (R Z6782 u25 25) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3005,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3981,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u116 Z1030 116),Z5304,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u48 Z2050 48),(R (R Z6807 u25 25) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z309,Z4243,Z309,Z309⟩,⟨Z1377,Z5706,Z1377,Z1377⟩,⟨Z2231,Z7145,Z2231,Z2231⟩,Z3260⟩,⟨⟨Z557,Z4645,Z557,Z557⟩,⟨(R u96 Z1560 96),Z6030,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2363 48),(R (R Z7436 u25 25) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3445⟩,⟨⟨Z741,Z5059,Z741,Z741⟩,⟨Z1818,(R (R Z6357 u25 25) u89 89),Z1818,Z1818⟩,(R u116 Z2672 116),Z3719⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4035,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1126 85),Z5508,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6893,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3049⟩,⟨⟨Z354,Z4343,Z354,Z354⟩,⟨(R Z1412 u89 89),Z5749,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2259 48),(R (R (R Z7245 u25 25) u74 74) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3322⟩,⟨⟨(R Z617 u74 74),Z4734,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1606 96),(R Z6102 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2407 48),(R (R Z7519 u25 25) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3498⟩,⟨⟨Z777,Z5097,Z777,Z777⟩,⟨Z1886,Z6444,Z1886,Z1886⟩,(R u54 (R (R Z2759 u50 50) u53 53) 54),Z3774⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4121,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1203 32),Z5580,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2143,(R (R Z6984 u25 25) u89 89),Z2143,Z2143⟩,Z3115⟩,⟨⟨Z401,Z4455,Z401,Z401⟩,⟨(R u96 Z1452 96),Z5827,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2306,Z7319,Z2306,Z2306⟩,Z3372⟩,⟨⟨Z651,Z4854,Z651,Z651⟩,⟨(R u96 Z1652 96),(R Z6184 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),Z7598,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3591⟩,⟨⟨Z921,Z5146,Z921,Z921⟩,⟨(R u98 Z1957 98),(R (R Z6532 u25 25) u89 89),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u113 Z2927 113),Z3853⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4177,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1245 96),Z5671,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2203,(R (R Z7071 u25 25) u89 89),Z2203,Z2203⟩,(R u54 Z3163 54)⟩,⟨⟨Z512,Z4557,Z512,Z512⟩,⟨(R u32 Z1522 32),Z5871,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2335,Z7370,Z2335,Z2335⟩,Z3399⟩,⟨⟨Z694,Z4969,Z694,Z694⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),Z6288,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨(R u112 Z2485 112),(R (R Z7715 u25 25) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3660⟩,⟨⟨Z989,Z5242,Z989,Z989⟩,⟨Z2016,Z6710,Z2016,Z2016⟩,Z2982,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3995,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1070 85),Z5311,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2065 112),(R (R Z6832 u25 25) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3031⟩,⟨⟨(R Z322 u3 3),Z4251,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R Z1384 u25 25),Z5726,(R Z1384 u25 25),(R Z1384 u25 25)⟩,⟨Z2236,(R Z7189 u74 74),Z2236,Z2236⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z563 u67 67),Z4677,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1576 32),Z6042,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2377 112),(R (R Z7443 u25 25) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3454⟩,⟨⟨Z749,Z5066,Z749,Z749⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6374,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,(R u116 (R Z2676 u114 114) 116),Z3758⟩⟩,⟨⟨⟨Z181,Z4045,Z181,Z181⟩,⟨Z1138,Z5531,Z1138,Z1138⟩,⟨Z2116,(R (R Z6921 u25 25) u89 89),Z2116,Z2116⟩,Z3075⟩,⟨⟨Z365,Z4367,Z365,Z365⟩,⟨(R u32 Z1420 32),Z5788,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2273 112),(R Z7258 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3326⟩,⟨⟨Z626,Z4746,Z626,Z626⟩,⟨(R u32 Z1629 32),(R (R Z6126 u25 25) u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2428 112),Z7532,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3505⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5126,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1897 u53 53),(R (R Z6498 u25 25) u89 89),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u55 Z2807 55),Z3816⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4135,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1218 32),Z5592,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2162 u34 34),(R (R Z6991 u25 25) u89 89),(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R u65 Z443 65),Z4481,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1466,Z5835,Z1466,Z1466⟩,⟨Z2314,Z7330,Z2314,Z2314⟩,Z3378⟩,⟨⟨Z663,Z4903,Z663,Z663⟩,⟨(R u96 Z1656 96),(R Z6206 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),Z7611,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3615⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5164,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R Z1974 u118 118),Z6576,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z2942 u89 89),Z3857⟩⟩,⟨⟨⟨Z288,Z4185,Z288,Z288⟩,⟨(R Z1329 u25 25),Z5684,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2209,(R (R Z7096 u25 25) u89 89),Z2209,Z2209⟩,Z3190⟩,⟨⟨Z531,Z4587,Z531,Z531⟩,⟨(R u32 Z1532 32),(R Z5964 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2340,Z7402,Z2340,Z2340⟩,Z3424⟩,⟨⟨Z707,Z5001,Z707,Z707⟩,⟨Z1770,Z6300,Z1770,Z1770⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R Z7731 u25 25) u89 89),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,Z3666⟩,⟨⟨Z1010,Z5257,Z1010,Z1010⟩,⟨Z2025,Z6724,Z2025,Z2025⟩,Z2991,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4005,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5389,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2073 112),Z6848,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3041⟩,⟨⟨Z336,Z4281,Z336,Z336⟩,⟨Z1403,Z5733,Z1403,Z1403⟩,⟨Z2240,(R Z7207 u74 74),Z2240,Z2240⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z573,Z4701,Z573,Z573⟩,⟨(R u32 Z1582 32),(R (R Z6060 u25 25) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2388 112),Z7459,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3465⟩,⟨⟨Z765,Z5070,Z765,Z765⟩,⟨Z1853,(R (R Z6408 u25 25) u89 89),Z1853,Z1853⟩,(R u116 (R Z2680 u114 114) 116),Z3762⟩⟩,⟨⟨⟨Z186,Z4071,Z186,Z186⟩,⟨(R u55 Z1168 55),Z5558,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z2128,Z6952,Z2128,Z2128⟩,(R u116 Z3086 116)⟩,⟨⟨Z377,Z4407,Z377,Z377⟩,⟨(R u32 Z1431 32),Z5815,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),(R Z7265 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3333⟩,⟨⟨Z638,Z4763,Z638,Z638⟩,⟨(R u96 Z1644 96),Z6140,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2432 112),Z7566,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3515⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5135,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z6503 u25 25) u89 89),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R u55 (R (R Z2813 u51 51) u53 53) 55),Z3822⟩⟩,⟨⟨⟨Z255,Z4147,Z255,Z255⟩,⟨(R u96 Z1229 96),Z5625,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2168,Z7008,Z2168,Z2168⟩,Z3147⟩,⟨⟨Z471,Z4509,Z471,Z471⟩,⟨(R u85 Z1500 85),Z5855,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2326,(R (R Z7350 u25 25) u89 89),Z2326,Z2326⟩,Z3385⟩,⟨⟨(R Z669 u69 69),Z4910,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6240,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2477 112),(R (R Z7698 u25 25) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3619⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5185,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1990,Z6598,Z1990,Z1990⟩,Z2962,Z3861⟩⟩,⟨⟨⟨Z292,Z4211,Z292,Z292⟩,⟨(R (R Z1354 u74 74) u89 89),Z5693,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2219,(R (R Z7125 u25 25) u89 89),Z2219,Z2219⟩,(R Z3208 u118 118)⟩,⟨⟨Z539,Z4617,Z539,Z539⟩,⟨(R u96 Z1546 96),(R (R Z5986 u25 25) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2344,(R (R Z7412 u25 25) u89 89),Z2344,Z2344⟩,Z3430⟩,⟨⟨(R Z723 u74 74),Z5030,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6320,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2615 113),Z7779,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3699⟩,⟨⟨Z1017,Z5267,Z1017,Z1017⟩,⟨(R Z2029 u119 119),(R Z6755 u74 74),(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R Z2997 u114 114),Z3881⟩⟩⟩,⟨⟨⟨⟨Z160,Z4023,Z160,Z160⟩,⟨(R u54 Z1114 54),Z5459,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2084,Z6862,Z2084,Z2084⟩,Z3045⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4319,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R Z1408 u89 89),Z5743,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2249 48),(R Z7220 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3317⟩,⟨⟨Z599,Z4719,Z599,Z599⟩,⟨(R u96 Z1602 96),Z6076,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2402 48),Z7494,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3491⟩,⟨⟨Z772,Z5083,Z772,Z772⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6424,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,(R u54 Z2754 54),Z3767⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4103,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u85 Z1186 85),Z5565,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2134 u97 97),Z6962,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3101⟩,⟨⟨Z383,Z4435,Z383,Z383⟩,⟨(R u96 Z1445 96),Z5823,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2287 112),Z7298,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3341⟩,⟨⟨(R Z644 u9 9),Z4785,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1648 96),Z6162,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2436 112),(R (R Z7585 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3572⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5142,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u54 Z1940 54),(R (R Z6524 u25 25) u89 89),(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R (R Z2890 u118 118) u119 119),Z3830⟩⟩,⟨⟨⟨Z267,Z4165,Z267,Z267⟩,⟨(R u96 Z1238 96),Z5649,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2185 u74 74),(R Z7044 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R Z3155 u117 117)⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4535,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u85 Z1512 85),Z5865,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2330,Z7363,Z2330,Z2330⟩,Z3393⟩,⟨⟨Z677,Z4931,Z677,Z677⟩,⟨(R u98 Z1753 98),Z6260,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u112 Z2481 112),(R (R Z7705 u25 25) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3647⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5192,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z2004,Z6628,Z2004,Z2004⟩,(R (R Z2970 u50 50) u57 57),Z3866⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4229,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5700,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2227,Z7138,Z2227,Z2227⟩,(R u55 Z3228 55)⟩,⟨⟨Z548,Z4633,Z548,Z548⟩,⟨(R u96 Z1556 96),Z6002,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),Z7420,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3436⟩,⟨⟨Z737,Z5050,Z737,Z737⟩,⟨(R (R Z1813 u67 67) u97 97),Z6344,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u116 Z2662 116),Z7801,(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3706⟩,⟨⟨(R u116 Z1022 116),Z5293,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u48 Z2041 48),Z6784,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3006,Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3983,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1031 116),Z5305,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u112 Z2058 112),Z6809,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z310,Z4245,Z310,Z310⟩,⟨Z1379,Z5707,Z1379,Z1379⟩,⟨Z2232,(R Z7175 u74 74),Z2232,Z2232⟩,(R Z3261 u119 119)⟩,⟨⟨(R Z559 u67 67),Z4665,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1561 96),(R Z6036 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2364 48),(R (R Z7437 u25 25) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3446⟩,⟨⟨Z743,Z5060,Z743,Z743⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z6358 u25 25) u89 89),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,(R u116 Z2673 116),Z3733⟩⟩,⟨⟨⟨Z178,Z4039,Z178,Z178⟩,⟨(R u85 Z1127 85),Z5524,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2110,(R Z6903 u74 74),Z2110,Z2110⟩,Z3050⟩,⟨⟨Z356,Z4345,Z356,Z356⟩,⟨Z1413,Z5751,Z1413,Z1413⟩,⟨(R u48 Z2260 48),(R (R (R Z7246 u25 25) u74 74) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3323⟩,⟨⟨Z618,Z4737,Z618,Z618⟩,⟨(R u96 Z1607 96),Z6110,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2408 48),(R (R Z7520 u25 25) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3500⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5104,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1892 u53 53),Z6446,(R Z1892 u53 53),(R Z1892 u53 53)⟩,(R u55 Z2795 55),Z3810⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4123,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1209 32),Z5583,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2146,(R (R Z6985 u25 25) u89 89),Z2146,Z2146⟩,Z3121⟩,⟨⟨Z403,Z4463,Z403,Z403⟩,⟨(R u96 Z1456 96),Z5830,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2310,(R (R Z7321 u25 25) u89 89),Z2310,Z2310⟩,Z3373⟩,⟨⟨Z656,Z4875,Z656,Z656⟩,⟨(R u96 Z1653 96),(R (R (R Z6190 u25 25) u74 74) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2467 48),Z7603,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3593⟩,⟨⟨Z923,Z5147,Z923,Z923⟩,⟨Z1959,Z6570,Z1959,Z1959⟩,(R u113 Z2930 113),Z3854⟩⟩,⟨⟨⟨Z284,Z4179,Z284,Z284⟩,⟨(R u96 Z1247 96),Z5679,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2204,Z7073,Z2204,Z2204⟩,(R u54 Z3167 54)⟩,⟨⟨Z518,Z4571,Z518,Z518⟩,⟨(R u32 Z1523 32),Z5872,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2336,Z7397,Z2336,Z2336⟩,Z3412⟩,⟨⟨Z695,Z4983,Z695,Z695⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),Z6290,(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,⟨(R u112 Z2487 112),(R (R Z7716 u25 25) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3661⟩,⟨⟨Z990,Z5250,Z990,Z990⟩,⟨Z2018,Z6712,Z2018,Z2018⟩,Z2984,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3999,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5330,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u112 Z2067 112),(R (R Z6836 u25 25) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3032⟩,⟨⟨(R Z323 u3 3),Z4255,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1385,Z5727,Z1385,Z1385⟩,⟨Z2237,(R (R (R Z7191 u25 25) u74 74) u89 89),Z2237,Z2237⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z564 u67 67),Z4681,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1577 32),Z6044,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2378 112),Z7453,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3456⟩,⟨⟨Z761,Z5067,Z761,Z761⟩,⟨(R u98 Z1848 98),(R (R Z6405 u25 25) u89 89),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u116 (R Z2677 u114 114) 116),Z3759⟩⟩,⟨⟨⟨Z182,Z4047,Z182,Z182⟩,⟨(R Z1147 u118 118),Z5537,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2119,Z6923,Z2119,Z2119⟩,(R Z3077 u52 52)⟩,⟨⟨Z366,Z4387,Z366,Z366⟩,⟨(R u32 Z1425 32),Z5801,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2274 112),(R Z7262 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3327⟩,⟨⟨Z627,Z4751,Z627,Z627⟩,⟨(R u32 Z1633 32),(R (R Z6128 u25 25) u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2429 112),Z7539,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3506⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5127,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1899,(R (R Z6499 u25 25) u89 89),Z1899,Z1899⟩,(R u55 (R (R Z2808 u51 51) u53 53) 55),Z3817⟩⟩,⟨⟨⟨Z247,Z4139,Z247,Z247⟩,⟨(R u32 Z1219 32),Z5597,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u98 Z2164 98),Z7001,(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R u65 Z447 65),Z4489,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5836,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2315,(R (R Z7344 u25 25) u89 89),Z2315,Z2315⟩,Z3380⟩,⟨⟨(R Z665 u69 69),Z4904,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1657 96),(R Z6224 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),Z7616,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3616⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5178,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1977,Z6592,Z1977,Z1977⟩,Z2946,Z3858⟩⟩,⟨⟨⟨Z289,Z4187,Z289,Z289⟩,⟨Z1333,Z5685,Z1333,Z1333⟩,⟨Z2215,(R (R Z7119 u25 25) u89 89),Z2215,Z2215⟩,Z3191⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4589,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z5968,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2341,Z7404,Z2341,Z2341⟩,Z3425⟩,⟨⟨(R Z719 u74 74),Z5007,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1786 u51 51),(R (R Z6306 u25 25) u89 89),(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7769,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3668⟩,⟨⟨(R Z1014 u52 52),Z5263,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z2026 u119 119),Z6730,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R Z2993 u114 114),Z3878⟩⟩⟩,⟨⟨⟨⟨Z141,Z4007,Z141,Z141⟩,⟨Z1095,Z5414,Z1095,Z1095⟩,⟨(R u112 Z2074 112),Z6849,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3042⟩,⟨⟨Z346,Z4289,Z346,Z346⟩,⟨Z1404,Z5738,Z1404,Z1404⟩,⟨Z2241,(R Z7208 u74 74),Z2241,Z2241⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z588,Z4705,Z588,Z588⟩,⟨(R u96 Z1599 96),Z6066,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2389 112),Z7460,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3467⟩,⟨⟨Z766,Z5071,Z766,Z766⟩,⟨(R u116 Z1854 116),Z6414,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u54 Z2748 54),Z3763⟩⟩,⟨⟨⟨Z187,Z4077,Z187,Z187⟩,⟨(R u85 Z1175 85),Z5560,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2130 u97 97),Z6956,(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u116 Z3087 116)⟩,⟨⟨Z378,Z4415,Z378,Z378⟩,⟨(R u32 Z1432 32),Z5816,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),Z7293,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3335⟩,⟨⟨(R Z639 u9 9),Z4769,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1645 96),Z6142,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2433 112),(R (R Z7579 u25 25) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3528⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5137,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6504 u25 25) u89 89),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z2840,Z3823⟩⟩,⟨⟨⟨Z261,Z4155,Z261,Z261⟩,⟨(R u96 Z1232 96),Z5629,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u98 Z2170 98),Z7009,(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3150⟩,⟨⟨Z472,Z4521,Z472,Z472⟩,⟨(R u85 Z1501 85),Z5856,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2327,(R (R Z7351 u25 25) u89 89),Z2327,Z2327⟩,Z3386⟩,⟨⟨(R Z670 u69 69),Z4916,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6244,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2478 112),(R (R Z7702 u25 25) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3620⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5186,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u55 Z1993 55),Z6600,(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z2965,Z3862⟩⟩,⟨⟨⟨Z293,Z4221,Z293,Z293⟩,⟨(R Z1355 u89 89),Z5694,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2223,(R (R Z7126 u25 25) u89 89),Z2223,Z2223⟩,(R Z3210 u118 118)⟩,⟨⟨Z541,Z4619,Z541,Z541⟩,⟨(R u96 Z1547 96),(R (R Z5987 u25 25) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2345,Z7414,Z2345,Z2345⟩,Z3432⟩,⟨⟨Z724,Z5031,Z724,Z724⟩,⟨Z1796,Z6322,Z1796,Z1796⟩,⟨(R u113 Z2616 113),Z7780,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3701⟩,⟨⟨Z1018,Z5272,Z1018,Z1018⟩,⟨Z2030,(R (R Z6768 u25 25) u89 89),Z2030,Z2030⟩,(R Z2998 u114 114),Z3883⟩⟩⟩,⟨⟨⟨⟨Z161,Z4025,Z161,Z161⟩,⟨(R Z1116 u21 21),Z5480,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z2105 u9 9),Z6886,(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z3046⟩,⟨⟨(R Z350 u69 69),Z4327,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1409 u89 89),Z5744,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2253 48),(R (R (R Z7239 u25 25) u74 74) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3319⟩,⟨⟨(R Z613 u74 74),Z4725,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1603 96),Z6094,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2403 48),(R (R Z7513 u25 25) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3493⟩,⟨⟨Z773,Z5090,Z773,Z773⟩,⟨(R u98 Z1859 98),Z6438,(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R u54 (R (R Z2755 u50 50) u53 53) 54),Z3769⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4115,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u85 Z1188 85),Z5574,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2135 u97 97),Z6964,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3105⟩,⟨⟨Z386,Z4437,Z386,Z386⟩,⟨(R u96 Z1446 96),Z5824,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,(R (R Z7309 u25 25) u89 89),Z2295,Z2295⟩,Z3351⟩,⟨⟨Z645,Z4816,Z645,Z645⟩,⟨(R u96 Z1649 96),Z6164,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2437 112),(R (R Z7586 u25 25) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3574⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5143,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R Z1946 u34 34),(R (R Z6526 u25 25) u89 89),(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z2920,Z3842⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4167,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 Z1241 96),Z5652,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2189,Z7055,Z2189,Z2189⟩,(R Z3156 u117 117)⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4543,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R Z1515 u89 89),Z5867,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2332,Z7367,Z2332,Z2332⟩,Z3394⟩,⟨⟨Z678,Z4932,Z678,Z678⟩,⟨(R u98 Z1756 98),Z6264,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u112 Z2482 112),(R (R Z7709 u25 25) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3649⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5203,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z2007,Z6648,Z2007,Z2007⟩,(R (R Z2971 u50 50) u57 57),Z3867⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4233,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1359 u74 74),Z5701,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2228,Z7142,Z2228,Z2228⟩,Z3234⟩,⟨⟨Z550,Z4637,Z550,Z550⟩,⟨(R u96 Z1557 96),Z6020,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2351 48),Z7421,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3437⟩,⟨⟨Z738,Z5053,Z738,Z738⟩,⟨(R (R Z1814 u67 67) u97 97),Z6346,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u116 Z2663 116),Z7802,(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3708⟩,⟨⟨(R u116 Z1024 116),Z5298,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u48 Z2044 48),(R (R Z6795 u25 25) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3009,Z3975⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26908 ok26908)
