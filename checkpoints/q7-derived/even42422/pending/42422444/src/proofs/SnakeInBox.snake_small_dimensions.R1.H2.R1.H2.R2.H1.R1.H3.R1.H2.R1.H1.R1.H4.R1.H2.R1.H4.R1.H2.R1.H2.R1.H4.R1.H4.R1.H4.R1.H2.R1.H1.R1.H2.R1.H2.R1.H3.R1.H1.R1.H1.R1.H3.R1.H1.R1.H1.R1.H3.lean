import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s21164 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 8707556834106585333772) (lf 2113542) (lf 2113542)) (node (lf 168228903354419) (lf 7748542322750639390746) (lf 168228903354419) (lf 168228903354419)) (lf 2072795) (lf 734170311808974864)) (node (node (lf 9961593105864873598982) (lf 9076536752677232869390) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12617998490) (lf 909835981346619430) (lf 12617998490) (lf 12617998490)) (lf 1657395039200477232) (lf 954870334929666092)) (node (node (lf 50029859676187) (lf 3355754516) (lf 50029859676187) (lf 50029859676187)) (node (lf 4899528711) (lf 9076707920249398837318) (lf 4899528711) (lf 4899528711)) (lf 3482023) (lf 1080981571400237142)) (node (node (lf 10920724719606218129416) (lf 1062931982679588886) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5436416017) (lf 3408193) (lf 7305586267904576503816))) (node (node (node (lf 1543626759) (lf 1107962482066243596) (lf 1543626759) (lf 1543626759)) (node (lf 134702859460773) (lf 11006165028) (lf 134702859460773) (lf 134702859460773)) (lf 1990891) (lf 878300893584719896)) (node (node (lf 82209907429036952849055752) (lf 9529868302) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058221) (lf 15838576678) (lf 12685058221) (lf 12685058221)) (lf 1135043461982863540) (lf 837768497676632116)) (node (node (lf 10478020867438799962124) (lf 409620) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 110514274869385) (lf 9076861049233799479378) (lf 110514274869385) (lf 110514274869385)) (lf 3293461) (lf 8043618184630142189620)) (node (node (lf 3288702989) (lf 7453376400973216923670) (lf 3288702989) (lf 3288702989)) (lf 64327135158341) (lf 3260747) (lf 9002749773083725561864))) (node (node (node (lf 92919001391241) (lf 8707773006888699510796) (lf 92919001391241) (lf 92919001391241)) (node (lf 135802102669463) (lf 7748524313849688014884) (lf 135802102669463) (lf 135802102669463)) (lf 16644636840) (lf 900809546141335580)) (node (node (lf 1243039680132513813) (lf 693636807732150292) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 17114325179) (lf 945866977925742642) (lf 17114325179) (lf 17114325179)) (lf 13872528070710259286072) (lf 954863187500105782)) (node (node (lf 104464276177038) (lf 1062964968028782612) (lf 104464276177038) (lf 104464276177038)) (lf 59928551710789) (lf 3359007) (lf 945863679390810145)) (node (node (lf 1062946280693858444) (lf 738675004639838234) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 65426781003799) (lf 3375457) (lf 107761266884616))) (node (node (node (lf 1207006484530167821) (lf 1098956382188765198) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416639129) (lf 135250937036836) (lf 12416639129) (lf 12416639129)) (lf 1080994218401956012) (lf 774711505823563816)) (node (node (lf 963857191877664914) (lf 909811792090447892) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1630403) (lf 9076689904751377694788) (lf 1630403) (lf 1630403)) (lf 17114783935) (lf 954873083104755784)) (node (node (lf 30239724216359) (lf 9076491721079005593622) (lf 30239724216359) (lf 30239724216359)) (lf 1695823) (lf 3326251) (lf 7453124191697502322696)) (node (node (lf 7583703087) (lf 882790193923768346) (lf 7583703087) (lf 7583703087)) (lf 5973401625) (lf 3424633) (lf 7305550241306580729868)))) (node (node (node (node (lf 1597587) (lf 7231862344203410636812) (lf 1597587) (lf 1597587)) (node (lf 31339638579221) (lf 115459056353306) (lf 31339638579221) (lf 31339638579221)) (lf 1745053) (lf 810737552788455440)) (node (node (lf 113811198828687) (lf 909805195020779534) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094124077) (lf 13288128550) (lf 4094124077) (lf 4094124077)) (lf 16577896691) (lf 1080958479508570156)) (node (node (lf 1270064576834273307) (lf 115454224154644) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 118211393167559) (lf 9076743949046417866822) (lf 118211393167559) (lf 118211393167559)) (lf 3178765) (lf 1117012567442522202)) (node (node (lf 12416524453) (lf 891795194289471510) (lf 12416524453) (lf 12416524453)) (lf 185823237144659) (lf 3522881) (lf 82472499068936))) (node (node (node (lf 4764917767) (lf 909804095509250060) (lf 4764917767) (lf 4764917767)) (node (lf 134152768102564) (lf 945846087204618276) (lf 134152768102564) (lf 134152768102564)) (lf 1990819) (lf 954852741401444376)) (node (node (lf 96766755176584) (lf 7453376396575170412558) (lf 96766755176584) (lf 96766755176584)) (node (lf 16980091053) (lf 909834881834975282) (lf 16980091053) (lf 16980091053)) (lf 69827109511223) (lf 954862087988478004)) (node (node (lf 12684861581) (lf 1062957271447273492) (lf 12684861581) (lf 12684861581)) (node (lf 1663051) (lf 134156257230956) (lf 1663051) (lf 1663051)) (lf 3375385) (lf 134148203487252)) (node (node (lf 7315234829) (lf 7748542320551616135190) (lf 7315234829) (lf 7315234829)) (lf 64327135043605) (lf 3457357) (lf 891787497707978760))) (node (node (node (lf 756688309946753156) (lf 9002956940865608237068) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 135252279746710) (lf 8707773020082839044132) (lf 135252279746710) (lf 135252279746710)) (lf 1941613) (lf 981874339434151964)) (node (node (lf 30238247673863) (lf 891795194289242132) (lf 30238247673863) (lf 30238247673863)) (node (lf 12819226783) (lf 13556596786) (lf 12819226783) (lf 12819226783)) (lf 16712114361) (lf 981891933365026870)) (node (node (lf 270353) (lf 1099008059235991572) (lf 270353) (lf 270353)) (lf 59928551661581) (lf 3260709) (lf 1098993765584617505)) (node (node (lf 3288719399) (lf 8707601877799440515098) (lf 3288719399) (lf 3288719399)) (lf 103367511432038939215052822) (lf 3309933) (lf 108860778528776))) (node (node (node (lf 774704907479523460) (lf 7453160223793056235534) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16711622837) (lf 115454224252966) (lf 16711622837) (lf 16711622837)) (lf 17114734799) (lf 954855490918711336)) (node (node (lf 13745439023113) (lf 1107970178647539732) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412161093) (lf 9002920942854914785348) (lf 46734412161093) (lf 46734412161093)) (lf 1056889) (lf 1135019267223158860)) (node (node (lf 2751782919) (lf 7305649325995941199894) (lf 2751782919) (lf 2751782919)) (lf 13893198023) (lf 3457327) (lf 675614712372822024)) (node (node (lf 11879702701) (lf 1098962979258777626) (lf 11879702701) (lf 11879702701)) (lf 8120901705) (lf 3187075) (lf 76969169551372)))) (node (node (node (node (lf 13221568645) (lf 8707601870102859120652) (lf 13221568645) (lf 13221568645)) (node (lf 29140480991253) (lf 90163309232164) (lf 29140480991253) (lf 29140480991253)) (lf 1135026967093543068) (lf 954870333050617872)) (node (node (lf 113261375897743) (lf 9529769998) (lf 113261375897743) (lf 113261375897743)) (node (lf 8389107765) (lf 1107996566926999590) (lf 8389107765) (lf 8389107765)) (lf 68727597867093) (lf 837765199141748782)) (node (node (lf 981871590655615122) (lf 311316) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 117661570228418) (lf 135253218738246) (lf 117661570228418) (lf 117661570228418)) (lf 3244303) (lf 6862900447727854010392)) (node (node (lf 828759099802157192) (lf 1107967979624480790) (lf 828759099802157192) (lf 828759099802157192)) (lf 133605361377491) (lf 3293509) (lf 7453178234893030866952))) (node (node (node (lf 40133852209159) (lf 9395650572) (lf 40133852209159) (lf 40133852209159)) (node (lf 65425170161715) (lf 11006263332) (lf 65425170161715) (lf 65425170161715)) (lf 581671) (lf 981891931351760920)) (node (node (lf 115459056910483) (lf 9076707889463073259534) (lf 115459056910483) (lf 115459056910483)) (node (lf 4228309039) (lf 1107993268392067122) (lf 4228309039) (lf 4228309039)) (lf 136905775308983) (lf 981883685752750132)) (node (node (lf 87421577519247) (lf 1062958370958917652) (lf 87421577519247) (lf 87421577519247)) (lf 181425459019851) (lf 3244315) (lf 10335821850)) (node (node (lf 130304007577765) (lf 9002956946363166375958) (lf 130304007577765) (lf 130304007577765)) (lf 134704470319301) (lf 3277139) (lf 9127116808))) (node (node (node (lf 900812294652559497) (lf 129751768203276) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825655833) (lf 9002956954059747770404) (lf 3825655833) (lf 3825655833)) (lf 1639378441600868428) (lf 774708756708950046)) (node (node (lf 10256777044238889312262) (lf 1098960780235292692) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564861) (lf 14093533234) (lf 1564861) (lf 1564861)) (lf 1711438235534524476) (lf 954865386523361338)) (node (node (lf 160531650773029) (lf 16509747220) (lf 160531650773029) (lf 160531650773029)) (lf 112713566560397) (lf 3309863) (lf 630578717172793352)) (node (node (lf 4228243471) (lf 84665751093274) (lf 4228243471) (lf 4228243471)) (lf 135804116066455) (lf 3408241) (lf 9076707886164538376200))) (node (node (node (lf 918828892453707908) (lf 693632410490978318) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9150418326558640242840) (lf 409638) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 139654084772046) (lf 1134999476013858856)) (node (node (lf 84628054252200188107210760) (lf 882795691481792532) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 178126521466949) (lf 9002956971651933814852) (lf 178126521466949) (lf 178126521466949)) (lf 3227907) (lf 963886881576763476)) (node (node (lf 3691307015) (lf 9002749780780306956310) (lf 3691307015) (lf 3691307015)) (lf 113813011087502) (lf 3277107) (lf 891787497707831304)) (node (node (lf 11879686313) (lf 7748515301152875118618) (lf 11879686313) (lf 11879686313)) (lf 1558297154224275482) (lf 3416479) (lf 1098955282677137420)))) (node (node (node (node (lf 1006706695) (lf 882782497342275596) (lf 1006706695) (lf 1006706695)) (node (lf 33538661720085) (lf 945846087204519972) (lf 33538661720085) (lf 33538661720085)) (lf 8523604055) (lf 734172511369134104)) (node (node (lf 82208726765350394861289480) (lf 945833992576712718) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685107381) (lf 1108000964973576230) (lf 12685107381) (lf 12685107381)) (lf 139104664576181) (lf 981880387217866798)) (node (node (lf 1286173) (lf 115454224252948) (lf 1286173) (lf 1286173)) (node (lf 12101460473106039095364) (lf 129755928952906) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 3457297) (lf 6862999530218191224862)) (node (node (lf 19998916652) (lf 7748515298953851863062) (lf 19998916652) (lf 19998916652)) (lf 8929188018558074372242) (lf 3424585) (lf 738665109035188232))) (node (node (node (lf 9740205143287027277830) (lf 107761535320076) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 65425170161703) (lf 8707745998485074772004) (lf 65425170161703) (lf 65425170161703)) (lf 16711753897) (lf 783715955829489692)) (node (node (lf 46732801187861) (lf 9076861011850404134926) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341855) (lf 1062958370958917682) (lf 8523341855) (lf 8523341855)) (lf 1144050661371822262) (lf 1135006073083625524)) (node (node (lf 855771350710796430) (lf 1062960569982205972) (lf 855771350710796430) (lf 855771350710796430)) (lf 1053955576194228418) (lf 3440925) (lf 8657453094)) (node (node (lf 130303739076749) (lf 9076897045045469675542) (lf 130303739076749) (lf 130303739076749)) (lf 48934106587207) (lf 3359063) (lf 1098953083654127624))) (node (node (node (lf 42334217805837) (lf 78067875872782) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825541145) (lf 9076861023945032040484) (lf 3825541145) (lf 3825541145)) (lf 139104396091565) (lf 878304192522305566)) (node (node (lf 118208171548823) (lf 84664945688596) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548465) (lf 1108019656671526962) (lf 1548465) (lf 1548465)) (lf 16980549821) (lf 981886984287633466)) (node (node (lf 810742502202319010) (lf 7231817313704694988822) (lf 810742502202319010) (lf 810742502202319010)) (lf 15906480325) (lf 3162411) (lf 639585915219591176)) (node (node (lf 104465417232526) (lf 1062934181702844442) (lf 104465417232526) (lf 104465417232526)) (lf 135254360244374) (lf 3178869) (lf 115457848393736))) (node (node (node (lf 43433863667727) (lf 738668406764765198) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959840795) (lf 1062957271447273510) (lf 3959840795) (lf 3959840795)) (lf 1974385) (lf 837764099630121004)) (node (node (lf 12349284502) (lf 1062939679260966932) (lf 12349284502) (lf 12349284502)) (node (lf 954873085387358340) (lf 9076897070334237114436) (lf 954873085387358340) (lf 954873085387358340)) (lf 3318163) (lf 1117009266760155220)) (node (node (lf 31338833174565) (lf 882787994900414486) (lf 31338833174565) (lf 31338833174565)) (lf 5436465169) (lf 3473719) (lf 9126969352)) (node (node (lf 16174686377) (lf 7748524308352129875994) (lf 16174686377) (lf 16174686377)) (lf 120410684874907) (lf 3539325) (lf 693631310979350540))))) (node (node (node (node (node (lf 1204357) (lf 84671790792716) (lf 1204357) (lf 1204357)) (node (lf 168229171789875) (lf 9076707896060143026202) (lf 168229171789875) (lf 168229171789875)) (lf 1794205) (lf 734172510832263184)) (node (node (lf 96217938927759) (lf 90169483231246) (lf 96217938927759) (lf 96217938927759)) (node (lf 12752216218) (lf 945864778902454310) (lf 12752216218) (lf 12752216218)) (lf 13577380161132188794928) (lf 963864889196724268)) (node (node (lf 50031738724379) (lf 107756703236116) (lf 50031738724379) (lf 50031738724379)) (node (lf 5839118407) (lf 111063962566726) (lf 5839118407) (lf 5839118407)) (lf 3514795) (lf 1144031966183538774)) (node (node (lf 97318121808009) (lf 1107967979624382486) (lf 97318121808009) (lf 97318121808009)) (lf 7583965201) (lf 3440961) (lf 7453160220494521352200))) (node (node (node (lf 2617368583) (lf 9395552268) (lf 2617368583) (lf 2617368583)) (node (lf 103366442524836) (lf 882795691481907236) (lf 103366442524836) (lf 103366442524836)) (lf 1925315) (lf 837759151089598488)) (node (node (lf 79724190736521) (lf 8707745986390446866446) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058205) (lf 16375513126) (lf 12685058205) (lf 12685058205)) (lf 1117027414004367540) (lf 900818892459933748)) (node (node (lf 10478020867438799912972) (lf 891820483057057812) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13490512009) (lf 129756465823826) (lf 13490512009) (lf 13490512009)) (lf 3326229) (lf 8043735278220454035508)) (node (node (lf 7315267629) (lf 7748524306153106620438) (lf 7315267629) (lf 7315267629)) (lf 46734814781461) (lf 3293515) (lf 90169080578056))) (node (node (node (lf 110511187435657) (lf 9076707888363561631756) (lf 110511187435657) (lf 110511187435657)) (node (lf 135802505322647) (lf 9002902910864219226148) (lf 135802505322647) (lf 135802505322647)) (lf 1941739) (lf 918823944650850332)) (node (node (lf 1237015) (lf 738672804676943892) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 1062960569982206002) (lf 12819292335) (lf 12819292335)) (lf 13872528070710125068344) (lf 954870335600754742)) (node (node (lf 270367) (lf 1098993765584617492) (lf 270367) (lf 270367)) (lf 42336231399437) (lf 3178789) (lf 1098986069003108385)) (node (node (lf 1062952877965025420) (lf 7231862351899992031258) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 65426780905495) (lf 3440993) (lf 7453376393276635529224))) (node (node (node (lf 95118293082253) (lf 9529622542) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711622839) (lf 107756703334438) (lf 16711622839) (lf 16711622839)) (lf 1135037413930401964) (lf 810740302842593320)) (node (node (lf 963870386017198226) (lf 945840589646282772) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1663171) (lf 108864805060676) (lf 1663171) (lf 1663171)) (lf 17114775742) (lf 954875282128011340)) (node (node (lf 3154452519) (lf 84672461881366) (lf 3154452519) (lf 3154452519)) (lf 43435743043599) (lf 3391789) (lf 7748272096877392019464)) (node (node (lf 3288703017) (lf 909811792090644506) (lf 3288703017) (lf 3288703017)) (lf 5973385289) (lf 3449251) (lf 8707502790911056789516)))) (node (node (node (node (lf 106663500726404) (lf 7305649320498383061004) (lf 106663500726404) (lf 106663500726404)) (node (lf 64325255864371) (lf 129752707727386) (lf 64325255864371) (lf 64325255864371)) (lf 2072781) (lf 837759150552727568)) (node (node (lf 95668115996815) (lf 945833992576614414) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094124061) (lf 945866977925742630) (lf 4094124061) (lf 4094124061)) (lf 16443662547) (lf 1116987276527599660)) (node (node (lf 1270064576834289691) (lf 129749620146196) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 963883583378350274) (lf 115462009143366) (lf 963883583378350274) (lf 963883583378350274)) (lf 3244301) (lf 1135026963804553306)) (node (node (lf 11342749833) (lf 909809593067388950) (lf 11342749833) (lf 11342749833)) (lf 185823505580115) (lf 3547567) (lf 693629111956094984))) (node (node (node (lf 4765048839) (lf 945832893065084940) (lf 4765048839) (lf 4765048839)) (node (lf 134153036538020) (lf 1062939679261081636) (lf 134153036538020) (lf 134153036538020)) (lf 133056612024482) (lf 954870333587488792)) (node (node (lf 10403111059) (lf 8707754993589701623822) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 945863679390810162) (lf 1564735) (lf 1564735)) (lf 69826975031351) (lf 954870335466537012)) (node (node (lf 1302559) (lf 1098986069003108372) (lf 1302559) (lf 1302559)) (node (lf 50033081294923) (lf 135255768875116) (lf 50033081294923) (lf 50033081294923)) (lf 3408153) (lf 134149076582420)) (node (node (lf 59926403915789) (lf 9076707893861119770646) (lf 59926403915789) (lf 59926403915789)) (lf 12544308436063486623812) (lf 3359055) (lf 909801896485896200))) (node (node (node (lf 900803498022609028) (lf 9076743917160580661260) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 135252682399894) (lf 9002920925262728740900) (lf 135252682399894) (lf 135252682399894)) (lf 68727060930637) (lf 1080953531236483100)) (node (node (lf 47832447000599) (lf 909809593067159572) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325167) (lf 1062964968028782642) (lf 17114325167) (lf 17114325167)) (lf 136905708437688) (lf 1135007172595253302)) (node (node (lf 1351843) (lf 15838576660) (lf 1351843) (lf 1351843)) (lf 12249124497688531337228) (lf 3309861) (lf 16509747233)) (node (node (lf 3288719375) (lf 9002749782979330211866) (lf 3288719375) (lf 3288719375)) (lf 135804116164807) (lf 3342701) (lf 7748542312855034740744))) (node (node (node (lf 918820095555379332) (lf 7748308128972945932302) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416524441) (lf 129749620244518) (lf 12416524441) (lf 12416524441)) (lf 17114734767) (lf 954870334661230632)) (node (node (lf 31337759301653) (lf 10334978068) (lf 31337759301653) (lf 31337759301653)) (node (lf 1459212463857270853) (lf 9076707919149887209540) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1056881) (lf 954876383787122766)) (node (node (lf 30239724199943) (lf 7453223278585886048278) (lf 30239724199943) (lf 30239724199943)) (lf 113813078204559) (lf 3522863) (lf 738665108095533064)) (node (node (lf 11879702697) (lf 10335174682) (lf 11879702697) (lf 11879702697)) (lf 8120901657) (lf 3219847) (lf 882782497342128140)))) (node (node (node (node (lf 11074117765) (lf 9002749775282748817420) (lf 11074117765) (lf 11074117765)) (node (lf 64324987412517) (lf 882795691481808932) (lf 64324987412517) (lf 64324987412517)) (lf 6376087639) (lf 963877532305375248)) (node (node (lf 1187857) (lf 882783596854001678) (lf 1187857) (lf 1187857)) (node (lf 4094009373) (lf 13556596774) (lf 4094009373) (lf 4094009373)) (lf 68727597867061) (lf 954858789453594670)) (node (node (lf 981886983952629915) (lf 107756703334420) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1646665) (lf 9002956974950468698186) (lf 1646665) (lf 1646665)) (lf 3293455) (lf 6641539521041959993372)) (node (node (lf 3959808045) (lf 10066739222) (lf 3959808045) (lf 3959808045)) (lf 133605092909203) (lf 3342661) (lf 7748326140072920563720))) (node (node (node (lf 22541666230281) (lf 7748515293456293724172) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239992635415) (lf 7305793448880598712356) (lf 30239992635415) (lf 30239992635415)) (lf 16712081609) (lf 1134996726496591896)) (node (node (lf 29139004497941) (lf 111060204470286) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309023) (lf 13153894450) (lf 4228309023) (lf 4228309023)) (lf 140204310421719) (lf 981891933230809140)) (node (node (lf 105014032031895) (lf 1098987168514752532) (lf 105014032031895) (lf 105014032031895)) (lf 120410416455883) (lf 3277083) (lf 1098968476816801825)) (node (node (lf 130304007577741) (lf 115458787917846) (lf 130304007577741) (lf 130304007577741)) (lf 16443416773) (lf 3293523) (lf 891787497708077064))) (node (node (node (lf 1155085) (lf 134149814779916) (lf 1155085) (lf 1155085)) (node (lf 3825639465) (lf 9076743930354720194596) (lf 3825639465) (lf 3825639465)) (lf 1639371844329504812) (lf 810737553727979550)) (node (node (lf 10256777044239291965446) (lf 1107967979624251412) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564857) (lf 1099008059235991602) (lf 1564857) (lf 1564857)) (lf 1711438235534458940) (lf 954870335869190202)) (node (node (lf 160532187643941) (lf 6051225692985136201750) (lf 160532187643941) (lf 160532187643941)) (lf 15906480331) (lf 3424553) (lf 7453115184498247565320)) (node (node (lf 11142112670088899641358) (lf 882790193923670042) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 135254360342726) (lf 3457393) (lf 111059801817096))) (node (node (node (lf 1171471) (lf 7453178238191565750286) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 891820483057057830) (lf 1531963) (lf 1531963)) (lf 139654084772014) (lf 783720904101576748)) (node (node (lf 84628054252200188107194376) (lf 891802890870751252) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 117111747289221) (lf 115461874925636) (lf 117111747289221) (lf 117111747289221)) (lf 3252619) (lf 981901277938794580)) (node (node (lf 10846928735012546469894) (lf 9076536757075279380502) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 5436465229) (lf 3309875) (lf 945830694041583624)) (node (node (lf 11879686289) (lf 8707745992987516633114) (lf 11879686289) (lf 11879686289)) (lf 14698569931) (lf 3441021) (lf 9395404812)))) (node (node (node (node (lf 1543577607) (lf 909804095509151756) (lf 1543577607) (lf 1543577607)) (node (lf 64325524299813) (lf 1062939679260983332) (lf 64325524299813) (lf 64325524299813)) (lf 6376054815) (lf 756694357796782104)) (node (node (lf 82209907356971112272592904) (lf 1062927584633176078) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12685107373) (lf 14093533222) (lf 12685107373) (lf 12685107373)) (lf 139104933028021) (lf 981891932828155950)) (node (node (lf 15944730714125) (lf 129749620244500) (lf 15944730714125) (lf 15944730714125)) (node (lf 12101460473106039095304) (lf 134153975529546) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 3490065) (lf 8043591150937750011934)) (node (node (lf 19998916654) (lf 9002893895968383074326) (lf 19998916654) (lf 19998916654)) (lf 8929206032956583854226) (lf 3457353) (lf 7231862342004387381256))) (node (node (node (lf 9740205152083120300038) (lf 7453376395475658784780) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 65424633159703) (lf 9002893903664964468772) (lf 65424633159703) (lf 65424633159703)) (lf 16644964552) (lf 810737553593761820)) (node (node (lf 1243022086335823893) (lf 129751902421006) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12819325111) (lf 1098987168514752562) (lf 12819325111) (lf 12819325111)) (lf 1117028513516011702) (lf 1144013272338382900)) (node (node (lf 87421510402190) (lf 1098989367538040852) (lf 87421510402190) (lf 87421510402190)) (lf 1053962173263995074) (lf 3473693) (lf 107756703236129)) (node (node (lf 130304812884109) (lf 134150485868566) (lf 130304812884109) (lf 130304812884109)) (lf 52232641470487) (lf 3539287) (lf 1107960283043086344))) (node (node (node (lf 1206988891270283277) (lf 78068681179150) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 8120639513) (lf 129753378816036) (lf 8120639513) (lf 8120639513)) (lf 132507057627309) (lf 963877533244899358)) (node (node (lf 118209782161559) (lf 84665750994964) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515697) (lf 16375513138) (lf 1515697) (lf 1515697)) (lf 16980484285) (lf 981891933633462330)) (node (node (lf 774711505958748292) (lf 7305604289999667413014) (lf 774711505958748292) (lf 774711505958748292)) (lf 13758931085) (lf 3244331) (lf 5534662808028219293704)) (node (node (lf 1450033) (lf 1098962979258679322) (lf 1450033) (lf 1450033)) (lf 1108003719927611542) (lf 3277173) (lf 129751499767816))) (node (node (node (lf 9961448981879765196806) (lf 7453223274187839537166) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11584834534455804051482) (lf 1098986069003108390) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1657395039200706640) (lf 918828892922937388)) (node (node (lf 12349284488) (lf 1098968476816801812) (lf 12349284488) (lf 12349284488)) (node (lf 954875284410613892) (lf 134153572876356) (lf 954875284410613892) (lf 954875284410613892)) (lf 3326211) (lf 1117009268907638868)) (node (node (lf 22542605918217) (lf 891795194289373206) (lf 22542605918217) (lf 22542605918217)) (lf 5436448841) (lf 3359035) (lf 675614713446580232)) (node (node (lf 16174686353) (lf 9002902905366661087258) (lf 16174686353) (lf 16174686353)) (lf 120410617757850) (lf 3359103) (lf 7305604284502109274124))))) (node (node (node (node (node (lf 1335429) (lf 738667307253137420) (lf 1335429) (lf 1335429)) (node (lf 168229171806259) (lf 111061009776666) (lf 168229171806259) (lf 168229171806259)) (lf 1745101) (lf 756694357259911184)) (node (node (lf 113810124972175) (lf 78068681326606) (lf 113810124972175) (lf 113810124972175)) (node (lf 1548349) (lf 1062958370958917670) (lf 1548349) (lf 1548349)) (lf 1974509) (lf 981879287706239020)) (node (node (lf 50031738740763) (lf 108856349081620) (lf 50031738740763) (lf 50031738740763)) (node (lf 5839052807) (lf 8707809067571555745862) (lf 5839052807) (lf 5839052807)) (lf 3178761) (lf 1080983770423492698)) (node (node (lf 11879653541) (lf 10066640918) (lf 11879653541) (lf 11879653541)) (lf 1728595) (lf 3473729) (lf 7748308125674411048968))) (node (node (node (lf 4764852231) (lf 882782497342373900) (lf 4764852231) (lf 4764852231)) (node (lf 1098981675520925860) (lf 891802890870865956) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1925283) (lf 878304192119652376)) (node (node (lf 97316510998665) (lf 9076680867865308987406) (lf 97316510998665) (lf 97316510998665)) (node (lf 16980091061) (lf 16509747238) (lf 16980091061) (lf 16980091061)) (lf 1135041812513849524) (lf 918833290969448500)) (node (node (lf 103914386186381) (lf 909834881834975252) (lf 103914386186381) (lf 103914386186381)) (node (lf 13490495625) (lf 134154512400466) (lf 13490495625) (lf 13490495625)) (lf 3277079) (lf 107756703195156)) (node (node (lf 3020201997) (lf 9076689879462610255894) (lf 3020201997) (lf 3020201997)) (lf 64327135158293) (lf 3342667) (lf 74770146443272))) (node (node (node (lf 110512261177481) (lf 111060070252556) (lf 110512261177481) (lf 110512261177481)) (node (lf 104465954168982) (lf 108862657576996) (lf 104465954168982) (lf 104465954168982)) (lf 15906726091) (lf 954852741669879836)) (node (node (lf 30238650343447) (lf 82465922400276) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292319) (lf 1098989367538040882) (lf 12819292319) (lf 12819292319)) (lf 16712130805) (lf 963877534855512118)) (node (node (lf 270365) (lf 1108000964973576212) (lf 270365) (lf 270365)) (lf 59928551710733) (lf 3195173) (lf 13288128545)) (node (node (lf 1062952877763625100) (lf 7305649328194964455450) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 103367511432038939215151174) (lf 3514795) (lf 7748524298456525225992))) (node (node (node (lf 112711552868493) (lf 675618011981463566) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622761) (lf 108856349179942) (lf 12416622761) (lf 12416622761)) (lf 17114734827) (lf 837761900606865448)) (node (node (lf 963870386419851410) (lf 1062934181702746132) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1728707) (lf 7748542345840383574084) (lf 1728707) (lf 1728707)) (lf 1056895) (lf 981896879892283468)) (node (node (lf 30239321546759) (lf 738672804811276310) (lf 30239321546759) (lf 30239321546759)) (lf 12322848423588720623630) (lf 3457325) (lf 9076437670186895654920)) (node (node (lf 7583703085) (lf 945840589646479386) (lf 7583703085) (lf 7583703085)) (lf 8120901717) (lf 3473785) (lf 738667307118788620)))) (node (node (node (node (lf 9463472261) (lf 7453223273088327909388) (lf 9463472261) (lf 9463472261)) (node (lf 33538661834789) (lf 134150754304026) (lf 33538661834789) (lf 33538661834789)) (lf 1679517) (lf 918823943845543952)) (node (node (lf 113260302041231) (lf 1062927584633077774) (lf 113260302041231) (lf 113260302041231)) (node (lf 8389107771) (lf 1062960569982205990) (lf 8389107771) (lf 8389107771)) (lf 16577880275) (lf 1135001675037114412)) (node (node (lf 102815008792731) (lf 134148203528212) (lf 102815008792731) (lf 102815008792731)) (node (lf 113263121064130) (lf 129755660517446) (lf 113263121064130) (lf 113263121064130)) (lf 3293453) (lf 1144034163059310682)) (node (node (lf 11879653513) (lf 945838390623223830) (lf 11879653513) (lf 11879653513)) (lf 185823505596499) (lf 3178821) (lf 7231817306008113594376))) (node (node (node (lf 1122313) (lf 1062926485121548300) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 1098968476816916516) (lf 1499191) (lf 1499191)) (lf 974919) (lf 963877532842246168)) (node (node (lf 14161207443) (lf 108861181181966) (lf 14161207443) (lf 14161207443)) (node (lf 4228341815) (lf 1062957271447273522) (lf 4228341815) (lf 4228341815)) (lf 136905775538391) (lf 963869287243235380)) (node (node (lf 17044242358287) (lf 13153894420) (lf 17044242358287) (lf 17044242358287)) (node (lf 181424653697099) (lf 135256305746036) (lf 181424653697099) (lf 181424653697099)) (lf 3424537) (lf 84671052791834)) (node (node (lf 90673421238059478307602444) (lf 111060741341206) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14295916741) (lf 3162451) (lf 945830694041731080))) (node (node (node (lf 900812294115631236) (lf 115458116829196) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1515577) (lf 9076707901557701165092) (lf 1515577) (lf 1515577)) (lf 68727060930605) (lf 1116982328255512604)) (node (node (lf 10256632915856673923078) (lf 945838390622994452) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 17114325151) (lf 1098993765584617522) (lf 17114325151) (lf 17114325151)) (lf 2072701) (lf 918836589504331834)) (node (node (lf 1351717) (lf 1108019656671526932) (lf 1351717) (lf 1351717)) (lf 13758980293) (lf 3326245) (lf 16509837430)) (node (node (lf 4228243495) (lf 9076536759274302636058) (lf 4228243495) (lf 4228243495)) (lf 118211661586583) (lf 3285391) (lf 8707773004689676255240))) (node (node (node (lf 918828891648401540) (lf 9076473702282449567758) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16711622825) (lf 134148203626534) (lf 16711622825) (lf 16711622825)) (lf 16174932143) (lf 981877088682983464)) (node (node (lf 48929945346069) (lf 90162503909396) (lf 48929945346069) (lf 48929945346069)) (node (lf 178125984563269) (lf 111063828348996) (lf 178125984563269) (lf 178125984563269)) (lf 3162371) (lf 963883583041880142)) (node (node (lf 3691372583) (lf 7748371183765775745046) (lf 3691372583) (lf 3691372583)) (lf 13893197967) (lf 3162419) (lf 74769340989448)) (node (node (lf 11879702673) (lf 7305793443383040573466) (lf 11879702673) (lf 11879702673)) (lf 1794139) (lf 3375485) (lf 909804095509004300)))) (node (node (node (node (lf 13221601413) (lf 90169349013516) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412501) (lf 891802890870767652) (lf 64324987412501) (lf 64324987412501)) (lf 6376087631) (lf 981874338628845584)) (node (node (lf 9346855575561) (lf 891790796242960398) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107757) (lf 1062964968028782630) (lf 8389107757) (lf 8389107757)) (lf 68727329169461) (lf 954870335063883822)) (node (node (lf 981886983818403986) (lf 108856349179924) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 40136939708425) (lf 9076743951245441122378) (lf 40136939708425) (lf 40136939708425)) (lf 3375377) (lf 6862999529118679597084)) (node (node (lf 163831125229612) (lf 7305793441184017317910) (lf 163831125229612) (lf 163831125229612)) (lf 8929206034056162730178) (lf 3342663) (lf 9076491713382424199176))) (node (node (node (lf 40134926082057) (lf 8707745985290935238668) (lf 40134926082057) (lf 40134926082057)) (node (lf 65424633258023) (lf 7453367401470543560740) (lf 65424633258023) (lf 65424633258023)) (lf 16712081577) (lf 756694358065217564)) (node (node (lf 46731190542357) (lf 8707809036785230168078) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341879) (lf 909835981346619442) (lf 8523341879) (lf 8523341879)) (lf 140204310192311) (lf 1080962877555081268)) (node (node (lf 105014032031887) (lf 13288128532) (lf 105014032031887) (lf 105014032031887)) (lf 8634058124478226456770) (lf 3293467) (lf 1098968477689872420)) (node (node (lf 103915460010125) (lf 9076861016248450646038) (lf 103915460010125) (lf 103915460010125)) (lf 134154714497220) (lf 3342675) (lf 909801896485994504))) (node (node (node (lf 24740957921293) (lf 135249326424076) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639449) (lf 115459727441956) (lf 3825639449) (lf 3825639449)) (lf 1639378441399271468) (lf 878300893987373086)) (node (node (lf 118207768879251) (lf 10066509844) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564849) (lf 1108015258624950322) (lf 1564849) (lf 1564849)) (lf 14020102025498824900668) (lf 963872585778118714)) (node (node (lf 160532187676709) (lf 693636808537489430) (lf 160532187676709) (lf 160532187676709)) (lf 13758980237) (lf 3457321) (lf 7748263089678137262088)) (node (node (lf 11879702671) (lf 891797393312628762) (lf 11879702671) (lf 11879702671)) (lf 118211594469526) (lf 3482023) (lf 9002956938666584981512))) (node (node (node (lf 43432789811215) (lf 7748326143371455447054) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228341811) (lf 909834881834975270) (lf 4228341811) (lf 4228341811)) (lf 131957100495022) (lf 878297596391964716)) (node (node (lf 101715094462601) (lf 909817289648668692) (lf 101715094462601) (lf 101715094462601)) (node (lf 954875284611965122) (lf 9003074065242245660740) (lf 954875284611965122) (lf 954875284611965122)) (lf 3260675) (lf 981901280086278228)) (node (node (lf 1384489) (lf 90170020102166) (lf 1384489) (lf 1384489)) (lf 5436465225) (lf 3326259) (lf 1098953083653881864)) (node (node (lf 16174686381) (lf 9002893898167406329882) (lf 16174686381) (lf 16174686381)) (lf 14698569883) (lf 3473789) (lf 7453160222693544607756)))) (node (node (node (node (lf 2617319431) (lf 945832893064986636) (lf 2617319431) (lf 2617319431)) (node (lf 64324987297813) (lf 1098968476816818212) (lf 64324987297813) (lf 64324987297813)) (lf 8523604047) (lf 774708756306296856)) (node (node (lf 82209907429036952849072140) (lf 1098956382189010958) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107357) (lf 1099008059235991590) (lf 12685107357) (lf 12685107357)) (lf 136905641074869) (lf 1135002774548742190)) (node (node (lf 85835946946058649289785356) (lf 134148203626516) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12101460473106039078920) (lf 135253487173706) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 3178773) (lf 7822230227550390878248)) (node (node (lf 1417261) (lf 9076680872263355498518) (lf 1417261) (lf 1417261)) (lf 8929206034056095482002) (lf 3162443) (lf 7453223270889304653832))) (node (node (node (lf 9740205152083657170950) (lf 8707754992490189996044) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 93694038668630720082395158) (lf 9076680879959936892964) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16644964520) (lf 819744752848519196)) (node (node (lf 1243039678521868309) (lf 9076897040647423164430) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12819325103) (lf 1107994367903711282) (lf 12819325103) (lf 12819325103)) (lf 1144050111280234678) (lf 837769597188259894)) (node (node (lf 104464276209814) (lf 1107996566926999572) (lf 104464276209814) (lf 104464276209814)) (lf 1053962173398212802) (lf 3490077) (lf 107760797122598)) (node (node (lf 846773498580074636) (lf 135249997512726) (lf 846773498580074636) (lf 846773498580074636)) (lf 65426781003847) (lf 3359067) (lf 9127215112))) (node (node (node (lf 1207006483456327693) (lf 891790796242714638) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12416639157) (lf 9076897052742051069988) (lf 12416639157) (lf 12416639157)) (lf 1135039063399416012) (lf 981874339568369694)) (node (node (lf 118209782210711) (lf 882790193923571732) (lf 118209782210711) (lf 118209782210711)) (node (lf 104466222612656) (lf 16509747250) (lf 104466222612656) (lf 104466222612656)) (lf 139104597409980) (lf 1080966176089964602)) (node (node (lf 810740302977712260) (lf 7453178242589612261398) (lf 810740302977712260) (lf 810740302977712260)) (lf 130305886822541) (lf 3260715) (lf 639585916427550728)) (node (node (lf 3288719401) (lf 1107970178647638042) (lf 3288719401) (lf 3288719401)) (lf 5973401685) (lf 3252619) (lf 134149546344456))) (node (node (node (lf 9961593097067841052678) (lf 7748371179367729233934) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 104466222637210) (lf 1107993268392067110) (lf 104466222637210) (lf 104466222637210)) (lf 1657395039200706608) (lf 927836092177694764)) (node (node (lf 1269787) (lf 1107975676205760532) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 135253084520516) (lf 1630279) (lf 1630279)) (lf 3350935) (lf 1135023665269669972)) (node (node (lf 89462576903014139050622984) (lf 909809593067290646) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7583965261) (lf 3350935) (lf 675614714251886600)) (node (node (lf 32439284441139) (lf 9076689881661633511450) (lf 32439284441139) (lf 32439284441139)) (lf 1794261) (lf 3383707) (lf 7453178237092054122508))))) (node (node (node (node (node (lf 1335443) (lf 738667308058443788) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 9002956948562189631514) (lf 1482805) (lf 1482805)) (lf 2072789) (lf 774708755769425936)) (node (node (lf 113811198713999) (lf 882783596853903374) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124085) (lf 1107994367903711270) (lf 4094124085) (lf 4094124085)) (lf 1974449) (lf 981891932693938220)) (node (node (lf 1270046982769180699) (lf 111055640772628) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12027664488512367419398) (lf 9002956972751445442630) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 3211529) (lf 1117012565295038554)) (node (node (lf 101716168319113) (lf 882787994900512790) (lf 101716168319113) (lf 101716168319113)) (lf 50033618231379) (lf 3506497) (lf 9076473698983914684424))) (node (node (node (lf 2617434119) (lf 891789696731332620) (lf 2617434119) (lf 2617434119)) (node (lf 134153036562613) (lf 909817289648783396) (lf 134153036562613) (lf 134153036562613)) (lf 1990851) (lf 918823944382414872)) (node (node (lf 96766755192972) (lf 107761669537806) (lf 96766755192972) (lf 96766755192972)) (node (lf 12684992669) (lf 891820483057057842) (lf 12684992669) (lf 12684992669)) (lf 2023543) (lf 927840490224205876)) (node (node (lf 10537361549) (lf 945863679390810132) (lf 10537361549) (lf 10537361549)) (node (lf 110514207752328) (lf 135254024044626) (lf 110514207752328) (lf 110514207752328)) (lf 3326231) (lf 115454224113684)) (node (node (lf 7315234853) (lf 108861718052886) (lf 7315234853) (lf 7315234853)) (lf 64327403610181) (lf 3391821) (lf 882780298319020040))) (node (node (node (lf 110512261243017) (lf 8707809035685718540300) (lf 110512261243017) (lf 110512261243017)) (node (lf 135252682408119) (lf 7748542328248197529636) (lf 135252682408119) (lf 135252682408119)) (lf 1925323) (lf 954870333855924252)) (node (node (lf 47830836387863) (lf 882787994900283412) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325175) (lf 1107996566926999602) (lf 17114325175) (lf 17114325175)) (lf 16712130745) (lf 981884785264377910)) (node (node (lf 270361) (lf 14093533204) (lf 270361) (lf 270361)) (lf 59928820162629) (lf 3227941) (lf 13288611910)) (node (node (lf 1433647) (lf 7453223280784909303834) (lf 1433647) (lf 1433647)) (lf 103366625961301253300994070) (lf 3244397) (lf 8707754990291166740488))) (node (node (node (lf 112711552835717) (lf 7231799294908138962958) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416622745) (lf 111055640870950) (lf 12416622745) (lf 12416622745)) (lf 16175161551) (lf 918826693899681832)) (node (node (lf 1253401) (lf 1098962979258581012) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 8707773037675025088580) (lf 1613893) (lf 1613893)) (lf 1056893) (lf 1117004868713644108)) (node (node (lf 3691323431) (lf 738672805616582678) (lf 3691323431) (lf 3691323431)) (lf 12322848423588720590862) (lf 3359023) (lf 78074452492296)) (node (node (lf 7583703057) (lf 1062934181702942746) (lf 7583703057) (lf 7583703057)) (lf 5973385241) (lf 3506553) (lf 76968364245004)))) (node (node (node (node (lf 11074084997) (lf 7748371178268217606156) (lf 11074084997) (lf 11074084997)) (node (lf 33538661834773) (lf 135250265948186) (lf 33538661834773) (lf 33538661834773)) (lf 2072733) (lf 954852740864573456)) (node (node (lf 113261375783055) (lf 1107963581577871374) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094074909) (lf 1098989367538040870) (lf 4094074909) (lf 4094074909)) (lf 2007157) (lf 810743601377476654)) (node (node (lf 837756402579759250) (lf 135247849373716) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 117661167575234) (lf 134153707094086) (lf 117661167575234) (lf 117661167575234)) (lf 3211535) (lf 1135043456478969976)) (node (node (lf 12416524425) (lf 1062931982679687190) (lf 12416524425) (lf 12416524425)) (lf 133605092925651) (lf 3227973) (lf 7305604282303086018568))) (node (node (node (lf 22541666164743) (lf 1098955282677383180) (lf 22541666164743) (lf 22541666164743)) (node (lf 34638307680295) (lf 1107975676205875236) (lf 34638307680295) (lf 34638307680295)) (lf 974887) (lf 981874339165716504)) (node (node (lf 14161240211) (lf 7748542316153569624078) (lf 14161240211) (lf 14161240211)) (node (lf 4228341807) (lf 1098986069003108402) (lf 4228341807) (lf 4228341807)) (lf 140204444672183) (lf 963877534721294388)) (node (node (lf 86441664369572614550798358) (lf 945864778902454292) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 181425459003467) (lf 3490073) (lf 10335035418)) (node (node (lf 97318390243469) (lf 8707809041183276679190) (lf 97318390243469) (lf 97318390243469)) (lf 16443416787) (lf 3227987) (lf 1107960283042988040))) (node (node (node (lf 900812294652502148) (lf 9003074034455920082956) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825655861) (lf 111061680865316) (lf 3825655861) (lf 3825655861)) (lf 68726792233005) (lf 1134996726765027356)) (node (node (lf 10256777031044749778950) (lf 1062931982679457812) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 96718788214909369626001440) (lf 1108000964973576242) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1711438235534524524) (lf 927843788759089210)) (node (node (lf 29140078370853) (lf 16375513108) (lf 29140078370853) (lf 29140078370853)) (lf 130305886871749) (lf 3211559) (lf 5682227753418909384712)) (node (node (lf 3154436111) (lf 90170288537626) (lf 3154436111) (lf 3154436111)) (lf 135804116164759) (lf 3375473) (lf 9002920909869565952008))) (node (node (node (lf 918828892453732493) (lf 82472901722126) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622809) (lf 135247849472038) (lf 16711622809) (lf 16711622809)) (lf 17114685647) (lf 981891932425502760)) (node (node (lf 84628054252200188107210772) (lf 90163309215764) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 178126521434181) (lf 8707809066472044118084) (lf 178126521434181) (lf 178126521434181)) (lf 3195139) (lf 981897981551394894)) (node (node (lf 3154436103) (lf 8707601875600417259542) (lf 3154436103) (lf 3154436103)) (lf 13893165199) (lf 3227955) (lf 74770146295816)) (node (node (lf 16174686383) (lf 7453367395972985421850) (lf 16174686383) (lf 16174686383)) (lf 50033349713947) (lf 3391869) (lf 1062926485121302540)))) (node (node (node (node (lf 13221798021) (lf 76969169698828) (lf 13221798021) (lf 13221798021)) (node (lf 31339638464533) (lf 909817289648685092) (lf 31339638464533) (lf 31339638464533)) (lf 6376087583) (lf 981891930814890000)) (node (node (lf 26939175837705) (lf 909805195020877838) (lf 26939175837705) (lf 26939175837705)) (node (lf 8389107741) (lf 1098993765584617510) (lf 8389107741) (lf 8389107741)) (lf 1675405039931916340) (lf 963877534318641198)) (node (node (lf 981886983952621714) (lf 111055640870932) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 48933166964745) (lf 115462277578826) (lf 48933166964745) (lf 48933166964745)) (lf 3408145) (lf 8043591149838238384156)) (node (node (lf 19998818348) (lf 7453367393773962166294) (lf 19998818348) (lf 19998818348)) (lf 8043744303020015894674) (lf 3375433) (lf 84671522357256))) (node (node (node (lf 9740061028098951421958) (lf 9002893890470824935436) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 65424633258007) (lf 7748515306650433257508) (lf 65424633258007) (lf 65424633258007)) (lf 16174882985) (lf 774708756574732316)) (node (node (lf 46732801155093) (lf 115458251046926) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341871) (lf 945864778902454322) (lf 8523341871) (lf 8523341871)) (lf 1144050661371822294) (lf 1116991674574110772)) (node (node (lf 105014031999119) (lf 945866977925742612) (lf 105014031999119) (lf 105014031999119)) (lf 981897982156300482) (lf 3391773) (lf 3355754529)) (node (node (lf 130304812884133) (lf 129752439291926) (lf 130304812884133) (lf 130304812884133)) (lf 1761367) (lf 3539285) (lf 945830694041829384))) (node (node (node (lf 42333143965709) (lf 693632409685622798) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639541) (lf 9003074047650059616292) (lf 8120639541) (lf 8120639541)) (lf 139104396091597) (lf 837759151492251678)) (node (node (lf 100615985504407) (lf 738675003700232212) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548473) (lf 15838576690) (lf 1548473) (lf 1548473)) (lf 16980549869) (lf 963877535123947578)) (node (node (lf 99517413531813) (lf 693636809342795798) (lf 99517413531813) (lf 99517413531813)) (lf 130305886871693) (lf 3506473) (lf 76974940848136)) (node (node (lf 12819226767) (lf 909811792090546202) (lf 12819226767) (lf 12819226767)) (lf 135254360342678) (lf 3506545) (lf 9076743914961557405704))) (node (node (node (lf 43432789794823) (lf 9076491716680959082510) (lf 43432789794823) (lf 43432789794823)) (node (lf 4228341787) (lf 945863679390810150) (lf 4228341787) (lf 4228341787)) (lf 139653681889454) (lf 810742501865848876)) (node (node (lf 10268885128) (lf 945846087204503572) (lf 10268885128) (lf 10268885128)) (node (lf 918844288368394372) (lf 129755526299716) (lf 918844288368394372) (lf 918844288368394372)) (lf 3293443) (lf 1080980469741125716)) (node (node (lf 26940786663461) (lf 82466727837718) (lf 26940786663461) (lf 26940786663461)) (lf 7583965263) (lf 3359031) (lf 1107960283042840584)) (node (node (lf 11879653521) (lf 107762474844186) (lf 11879653521) (lf 11879653521)) (lf 14698504347) (lf 3506557) (lf 8707538819708075819020)))) (node (node (node (node (lf 4764803079) (lf 1062926485121449996) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025317) (lf 1107975676205776932) (lf 134702591025317) (lf 134702591025317)) (lf 12987084340326780502048) (lf 810737553325326360)) (node (node (lf 82209907429036952849072136) (lf 1107963581577969678) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091067) (lf 1108015258624950310) (lf 16980091067) (lf 16980091067)) (lf 1135043461982863572) (lf 819754099167117364)) (node (node (lf 10478020867438799962132) (lf 135247849472020) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13490512069) (lf 9003074072938827055186) (lf 13490512069) (lf 13490512069)) (lf 3277077) (lf 7527109346167288709164)) (node (node (lf 3288703013) (lf 107762206408726) (lf 3288703013) (lf 3288703013)) (lf 1744981) (lf 3244363) (lf 7748371176069194350600))) (node (node (node (lf 110510650499205) (lf 108861046964236) (lf 110510650499205) (lf 110510650499205)) (node (lf 93696104730989123407757334) (lf 107763145932836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16107765928) (lf 837759151358033948)) (node (node (lf 1243039680132481045) (lf 135249460641806) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819325087) (lf 13288128562) (lf 12819325087) (lf 12819325087)) (lf 113643749955258445950812216) (lf 918834390481076278)) (node (node (lf 104464276209806) (lf 13556596756) (lf 104464276209806) (lf 104464276209806)) (lf 1679437) (lf 3522845) (lf 409633)) (node (node (lf 1062952877965025444) (lf 738675003834531866) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 47834326425623) (lf 3318163) (lf 7453367386077380771848))) (node (node (node (lf 1207006484530069517) (lf 909805195020632078) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12416639145) (lf 134151425392676) (lf 12416639145) (lf 12416639145)) (lf 1135039063399415980) (lf 981891931754414110)) (node (node (lf 819742003801809042) (lf 891797393312530452) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1614019) (lf 7748524331441874059332) (lf 1614019) (lf 1614019)) (lf 14093889002893308837950) (lf 1135009371618508858)) (node (node (lf 810742502000967812) (lf 8707556839604143472662) (lf 810742502000967812) (lf 810742502000967812)) (lf 15906480269) (lf 3309867) (lf 7305550239107557474312)) (node (node (lf 3288719377) (lf 10335076378) (lf 3288719377) (lf 3288719377)) (lf 5973401673) (lf 3408249) (lf 135249057988616))) (node (node (node (lf 9961593105863934074886) (lf 9002749776382260445198) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12752224443) (lf 13153894438) (lf 12752224443) (lf 12752224443)) (lf 13577380161132188794928) (lf 954857689941966892)) (node (node (lf 32437673631771) (lf 11006148628) (lf 32437673631771) (lf 32437673631771)) (node (lf 5839069255) (lf 8707773038774536716358) (lf 5839069255) (lf 5839069255)) (lf 3449251) (lf 1144030866671910996)) (node (node (lf 10920724719606218145800) (lf 945838390623125526) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5436448785) (lf 3375425) (lf 7231799291609604079624)) (node (node (lf 1378133375436881971) (lf 108861986488346) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 1794253) (lf 3539327) (lf 7748326142271943819276))))))
set_option maxRecDepth 524288 in
private def p21164 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ac0484c1987da17f260bc31f061d30565c0840505ed304e1898be289cb0cb419f84e505e93046109890c981f08444814c0d85be10aa605c34117c6302659e832c980f084c1004c0597c6300e59d8000980300ac27b4bff834e05525fec1cf032d2fee00b85b30b460fbc197838b067e0e7c17d4bf982ea056a5fbc01909f52fd6074801b17e7034429284f497e3006427b4bef89ee15cc1004bed89f62fae2d2832c97d308541004be784e606622efc5df0bde13425f2c35b05f52f8e1a082ec97c30d041d182f097bf17345eec33117b70edc1b0831097b30fbc186830f06c20edc1988b6f0b992f5e00d84f697ab16cc2a54bd386de0c325e8c21117492f3e1d2821516a92f160e3819697770c4c1b0830c8bc70e8c2f14bb780320254278850b00bd2e961008b4d969a05525cec2790afd2dae2c7858708a92d4e13c82030332081c0ce815e88a3133423c84508be3005c17d45eb86c20cb22f4c01702bd178e1c485dd96c20bc22edc2e1173d17661a2832c8bab0fbc13c8331040a15d42d245cd87de0e3208ec145023917160a28bba87cf0f9c2e245c7828a2eda2dfc14516d503ce1f380f28b17139c5e2451989d214622bec1451739130e27484c2898313a42604121828a048208fc145023d048e0a281228133052404c409b8292026a25fc4e9097d02860a480a088fb13ac23e447b89d611ea077c14701dd03c60a380f089a3139c26844d589ce1352267c4e7099d134e27384d288ff13ac23f456b8b1615aa29fc58b0a7d13ee2be84fa8aeb15f42ba45278afa149a291c57d0a4514d62df85348a4316fc290450d8b7e14322d4c5d50b5115a62ea85688acb17542b245998bc616622d3c5f10b4d170e2e685da8a671734299451f8b9a147a2c3c5dd0b8d142e2ee850a8a0f17ac28345858bd2176220fc5c3083d0b3e2c382ce89db1614167400189da000227dc4fb0001050e16f8b52825f050c097409f8292027a17cc01705f117961488ba4813b052404e448389d6120a17bc2df05ed0ce6171833885f70b7c17d439985ca0e621cbc2e5072d0e56172839485eb0b7c17a430f85c20c3a186c2e106190e6e172839a873b0b941ce433585c60cd219ec2e306790cde171833686770b8c19d415b8296056a0acc14b02b1057e0a5815e8b070b7c2f2417f82fe0b3c2c185538bc6154a2bfc2050ae20662272c39f071109ee167827b09ca15fa2c4c2cf0b1616225bac205033615c65ba8570979b04c40464bcb86de0c425a1c0a300d917f60558131022d159e2fe856689eb13d4000407f812a01fa277c4ef0001144e2df85128a2304b40108259810200045a1851081e7051405a825901e52f260f980a6890313ac2404bc783e6070a5e2c29709a5179600885e481b7036c5e1c26101f12f06219843500992efe174837b06952ef60a2828b0206047a5d2c4e7092a13522ebc213043a24522b0c0010ac2041a2e2c0b51749146e2eb85c50a3502760f3838301392eee5ce8bb509a92ee6170801106420bda5dbc29709aa047c5dac5f70a7b171429e4bb3891210aa5d8c2e108552cbe17080ad09162cba5d7c2e1063e0be25d6c14517590f961f2814504b602d45d6c0f30a56047a2aac5d50aa92e960a38ba497570b3c07885830a5b178c29645778bfa15da2f3c5e70a5f17142974ba98886117a5d3c44308e12e7614b81228a33124c5ce45018a0214622a0c5fd0a812e96079852b02452d561c48b55040105760a5815c8bcb0c9417b45379732054a295c5370be214aa2e9c5010ba5166e2f285d50b352e8e009800a974300340054b9f8156002a241c1e70706120a5cec29109a917be2f885ee97370bc42c9854d02a92e662a585918b7e16425cbc48b08552e561c685b1800216c42e684f4972704c40884b9183362cc42d74b8f81d2000401e84ed0a0b17a42824b8d879a0c425c5c0af00152e2610e8154970f0b3c26084ff0b052e1617283d497070b7c1fe83ff05f50cce19983708b0316041674b8185be0be22f0c14b032113fe27f85e0823b140c08e45638be2158a2fdc5fd0bf52dfe52a83ef149d2df61c5810b0b5e14c62ee85308a0714f416785030b0d2dee15d827c96f30b840054b778a662dd62e6855c96e70cfc1964b3f865a2cfc0cc4b7187160cbc5b7c58d0b5d2dae14b8b6a8af7177428844e58bfa15ea185c2e10615137e272841d09bd2db627284de96d7139c16781230b0217c429b45c1859e174c2ea85848b7b107c2de85fd0b8116e62fe85b88b9f173c2d5c5fd0b550c4617083108a4b17342924b6989f2066a5b3c1cf033515865a1853089fb13f42b044f98abe13de00084f909ed143e2f5850e968b0f34072459f968a0cc2278c4f1000116362ee859e8ab716342f4856c89e7156c0a884f30a8d153627e854c96cb0b8c00a835105f52d8e2a1855896c32cec2d64b3380022ccc0aa451d8bd214725afc11b02112d761018b55071516ce2df85b296b717342d84b59863e10ea5abc38d040a2d562d985bf0ae52d4e00a800a96a3046c0604b4f846a08125a6c56d0a8717a42a14b4b8426080a284c5e90a112d262e68570968f0cbc5a2c0010b3e2d0e2ee84f096832cf41764b3f8abe168e2df85a2967b167459dc5e90b192ce6051808e966f054c59ac0011667150c2f484ec966317742ad4b2f879a0e722a7c5eb0a9d) (ReplayFast.packedGroup 6 0x6ce0dd81b305b936060d38b889aff084c10e885a9afb0fbc13c8b5c9af70fbc19742ff8b6a164c1c482ff05dd35e61fe8405067535de21788809aeb15d427d8171040135ce2a1856d169535c61a081a71ae6000427b85430abe35c26b9cc4b02de065a6b8c1a7032e058c0a84d6f86460c3a6b6c02717752d1e1f78b469ad7009c27d4cbb842632ea642cc67068232142c74d6984f231845a54d2b834e34ac6964d67845a12ea6b2c4f7034e152c5c44cdf86720cf419f83ed19bd2eae1f68baa9ac70da419c8d6187fe0cf26afc3691a69348e01483bf18592eae19f833a8b6316c41c545c1828e2eaa0a4c1490b81177e0a385de9997110c665441f828e107a2e2c2970b890f860a58d2284ab09541f04cbf801a32fa2e3c4e70b8d35261f58d489a5f11146974d5d87d606d2663c443198d334e1308cd29993110c66440dd858a03726adc2cd09c5356616681409aaf09bc07c4d5584d603e26a9c485087935460018b809a9f07a40ec4d4d84ce089a240c0130372056a0f0c1e10901352e16181d88a5303c411f85770a51352612d84c09a8f0f441874bab87d6096c5d54d4588862eca38bc0ff0e2d10ee242843a9a870c7c6214d3f891a0f2c1ce45c183ce0e0c2e08d3e9a830db468f4d3f83ce11fa69ec44506ae0cea69dc447067534e60c5815a9a6f131421d4b87898a10f22efc25b07d62e1a261c5df0985107e274825b07d6107c2604d35861a0c4418983b719f9302669a88fb074628ea5f0c34118122f8269ac3a1074a23c2699c32317b134c60d2815081bb037409e4d2f869e0cea696c1a7033134ae5b181549a530a8411140818102066a22bc1b906ba118422b84629a4f030408182029a4b16941984d23838219ea5c9c00317252f9600a8be49a430e8c1c54d1f888e0cf217cc2df05f12d460d28b5102aa347628f85489a370c7c21f4d1984e6080a68bc211169b2d341014d15898a1282689c1210b7a14e2688c29709a1343e2628440997332e42b94d0d816607fa685c4b908ca10ea684c50709dd00c6290859109ee02fc01882ee9a0f004c0dc815e9a0b04c42fe80ab1a07100c08741c586460c320e0c1c105b20712680c02506c62fb267fc1e70706120225fc2e505c20f4a0dbc2e105c60dc20dac25b097d06c60db81b105b906be0d781b505b933f61c48b6196c20bba67dc36b067133e6223836d067133de1df838899eb0b3409f408783da021c0534cf3802e0bec1fe833a99e30d0c1764cef801e061c0ad4ced801e061c0ae4ceb82b60a840ae4ce987a2038a673c29902bd3396151807096df03a401e438d86622dbc1c64ce3858a03740a04ce186c2024c0474cdf85e22d841c54cdd867e01aa22bc01708ae101c17d4cdb88be102c2304cd986820cb2258c4b104c5335e05683cf091a0e621f0c0b307c203ba66ac5ef09a5334e06b80f8896b0b1c25a84e299a309bc07d4ccf83f602a2666c3d10621310e1ae8c429997121421d849b08bd33262428cc7059611c2663c48508e933161ff840507350a0e221835f05031214230422b85020b44141422984560b5c1144c0398060bba661c575040514de29b82ee998306a40cb40cd987214940664cbf8146012a04ec121013a140429d4cbd8b660e2a5c7c01b171d32ee1198200997316441774c29835230a25a1c00d168532de1f7838a883f13fc20f4cb596920802289c58708a502062898080996708740a94cb185da2cec2ac4c2998520cb2657c33f05e932b6221842a99570d0c2f14ca9829610aa279c4f30331120e241851b0139329e0d2854302a1329622283570671328e00b82f699430b2409f4047808e09ac07d4c9f83da02a264ec01d0f891e0600e80270f01326e0ad815d04970674103824a993317bc2c04c9786820bc4197839f07da0e6a64ac4f903312fe60ce8bf897170b945c54091827a0242649c09500bd324627c8196991f08d41004c7b868a0d0441245ad98f6163c2c6832d06c216b41884c8d87422432645c0011676319a644c15d02b6081c0ce82010ae2065a2dec4ff09850fc62de83f0990f007427d4c858b1a0cba641cc0317c106260c4821f843e0572640c3ed071531fe1e08c6c97f72fec63ec55f0ae62d4a63dc2eb06260c3c2d6c3b70b5916be2d785b5166231e62ba8b5280bf06a402f4c7783160c8c21f4c7585d631ce1c48c7186260edc1874c6f867e0bea614cc290b4931b611b8bf498d709e45ba4c1d864a3072634c3ed065e167459d82f098cf0d041784c6580362eee2788c3b0b1a2eea631c20518c32d2427a4c5f84f20812131c2630995315e0368c5700d5317611b820498270d84609830c98b7151c5988198849706642b882028493092c169824898b309e45a74c57854e06fa62ac31f05ed314e1f6839b073e314660182f0989f008427d4c4d87620bea625c55f189316442d182ed17772eec1964c47987e0e6a622c02109ed310e00a82f698830e6461fc00305f530f659d82ec8b5b0e242d785ad0b1a2cec1968bbb05d530ee60182ec9873006c27a4c1f983e0cb261bc127022130d61d2838898672dbc19845138a26157a618c4cb087930be11b8c06985b16c41c44c2b86220c3c1b0831316820cb2614c4fd032d309e00883211701309618f830c984705ec0a84c1f983e1682610c4f5073e307e5ad8388983b00445c04c1b86c2)) (q (ReplayFast.packedGroup 6 0xf2c21789608ab703ac0578009000e1df43d58967068227e411b842f0ab6276c245842b18ee2dba4fcc341015e35b44ee4967815e27e421789d68f5703ac05789ce8efb000c0568009000e12341e5842b061e0c4423784b7097a131c21c84c5048a0b44113815d14020c6e1a0831a81d702b4004800701d61eac4b3898b068238dc4bb8bbb072600742158c770ef91eae3d580eb0012001c5018c89068238dc5dd83930036009c2158c770f493226563842f14cd280e517842f14211eae07580ad0796280c188898b06c20dbc44b834714cd03ae05680eb0f5632242178984991302b44de4875872610aa3d5c0eb015a00240038003091a0f2c501842b061e0c446f6846f06de12dc25e886912fa10e411681cf191103ae004800701d621d46b3842f0f560d0471b8bbb0726006c21587b118ef07142338c768f57000c217823704f215fc62e819d0ae6056c5eb818b0f55359e6b383411776008400d8027111e1ebc721c36f0389359e54884c18466009c260487581d609e443a842f18ba15cc2c885a31826285a43aca4d06822eec013887481d700240038003091a0f2c501842b061e0c446b780eb08de12dc2638439098a0574675822681d70f2c24682fd0f3a006c13c80ea96df31943c54a1f9692157c5a940eb81d613d45258b49098a359c1024875942e280c50f479380362dba3c2c79301561e12435c875015621aa720c22102bd38fe5458c139826336271ec96d004e286271dca03159d38e62238d629c2738e41c98e129c73111c2154e37868230aa501c341140538d626682070949130627b84c0940703f44d18c2a93f3280c0578b1493470f441e580b091932324056892e92b7256c05580ad13f1256e4ad80af1345290e10a8a42990b0fbc6424e33874616b2718c3d1179538be53381a71a5938b62a68c5e9a5b008c6964e2b8046380a714c54d1695389e1d08d7c9abf0e8c6af42eb85d60e22712c17109ed318e01184fa98bf0e8c70045c3842a166e1198bee8ab70ea45f4855b18cd14461198c62898315cc62f4347839e144218dc3cb185503b61cf82ee81d708541d48c5109ea13ec1a3851f1692170c2c980bf0402125c17780eb01da03a411b84c10b360c6a70dc0e91c3630e2711c1cf1c43069c0cb4b3d99b22cf46334e1f87962f2a70ec0e9017d07fe13c81fe9c37147c05f4e19868231242af8dc29c2f0d046244e15867e0bb2709c3690621373e6e78204978b06745e24e11842a03225efc3ef0b6a16945ef4c3387de30cc69040c9817e03241004e0f976a162a706c3a11c05382e1d18c3c9c130e8c7014d7b874635ea5d5c5b518a22eac6904d2d89ee34b2289c51305e10bae1db83ed061e0cec189833f05d5381e1a085ac8bc70d042f14e05814601aa2bec4d1176a15f26bdcc4f1c0130f61b78d348a670edc5e5410b8a66042a2f1cd7b17b216741898c3c8197178c17885930a4615d40654e0389f638062da859318e537fe1d18d9a9bfb16442d9838b85e22eac1c54dfb81fa02c26b0c1ab176d33ee67d836b1ac1259e51480ad12cd37e61d2838a9bef0d046d54d2586c63714692498d931602ac4f14957931a02bc056895686030e841804df5958202bc4f149c792d602ac4e34df3815e02ac4cc48c5918a02b44844dd79bae23122e6c5cd06060cc26f8c9f1015a256260dc1c7183537be48480af11b137b652380ad12d5280652380af138d159e2b381d292bb280405780ad12b9280650080ab1351238649b80af11c137ae13c8c949187230c05688f69bd302bc47b48e38746348a460cde911c602b44604de981fa02bc4714de791c202ac4654cb7874232da030c1a900c1379613c81a90331378e0d28d1784f2345a4f2c1a5166526364c680ab13c9238e46680ab11c5378610e81ab1665377e10e8ad29bbb06945c44dc9869231426c4c3a306030bfc18084fa99fb14742b643059b1209e46e44301860a0c0467e4ddb87460e844a44c8199020cea6ecc213169b09e40d28b4c9baf02ac46c4dd584221fc26e9c3a519ed3746287807c9b9f042c29a85729b9b09e438d4dcb8422054a6c2c4cd1b0936de00f8db69b93157c0cc4d2d8abe2ff2443c0250056221a661c27919852ffe4fb8279156525e62188978969708445ff457184f22d2c2b88d2c9b8f028c0344dc5804a13ea6e1c1a71b8309e40cc4dbf874231426dec3a318a136ee46180ab11ad233e47280ab119d36e607380be8e33007c38c4db780521df268ec21d074a02fc68e8cb2805f00bc05f4db587460bba65fc0a3000632fa6d9c3a9163d36c61f785b09b5f0e942d84d55860e13ec2ca4cbf997e35540264dad81f201226d5c3a918a1144e289858e9b530e841d189329b4f06745a14da5859204f2652c36d1949368e1d28d229b4301a4206806c9b3f31242a54d9d82aa152c6cdc5910b6631ce63982ee9b330f341874d97803a36561a08bba9b2707d40fd806c9b230ffc19c4d8f80060c8c0274d8d854206fa6c5c1a71665362601484f69b0f0fbc5b84d8582aa11542c385468e43100c038471b98c2080a38cc31518751c5e13c8d2a8e2b0b2c25c4713834e2e92082c715020a1c4c081871a820b041438b47158e2a1c840808718997309e465c82028197080406580be9aff164c177489d80d60a9c03648619afe2184108889c9b07054c65accb50a91) (q (ReplayFast.packedGroup 6 0x268c215848912ea26ec5b7886f13592dbe1098e2696cf001c00489a3085612244ba8b670156351c4ef8313141a0e84109853702f60c8c3cb4b67930a2354501c21118be15342ba8dcb0402059427d49a392ea280c66683d1088e2d9c22188cf8196233c1088c5f0a9a15d46e5820102ce260405589d892eb002400389750156351c18989a316de10ac2448a09128e2c9410a83a919712dbe06589a316c3110c59149a392ea351c1898ccd06c2268c004800716c210ac244836916dd2f864a788630742318c6bf4b6f96de22bc6198b1b042a2e766618c5e915f24fc457894e96df02ac4758a0d042a35d462f4b61888e25d466683d101562d845b3c443019610841b0846f097a08b45b38c3316312d9e2ea893896c3110c0658a0a92eb25d44d9420582da0812437ccfb000e00242158489019626dc4dd886f0742318c2da8353190125d64d18975068e23543c48c8718bd280e0048007084232b44fcc0cb136d268e4c2895d1536156c666498d80321ec24aec9850156277a457c3a116c232da2adc36106d2156a3c2c3ef1525156e4888c3315250e4e0f98d8c81d705ec3cb40cb9c72156c1c98a67115e0e4c065855b01d60f2c5e58e2f112d0e4e2ad878514e1032e065855b07262b044abca6710d2317c2f1c36f18c6225a065c0cb0bc6156c534842f1c75230662e802118c117262c985a51825156e075839304221c5c065c0cb0ab62302065c0cb015e0e1407585c91bea35c44e845c981d60e4c06580af0b92069c5e8823313bd230671c80cb8196230456080eb1ae229a2470ccb51b9523060658b1701960e4c0758e290b4a164c6b88e3e819717241c98c5f10d20d84065836f07462cf4627889681970e4c1d180eb0422032c19f83490682317c10880030a4615342ba80c102aa080408c819d046601c440d45c98b9225744ab839301d6217e5a58e170a9517261c983a30b92381c4c645c981d60e4c7148c5e872724840038009134610ac2e4848b091a0e4c46080eb0ab62f2c71b885f127a24ec0108c61185d172671c88e10b9203ac4fc8a01151527e670c80ea91c317244fc88e11346358a4fcc5c901d635c46f749a3918217240758a03134608dc4fc8dee951f251c05788ea940717240758a010f0a111c47049a3918217240758def01fa370c2af84f71c2e0084483885906d6243c4d183109183172446080eb14022312069c021025a034c27a49f9834e2e722e4c5c9085e24422e4c5c912a203ac4fc8d711c7224fa4fcc0eb034e001c004842b091227e449f8a031bfa152c0aa8a1f8426253a501c007001210ac2448c8c93f30d0464685ac8b9317244fc8785088e24f24fcc90f0b9303ac2e489f91403069c6e182790abe38942bf49f981d6069c3c289f91a6a34b4223836f10bd27e607581a70f0a10841cf83a1088e379c49d8233174a081c50047859ae203aa2e4c7850b91042e010812d021613d23c2c0eb0e2e15c46e182070abe16442d98e170f0a0e7c6394785884228042238a8e8b93172469a8361167a241c1b587851c0117261cf83a10b92111c48348e9840e36122e4c0eb034e10841a08c49121a152c2e481551c6a1152469c8e90156234a069c52501a527364e680ab12e503ae71c80ea90e321c4055886490f72fdc3c5487390ca2fdc3bd47859bae313c42c40eb81d61e1443d89f9068221cc5018e331bad280e075878510f6178c4fcc8730006241c4be80ab13ae299c62f896189fa31e2439c87312c20d04061834718ca1db24e3c46f0621264e27a84f7143d2586483887390e625823d5c3a30f552586434836f1af6222243dc0eb10f6258447a85e31b75258607583a31c0e1e1450b487b91fe03ac1d18e0710d20dbc6bd887a90eb122450047859c721e12434c3a31a69215e4c980ab13d51e1607589c713f221a46f383410f0a02ac21788e9199a0dbc4b088568f0b271c4fc80eb0f0a21a46f38341068e21d43b4486990d221ce1a08e3290d30e8c62f8d3510d202ac1b78c6310e521a61b78c6310d127e607585e313f224fa500c4c5094527e61d18d35190a317c631836f1165271e07580271b2a271a4f1c207017d271e49f8967804e3822457c42f158d1e163c288fe90d7122426284b68f0b38e43c247ab842a032a3c2c78501d60e8c3d58d3506c22f844e347ab81d6009c6418a4e8f0b38e407583a3190a34d41b78e2b10f50d1e0c58323068e363a075c0eb153638e43d580eb115e25741a0896110d60dbc0e288750f0925860118bba915f03ac21788af1c762b02457c42f01fa02c4457817102de31aa457cd95162a333413c836f09ee22bc465c55f16cd1eae07587ab1c72232c54583411776008400d888b1c861eb2465c0271196365456048cb804e08cc00184f70ae60804103815d03162c5c6cb87d891871314251840709411eae06180eb1c72291c1a08e3d17751df61918cbe868f355c22040eb8ab603ac05783471bde1df421788e8868f03ac05683471186232c1a088c510ea1eac3b44875803a2eea3d5c009000e35bc63b8874868f03ac3d583470012001c1a08e3717760e4c00d8027085631dc3b64347920e0d1c217893c868f0f2c1888bcb06c20d1c42f47ab91ea0d045dd802711d903ae075855b8012001c70940eb815e03ac2ad895713c60d046b689d08ab702b407580af0ab625741a089551856) (ReplayFast.packedGroup 6 0xbce179839a971305ec59b4b55845a0edc5aa4b7d863e351a5b7c3431b552d9e1a28bec96c30d140e78c2896af354c0e14869888632a2033c06700150bc65c483a917320bc23a4c01d10d1137626e8401162507de0fb80a882af055c2524743858a038c09d471f85260a2c38f474196062c2c312c3ef13fd188e31186250015196615381bc8caf195c32c800a8e4f018c5e445bd8b7a17ca392c7250e821c9c1d487488e4b2d5c39283a50e852d5e1d083a30e512d4e1518222966b008c27b4b13875e25f253dcc6118b1280e2178b1c93af27dc57983ef15d927365bf89ce8f0b2a6c3c289de9377268c53b8a7b074a240a4d1c9a3191a24224d1c3a907462a5a2ffc13d011515ae2b585fe92fb122c1cd4967890a101c22e495786860cba4a8c22b04fe0afc08848e385f60ffc1cd48d382ea360a467c14b045101fe2bd807e82e706946964159839e34b40b9819d02ea05622a7c233004e153a0a4c4eb029122be6f98df08b8b139c2e241e186ee07822a7c4ef0b36153c0e78173029e34b2446c3ed022d21ee103859a90f30c4c70a48778a3e02f2439c14b174521c621687ae8adf09e4101856f16623702434cb351845216e0c5800f02b90e2e2da859307151eae096865e8b0b0b8c005456d891234521b4c00306d112ce2168a6e892f16d42c983a1071509c60c78270877710bc5804347868e12cc1dd841f0862257220fc9ff0156269a1ddc3bb068e2afc471892087770eec47183bb086224421ddc347126a0e8c00480071512009c1dd842b195a111c5868c8b16050eee1a38935085e08cc58883bb09122c3a1ddc3a3042a2f3c3d58be9077615cc2b685210b22161405f82ef092e0dec20f416b804e08cc0b54857877a0e22259c4b30862362448844b3868e12cc544455b86da22b2259c347157e24d41d18857148a000c2d78d2107da12cc68f844706da156c456485784f2084438b8d7d16a22d745868b03107e0fb469e4795840e21d23a8c5ef09a91c8610a88ec8bc70db419c45c38912131424f45a1885e2af2282c48508b913f62238bb28903062c24044b387de2c0a1a3c385068d0da669e835703721c821a3c34700ee38e45338505122d0d1e03b834706d221a462f836f09f6313c013888486d30da44808027090a001c004844308562eec217833f123e1184259819d1a5a216a1b4c0cb123621a462f836f189e226a1a3c07709fa21a41b4895710d20d841a3450590d2317c1b485e289fb01dc49043479866215a175c485087d05ae1088bee80ef05ac217850500ee2c9a0b5ca9b00ef0d1c03b84fd0a0a05ac119842f134629820b5ca03085e032c52c89cd088605ac52682eb19f6318c440416b84f20e8c1f787951b6234840b58b90868f168403b40c99af2129203bc4fd00ee24441d18a210422317c2918575019213ea03bc9111abe244427e85050b8622bc1d180cb142e286c13c83ef1b622df46198077068e21e22e1c8730bba08441d18c5f0a9a16b419f88cf088612142e181548bbb259405589be8b870674230455b8746008c6318baa86730e8c19c833d067e0fb42ad44fd9c7213f2175c3a30b6a164c1758d208ab7177469044fd89fa156c4b3855b0b43141421789508ab7156c54940d1803603a4068455b92220e8c28284fd018626ec2d0823707820f5c1c483610b6a15d410082071a0e156c446834301aa1d422d0c88d01aa1eba2adc3a3065a16742d08b3b16b631d21ebc3d7062113f62e18505000621a462f84fd0aea21c41b78b5301aa156c217887393ae02ac4be487186c230cc438842f01aa0dbc2ad487181aa0dbc4398871015621ea3cac3ef04f217545ed8b56868f110c242879481ab0d1c6b7818b01aa363a42cc01d10dd170e28285c3127a10bc48345c38a0a170c5ec850510b221dc21783230ed921de191877690b30fbc28280cb10de007400c890b0886121442c879586de332427184708b87234c2178dd68ab715d427e80030ab602ac5a9879517ee21da2adc78717ee21b2282c5c30a0a156a391c4891185166e013859a8b871414547455b8012001c6a2855b0e462a6c59280270b852a3e0658b2293c708cc4d1c211040215d462f450593c61c8c2ad85050012001c65684431c12009c01084b311211df622184b28a0b141406589a30efa0712282c3a301961414550817b14b5278e2ad872313c62c4c00480071a8a030c1a38a8e9627156c4468722951f0e8c62f85230aea13ec70887dc93c71c8c2ad89bb819621a43becc5f09f60dbc3be49a381961f6a446c3a3000603a42828c3902ea147c4f1815c8a0b006c61c800116b614141c48c710f251c8e2ad80c31bf61c8a431c34317751c8e3918a8e8efb009c010888c8a23009c28844b386de2f2c24284b308e11c8e2ad8723018602c400380090856122406180cb1296253c1d089a3127e38042d684fb0686008400d87f310c61df43bc49a386a60fdc19d4975868616b2437c4fb172a16945ee47238886032c4a5455b8e46351c2ad89750012001c437842b0912268a4d9c3a91625268e1898a9b128e2c9410883a90a6e05ec19187d890df156c0658b608e4726cc2adc9750012001c4d1842b09122d9c4378ccd1a8e0c4c2ad872319f62f84457c21117391c8e0a6822905ce0ed407e83fb115e08441d18c5f0e46148c2ba8d2690df26145b380070012)))) (q (q (ReplayFast.packedGroup 6 0x40431186571aae036406186d508260e1c1ee83c7093710c454d412f828e0ffc2148007198a1274467848f006606d4043868d025e19fa20bcbb51a210f9e00383e6825f081c003812f0cf20f9e14c8950825f1a1431b800704e6040c08a8d1113d6277c50485ed0bee09d41c385410a7a1a0c2cd8bbd12c602d430e80d90ca2105c0974147893a00cc0da8087000a109417d841100e2118c0a3849b0cf61a3431b86790bbe015c303860108961a240fd83e68c032bdc1a18ad704f2282c1fb8b188be72ab41a18ac28bbf06d4019849b0d1a127431b81470cf2001403888cf091e0a5c2a480fd0b83048429e85f709a115264188279100513fe0a581a7099f20241a0880c893700cc24e8005036a01c42128463095206a424d44a9829621440d28a5a828f0a640198087029610a40a388ce893b10a40198087119e127c134814b16a5126e0a581a710290f9e33d805706920d1430380a719f22bb2149c10305260e8450443e58dfa1b447078bbc872710c43a042ad8296282c0d389ce8527040c5064033829608a4200840b010e103c15281b50296126c26b803304450a2632282e90c8500ce0028071084a0cec17d8429000e0e6c16982db049a0994133825d04fe045401986850c5e1bcc3728649016a01643f687ef04630d043f54033800a01c40a589cd0f0a00cc31b864d0c6a186431e863f09d2078c0bd82ad0512177c11d85c08067001417d89d7006602a4016823105260e4c37386270e3e1b3408183e4872701641a183490c3a02d449c42938cfe016437142318fe608c43688103100508c60038005016a0e8c31181030ffd00ce3c2814b139a001402480330c0e183430786010c0a0a4c02c817b07cd00ce00282fb13ae1e140a589cd03ce1fcc11886d10c5219a408180330e9d08c605a83a30c3605ec3aa41e780aa015c33d41b58296233c0da840b081e135c11841b58542021c214814b028f127c1348222817f10940a581b50381021e212814b080a101c05f814700a6021c0e082a1036b11740fa81bc828f079c1fe81470812101c20284251af2081c0a581b5119e118c247849d033a34a415082d3049a0994133825d0726193c30c864d07d616f42674393891e0e4c254870f09d209fc36586710e160514003814b022a1b7c2a489cd0f0a0a2c156812102ee140a254c48f052e13542f985f709fe14f409080fd04fa152436387071aba129c25484e30e19152607e814b02062dfc3c286bd0cca05945994393800e00143178633052e13542fb853d024203f4081827d0c45079e2048405029611240f38231846207020dac409080a06d4118c005029601ac1c98070836b0ff40a38409084a35e41cf8230828f001c0a58b13045102fe0a583b30451021e0a384090c6e101433d80570c0e079c1fe8685084a101c231800500e2001c05f8343065629e433e80870ce6073c45180850ca2044408089f2817f052c2128d79080e101423181e7028e19ec261839f040e2b9c0aa854b0a9214842c88b4905de08a42128407080a118c6bc81e715862a3420481470c6e1a3414b839f040e123c24e84d512721a2c2f980bf07d2323c27f81b483cf10240a38637080a19ec212800500e20ff46bc8207000e052c114849d03ce1ff41a48345124a28d408d8d2b13de09cc08a47fd908a0d0441c41478296051c11447f78b5a10c440544c394720d0c524423987de383c08f4231840e001c420881f108e20b46be859b10021fdc0888133022a0a6413f4147884a101c2028463000a102403883fd1af20e7c1038007091e0ebc3fe8147050a0a6408a823104721ba438586df00b2040c4004239829613542fb853d18e6016437281a5139908c60038115029619244e6894b10a22d4450541478ffa12742478425080e101423184090296088c126826504ce0974261864f0c9a18d430c863d09ce0a5426a81e3028e17cc2fc858909fe357411c823114d5130e0a5822304ba09943fe83af093a123c2128407080a118c002840900e235e41cf8207052631dc26a85f70a7a31cc02c84c30dcd31de37486710d9601640b3881e8ffb12740f3848f080e1014002840900e2052c63a829318ee1ba438780590ffa0a6411182d3049a099c13e863301fa0fac68947fd87fa101c38584050dd20ebc20484251af2001c08a86df13ae040c1a087fc98ef1014203840918ea0a4c1d7849d091e1094002807107fa35e4003814b089e1b9437384c30532045436689cd020606ac40144c38296088c12682670c4e0fac2614c758c9e113c3214c739082211c4168d7d0241079e214800507660bec205849e813f079c04f47cf85b20b6c11347cd834a055214ec111053a09fa3d0c3cd18c91dae3b787990f4208543b547918f221f343ce87cf0ae21ed23b7cc730f7208743b74c73842608443ba4c6587320ff41ce4c5b89ae129262cc48b0762238a590cb21085e2a52040c023039e02025b8c3a116e110fe00b815b1946116c21f4321864236622f5c33f0bd5313e1db8c16972303a45c84c3386c60cb2617c34f088a1172179c00305e530ae1e58c169853121422f40bb81d230e428f80ba9827003c69c4bf7834a2eda5f0c34318a12f760ce8c9497b70d842cf407f80fe13c25d5c1a5032d2e8e6e285a4973b37740d28c5a85f30c4c17c4b958b6a007c27d4b919a1200da470c21111c1) (q (ReplayFast.packedGroup 6 0x40c5de872d0a05047620283fd02ee05e40798007022a00cc08e86b90c9e1b7c385823d842206d608189ea823b05e40bb800707fa0454202803309ce04740a28297036a1a8435881030b1627ac2fc82750b1106d6273817902ee084410e84d50bda17d42fc85ab0ba616240e681b30db21b343488d4f00e611f436e846d0d9e10541b9832b06c906ce13b89ea823b001c1fe8115084a35e4019863b0c92084410e8ac913d62b6c1f783af15a103ce01982ab05a202fc02980f3023a139c0d9863b0522084410e873f193213520d9c4e7028a0a5c0b2c5810bde162a08ec007022a00cc35c864f0dbe1c2c1478211028a040c3968503024103ce0038115006603cc35c864f0dbe1c2c14781030e620472079c007022a00cc27385bf0c7618fc14884d30bf2162439f82790e5d036e0a38033084a036c07981650dfa191433486a902ee05e40a782130cfe246c0d983e50de60ffc28241b3828a0a5c273829b02c203f408f853d059e0aac13f416196f609f436082bd02c21a4a0b2c0f302ca24820cac00506b20bea0b2c0f301b600cc21484a5028e084c35c863b0cc6139c14b849102ee05e40bd86b702ca1a7c2588263095e1ab425386bb07ba10640ca82131ad213045d2802b034a0f24091853f0b7506560a28033023e2eb429e861f059e334c15c865282cb05e40bb8145052e139c1178165059e14f46b4811e81e7036c0198429094a051c10e86b90c76198c3548491016a0e941d486b70c3e33446ab826f183a132c66b8aab15de03cc0b38bd081e710940ce81a508c60d7c41940db828e00cc07980db0cc618d405c866881b700cc0bb8179032a036c35c80b90df9036e0a2803309ce0a5c26a85ed0bea17e42dc85d30b120aac0d98211045e1aa434f80b50c3e036c1308cd3178610c435682470ca6030c20d83dd094e0f220d9c429094a2b4c242847d0d6a02e437b419582f600cc0038429094a109431d864504221dbc5698c1d155e0e8c5668cc50a0903ce0198005085212940a3814b0e52252448e872b010e05dc0bc817b0eea03cc31d864f0c8a053c10685e50c6e17e42c482ab039a09d431c863f1a9e07a414d81bd06be3812079c033085212940bd877502f205dc395891d12921ca40a581950d721bf40a7820d0d1a06d408f85390a7a14b416780f3055608bc0e682750c661b2c34e86df04c207a414d81b3037906d607e82790dbe0a6c13e8b7b057a1b2c0b0869c832b1cac39485c70b8a0a5c13c81a509aa17e42c481cd032a157c2ae84f7169210c40138b4f126623444a683231a8d021e0a586710c6a021c2e280fd04f2014c0d286650cc20a6c13e82d50379051e01981b50cc619c431a81470cd202e424a84c8828f00cc0da86630ce20a4431a84251af210141fe86670cda051c26a85f70a7a08f41088a6d14ce0ecc1d78a6314d20d0c1f78120847b00cc0da8663028e1274043414787fa1014003821d055a084c1e389d1028e0f9a10bc29b022906d601981b5042e087435c863b0bbe0ff42a086b101fa040c11e45df891e00cc3548491016a1adc30f8d5719a209bc2658c1d19ae26ea2a0c033000e10141fe85df0a8218161fe8601800e0a6c4a845df800a109403884630cee0a560d2881e842f06d40198429000e109410b85df080a0ff4300821114da274453584a1022a0444231845d05360afc0fa82948c0300cc00386b90c760a5c26a85f70a7a048402981a50cee02fc14d85408bbf00cc2148007094a2a744ed8a6d04221aa42bb8cc506b226ea2bbc0330852129400282fb08220fd44dd4217836a00cc07e8217042209e411ec22b0d41085e0198429000a109439c8a6d14d61cdc25284a1075e35e420283fd14d2299c231845d07de07d4324870b0d620a3c08d82170166135440b862f0bda17e40358d5719a209bc2bb80c3014606cc1558589047a07743638d4b0d3106d601981b5055a132424ec49d1201132621484a512191276156890b084a0e7c6bc840508c606744868907075e24246e083ef197a157a156c90b084a12742318901006609e410982ad0d42014c09741b5800e052c0da83c707ce070424e80bf053613241fe8541822a277a264c48f0066001417d841111b2240448183f50426268c354449d891e00cc2148007080a33141ac89bb1202084c35443e7806610943f381a50cee1a34109849514d619fc2028462878f014c48082ad8066084c35c863b052e383c09141b5800a109448581b506be01c40dd82ad1b261172156c0330852001c48688d9094a12841fe8111022a0afc14ac4c905b906d60198429000e109448688d9094a10141fe8463028f0454097c29b017d021e33885c70c6900ce0978033000e12740a383ff07ce04542148cc50296021c0da86d9035206944e6835314b506d60a581a504f228c2043c14b034a273a019c49d028e0ffc1f38033010e193c36f82950e15021e24e814707fe0f9c04382ad036a1b44379829582060a52156c007093a051c1ff83e7022a04bc2148cc5029618fc32482950a920d7c1aa89cd04f2069c56b4295800e12740a383ff07ce045409782ad06be200a0dac12f052a001c24e814707fe0f9c08a8429198a00cc04388cf093e09a424781b5029634442f685f70b7214f40908123016a088c16883c70db218bc07f80fb0cba04fc2a480051b8d0f1e00380050206) (ReplayFast.packedGroup 6 0x19fc05c8636810f24840198429084a021c0648ac88143129406d408380d602060f981be80af00cc2148c5a807700cc2148007000a10940a5803b023210242068403081e129417d839b0676015c22e846303ea067432c805300c6049c04086a90d62020c0508109074624ec1f788e682132ba41f789f481432b342b78a06810700ec206803302321024201840f08521294212805708c606740a5845d03ea19640298063024e0204352860906fe001417d800707361aa44dd86b909221adc21a866302ee05ec05085170b4e2efc21986a28103109419d8429000e0e6c00282fb0102087410989191226245c46d83ef07421bca040c425067610a4003839b010603cc0408acd0422250a040c3ef010103ce473821113d1020e49d82111589020638586f30dca185414884d506fe17d42d4834b074624744738dc104f2157c29a810880af00ec21484090066103c252811d0076103420184290812001c1cd800505f600cc20784a50d520116022812f1bb636ca022caef15ea0e94494403b806600140a580570076020c0a380f30d5202040f881c1037e2f9416b829b0bc206cc1ff86a500d605e4022861f0d4602d41748928810300cc04180f30d52001c214803b010212940a386b900ae19dc0d28123198a06f458f884f12920e8c5f28af4837b1aa400284910d6e10e45c0812f07520e945774123800a0bec0388835109e0ea43f740f3828e00ec040803301061ae414b805702ea001420283fd036609cc300867700e206940de80f3109e383c0918d73196506f62128d79073e0a5c24783af09aa17dc29e8c7283671ac400386a1022a040c5054147807602042128147080a0ff423186010066020c01d8081084a051c202845d08c606741fe86b10d4a35e435c8297000e1a8408a81030a82281426989eb065617dc353853d08da047c347816d17a1051e01d80810066020c02b8429084a12940ca86a9036606f40a38505006610a40038cc507fe0d4c05f41bd80661aa435c842500a60d7c22e8179086a06f20d9c03301061aa401d80810d72015c212845f0cee06cc21a81a5037b187c35b80b5092217120a3c14b03e2051a0d9c0330106015c02386a304d603ec0208609070200b4354803b01021ae414b842508be19dc21a81a5033e1adc05084910ea2145a0a4c14b028f0a6c0de40bf8d62001c35081150526275a041c03b010200cc2148425028e020c22e8405094a02fa041c005006600ec040805708521094041811d1af2101425083b304da0524038806b033a07c42f080a3129608445358d2d113505260a48211125224e43f781a506860f820bcc26b000a01c403581f1008217820a4c82d034a17cc1f041478076020402b8033085210d42508485023900ee02b80330c7600ec0a4864f086a10dc326864107d2051a0a4c0570076052400380050802102c0bc80710c6e069408081150a9218fa0a4c0330c7610d421b864d0c820fa40a3864f09b6136408e414784ae146424985bc807700cc31d80570852001c212814b0076193c0a3845d08be10141ff835f03e2129432281bd092a0a6c08a863f141a09e456d4147806618ec01d864f0522192c04184050c860df423d8cd50ba1020e21484a5023900ee019863b00ae10a40038005084a1004203840b07360cec324864505f600ec08e84d9020204544eb894b04220e8c565403b800a101c20582fb0c8a00cc00384010c92109419d8429073618ec0ba814b09b6135c2308101137606740f88115037a275c035828902a2024c3208545008a141c3b5801d0075015e0198429000e0014212814b00ae1004203840b07360cec17d80810c76191431a86430c92053c12986370552040408a863f0f0a0a1c0bb808302f2192c2758149028e180c2e981f309da06fc26b872482f30aa40a5845902cb07d40df414786fa11fa041c275036502060418080825f24a46ed8940823b04741088dde823b246c10989488107020c26b80bf817e036e50f8920817f0844043c21d15b5020e4a5821115ad0206002840708160bec0198007084a100419d842907361aa43588081022a1a8408189d714120a4c1d184d711c90206200829f0201015e0198007000a10940a380db1af210141fe805704e6020c35c863b0cc61a94358829702ee05ec115810101fa044414d812b08c601c433b81a510820484195853b01021a9c28080990fc60214304408380ae036c1fe8405084a020c0a7808708c618dc346822b15ae03f410882130b8d021e002814b053602fc03581f3037e109428240838106021c30080f28203001c4a840f3800a109423180711059021e02981a5025e198202bc0db07fa051c0198007022a015c33186350cca19b408189eb01070844109808680af001c1fe8115084a1014019800502ee05e402b846300e2020c0a786370cf21a1411e8276810719dc0d2885080af05e40bb83fd0066047402b86b90c761a8414b816504ea098a02bc11d080a0ff40bb817901e6001c08a82770dbe18fc36c86cd0522015c10988db0c7e001c00281010cae04fc04181630d21020e00284250296020c03585050381015e0a284e7000e001426a85c50b8e17e40298057020216243058657039a2f24041869084ef001c1fe8115050e098c13c88ea84c7001c08a81b304c6139c269873f19310596273814502c9098e327870b028a))) (q (ReplayFast.packedGroup 6 0xd540a589cc810700cc0a5803b028e10a4252810317ca036c04186d10142052c01d8147006610a4252810317ca036c1ff86e3010e0fdc0d981b5042a23fa0dac14b144e28ac1a08a228367021c0a5803b028e00cc0848429094a040c5f280db0dfa0a44322805301fa048429e85f70892162a041c005028e040c08483ff00e200cc0d9814b007610a42528be501b6021c37e84930df219140a2829109ce014c212829b0106117421a866904a6058407e812104fe14f415582bd059e072434941b3810e00ec0a587211421051e043803b0852001c1cd83f50456028436f84950da1040e01980050852129401d84250296051c1ff8b8301b6141408141478066042421484a5010e00ec0a58411067e05dc0d986fd0c8a0a44081844906a60d640a388f7047223d20a3c0870076052c10a8a29144e28445118c51005616b45124103828e021c01d814b038219fc08181a9042a28aa0d9c0870076052c24a80db0c9e0d6405c81c102061a320bbc70b092a1bca084c42900661294043803b000a052c20682fb0212288c51d821511e10426214800708060e6c002840d05f600cc252803b0296042406d86e30de60d0c0bb81ab828e204a0bbc4250806103419d803b0296049c4e64147810e00ec0a587e5042a201a084c4250806103419d842900661294043803b029603ce5138a4b042a23d2043c087007600cc2148007000a10940a5840b0802101c20782fb06761ac41cd86a901b6136405fc9cd02020452043c03b006610a400380050296021c25286a9017e103420182fb0736036a05fc08701e602fa081c8f903521f92079c033000e1aa421484a50076052c11580f3073623fc52f83a514a903ce01d800502962e0c1fa80da817f00cc00280870d5210a4252803b02961a8405f8b8301b60fd405040db981228dc52883a911ed02860a580a1146102fe01986a10c7600ec003814b0d62045408189ce810f00ec019800702960ff420480870d42042408a80a184f2273a043c033081210141fe86b9084a021c3008462810f00cc204863b080a1a9401d80050296020c33b8071089e01644084083800a052c0e0829b0105010e003814b022a273201dc033000e0014212814b007611240218087034e19dc0e080a107fa10142048d790d621a9403581f3037e0a6c350811504f228144ef834113ee0bdc1d6831f072502860a5803b0892021c01980a1034e19dc0e080530d7210a400384a50d522f9406d86a507fe3314206806506aa26ec31d8609052e02fc14d81bf05aa07a40fa827d0d1e1ad407e81cf0139036e0a5803b0892021c01980a1034e19dc0e08be50d52014c35c8043067e112c35a81f5037e0a14153829b0c761a8413c81210a7214f42cc85f71a22124435b84350866198c35182e907c60dec18e817b0aee274a050c087007611240198005084a052c2058401080e0204352833b05f6070433b81ab09fd021e0218211042600ec0198429084a069c04383ff0816101426484a5014224ec19e8d2d06da2182050c043042210a40038087198a102c0198405094a084c206894309920ffc19f803b034e0834224814b01420d6c0e0868d0c6e1a141f78417023d02860d382110426001c4958a01086203cc499811518962f9a043c03b0086084422480330852021c04080a101b600ec22480870102014c0218211041a084c204814706821ba42be8642828f010c1088147076624b20a3c0430247084450f40db8086084406d84251af224fa06dc03b0892021c04080430422084c0198429084a129449d890d06760fdc50080f2810f00ec0d380430422084c2248033085200140a581c107c2036c346844b0d12048c04382fb094a1fc41a4892a810f052c22481c1081218dc2128d7907c21fb40f38607199e160c0434123829600ec22481c1034e0f84021821101b61a3410682130066048c1a08147081215f431b41478852001417d84a5106d036e01d8005084a1004203833b05f6021c0918230810f1fb41a48924808700ec22484250296036c021808708161004203840f01020cec0e08917034e0322021c0db0076112401984290296010c2058405094a1aa40d3867703820d541ad8aa9122e0ea4562404380761124019814b008602040e081a70ced010e01986a501b600ec2248429000a052c35c844b089e1ad433b81f5038206fc16b82a7053618ec035810907fa2e0c25286a90086245c489891d07e60e845684043829600ec22480330cee070405a861f01f6028c02186a305d2298c696889281b7036c01d8449006610940a581a70cee051c19f83ff081a0424139829b167e06fc1b081e903ea11d20a3c14b0892070401980050d4a02041a086b908961ad40fa81bf054e0a6c0848b8315650426350863b000e1ac408a81b481b700ec224800501b6042409181a707c231ec17d83b3105e04be10e87e8824711240d5834507c1042606d803b0892001c002814b01022484084821d073e0ff4204807100d607cc0df829b022a2b6c1d983af13d62acc6428ad0810300140a5840f00e201ac15480808213036c00282fb007600cc21480071242129410e8aaf06821b8c1d180b9159a190c201839a81b700ec22480330852001c0a5833f198a102c20684051242129410c821d159a29b40d38d2d01920704029806506b62abc1d18c850a26183c04e86448193) (q (ReplayFast.packedGroup 6 0x95e18f8c1484ab02346d2808e847b0b942468cac847308e4468899b074626c211cc239119a0ea44cc4239874a0e84463408585c20b8c04283708463246448e83a1122508be47b89430426246210cc8131baa20ba0fcc40b0b8506462628d37088207e40c8420d876225f2105c3ad073507ee1a08b41065d07ce05687a083cf0ec424582f505e62e020f2c315003e0c1c19883b707da0bbc1cf839683c7149406741e187f235020edc21317dd00e6684803883830fbc2d185b30b9906f615d82c5021d06ee0c2815a836b32841fd80891b2106ce00c80951ba213ba0d6c307070e0cc20d5c00303470f2c632411f87fa0e62059c0b3051e0954295811e834330742028bb8832b0d4467c4181840233f470e417985a20b640ec417781962de20b2c0170bd2056c10381751c3a1e4c1cf82f882c310340884149869e33e20a3c54b02a5028608880a1022905060a089ab079a2c020a0c3cb079e2682090c2cd027904265b6856b03a5040e1bb81e10b9e0d9a080c2cb09c503ce1088215139502fe1d682f5062602fc2f8836106120bec6238011091612341db80f30862355400f887081e72a242d08b0f148a1f245888213003a032611a8bee817f30fc1cb40b996b2346c13684ca813b33fc28d809c816b09b416e40a7816602d435540a1857e050204fcb93173d02761c1809e810f16042b181ac810712145d34081970634ba02bc44706a233ca02ac99112e6084c4dc404392f6260c1de897e807710c4584403588622692019c1a51921001e3a1813e800b0014212814b007600cc2028407081235e401a804300e2118c02b80070dd21a3402c881100aa133a02bc4250066101c20280350086118c002840900e235e4043803b0296190c31b8c751456204426183b30105001e0038057084a00cc2038405006a010c23180870076052c0408a2b0107295c10a88f8810300d40218425006635e420280870076052c0d4867b068a03ca003c057084a00cc2038405006a010c231803b02960ecc00380811455001e019814b00ae0ecc2478087052210942038405006a010c2318005081201c46bc803b0102130c26a83e10bf2068447c814b084a00cc2038405006a010c231803b1436015c0a280870522139c20483fd000e0824059811b1392189c0888589084a00cc2038405006a010c23182730076052c288896f01ae08bc35f4081806a010c21280331af2101401d814b035219ec1a483451469015e2128033080e101401a804308c6001420480711af20e7c01d814b100a203440880551012133c02b8813075e1fdc40740578076052c0028033080a102401a804300e210942038463102235e402a84cf07c2068c403880504e6021c10a820b0b7e07341178b7480ab00140198405081200d402180710076052c1d981aa806b001c01983fd006a2c4c043803b029628c447f821514bd010e01984090c0900d621280331af210241fe803b000e045402180a10db100ce01d8429000e0014212814b0066102c200840f05f60cec1cd803501b61bcc02a867f0552001c0a580be80ab00cc205814b0076001417d8007081e10a4200839b006a036c3718645033a016403881aa806b10a4003803308020e6c212840b0676001417d840f0076052c02b84d9010204040e08115139a1924372868500b213fc2544033810e00ec019842902961294084803511f6015404180c9013a036c5f2819503810276043814b0066001c0848429094a00ec01a88fb00aa02e41cd83f50456028431f408380aa00d401980070852129401d8425029606740418a5708c6065466280da8107021c0a58033000e042421484a5007600d447d8055017206a463a8813198a2f9406d4055810e00ec0a584290066129401a8a2d000e042447d820f0dfa191404e805514ae06a422788130dc60ffc66283550de6294452583ef0b81015604e819d0106052c0198007021210a4252803b006a19145168a1d084a118c1ff8cc506be0d4c3798a511026292c02183ef00aa09cc4e5860f0a2204440fd80a7026225c204ec083010e052c01981090852129401d803511f6191405986290dfa28b41078a1d0cfe027452b84d5032a116c2fb8a3b08221b8c29e81031026046c1a189cb07ee292a081c64500a606ec0bc81210cd203f413c81610da1027633f808308f2021c0a58033000a042421484a5007600d447d8645016618a450e8449038205946968be505ae21fc51d80fb0a26028c66e4083810e052c0198007021210a4252803b006a23ec32286fd145a083c50e86f7010619fc08184490896070469686e300a62f94662835500ca28ec5288a4b0c1e321404e4103807610a401984a5006a1bf437b80830cfe052c5168007021223ec0438209041e1cd43998a1d084a295c26a845d06a617e41ff8cc506be1bcc0218273029215fc0ed822f0b11020e212814b033a113422f8a56806b00cc0848429094a021c01d814b028e040c0298be501b61bf43228291010610440bb8355008606cc07e81210a761594080829b0cfe00d437b844d03ca06b201ac429006612940a5803b028e04240818be501b6021c37e84930df2020c0bb841106aa010c08082d7053619fc148864500a606cc07e81210a72154c21a84330cd21b8412981e3030200b401a80fb0c5105960a58164836700ec0a38109010e020c0bb81030822) (ReplayFast.packedGroup 6 0x8c412d83a31599027e204809e8b030074431457d8ad61dca2bbc273183115ae0b4851a87c30f84019c4f70a9600ca25ac4fb0b262ccc25a8b368acb13ec2d2834318a6255a2b1cbcb028226a47188b148abb09e4102c4f7051e15cc10245599ad2084c1f84553867e331c5e2828083eb00740138782831b06340fa454d886216822a4c167166d05a60b8816911c100ce01981631a610f860b7816907c22eaa2a2c01d0ec51506095888c8a7f0d046df453d8342388c2af82e1038a13ac1b08e1716c2209229dc39f1aa114e65ed81c485ff160c17f8c1c8a5b0fbc692452b9b620e7c17d833f168d127624e8d2c8a530c7c5ec42ff873e0bfa28dc211074d146659a82791195145e169813e8a27084c2484503803a1d7a280c0ad028513361d88c2688c70d0c0ce8bb688a70e7c70d4307846e0c1a0c8c2ef08c60cc2079c9df01d703ac229843101e606444ff4491803a2e220c8cb7d0342047c4f589630f2e110450640f3938227145be811f12a6009c11980f311ad051e0d28748823f068418f819081d727dc08f8453139e124428089eb141a084c2cd896307a235bc07581468923273c2818501140a11bc266842913ce14444af446f8912124466683d108de21aa281c489086227fc265c2e109cd047e229811f13e2270c4f085030995141610882008a0712340f983cb12b235bc119878d02f6238446e42d58196068a08fca0905aa114c280848d023e282a280c43113fd0b56229823d1411001600282d489ff00145cb423d800a08f20bbc00502ed027e002809e84f7001413d4067800a019a27ec00516f113ce0028d4489d700145d044e7800a32b226dc005171513660028c0c89ab00142ed44d3800a2eca268c005173d050e002814280170014005442b800a10aa266c1a7073510561d383f182d205c46c143a7966e059c5f74375803a320a0a8c34102a216442d18c6705da336419783a706ea10541f843c3834e073c268411f8796032c08f8d3e87370d041e1839f07362e6c26682070ad913467108b631845133e0d38748899710c44f644c984222e22054c31f076202a41ff82f48987001416f8cac81e703cc5f7445388a6283a25ac175033a12c61758879050112a600284a888a710bc4ef410388a6105408144af879a11f2254c78f17421fea24ec33f0929115e2218456892b067414041478742084c6cd8146892704dc0454441842611e20c8c00505be12242628bb30322110412f8d0a892300145d8447f983a10142c14439887212da23ec48b015a047c597447b802e095a23cc17b0466360a0d1c48d0345118e1cf83ed072f0f34056839688c3338c22fcd59096d116e108871a853b0a7408b4459846626f222ac1a5192911462188218889f088c25140e181c212d406f444d84f2277a225c43107d1001e00380e0887f10c455f442995ae09e45054425868e2a3a20cc0fb01ee098419b43f3985e10046974337815a2d1219ac3f3017e0cda184c309066a0fcc05f4309861210841d68c40882f02bc208c3ff080a0e5a1f4c9ff04f22afa0e1c7cf0542070a1aac3b109160e520c0c23303010d3e1a7859686130d541a68309075a0bd21aac34d07e60cda19ac3f3066902461f9833706aa3314057809085ab004c2c24255881a02820f3c3ad17c902a618f81e6812309540548c9f05aa02420fbc0a903ee333c16d8c3087cf335c1e7839f18d201921f2cd59059d0f8e1a48cb1198106ee0dd82dc82a705ec0a943e1994e15621eec21113c90f26263818f1aa50f1e11082dc878b0c7c5e943c390ea23a42e141f1803235a205ac1f101690f06007815a877b10bc42543af81ae022a1cec1a709e50e6e633834116d50ba600d833f1666386c05d819d05d2046401c806f812601ba1c3ce2d1b950e0e1a18d9f1a610dfe1d1838a827b13c427d858d0b26325a06cc0d902790df61708b8486f7331c2f5828188860a02030c11b00c10dde0878403022d0c2e189836106150dce6bc8b6483c704b407481e318710d6e1ad8359804e0d621adc35b10ca00743ad435b804600841ad436999662f5461a436595a20fbc564435b80321dea1acc02100361d721a9c23701a50d3e2dc83c486970edc61a433d874a386a19dc22d17dd0c76095808a860f00845f742ff867e361a17cc34118ce0bb41cf831305250ade243843c83db07a40f68da082130adc084425184a214a201cc01b0071096e247825a85ef110c4b3427b85c613f20a5c2e3029506ae24681aa84371314244849f054a21d201cc0e9007105460d3854b0abe05440aa8199032e094c0ee821304360abc13d428d8682069c633858f0b262cc42c3854d0332065c22a815102aa0abc0ee828d09a2094c64c42f38006095a167c3d509790aee21887e685730c5404e428f84f22da212dc231074a0ea45554219854e2aec2eb8a24825f0a3c10c812f100d03be12d80ee8087010c15c8a87077e2a6215cc3c107862a0a156c42f12ed0a9e1538211042624ca153ca4311e50a5e21689dc81df35241f585e701dd0a4e2e184511a6d0a461e5830a835b13ec2ca85a5035a0bfa147c219042a084c3f24065891a0e72028c583064a304c42d818b00ca014407cc26701f1052e009814b06d2002a144c34116e10a162ec8345012a1674284805e84ef028c2ff41f583ea2e1a13ac18b064a10fa131c01f09ed))))) (q (q (q (ReplayFast.packedGroup 6 0xbd205cc4a701920154079822b03420c7c05480b91b3208a42d38191182e121400a813b075a0e443c882f5067e1034082811d1ac204ba064c055019238e456440c980aa38e445980c91c72015452740c98196015471c89ad03e62a4c05682130046068c0648b1c83e738e44d684af1635032e0658055035638e450180f780aa2a4a065c4db1c7201540658a4e81a738e452740cb8196008471c805509ee15cc65d8b1b02a603dc58e40cb9c7203cc71c805501a603dc5768b1d019608f458c40d380aa068c0f9802109ee15cc71c80d3180e0edc632848b163507ce71c8237152107c6246842a82b3084448340f7860e084449f40ed842a2872075cc1111d902fe21787de80ab015405f80eb091a07cc615815910cd01560f880ed01d6009c1708055091a21a461580f683e303b402a80eb0356166c103815d01f712341e5815108720c3a07bc0bf11260dec44d40eb81da03ec05fc0eb00aa0b8405f848d10d207cc0f880f71856261a0f8c0bf01d6056461580ed070a068c28c88ae82b312340f982e100aa21a44fc81a2817f03b407580bf01da01542178159000e2bf20acc42f04b2267205fc159088602fc21789bc82b3008c27d842f02b20d040f883cd137905662178b2a81d7056461580eb04762aca0acc0eb00aa03b40ac842f04b22ac20acc02309ee15442cd82070466056212cc0170b4d03ae1708259091a03b402a886901d6008c1bd8ad681d70b8402a8259091a21a4076802306f613ec2c983cb0a2210a40578d3f07320fb41cf80ea84b303b411d842f05ce03b4011825909160bb212cc0ed1a5a06740118ad904b22b54148c281090a102c5d4425999160ea448f423b81da08cc2cd820701da008c27b855100aa05660118158832302e426c831f08ce0c3207bc31b131d015607b805502a70f2c0a8886a81ef03dc0a984ff113d054e07b80ed032203b402a80f705c2122c273842f15aa0f0c71184cd0abe385c55840f781ee03b407dc42f117d03de07b80ed085e298207bc05501da10bc257854f137903ae17783130521015602a823d01d50156075805503e6108405fc0ad079a121420882f708ba10041cb4055817e03b402a842f10d9015607580bf01da008c217848507ea25cc02a84b5133902fe05f80ed004e03ac24283f5085e2ac45178ad9096a087448f40bf81da03ac05f8233085e110445e88810646084c46982ea817f03b46228573046610bc05f8a5d17d223f205fc0ed085e166c10982111299001e5c680ad079a0c8405f80070832145c07d40eb81d603dc0a9848d185607cc4c382d5131d054e07b80eb02a603b20c8c42f145d054e2c783cd1b322e3460b831306c210bc56a8c0b156103de07580f7079612346158d6f03e60d6c27d89b70b92267a07bc0eb01da03dc11a819102a622020c8c0ed01ee08d4075819101da03dc116823b171a0cdc1b0812b004605b412c423b81da008c07b823501d601542a440f781d603dc0768d7701da10bc0a9c86d117a22e41e68d99042635bc60b83130eca22945f18b9902a503de07680eb01ee10bc0c8c97314b20f346cc8b8d182e0c4c1b08c0b147903de076842f01da008c07580f7079a01545f740f78046305c5f784fb00aa084c2d2859303222be2075c0eb091a0f2c07b822d097a054624683cb05c2271c21540f781d630ac1e58d6f091a03b401380c30652068c188830f015e0d8418980f701e604ec6b5859f0b260fb41ca839f05de2acc18588a681d703b411d815101da13fc45f8d6f076e07141b0802706520b8406980eb015e13ac2d68a2f0a7a2b522d6cbef09f604bc2d285d9023a296211dc23304762b720a8c0ed070a054418f8c25075a0d8417a833f1ad62faa0a8c42f08820f0c5968b2b0e96298457e874d0ab205421e1ca2f0f760f0c56a45a7875a2eba220c89f117a1d94220888089ff10bc0764359840e386a176c2e105da0dec558430b8456267c5ff892d0042311409685610ae6343438842ed89ce2b520c8c3cd061e2e341898361032107c62d28593065a0c2c17640ed94e20d6407689851b320c7c53f40ed83e203b406a8417931a2242076c35909f6164c4c28d99171a0c4c1b0859f07da03b41cb435983e20d6423d8a7e86b307c406a8359082e3654550441783e203541708417091a139a231c01309b5035606a84fe882f2a9411b889101860d6c3d884630026208c4888417012a31c401c446397de1ec41038d0702be118c41144ff85c2003c005423185ce08c20f1c01903c50cd61a6833488fb0b9427f441794e226143d88aa518da24421facc2b015202e2148cbdb0521076e00d81da86f7032c09e40bf879a105c05f41f186f629c419483f501e60f346b7847d1442224455181f10f610fd61bd80ad079a305c5c6836107ea10441cb82f7073e29fc59e8aa086f729c419485a701e628841bd8985004222421bdc27909ee157c0cc819d1b860a3c0e384fb0b4a0dec55045a78b4e28822d4c0af0b51169e53885a7112224444c2882300420f722d4c3f5162502fe1fa80be84ab02bc18f83ad05ea0fd412a45a7815e049c1fa80a08b43028c5e6459d85f610240354599873e36e20ffcc6103fd165e0518dad05a617fc5e28da08af30fbc13c8c6b0baa306c6e745698ad215e22c7c42f1321162e2c282f3125d16164978077124d14ee189853a8463) (q (ReplayFast.packedGroup 6 0x45ad8b3b07120edc18783131b69047627d81018b2a16942c981e480cb0f3c03240fb80220d74051859c813f0d445a1408189f2330203ec003010100be04f807d005e00c407d801d01d713ec07540fb81f61f7a05ccc6f065d027e217807d813e0ca407d87af005e0bcc0188c2504ae14a44878361002a03cc108882100fa0f14447407d97e202e403e409f820200bc0188c17076e30941b0891118fe2614179831f06520b84294811d071a03cc44883ed0262027c0b082f4823b006406ac4fb185a169406a410181f61ec2075c5b50b4a0c7c60b8c25076e0d8427240d5865a0e7c657402f805e10bc06a856b01d610bc00e87491776067419f834105022caa075c0fb0eed035608e802f94fe00c407d87b1005e2442041c3a112e900be10883a3070e317c291802f09f500c60038a5501aa00c407d800701d604040418513028e212408f83bc8203001c40e81a501f61eb408080190036222c4bf8909042205542a38b31033209cc682410187ba2422075c0d51a8603ec0418101003a00042a1817b000e372c075410181aa350c07d80d50062005426a8083000e25fc5eb854b152a2d2c07540ed800e0b8442484f31095035607680d5000e0b840808491085e0844117812f89e62512076c0d5000e03ac108849114ee217c54a40eb9212133c4a040d581f6001c2be87ac817315cc68c407d803206cc2a0859e80630ca400380f30062286400380fb0f3e007428c84c114f621f44b68e3114a500c619480f30062035403e82790172001c18f8c43103a0694075856e81ab001c0768a010a32035459040ed84f22a5469580eb8422242203ec0fb010500c619480f300fa03ac13c8031017300741024031800e0ca4079827900fa03ac05c80ed12120844101857317ae00c44bf846f137503b600382e114ee144c2798af081d703ec00382e10f5a156421787d509e61f5a03ec32901e6001c03e80eb152a146406a40eb8ae2069c5008a97073629da06ac007152a22d42608e31135d01f60038b211b8628042af8e1714ed01be19f84f10a6215ec096810b020e0cac08c806f00f9020e00387d880ab03540038083007e2b040768055010600fc51382e109d603ac41440ed868e068455440eb810600fc0d28e431a5a225a02ac08314ce00fe0d080d5010603ac01f8347156500fe04180eb007e001c55584251ade0c8c2178acf00aa132a075c083007e0b8427580eb156620c46b783b719562482075c2e109d6001c5558a2910560d0c0d28c490abe2ff47218898807f068406a812f010600fc064c34714c500fe06480f3025e020c17084eb0282002c5e9836f14c61ce439b8a11102e240401f81a506860e8c17880ed051a03aa0a0c2e109d6020c0168a630e721cdc4428a11102e06941c183431892152c2af81551756066412981cb03a20a1c0bf412f8106001c534408381aa068407d8a4f01f6020c097800705c2050403b84eb02a610bc0b78d6f07a224fc4f189ac82df390c458415382e621120a0c0fb010604bc0a08aeb124a35bc19183b707a2265c11988e1179e05d46878ae8828310bc041412f800e291c49b842f162a35bc1e8816b1351020e09780fb000e0b8453a8a1700ee13ac40d81a5120e020c1d18d9c825f03ec0038a8a81f7068406a8153025e03ec0b7834307c205020b7c0fb025e05bc3f9856b102905c61d1897482df001c03b815082a70354003812f00ee03ec0a8815314aa0d0c6258bab02c60e0a0a9c0071099054617084ea828323fc1d18d6f038a0edc1b08c1e825f035407d812f147e35bc1e8892d02d6267a097c0fb023b10bc57e40fb94fe040400382e100ee13ac07d88228203001c54d40fb868638cc48840f7874623fa076c007179a0f5a064c0ed01922b22076c0ed04f215740b8816f16e903b60648a9281970ffc2018e048193390c00380c906ca34cc06540eb94da13cc53540cb800e29a40658898819334cc06440cb804614e2064c007116e146454d40b9800e2a6c2178b2680ab12b421d400780aa0f345e5800680ab001c70f80548153046c05d408f930a2fd4488408382b2285a02ac00700aa023c054899114de2b1c013836f078a2ac40418d9515a902a604782ad085e023c02a800714ce0dbc5e983c51c860c4c53187a50106006c6028a6a811f0154003838505fa0dbc5e983c51c860c4c04780a90172158c4ce8787003a020c60289b4817302a402a8b1d000e0f145e983130152023c013836f010613ec57e8b2b0b262f8a054c42f011f001c5e983131c860f141b78055011e260c5488a7d0f5e006c27d80830b262f8c54f408f811e2612041ccc70202020a047c237000e2f4c1898e43078a0dbc05485a914fe2a8c05c846303ee023c0e3810101062a841f1882281731ec40ed8a208153113462e857317ae1ec2050c0eb042203b2048c18307810156003836b19f607142108090800f38e407b80551406001c1e5848d0356054c0a880fb096e057467584c7044d001e71c80070192015461588b1085e2222003c0c90142001c05480c900aa30ac5264007819202a405080c900aa289c003896b182e09541db835301e5028606480a90142032402a82fd1856068418f8c170fa236641db8141127a09540f180f28143032405080a9869a0c22050c0c905e6129c06480b9063e02a46cc8191182e0e441c780a1081a) (ReplayFast.packedGroup 6 0x10c449a8ae316160a2458740db800e10c406d81659826067469688ac81b710c4217832d01b50306009825680a300f4009801b00a20304041805509fa059402e8ae9124a2b9417587bf042a0e947188181132d059655483471581030621880071605014600d803d02ca004c060805100ba00fc0e687c081830a4406080130316216c6758d4d02a5030621880c106ba24cc498892f0a7e248a0b2c2910862004c028800701b6136c12540db800e10c449a8007018310c45718b0d161e0ba46fb40518522004c02884fd028e2aca028c05108622aec48a8ab705122a9a028c431085e001c55d8915157a2a9c1488ab90682036c1908daa803700f4009801b04ae020a00dc03d0026014400d83251829006e0098257086224d406084310026006c5fd8b0f042a0594061841f0285059658787c9067a269a00dc4310f8a0c64583801b042a050c6e6895a80a314040288007086224d41c2800708621f2400d89a68183004c2188257157d019e056887280bb01dc27e405185ca01446098583015a019a01ec2ed007a070c146842f08620174422893f085e020c0b68165018105b600e81f5055a38c43e840c195da2c6c02cc0010a3a13dc2b9855f042a0ea46d58be9018205b402c819682cb11ec041c431160501764148917158a2b1c55a8ac10f6a132c23d83a5003a1df4554830d112d00f601e803f000e0bf40b2847b0616096c02e894f010624b202ec171007e001c57d87c1039a0854102801d114e1c6c4eb81cf00b9096e3f9883910a61d5c1d2801d0611059623d8921000e00fc418825b0f6e2b340b28aaa865f0d441c0403d85da10c455f81c3086210bc41f803d065a2b8c1748b0b1b522f8201ec03d065a0a02040c08102da2fba081c431003a321c2d285cb000214241a281a901022d9c6498103065d0bb6176805506a20952176c2ed070e0d5458b884516361f4c5768b19074200746e4435588620d54185838d071e25d41d183a1129d0e3e57b87c10352073469688a6871b1fcc3ab885106ea20e2185c431109a0c2c579425b90622b6c559825b12e90e1e176800708620d5641f8935161e2c34174835515c50bb602682ed086211ec55f8b03007b2c3c49a8215007a0e0e2cd89a685db013421882ed08f62c2a176c00705d2001c12a843105da0fa400b8311192a20fc0d48ab885db02bc00b848d075a238a011c02b004622aa0aac01305d9003e0c58155001d074610381d0870310bc2188ae086f700ac011885c86df00ac01389a686d7008c00e875886cb0b8c2228ca886bb00ac00e877085d300ac174434f80561e0218cc02b19390a261d18291161a320c1448b3d00460074013862506c222b43e485a1134d05961a1801d1b5500f600b82df0f922c3c10284d10c4900de00e80270f11006e00e842f05ce03a45eb8c3909de157c28f850702ca06740cb816302da00f401b8bf500360f7c1c0841b069e0c621aac3a91b910cde15e809084eb26dc70d87da81230b740d78090809b09d4026400f801e062c42d80f9066d0136007818b18260c946758bc700990d4e1a3895a86a30adc0e1c00f0316304c42d8ceb0386089c1348d52856f003c0c58c13098a33ac15b8b5683f30ec462c8c4d015a0ffc1aa81f907b10736003801d15e613ec2da892d15f614cc61a41c999a210ec0238d5280bf33041a285d9038e338402f408796d21c6c64a81c9039a0824107808686930d246de434b907e33c418984c505f210ec586424b87d2304c125885a866f056c6758bc7009107c617281f0865b001c196428d800e08f4146432d847a2c42195c48d0ac90c8e011801d0ecd0c86015802713110c6e6318b0f088e125a188c71b040e2f740af430f805600743e1429183720a42186cc511b9234b419f84950be50c2e1a18b0b00aa2eec00e87d88613380c41f430780460ab402a88a885eb01543da42f180461512177ce3915c90176139805c85db06bc0ad42eb885e38e457541bb83ae124a0d8c1b103750ba600e87c885ab121466d42ad804600743b0425980460962146c43107750a1e275883c850310c458542598056140a12ac42f04a710c4588422f885e2c420b0c00702c100be0a6802e819700340654147800e109201fc329007d01de003807681b702b41f340d3910607dc0f980d3148238e40a340d3944207cc52280d305c2036c117802304a610bc2798a6084a728fc52d8c8311fd08ee0118e0c845f008c07540db83e6036c5224205990e16d46fc40db840a07dc11780db147e008c11d8a5b093a314211dce07147d08be01184fb182e297c47f85b5069508160f98a4f1c7229120fbc1f3000e29120f9c431144107964b6800712d101be0ce806e80f7123403d41e3927a13cc49d4113802a0d7408941db898a122c24f821b09b9074608c80ba82270bdc17d407f890a0fca03dc2e3088e10aa02ec3ed0032000428484ef0a1e025403f807b065604ac02e81190225072e1ea84ba838b2c2c1a38ae2835716141a389228347111c23e41999c7201543de40d5982e30941db836101a906461038722830738e402a417f85d21c620b9c4f3129505be2058c4c82c32b940188aaa8173000c1018b5d0ae60e7c2d180b8828f051c51440cd87fe01aa00dc01b01d203320aac0a3001a36b20a9c0a3001a0122032c0ad00c9051e0188a4680ff006403f414189ea))) (q (ReplayFast.packedGroup 6 0x666170844a832f065c0cc41b185ca0b841718392831306240ccc00d0332076405281eb1b590666172842705c20b0c27082ce8313071c0c48197801200340ea81d701960b740c8c125042e371a0c4c2e301e603b413c819b0abe0b8c17282e107f608ac36d8c010e810616359866f029e1a1a0c0c0a3075e09da0bbc26104be054a0b8c2a31b8d059616182c5011500860108027112103ae1ad80ea82970e8c4d9414787ee34ba098c26704d60572015c02b060d047e10e89e481ef04c40658c36817f001405f80d5803628fa05fc00501a6001c52a8bcb076e00dc27d85b501ee0e2201bc0051c72007401b80550f4500de01b8e3900aa0c8a01bc01d1c7201543e980370f7a38c4017401b885e001400d811f017e38e458e40bf863e051c002801b023e00bc56e401b863e051c00d894f03421de42898920803702fc00e801b1c722c6c18f800701aa2c9200dc01b017f0c7c0a381a10fba08740a58d47017d052e0d087890b361ef200dc31f028e05ec00d8c4f06d1006e00381a1063e051c4a38b2500361f620a3c00517a6034a099c00712f610b411e8982825f134c5514103885a2a92076c0ed02060f843a4819d034e20c41418ad68207066421f40ed887e001c00280d314522f4c72183c506261e6451188ef0746321c6bf40db81a6001c1e28a3681830a1c3e34065864a343a02fc09d0e0901761d881db09ae170a02cc4f709f613c42af85a50a16017a028ccd707fa019200dc21d0921004e0098067035e39040484005803638e412a801b04f6001200dc05105c2016402e801b000a123c21781e280b3017400280591a0e06e406084cb0886126461440c180b201740dc8c13000a341c22b83271995016602c82e1000a017402a8007003610bc076812f01d6036c43187f280bb006c02e893e810f1314244808709c21c8c5f2886b0972081c1cf8b5480bb006c4a5805d0182006c028801302ee24b2060c01b1296014402e805500361fcc06080ed885e0074013836b0ed238c43bb40c1868a2eec496405d88f6014600d803d886224d200dc42f00a22c74002803d00a2006c099805d00aa05b40438489098a1c8c2708207067612e202ec00705ea2b045638aa9074611bc39183591315006e01e805105c20014217801b09e62c7200dc133007a0154028842f02da001c58b8aed0746006c6e48b18803700f40038051085e017458b813315da0e8c17e80050036210c23787f50322060202ec03d00aa0144217816d000e20a45618ac108f60d245764051807a0b8400280510182004c22b842f01da017406d40ed885e014401e800505c213cc56e40c1807a0b84002805100aa10bc09980c101b60e8c4ba84f310a9036e2798afc818310bc0028007091e03b43ec858115e5014601e80550206030406d842f000a051c009814b003a01441d18311191610a459584d50e46081c13a405185fa004c002831115fa09e4028887b0e45052e02e87c0828f1ef400e8ab30746322c56b40db885e001c00287d9190e164c2e58af301b60be4593413388f600f2060c03d0182040e01e805508f6001c09981470f8220e40818af6828f0e8c4ba838c82671f6442681031645036e0038b2281070b0c38a403d807a020a043c013031206bc0aa815f030a0f1a01ec03d086205942188087007a10fc02c8013000a062406d8d07040e088421781b1115a2c4428c859b13fe107c4d381c90266090c06f40db84b200140b88147091602b4571813d1619021e02c800507662f9201ec059002600140c480db029610c421f805900a6053401e81710892341c10387470e8a2b8c58582e9074637342cd80870b6227fc2bb89a682e32b8c5868b0b05d2320a01ec013000a0b94245803d09ce051e1a7800509162b8c5868311028e04f20a5c431087e0164002801305be079c585825517f61c8c4ff820709a20e0a0a3c0af07d1036e60981af0372003c05181ba80b310c4581843100b2001411782b705d2001427d85930b960d2c12a405980b202062188ae280b3016416f800508622c3421784f31621019e0c3821e80b30134218883f160610c408187c8803720ec02a8752800b006c71c8431126a006c002814b0386020421f80670036001422280db00b20c642f1825880b310c402c84fb06fe2c1a06dc431003600140a5883e810310c400d800500fe2b8a033c01b000a0d942468254800b006c71c8431126a006c0338431000a111c58583390636156a002c01b1c7210c449a84310036001402b8ae2800b0014040804d065d02062188b0f08622c3410a8431107e0ba404040678036001c03d8254800b006c033842f0862036c0b88231032e051c0024197885e10c406d8ab7088e337c1c5836d18c622520b8c4311c72015c5534067803610bc218806701b7001c03d8abc80cf38e448a801b086238e40e18827156e2aec55c87b30352081469683ed1a822252028c1cf15c500f617280668037014400d803d01062bb400388b3162e08ec58d403d8036014401e80db02e200fc0cb81cd06d6251c496894f0742322c148894a839b0a4401f81cd03ea2bec59483a30646322a0fac03f002608541d2859b1afa073c1918c83047622ea0e7c9f709aa267a0e6c2f115e62c946fb8b22832f2484148803f032e0734559823b1141073656987b906ea2aba0cbcaab05e22b346fb8aca82e3) (q (ReplayFast.packedGroup 6 0xb74006806904520234202821a80d30214270805f014a0b740068069009e108c036804b08ea00ec03980d3006a0b9416f82e105c602640598071055210cc2b680fd013502ce03980d305ca0b7c21382e105c6102c053c405013b129404dc9bb0d561bac10c8363027102660928727027d02366948ce480d30214270805f014a063c16e842300da012c23a8435094e00d40068129011a01a4122408d810a138402f80a5031e0b74094842300da012c23a8435094e00d4213800d09760df4034c0c305ca0b7c07e8105137608a432386fb0c56029c077405f884601b40258475006a00345e08485090e315c1728009084e0b8c20583ff080a103424f8069037e0a6c08a814e80970214270803b00e602ca01dc06d006a0b9421182e3005a22440518b39011a00ec5e6804b00be06d43c28616809700ec03680a3011a108c00684710132035c0254099884601b423880a3010a109c0068bc10971017e17182e5084611ac0da878500bd00ee0368b3903ae028c046808505ca109c170803b048a0b3c0cb8120810b01b401a82e505c2014c016808500e6028c59c809907b6092402186ed0d8a184c1bc809b0a2a17ec2d580c70e0611ac04e8700818f107415a84df085a0d9a04cc06d010a2ce40eb81d5014600d417282df08460b8c0068bcd018e03d416e809908e22f0407e80cd1376032c3c286f48133021403680a31ab60232042c099010a0b9400482e101b203d41e980dd059a0b1c07240dd85ca0b841e98009048e356c07240d9810a356c004808501c20262025c04b086e012204cc085006a0b94448806d05c20f6c0218d590dda196c03c80750d2e184c16580a503b1021601a806d084611dc238817903de352c0ec82bd05a60b9444880d305c20b8c111808507b6010c37686c50dae1abc0fe813906c62992042c2c901c501b60db811101b201b4051808b026e138c088808501b2026406582e105ca0f4c03680a3011604dc0c08073021a00d416f8423001a11cc5e080fd020a26ec07b86950de2184437f86c30826077c255810881b30444042806d006a109c2118053036e01cc051808b026e04ec239812d01b203740a98435097104ee17180f305ca0b7c170846907f608ac3c286db0c2e1c145ff827907d2120c15c81fb14cd04b60518427084600342398bc1096d0446042806d022206e40db411185c60214079806d006a0b941708053005a0f6c12480430d2e044403980a30111044617082e500860f6c4c28891025a04ec32d410d85c60214079806d006a0b4c086827705ca0b8c022c3fb05ca0b8c022410d85a6021416b827d00da00d417282e3005a030c07a8099094e090426383fb0f0a1c2434d86db0d9218c41f582af04a1026606381b681130b9417083db0086184c36281df01320ac42b38514810b002404281c3019606da042c2e105c60564036800d010a049c00480890221021604282bf021a01a414d827e81130b84035808b066501b603682e105c602241b8406d85c20b8c036815981460dc2036c2e105c60dc403681d70196002414e406d88da0b8421182e3001a07b41b8815900d601b444e840f08ba06fa0acc0cb006a0b9421382e3001a10341af84050816371c6c684a5029f1e1407b413f85ca0b8c1fd8785030901163c280448273056453340f785ca0b7c4dd83b50de90116448898502721eaa01ac0ed008a00d4172800905c20b8c06580f701e608ac13c83930db5038e172800905c20f4c07240c7814600240a984bf01c6031c0b28246808b01140c44105884e033422740fd85ca0b7c21383b50812101420380711a521282063c00901ea097c0714045818e0b4416982230e46108c08280d305ca0b7c17083b501fa069c218821905aa01143554105833a041407ec0d305c203f40764105884e230a063c0c7020a04fc1508d8d07920b7209fc105033a03b406380d3006a0b8409f82dd055215b407ec0fd08620864599413f848203d409f41058166041209fc4c704e1041607680d305c203f42188105166e084449a410581da059c0b18675029e2fba07ec2e102d20dea066c42709460a9424f40c7818e0634052800d1b41031e16c800d014a09fc16d822500120b8417180c700d60ffc08a80f3027e114408240c784fe049c2018198816700340ec80a503d2368201ac0cd05a60b5c01a803b098e031c0bb825d04c206441be81b105ca0b7c17183fb07fa03f409387230472191c35586f1016618aa0d8c009053a09fc0cc40c78862031a0c8c42708c1031e0668035098e00ec213837d08be05dc130825d05c20df439182190d5e1954063862082ef131c172842705c2072a01dc2e5084e0b8401d8177039500ee136826f02a500d621782e1006a0b9412482e107b610c455e823300761b120c4c42f05c2094a066c2e5019a092417083db03121b14217803b85c20b940c8803b05c20efc588419185c200d20c4c189046a11620c4c2e10a9903360d88189001200340de80a3011604d40668191001a028c066800904fe070e0938114837b06c400481c3048a049c0de41c383620b94004842705c200341f281c3039a0b74052829d019b049c06641cd801204940878111053607261ff807083870b9421382e107ca06c4004837705820b3a0dcc2e5084e0b8405182770116059409082ce83630b8c17283fb045606660cc81b10db5) (ReplayFast.packedGroup 6 0x184079807b13b901860248aa3003a00a46b4405794fe001c04040438056001c0218aa70862298a021c04300ae0184535823d096501862188057800e2ae411e854d14c9010e02b80070085015e024801d005210c46b28aa2805700ac5558a69000610c412b8ab6805700ac54d404f85e600740618489098a072a025c003064a30742cc804e808300741198713160900d62cd801c805705ac00ec085015a00740158035000a010402580ed0069012e03b804a8083010456f8e3902c1012e0158085015a0714020c431006900ae0158035803a02140568a9a80570bcc00e8085015a0a02011cac1042224da00ec0230006095c0118085005600d40558347015a275c00e40359c72008a00ec055068e2bb4437801d0f8100ae1a3802b14260214056806d0156274c0118089008100ae04280ad00da0d1c48180ab13a6008c1088279040615d40204023804610c44ae802b004610c401a8a93009607042af8dc1033e09e40cd84310a5a070444885730af2080c216824f0562074c2b4823e8097008c218803515260214056806d000614ac00f82ff0f4900d601a8347004610c4015808314c6240c03a827908b6084453c801f110e15bc1ab8da70f4d00d6015802308620d1c01a8a631206378c40c4035886201f401a804b14d6345c485404b886201f401a8a71029a10c413c8deb0e2e0e7400f8211014210b40ba876d00ca243a015c02308620d1c015804b0bba284447680d3142609e40ca81491a82201450d83ed1bca2ddc5af404b804610c404280ab13be10c44888003009631f428685af08620d1c53f807d154201841cf838910ae0ee404880571045024629a852104f206a408d857f04c602f408382b304a1018600182fb16ca0cfc0308822809710c4538402b804607cc011843114e2008c2188a930862257400181c118f9008e1a38ae30096008c20f8043126a00ac045c005148900ae13c808b0422116c6958b4d00560c3c57f80fb1075012e0118043068e107c13c8003150229cc48283ef17f602e41088a148047008c0028a888047010c1a3841f04f2008c50a8a73009601f46958a848047107c0218085015a008c0d588f300fa28044984023868e2b8c03e8a4504f20844500845b169a15bc011801d107a067404f87c681172afc001852b02d224d2044c00312c102160488099013a022c0448085132e01dc4d040858112027404580a3010a26540b0805507de1dfc42c8984810b028c0448099068e01dc0f288c9042202144c240a381120264051807706a5028e04e899e811302744bc8431068e02644bf89650112231410887170266260204ec08d05e6269a04dc431152502660768976812300144c2408d88622612045c985086238e44d3408992aa02bc4bf408587e23732041c44706e501e61798a7680eb298c0d38c0f0add010671c804080e32a6c1d18a7e80db0324534406981b62902031c4d904ca09a412e843d08ca12e202fc45b08aa0aea02ec34f1b6e2992024c0490762001c544805d19ae040a02ec04900ba0cd4549405d809226140038a890052122c16f805d00060054106882307da167c1b184e711220164550405d800e07e2025c90504222992024c007086208bc1d885c300ba000c0b7404581d221dc61c404381da2992020cbdf152500ee19f8c54806b069c14a402d84261f32010c237077e00a46918bef016e2fca009c3a318050036006800b001a00b416f82e5006a0534002801305a609340c3813119de019c67681530092067403183b5137609741348d4f0c8e1a54361862b0cd61bec0a282b103ba13a41f5817d0aae155429784ed01e20a2c0108c9480270b84171805f0026011401d8d590592020a01dc035000a0b94022889105c2017c01d804307b6004c4c2800d0cb6012c376807900ea1a5c30982c30d8a0314316804101f20572025c1b7008b004c0eb80a30026059403982e100be0b9401a80050076010c1ed8053005a022434b403b8026017c01d80a3008a022c09a81b8808b00ec0eb8013806a001417282df002606bc0488045009605e41da89bb0d2a1b4c0c9868080bf00d402f8069084601b403882c9059a06dc23b407180d201b400482e105c601c407282c3058e020e1b8842308ed01c603484be80db028c09b816501c501a601d80a30376012e01a800d035e02440b8815e807700d401d804b00bf062c0aa404b85c2108c17184e106e211da022c035001a06bc6738090807700d400282e50012109c1718179007602441648083008a045c3c284c501ed0116172800905c60fec093810e807700d40bc8336806b108c01a806d010a00ec039804508ee11c40bc81ef03b20b4c16482bd04460b9400482e30096340c1fd404b85c60b9400481170f0a1c8c07b4045810a138402f80a5001a011403482dd009600ec039806d006a0b9400482e302520234038811519ea1e14377869b00f2197a038c12900e6034c17282df084e0b84171829b05320a7c0538070811b01cc06982e505be109c17082e307fe0ff4200808d013901a6172842705c203d426382610395011604284e1007601cc01a800900d20b5c13f8099048235641bb82e505c601140794099810a138403482d704fe0034263805f014a108c036804b08ea00ec03982e50012109c17084bb07aa037c2428cf5037e049c0e4811480d30214270805f014a)))) (q (q (ReplayFast.packedGroup 6 0x2c549800f0069002e01c804f00160d3400e400b800600e4171801f0096002a00ec07f1542017c510891100b6208c00e8a9b00923784551405f888e33ca00ec05f154a34ec1f689111b5e007202fc42d0071016e02d8a89001e008453f405b8042013e53f844705c610b455281f1025e0c0454d403d8006003400487b0803b09ec551400f8006054400e803d000e003c54d404d82da0c3a020c54f01d900f619184168077001c177402585d60e0200cc4c101d90056001800d0099004e1ee8a7080130c5400f84f709f6157c2c98be3154200241b085530e310026001801f09f60c5408081ad1535000603980091512004c0008021104600ec5fb40138032001c54d8a7f00e20502004c003002a2a4c00c800906c629fc009811d1535005600a8a7080270c540094015842200646e68bf113be152c5a58aa1096a051c53f400191220054008801710461ec420b8a211222000c0008509012a30941b081a508aa06cc02d82730256046408d810f13bd00261b1802517da0cfc2c187b1001228840208aa1050a00844114009885a2a940218a9b005a26144888363004a0b7c01e80091546069c2798aa0809700443d8404380060d8c2168aa5091a2e8c19883ed041500f60218891004a08740258823022600f2025c025023d010e001821d0652050c41187cd173a152c13985a3066217641f68aa10bfa010c3c24045800e2a24021c42d047a2a92016c029008600b4510842d154a122426189111542069c004402d805a208c0218a71085a021c55240439546368c488402d805a1ec41df802918423072016c04314422e540148cf7073e2794131842d040e152c552887514e200b45514043972a33dc1cf85f1081610b455285c31546374c4884041803e2fb419f82f70be100e671c8a88806b25d4411401d8042007453f40218006050a00ec911000e382454d400f9c162442004cb33042229c2001c039006a000c23f87b0800700d4020801d0012000c01c825715120efc5ca8c35154600ac1c280c30042023c0078aa4808300d4488403d9b162a8201cc009068e29fc01ac035007200241a3892c807310c4002802b003a08cc01a8039007a00241a38ae3006a38e4004834700aa1f0201ec02b042211e400e403980120d1c00e80d31466060c5e5879b076e2fd201ac0390056007401a84310006095c1198505042223842b9847902ea148402587c88073001400182570862291201ac00304ae00f2015c0ed14e1003e116804e801300240768009003a00ac0578007001e00d426088de806b003c01580af000e002401a801d0466009c002821103fe10bc079807b13f900d6007801d0012001401580af000e13044e2400f886200264888a71005600d401c8a210086002400e80290006264a004c0af0f1601045498009015e11fc4e9801d005212044ec8341191630ec14b8dab09e20e7c1898aa30b0e0a4a004c0af08fe274c00e80290186002400187f900822a4c5b7834309e22a8c2c6848b00ce30cc44884e7001d00e6538801d005600d40218029015e00e40248aa3042a017c0308063052e386c29d804480c701245518215003a03a40148003187213c438d80bb1c3614942c680ff073e033c5b282fb06062dcc54940619b9a26fa02fc0491546085402180af003a017c4df80a91009017e0248aa3042a00740148dcd00922a8c10a801d00be0c4c2298d5080bf02bc21689dd008b1234024801d00062e3c0ba815d19d6018c113403994e200ac01a8043015e011402f803913be0c5400e8003060a2fe45c7403980860c5400e8029015e26fc0698805023609e414780390ac2071c049831c80bf010c18a801d015e000c02f89bf060a00e40ce80931b410106057804080bf0c5400e80290006017c5c78c3b02ea0cfc0ae81d100d5017e00e8315012600e2022ca71003a00ac01a8043005202bc0018a1313a61cf439d80451032017c030815b012605d45c840618006368202fc19d06090116538801d005600d40218029000602a408d84f1040e0854104820f008a142c0af815d15460e7c0ce81750916055c02d8b8f09460aa404b8317016a0eac15585890b6d010e0038a65000e2854057800713aa09e400e800318fa326c5eb818b0f5100d6538814d005602bc003803501e62754020c07b052d00d60158279006a010402f803504f200740218a9300da224418284f7034e15cc62e8ca500c101b60218a9304f2007418288c10216069c1f68d3d00c301ec54f4043806a010c4488279003a0c140378d00808700d46b48aa30092244453f8211122213dc2af80af003a030c0018b3702ea165c0bf87b0808300ac01a8279000e116c4824035800e00740148a88805700ac01a8a69000a28a201ac49b006a00ae24d802b121229a40218a82805703b400e823309360184015821100ee08045d28d830ae606740ba859109620102030c49b0b15010e03b802a806b010c01a8077148200145414035806a01e45414035800a00d2021c01d018602c448480051bd100d651b8035008600142188068806b00140038049006a10c41534043803a00ac021821100ae01841198431040215cc290847911c205d402580af000e0074260878e80c30844057814d003a0184032802900fe37340794065800e2a22030c06100ca0844003871715090196057800713a90186057814d085a) (q (ReplayFast.packedGroup 4 0x29ac4808d811545004611e8007002608bc544400f80f60042001c015003a0004009801f004e001c00c8041000600cc3fd81e10fc1000e00c8005000e014c00783f91a7a000c0d18218800708cc00382e508f22e940d38002801f014c00382e5001e11e410981a313f5007e002800701a635041fc8019138900760008015004e08cc0028013000e13dc2b9801d17d232ec479401d800e00445874015811a001c4d34011802a0074009848b000e01941b78011085e0cb4586401d8092015a00bc0ed14210056003809b1605004e21880008007000c0604011800604f2007c003095100360018ce88017000c439400980060032000c00914fe00040038a8900162a4c007803d1045003e0018001000e2a2400789850052002453f800b152610b41958aa48013000c00480010092004455184db001a277c41180150026288200ac0150011004e6ec8a70801300040058a93000e2a243d8800914fe010c448801f008a2a840f380591045003e0008007151201440814001801e0004510801308f62a22009c0011442003c0058a93002a1ec454d801705be00b400f898509a214ac4ef4001801e11fc488800f00022a2401088230f62007c00940019222003c00e8891000206843d8401d878a003e54d891114fe003c6c48a88801f29fc54d89110746) (ReplayFast.packedGroup 3 0x8cc068400982ce1412001ce3900060b9c2178005148e2c5402a893700461f2c0bd84791b0626a4116846f1a8e00341da82290296011c38e40078006000421780050026001c0188069007638e458a805500462df43e584791351001e0008007001238e40128005124a01543df8a35042205ec23c8d83132e08b4237800d15d2039c68e400980360002003c001007e0024017800b078a001a005c001001200fc3e0892d006e1322004c00501a9001e5be80ea8007000c0038009002620fa004c00907c20002004c001000a07da001c0010006001c12a400385ca002c0048051000e000c007805d09ee152c00880ed002e))) (q (ReplayFast.packedGroup 2 0x140018031007e30f41ad83a70002001c0048003005e00fc170835b18a2048c1a08172801310541098009000600bc237894e8013000c0178d47062600140188211074637fc29b85730011000e001842f1c720154026851b127d000e0018e3900aa10bc002879d01a623d45268bcb1c62317c1db896b0a4e) (q (ReplayFast.packedGroup 1 0x15ac49a40058026000c04580008007000405f80010ad600040038009000600bc01f80050062002c1cf83a10ef223544a7879508f1002e00080070012) (ReplayFast.packedGroup 0 0x56001400080030026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21164 : (runProg 6 (evenMask 217) (s21164,get4 s21164 0) p21164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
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
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6711 := (m.poolC false [58, 60] [63] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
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
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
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
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h57 h61 h67 h69 h74 h83 h85 h89 h110 h114 h116 h119 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s21164 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z6941,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7461,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 (R u110 Z2377 110) 112),Z3974⟩,⟨⟨(R Z326 u5 5),Z7093,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),(R Z7597 u83 83),(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,(R (R Z2865 u52 52) u55 55),Z4344⟩,⟨⟨Z622,(R (R (R Z7216 u74 74) u83 83) u89 89),Z622,Z622⟩,⟨(R u51 Z1775 51),Z7774,(R u51 Z1775 51),(R u51 Z1775 51)⟩,Z3335,Z4680⟩,⟨⟨(R Z1015 u52 52),(R Z7327 u83 83),(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R u48 Z2048 48),Z3615,Z6770⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6969 u83 83),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1351,(R (R (R Z7500 u61 61) u83 83) u125 125),Z1351,Z1351⟩,(R u113 Z2515 113),Z4072⟩,⟨⟨Z379,(R (R (R Z7127 u61 61) u89 89) u125 125),Z379,Z379⟩,⟨(R u96 Z1556 96),(R (R (R Z7626 u61 61) u83 83) u125 125),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z2994 u114 114),Z4426⟩,⟨⟨(R Z695 u46 46),(R (R (R (R Z7247 u61 61) u74 74) u89 89) u125 125),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1848,Z7825,Z1848,Z1848⟩,Z3418,Z5603⟩,⟨⟨(R u21 Z1098 21),Z7362,(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2144,Z3666,Z6803⟩⟩,⟨⟨⟨Z184,Z7011,Z184,Z184⟩,⟨Z1396,Z7532,Z1396,Z1396⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4150⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z7173 u74 74),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1602 96),(R Z7705 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R Z3077 u52 52),Z4486⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z7273 u74 74),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,Z1930,Z3460,Z6541⟩,⟨⟨(R Z1144 u85 85),(R Z7400 u89 89),(R Z1144 u85 85),(R Z1144 u85 85)⟩,Z2205,Z3758,(R (R Z6847 u61 61) u125 125)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7050 u74 74),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1445 96),(R (R Z7566 u61 61) u125 125),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R Z2783 u114 114),Z4254⟩,⟨⟨(R Z560 u67 67),(R Z7194 u74 74),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7739,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u119 Z3255 119),Z4562⟩,⟨⟨Z941,Z7305,Z941,Z941⟩,Z1977,Z3525,Z6740⟩,⟨⟨(R u32 Z1210 32),(R Z7434 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2249 48),Z3860,Z6892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6949,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1310,(R (R Z7473 u61 61) u125 125),Z1310,Z1310⟩,(R u112 (R u110 Z2387 110) 112),Z3998⟩,⟨⟨Z346,(R Z7099 u83 83),Z346,Z346⟩,⟨(R u32 Z1521 32),(R (R (R Z7604 u61 61) u83 83) u125 125),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2921 113),Z4354⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z7220 u74 74) u83 83),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1796,Z7780,Z1796,Z1796⟩,Z3372,Z4700⟩,⟨⟨(R u116 Z1030 116),(R Z7344 u89 89),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3619,(R (R Z6778 u61 61) u125 125)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6984 u89 89),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z7515 u89 89),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u113 Z2519 113),Z4094⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z7137,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1560 96),(R Z7689 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z3006,Z4442⟩,⟨⟨(R u110 Z717 110),(R Z7252 u74 74),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1871,(R (R Z7847 u61 61) u125 125),Z1871,Z1871⟩,Z3432,(R Z6221 u74 74)⟩,⟨⟨(R u21 Z1105 21),Z7370,(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2156,Z3675,(R Z6809 u83 83)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z7019,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R Z1410 u83 83) u89 89),Z7541,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,Z2734,Z4170⟩,⟨⟨Z520,(R Z7179 u74 74),Z520,Z520⟩,⟨(R u96 Z1606 96),(R (R (R Z7711 u61 61) u89 89) u125 125),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u116 Z3093 116),Z4496⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7284 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1943,Z3493,Z6641⟩,⟨⟨(R u21 Z1149 21),Z7406,(R u21 Z1149 21),(R u21 Z1149 21)⟩,Z2214,Z3816,(R (R Z6855 u61 61) u125 125)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z7060,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1452 96),(R (R Z7581 u83 83) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u119 Z2821 119),Z4286⟩,⟨⟨Z567,(R Z7200 u74 74),Z567,Z567⟩,⟨Z1723,Z7745,Z1723,Z1723⟩,(R u48 (R u32 Z3283 32) 48),Z4614⟩,⟨⟨(R u51 Z946 51),Z7311,(R u51 Z946 51),(R u51 Z946 51)⟩,(R u119 Z2015 119),Z3540,(R Z6748 u74 74)⟩,⟨⟨(R u96 Z1229 96),(R Z7441 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2259 48),Z3866,(R (R Z6906 u74 74) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6954,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1315,(R (R Z7490 u83 83) u89 89),Z1315,Z1315⟩,(R u110 Z2399 110),Z4024⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R Z7106 u61 61) u83 83) u125 125),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1532 32),(R Z7610 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2958,Z4378⟩,⟨⟨(R Z666 u69 69),(R (R (R (R Z7226 u61 61) u74 74) u83 83) u125 125),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7796 u61 61) u125 125),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3385,Z4926⟩,⟨⟨(R Z1036 u83 83),(R Z7351 u89 89),(R Z1036 u83 83),(R Z1036 u83 83)⟩,Z2121,Z3639,Z6785⟩⟩,⟨⟨⟨Z150,(R (R (R Z6991 u61 61) u89 89) u125 125),Z150,Z150⟩,⟨Z1373,(R (R (R Z7521 u61 61) u89 89) u125 125),Z1373,Z1373⟩,(R u51 (R u49 Z2591 49) 51),Z4104⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z7150,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1577 32),(R Z7695 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z3035,Z4450⟩,⟨⟨Z761,(R Z7260 u74 74),Z761,Z761⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3445,(R (R Z6347 u61 61) u125 125)⟩,⟨⟨Z1134,Z7380,Z1134,Z1134⟩,Z2170,Z3703,(R (R (R Z6817 u61 61) u83 83) u125 125)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z7030 u61 61) u125 125),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1419 32),Z7549,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R (R Z2755 u50 50) u53 53),Z4194⟩,⟨⟨(R Z536 u9 9),(R Z7185 u74 74),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1643 96),(R (R (R Z7717 u61 61) u89 89) u125 125),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z3181 u46 46) u61 61),Z4526⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z7292 u61 61) u74 74) u125 125),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1957,Z3505,(R Z6718 u83 83)⟩,⟨⟨(R u21 Z1162 21),(R (R Z7412 u83 83) u89 89),(R u21 Z1162 21),(R u21 Z1162 21)⟩,Z2235,Z3827,Z6861⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z7069 u83 83),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1463,(R (R (R (R Z7587 u61 61) u83 83) u89 89) u125 125),Z1463,Z1463⟩,(R u119 (R Z2834 u115 115) 119),Z4306⟩,⟨⟨Z590,(R Z7205 u74 74),Z590,Z590⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7751,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z3321,Z4652⟩,⟨⟨(R u51 Z956 51),Z7317,(R u51 Z956 51),(R u51 Z956 51)⟩,(R (R Z2025 u104 104) u111 111),Z3559,(R Z6755 u74 74)⟩,⟨⟨(R u96 Z1238 96),Z7446,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R (R Z2318 u46 46) u61 61),Z3875,(R Z6914 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z6961 u83 83),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1324,(R Z7494 u83 83),Z1324,Z1324⟩,(R u48 Z2407 48),Z4050⟩,⟨⟨Z374,(R Z7121 u89 89),Z374,Z374⟩,⟨(R u96 Z1546 96),(R Z7616 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2979,Z4402⟩,⟨⟨Z671,(R (R Z7241 u74 74) u89 89),Z671,Z671⟩,⟨(R Z1839 u52 52),(R (R Z7811 u61 61) u125 125),(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z3395,Z5236⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z7355,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,Z2133,Z3654,(R Z6795 u89 89)⟩⟩,⟨⟨⟨(R Z163 u2 2),(R (R Z7000 u61 61) u125 125),(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1378,Z7526,Z1378,Z1378⟩,(R u116 Z2674 116),Z4134⟩,⟨⟨Z478,Z7165,Z478,Z478⟩,⟨(R u32 Z1582 32),(R Z7700 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z3047 u115 115),Z4462⟩,⟨⟨(R Z771 u80 80),(R Z7267 u74 74),(R Z771 u80 80),(R Z771 u80 80)⟩,(R Z1920 u69 69),Z3454,(R (R Z6407 u83 83) u89 89)⟩,⟨⟨Z1140,Z7395,Z1140,Z1140⟩,Z2191,Z3716,(R Z6836 u89 89)⟩⟩,⟨⟨⟨Z267,(R (R Z7040 u74 74) u83 83),Z267,Z267⟩,⟨(R u32 Z1430 32),Z7559,(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2775,Z4212⟩,⟨⟨Z545,(R (R Z7189 u74 74) u83 83),Z545,Z545⟩,⟨(R u96 Z1649 96),(R Z7730 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u110 Z3203 110),Z4534⟩,⟨⟨(R Z931 u114 114),Z7297,(R Z931 u114 114),(R Z931 u114 114)⟩,(R u110 Z1967 110),Z3517,(R Z6731 u74 74)⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7418 u83 83),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R (R Z2240 u108 108) u111 111),Z3842,(R (R Z6868 u61 61) u125 125)⟩⟩,⟨⟨⟨Z320,(R Z7082 u83 83),Z320,Z320⟩,⟨(R u21 Z1483 21),(R Z7592 u83 83),(R u21 Z1483 21),(R u21 Z1483 21)⟩,Z2840,Z4326⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z7210 u74 74),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R Z1762 u114 114),Z7766,(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z3326,Z4662⟩,⟨⟨Z991,(R Z7322 u83 83),Z991,Z991⟩,(R u48 Z2039 48),Z3577,(R (R (R Z6763 u61 61) u74 74) u125 125)⟩,⟨⟨(R u96 Z1245 96),Z7454,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2339,Z3879,(R Z6933 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6945 u61 61) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7466,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 (R u110 Z2378 110) 112),Z3978⟩,⟨⟨Z334,(R (R Z7094 u61 61) u125 125),Z334,Z334⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),(R Z7598 u83 83),(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,(R Z2866 u52 52),Z4346⟩,⟨⟨Z628,(R (R Z7217 u74 74) u83 83),Z628,Z628⟩,⟨(R u51 Z1782 51),(R (R Z7775 u61 61) u125 125),(R u51 Z1782 51),(R u51 Z1782 51)⟩,Z3337,Z4692⟩,⟨⟨Z1027,(R Z7330 u83 83),Z1027,Z1027⟩,(R u48 Z2050 48),Z3616,Z6771⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z6970 u61 61) u83 83) u125 125),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z7512 u89 89),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u113 Z2516 113),Z4078⟩,⟨⟨Z380,Z7132,Z380,Z380⟩,⟨(R u96 Z1557 96),(R (R (R Z7631 u61 61) u83 83) u125 125),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R Z2996 u114 114),Z4430⟩,⟨⟨(R Z697 u46 46),(R Z7248 u74 74),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u116 Z1854 116),(R (R Z7826 u61 61) u125 125),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3420,Z5633⟩,⟨⟨(R u21 Z1099 21),Z7363,(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2145,Z3668,(R (R Z6805 u61 61) u125 125)⟩⟩,⟨⟨⟨Z185,Z7014,Z185,Z185⟩,⟨Z1405,Z7536,Z1405,Z1405⟩,(R u119 (R u113 Z2708 113) 119),Z4154⟩,⟨⟨Z512,(R Z7174 u74 74),Z512,Z512⟩,⟨(R u96 Z1603 96),(R Z7707 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z3078 u52 52),Z4488⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7275 u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1931,Z3488,Z6557⟩,⟨⟨(R Z1145 u85 85),Z7401,(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2209,Z3760,Z6848⟩⟩,⟨⟨⟨Z287,(R (R (R Z7052 u61 61) u74 74) u125 125),Z287,Z287⟩,⟨(R u96 Z1446 96),(R (R Z7578 u83 83) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R Z2785 u114 114),Z4262⟩,⟨⟨(R Z562 u67 67),(R Z7195 u74 74),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7740 u61 61) u125 125),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R (R Z3260 u111 111) u125 125) u128 128),Z4594⟩,⟨⟨(R u51 Z943 51),(R (R Z7306 u61 61) u125 125),(R u51 Z943 51),(R u51 Z943 51)⟩,Z1990,Z3528,Z6741⟩,⟨⟨(R u32 Z1212 32),(R Z7436 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2253 48),Z3861,Z6896⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6950,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1311,(R (R Z7482 u61 61) u125 125),Z1311,Z1311⟩,(R u112 (R u110 Z2388 110) 112),Z4006⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z7100 u83 83),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1522 32),(R Z7605 u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 Z2927 113),Z4358⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z7222 u74 74) u83 83),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R Z1812 u115 115),(R (R Z7781 u61 61) u125 125),(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z3375,Z4702⟩,⟨⟨(R u116 Z1031 116),(R Z7345 u89 89),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3620,(R Z6780 u83 83)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6985 u89 89),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z7517 u89 89),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R (R (R u113 Z2521 113) u114 114) u115 115),Z4096⟩,⟨⟨(R u65 Z443 65),Z7140,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1572,(R Z7690 u89 89),Z1572,Z1572⟩,Z3018,Z4444⟩,⟨⟨Z724,(R Z7254 u74 74),Z724,Z724⟩,⟨Z1873,(R (R Z7848 u61 61) u125 125),Z1873,Z1873⟩,Z3433,(R Z6223 u74 74)⟩,⟨⟨Z1114,Z7375,Z1114,Z1114⟩,(R Z2157 u46 46),Z3680,(R Z6810 u83 83)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z7020,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1412 u83 83) u89 89),Z7543,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,Z2748,Z4174⟩,⟨⟨Z522,(R Z7180 u74 74),Z522,Z522⟩,⟨(R u96 Z1607 96),(R Z7713 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z3101 u108 108) u128 128),Z4506⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z7286 u61 61) u74 74) u125 125),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1950 u46 46),Z3495,(R (R Z6709 u61 61) u125 125)⟩,⟨⟨(R u21 Z1151 21),Z7408,(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2229,Z3817,Z6856⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7061,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1456 96),(R (R Z7583 u83 83) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u119 Z2822 119),Z4288⟩,⟨⟨Z568,(R (R (R Z7201 u61 61) u74 74) u125 125),Z568,Z568⟩,⟨(R (R Z1733 u33 33) u50 50),Z7746,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u48 (R u32 Z3284 32) 48),Z4624⟩,⟨⟨Z953,Z7312,Z953,Z953⟩,Z2016,Z3543,(R Z6750 u74 74)⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z7443 u61 61) u89 89) u125 125),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2261 48),Z3868,(R Z6907 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6956,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1316,(R Z7491 u83 83),Z1316,Z1316⟩,(R u48 Z2402 48),Z4028⟩,⟨⟨Z353,(R Z7118 u89 89),Z353,Z353⟩,⟨(R u32 Z1533 32),(R (R (R Z7611 u61 61) u83 83) u125 125),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2959,Z4394⟩,⟨⟨(R Z668 u69 69),(R (R Z7238 u74 74) u89 89),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1818,Z7800,Z1818,Z1818⟩,Z3388,Z5060⟩,⟨⟨(R u21 Z1044 21),(R (R (R Z7352 u61 61) u89 89) u125 125),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2125,Z3641,Z6786⟩⟩,⟨⟨⟨Z158,Z6994,Z158,Z158⟩,⟨Z1374,Z7522,Z1374,Z1374⟩,(R u116 Z2671 116),Z4114⟩,⟨⟨Z471,(R (R Z7151 u61 61) u125 125),Z471,Z471⟩,⟨(R u32 Z1578 32),(R (R (R Z7696 u61 61) u89 89) u125 125),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z3037,Z4452⟩,⟨⟨Z762,(R Z7262 u74 74),Z762,Z762⟩,Z1899,Z3446,Z6389⟩,⟨⟨Z1137,(R (R Z7382 u61 61) u125 125),Z1137,Z1137⟩,(R u110 Z2179 110),Z3704,(R Z6830 u89 89)⟩⟩,⟨⟨⟨Z247,(R (R Z7035 u61 61) u125 125),Z247,Z247⟩,⟨(R u32 Z1424 32),Z7550,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R (R Z2757 u50 50) u53 53),Z4202⟩,⟨⟨(R Z538 u9 9),(R Z7186 u74 74),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1644 96),(R Z7724 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z3182 u46 46) u61 61),Z4528⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7293,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u110 Z1958 110),Z3510,Z6723⟩,⟨⟨(R Z1173 u55 55),(R Z7413 u83 83),(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R (R Z2236 u108 108) u111 111),Z3829,(R (R Z6862 u61 61) u125 125)⟩⟩,⟨⟨⟨Z300,Z7074,Z300,Z300⟩,⟨Z1466,(R Z7588 u83 83),Z1466,Z1466⟩,(R u119 (R Z2835 u115 115) 119),Z4314⟩,⟨⟨Z591,(R Z7206 u74 74),Z591,Z591⟩,⟨Z1756,(R (R Z7753 u61 61) u125 125),Z1756,Z1756⟩,Z3322,Z4654⟩,⟨⟨(R Z957 u17 17),Z7318,(R Z957 u17 17),(R Z957 u17 17)⟩,(R u48 Z2032 48),Z3560,(R Z6757 u74 74)⟩,⟨⟨(R u96 Z1241 96),Z7448,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u110 Z2326 110),Z3876,(R (R (R Z6916 u61 61) u74 74) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z6963 u83 83),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1325,(R Z7496 u83 83),Z1325,Z1325⟩,(R u48 Z2408 48),Z4058⟩,⟨⟨Z375,(R Z7123 u89 89),Z375,Z375⟩,⟨(R u96 Z1547 96),(R (R (R Z7617 u61 61) u83 83) u125 125),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2985,Z4404⟩,⟨⟨Z676,(R (R Z7243 u74 74) u89 89),Z676,Z676⟩,⟨(R Z1843 u52 52),(R (R Z7816 u61 61) u125 125),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z3397,Z5242⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z7359,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,Z2134,Z3656,Z6796⟩⟩,⟨⟨⟨(R Z164 u2 2),Z7001,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1380,Z7528,Z1380,Z1380⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4138⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R (R Z7166 u61 61) u125 125),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1599 96),(R Z7702 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z3049 u115 115),Z4466⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z7269 u74 74),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R Z1922 u69 69),Z3455,(R Z6409 u83 83)⟩,⟨⟨Z1141,(R (R Z7396 u61 61) u125 125),Z1141,Z1141⟩,Z2202,Z3724,(R Z6837 u89 89)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R (R Z7042 u74 74) u89 89),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1432 32),(R (R Z7560 u61 61) u125 125),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2776,Z4232⟩,⟨⟨Z548,(R (R Z7191 u74 74) u89 89),Z548,Z548⟩,⟨(R u96 Z1652 96),(R (R (R Z7731 u61 61) u89 89) u125 125),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u110 Z3204 110),Z4536⟩,⟨⟨(R Z932 u114 114),Z7298,(R Z932 u114 114),(R Z932 u114 114)⟩,(R u110 Z1968 110),Z3521,Z6732⟩,⟨⟨Z1201,(R Z7420 u83 83),Z1201,Z1201⟩,(R Z2241 u111 111),Z3847,(R (R Z6877 u61 61) u125 125)⟩⟩,⟨⟨⟨(R Z321 u5 5),Z7087,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R Z1489 u61 61),(R Z7594 u83 83),(R Z1489 u61 61),(R Z1489 u61 61)⟩,(R (R Z2861 u52 52) u55 55),Z4334⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z7212 u74 74),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R Z1763 u114 114),(R (R Z7767 u61 61) u125 125),(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z3327,Z4664⟩,⟨⟨Z992,(R Z7323 u83 83),Z992,Z992⟩,(R u48 Z2041 48),Z3589,(R Z6766 u83 83)⟩,⟨⟨(R u96 Z1247 96),Z7458,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R (R Z2347 u111 111) u125 125),Z3880,Z6937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z6946 u83 83),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7467 u61 61) u125 125),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 (R u110 Z2385 110) 112),Z3986⟩,⟨⟨Z335,(R (R Z7096 u83 83) u89 89),Z335,Z335⟩,⟨Z1519,(R Z7600 u83 83),Z1519,Z1519⟩,(R u119 (R u116 Z2867 116) 119),Z4350⟩,⟨⟨Z634,(R (R Z7218 u74 74) u83 83),Z634,Z634⟩,⟨(R u51 Z1785 51),Z7777,(R u51 Z1785 51),(R u51 Z1785 51)⟩,Z3351,Z4696⟩,⟨⟨(R u116 Z1028 116),(R (R (R Z7331 u61 61) u83 83) u125 125),(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z2083,Z3617,Z6772⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6982 u89 89),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1355 u89 89),(R Z7513 u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u113 Z2517 113),Z4080⟩,⟨⟨Z391,Z7135,Z391,Z391⟩,⟨(R u96 Z1558 96),(R (R (R Z7632 u61 61) u83 83) u125 125),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2997 u114 114),Z4434⟩,⟨⟨Z705,(R Z7249 u74 74),Z705,Z705⟩,⟨(R u116 Z1860 116),(R (R Z7831 u61 61) u125 125),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3427,(R Z6193 u74 74)⟩,⟨⟨(R u21 Z1101 21),Z7368,(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2146,Z3670,(R (R Z6807 u83 83) u89 89)⟩⟩,⟨⟨⟨Z186,(R (R Z7015 u61 61) u125 125),Z186,Z186⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z7538 u61 61) u125 125),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u113 Z2713 113),Z4162⟩,⟨⟨Z518,(R (R Z7175 u74 74) u83 83),Z518,Z518⟩,⟨(R u96 Z1604 96),(R Z7709 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u116 Z3080 116),Z4492⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7276 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1934,Z3489,(R (R Z6597 u61 61) u125 125)⟩,⟨⟨(R Z1146 u85 85),Z7402,(R Z1146 u85 85),(R Z1146 u85 85)⟩,Z2210,Z3763,Z6849⟩⟩,⟨⟨⟨Z289,(R Z7055 u83 83),Z289,Z289⟩,⟨(R u96 Z1450 96),(R (R Z7579 u83 83) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u119 Z2815 119),Z4270⟩,⟨⟨(R Z564 u67 67),(R Z7197 u74 74),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7741,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u48 (R u32 Z3274 32) 48),Z4602⟩,⟨⟨Z944,(R Z7307 u83 83),Z944,Z944⟩,(R Z2001 u55 55),Z3531,Z6746⟩,⟨⟨(R u32 Z1216 32),(R Z7437 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2254 48),Z3862,(R Z6903 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6951,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1312,(R (R Z7487 u61 61) u125 125),Z1312,Z1312⟩,(R u112 (R u110 Z2389 110) 112),Z4014⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z7102 u83 83),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1523 32),(R Z7607 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2933 113),Z4362⟩,⟨⟨Z647,(R (R Z7224 u74 74) u83 83),Z647,Z647⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7790 u61 61) u125 125),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z3378,Z4706⟩,⟨⟨(R u116 Z1034 116),(R Z7346 u89 89),(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3632,Z6783⟩⟩,⟨⟨⟨Z141,(R Z6987 u89 89),Z141,Z141⟩,⟨Z1360,(R Z7519 u89 89),Z1360,Z1360⟩,(R u51 (R u49 Z2589 49) 51),Z4100⟩,⟨⟨(R u65 Z447 65),(R (R Z7144 u61 61) u125 125),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1573 32),(R Z7692 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z3028,Z4446⟩,⟨⟨Z735,(R (R (R Z7256 u61 61) u74 74) u125 125),Z735,Z735⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7852 u61 61) u125 125),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z3434,(R Z6307 u89 89)⟩,⟨⟨Z1121,(R (R Z7376 u61 61) u125 125),Z1121,Z1121⟩,(R u110 Z2167 110),Z3697,(R Z6811 u83 83)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z7021 u61 61) u125 125),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1413,Z7544,Z1413,Z1413⟩,Z2749,Z4178⟩,⟨⟨(R Z533 u9 9),(R Z7181 u74 74),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1608 96),(R Z7715 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z3158,Z4518⟩,⟨⟨Z883,(R Z7290 u74 74),Z883,Z883⟩,(R u110 Z1955 110),Z3496,(R (R Z6711 u61 61) u125 125)⟩,⟨⟨(R u21 Z1159 21),Z7409,(R u21 Z1159 21),(R u21 Z1159 21)⟩,Z2230,Z3823,Z6858⟩⟩,⟨⟨⟨(R Z296 u69 69),Z7066,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1457 96),(R (R Z7585 u83 83) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u119 Z2823 119),Z4294⟩,⟨⟨Z569,(R (R Z7202 u74 74) u83 83),Z569,Z569⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7747 u61 61) u125 125),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z3317,Z4628⟩,⟨⟨(R u51 Z954 51),Z7313,(R u51 Z954 51),(R u51 Z954 51)⟩,(R u119 Z2019 119),Z3553,(R (R Z6751 u74 74) u83 83)⟩,⟨⟨(R u96 Z1235 96),Z7444,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2295,Z3873,(R Z6909 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z6958 u61 61) u125 125),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1317,(R Z7492 u83 83),Z1317,Z1317⟩,(R u48 Z2403 48),Z4030⟩,⟨⟨Z354,(R Z7119 u89 89),Z354,Z354⟩,⟨(R u32 Z1534 32),(R Z7613 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2965,Z4396⟩,⟨⟨(R Z669 u69 69),(R (R Z7239 u74 74) u89 89),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1822,Z7801,Z1822,Z1822⟩,Z3392,Z5116⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z7353,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,Z2130,Z3651,Z6791⟩⟩,⟨⟨⟨Z161,Z6996,Z161,Z161⟩,⟨Z1375,Z7523,Z1375,Z1375⟩,(R u116 Z2672 116),Z4126⟩,⟨⟨Z472,Z7153,Z472,Z472⟩,⟨(R u32 Z1579 32),(R Z7697 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z3044,Z4454⟩,⟨⟨Z764,(R (R (R Z7264 u61 61) u74 74) u125 125),Z764,Z764⟩,Z1918,Z3447,Z6391⟩,⟨⟨Z1138,Z7390,Z1138,Z1138⟩,(R (R Z2186 u74 74) u108 108),Z3706,(R Z6831 u89 89)⟩⟩,⟨⟨⟨Z261,(R (R Z7036 u61 61) u125 125),Z261,Z261⟩,⟨(R u32 Z1425 32),(R (R Z7551 u61 61) u125 125),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R (R Z2759 u50 50) u53 53),Z4204⟩,⟨⟨Z542,(R (R (R Z7187 u61 61) u74 74) u125 125),Z542,Z542⟩,⟨(R u96 Z1645 96),(R Z7725 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z3184 u46 46),Z4530⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7294 u83 83),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u110 Z1959 110),Z3512,Z6724⟩,⟨⟨(R u119 Z1184 119),(R Z7414 u83 83),(R u119 Z1184 119),(R u119 Z1184 119)⟩,(R (R Z2237 u108 108) u111 111),Z3830,Z6866⟩⟩,⟨⟨⟨Z309,Z7075,Z309,Z309⟩,⟨(R u21 Z1477 21),(R Z7589 u83 83),(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u119 (R Z2836 u115 115) 119),Z4316⟩,⟨⟨Z599,(R Z7207 u74 74),Z599,Z599⟩,⟨(R Z1759 u114 114),Z7760,(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z3323,Z4656⟩,⟨⟨Z989,(R (R Z7319 u61 61) u125 125),Z989,Z989⟩,(R u48 Z2035 48),Z3561,(R Z6761 u74 74)⟩,⟨⟨(R u96 Z1242 96),Z7450,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u110 Z2328 110),Z3877,Z6924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z6964 u83 83),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1327,(R Z7498 u83 83),Z1327,Z1327⟩,(R u48 Z2409 48),Z4062⟩,⟨⟨Z377,(R Z7125 u89 89),Z377,Z377⟩,⟨(R u96 Z1548 96),(R Z7624 u83 83),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2988,Z4414⟩,⟨⟨Z692,(R (R Z7245 u74 74) u89 89),Z692,Z692⟩,⟨(R Z1844 u52 52),(R (R Z7817 u61 61) u125 125),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3412,Z5345⟩,⟨⟨Z1095,Z7360,Z1095,Z1095⟩,Z2135,Z3661,Z6798⟩⟩,⟨⟨⟨(R Z165 u2 2),Z7004,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1381,Z7529,Z1381,Z1381⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4142⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z7170,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1600 96),(R Z7703 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z3051 u115 115),Z4470⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z7270 u74 74),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R Z1923 u69 69),Z3456,(R Z6411 u83 83)⟩,⟨⟨(R Z1142 u85 85),(R (R Z7397 u61 61) u125 125),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2203,Z3733,(R (R (R Z6838 u61 61) u89 89) u125 125)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R Z7044 u74 74),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1440 96),Z7564,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R Z2781 u114 114),Z4234⟩,⟨⟨Z557,(R Z7192 u74 74),Z557,Z557⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R (R Z7732 u61 61) u89 89) u125 125),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R (R Z3206 u125 125) u128 128),Z4538⟩,⟨⟨(R Z933 u114 114),Z7299,(R Z933 u114 114),(R Z933 u114 114)⟩,Z1969,Z3522,(R Z6735 u83 83)⟩,⟨⟨(R u32 Z1206 32),(R Z7421 u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2243 48),Z3854,(R (R Z6882 u61 61) u125 125)⟩⟩,⟨⟨⟨(R Z322 u5 5),Z7088,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7595 u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R (R Z2862 u52 52) u55 55),Z4338⟩,⟨⟨Z618,(R Z7213 u74 74),Z618,Z618⟩,⟨Z1765,(R (R Z7768 u61 61) u125 125),Z1765,Z1765⟩,Z3328,Z4666⟩,⟨⟨Z1010,(R Z7324 u83 83),Z1010,Z1010⟩,(R u48 Z2044 48),Z3613,(R Z6768 u89 89)⟩,⟨⟨Z1255,Z7459,Z1255,Z1255⟩,(R u112 (R u110 Z2375 110) 112),Z3881,Z6938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z6948 u89 89),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1307,Z7471,Z1307,Z1307⟩,(R u112 (R u110 Z2386 110) 112),Z3990⟩,⟨⟨Z336,(R Z7097 u83 83),Z336,Z336⟩,⟨(R u32 Z1520 32),(R Z7603 u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u119 (R u116 Z2873 116) 119),Z4352⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z7219 u74 74) u83 83),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R Z1787 u33 33),Z7779,(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z3352,Z4698⟩,⟨⟨Z1029,(R Z7343 u89 89),Z1029,Z1029⟩,Z2084,Z3618,Z6777⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6983 u89 89),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z7514 u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u113 Z2518 113),Z4086⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z7136 u61 61) u125 125),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1559 96),(R Z7688 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2999,Z4438⟩,⟨⟨(R u110 Z706 110),(R Z7250 u74 74),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7832 u61 61) u125 125),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z3430,(R Z6205 u74 74)⟩,⟨⟨(R u21 Z1102 21),(R (R Z7369 u61 61) u125 125),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2150,Z3672,(R Z6808 u83 83)⟩⟩,⟨⟨⟨Z187,Z7017,Z187,Z187⟩,⟨(R (R Z1408 u83 83) u89 89),Z7539,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u119 (R u113 Z2719 113) 119),Z4164⟩,⟨⟨Z519,(R Z7178 u74 74),Z519,Z519⟩,⟨(R u96 Z1605 96),(R Z7710 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u116 Z3087 116),Z4494⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7277 u61 61) u74 74) u125 125),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1936,Z3491,(R (R Z6599 u61 61) u125 125)⟩,⟨⟨Z1148,Z7403,Z1148,Z1148⟩,Z2211,Z3813,Z6851⟩⟩,⟨⟨⟨Z292,Z7058,Z292,Z292⟩,⟨(R u96 Z1451 96),(R (R Z7580 u83 83) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u119 Z2816 119),Z4278⟩,⟨⟨Z565,(R Z7199 u74 74),Z565,Z565⟩,⟨Z1712,Z7743,Z1712,Z1712⟩,(R u48 (R u32 Z3280 32) 48),Z4610⟩,⟨⟨(R u51 Z945 51),(R Z7309 u89 89),(R u51 Z945 51),(R u51 Z945 51)⟩,(R Z2002 u55 55),Z3536,(R (R Z6747 u61 61) u125 125)⟩,⟨⟨(R u32 Z1221 32),(R Z7439 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2255 48),Z3863,(R (R Z6904 u74 74) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6952,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1313,(R (R Z7488 u61 61) u125 125),Z1313,Z1313⟩,(R u112 (R u110 Z2390 110) 112),Z4022⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z7105 u83 83),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1531 32),(R Z7609 u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2946,Z4370⟩,⟨⟨(R Z665 u69 69),(R (R Z7225 u74 74) u83 83),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7795 u61 61) u125 125),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z3384,Z4722⟩,⟨⟨(R u116 Z1035 116),(R Z7348 u89 89),(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z2112,Z3635,Z6784⟩⟩,⟨⟨⟨Z149,(R Z6989 u89 89),Z149,Z149⟩,⟨Z1371,(R Z7520 u89 89),Z1371,Z1371⟩,(R u51 (R u49 Z2590 49) 51),Z4102⟩,⟨⟨(R u65 Z450 65),Z7145,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1574 32),(R Z7694 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z3032,Z4448⟩,⟨⟨Z747,(R Z7258 u74 74),Z747,Z747⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3437,(R (R Z6345 u61 61) u125 125)⟩,⟨⟨Z1133,Z7378,Z1133,Z1133⟩,(R u110 Z2168 110),Z3701,(R Z6816 u83 83)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z7028,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1414 32),(R (R Z7545 u61 61) u125 125),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2754,Z4182⟩,⟨⟨(R Z534 u9 9),(R Z7183 u74 74),(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1642 32),(R Z7716 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z3179 u46 46) u61 61),Z4522⟩,⟨⟨Z894,(R (R (R Z7291 u61 61) u74 74) u125 125),Z894,Z894⟩,Z1956,Z3500,Z6716⟩,⟨⟨(R u21 Z1160 21),(R (R Z7410 u61 61) u125 125),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2231,Z3826,Z6860⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z7067 u61 61) u125 125),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1458 96),(R (R Z7586 u83 83) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u119 Z2827 119),Z4296⟩,⟨⟨Z588,(R (R Z7204 u74 74) u89 89),Z588,Z588⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7749,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z3319,Z4632⟩,⟨⟨(R u51 Z955 51),Z7315,(R u51 Z955 51),(R u51 Z955 51)⟩,(R u119 Z2022 119),Z3557,(R (R Z6753 u74 74) u89 89)⟩,⟨⟨(R u96 Z1236 96),Z7445,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2313,Z3874,(R Z6912 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R (R Z6960 u83 83) u89 89),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1321,(R Z7493 u83 83),Z1321,Z1321⟩,(R u48 Z2405 48),Z4032⟩,⟨⟨Z365,(R Z7120 u89 89),Z365,Z365⟩,⟨(R u32 Z1535 32),(R Z7615 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2970 u50 50) u57 57),Z4400⟩,⟨⟨(R Z670 u69 69),(R (R Z7240 u74 74) u89 89),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1827,(R (R Z7802 u61 61) u125 125),Z1827,Z1827⟩,Z3393,Z5122⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z7354,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,Z2131,Z3652,(R (R Z6792 u61 61) u125 125)⟩⟩,⟨⟨⟨(R Z162 u2 2),Z6998,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1376,Z7524,Z1376,Z1376⟩,(R u116 Z2673 116),Z4130⟩,⟨⟨Z475,(R (R Z7157 u61 61) u125 125),Z475,Z475⟩,⟨(R u32 Z1581 32),(R Z7698 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R Z3046 u115 115),Z4458⟩,⟨⟨Z767,(R Z7265 u74 74),Z767,Z767⟩,(R Z1919 u69 69),Z3452,(R (R Z6405 u83 83) u89 89)⟩,⟨⟨Z1139,(R (R Z7391 u61 61) u125 125),Z1139,Z1139⟩,Z2189,Z3715,(R Z6832 u89 89)⟩⟩,⟨⟨⟨Z262,(R Z7038 u74 74),Z262,Z262⟩,⟨(R u32 Z1426 32),Z7558,(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2774,Z4210⟩,⟨⟨Z544,(R Z7188 u74 74),Z544,Z544⟩,⟨(R u96 Z1648 96),(R (R (R Z7726 u61 61) u89 89) u125 125),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u110 Z3201 110),Z4532⟩,⟨⟨Z920,(R Z7296 u89 89),Z920,Z920⟩,Z1960,Z3514,(R (R Z6730 u61 61) u125 125)⟩,⟨⟨(R u119 Z1194 119),(R Z7415 u83 83),(R u119 Z1194 119),(R u119 Z1194 119)⟩,(R (R Z2238 u108 108) u111 111),Z3831,Z6867⟩⟩,⟨⟨⟨Z318,Z7080,Z318,Z318⟩,⟨(R u21 Z1480 21),(R Z7590 u83 83),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u119 (R Z2839 u115 115) 119),Z4318⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R Z7208 u74 74),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R Z1761 u114 114),(R (R Z7762 u61 61) u125 125),(R Z1761 u114 114),(R Z1761 u114 114)⟩,Z3325,Z4658⟩,⟨⟨Z990,(R (R Z7321 u83 83) u89 89),Z990,Z990⟩,(R u48 Z2038 48),Z3572,(R Z6762 u74 74)⟩,⟨⟨(R u96 Z1244 96),(R (R Z7452 u61 61) u125 125),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u110 Z2330 110),Z3878,Z6927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z6966 u83 83),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1348,(R Z7499 u83 83),Z1348,Z1348⟩,(R u48 (R Z2471 u46 46) 48),Z4070⟩,⟨⟨Z378,(R Z7126 u89 89),Z378,Z378⟩,⟨(R u96 Z1549 96),(R Z7625 u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R Z2993 u114 114),Z4422⟩,⟨⟨(R Z694 u46 46),(R (R Z7246 u74 74) u89 89),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u116 Z1847 116),Z7824,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3417,Z5455⟩,⟨⟨(R u21 Z1096 21),(R (R Z7361 u61 61) u125 125),(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z2136,Z3665,Z6799⟩⟩,⟨⟨⟨Z180,(R (R Z7008 u61 61) u125 125),Z180,Z180⟩,⟨Z1385,(R (R Z7530 u61 61) u125 125),Z1385,Z1385⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4146⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z7172 u61 61) u125 125),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1601 96),(R (R (R Z7704 u61 61) u89 89) u125 125),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z3075,Z4478⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R (R Z7271 u61 61) u74 74) u125 125),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z1924,Z3458,(R (R (R Z6529 u61 61) u89 89) u125 125)⟩,⟨⟨(R Z1143 u85 85),(R Z7398 u83 83),(R Z1143 u85 85),(R Z1143 u85 85)⟩,Z2204,Z3756,Z6840⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z7045 u74 74),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1444 96),(R (R Z7565 u61 61) u125 125),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R Z2782 u114 114),Z4236⟩,⟨⟨(R Z559 u67 67),(R Z7193 u74 74),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7734,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z3236 u55 55),Z4546⟩,⟨⟨(R Z934 u114 114),Z7302,(R Z934 u114 114),(R Z934 u114 114)⟩,(R u110 Z1970 110),Z3524,Z6739⟩,⟨⟨(R u32 Z1209 32),(R (R (R Z7422 u61 61) u83 83) u125 125),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2247 48),Z3859,(R (R Z6883 u61 61) u125 125)⟩⟩,⟨⟨⟨(R Z323 u5 5),Z7092,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z7596 u61 61) u83 83) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,(R Z2864 u55 55),Z4342⟩,⟨⟨Z621,(R (R (R Z7214 u61 61) u74 74) u125 125),Z621,Z621⟩,⟨(R u51 Z1773 51),Z7771,(R u51 Z1773 51),(R u51 Z1773 51)⟩,Z3333,Z4672⟩,⟨⟨(R Z1014 u52 52),(R Z7325 u83 83),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u48 Z2045 48),Z3614,Z6769⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R (R Z7460 u61 61) u125 125),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u112 (R u110 Z2376 110) 112),Z3886,Z6939⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21164 ok21164)
