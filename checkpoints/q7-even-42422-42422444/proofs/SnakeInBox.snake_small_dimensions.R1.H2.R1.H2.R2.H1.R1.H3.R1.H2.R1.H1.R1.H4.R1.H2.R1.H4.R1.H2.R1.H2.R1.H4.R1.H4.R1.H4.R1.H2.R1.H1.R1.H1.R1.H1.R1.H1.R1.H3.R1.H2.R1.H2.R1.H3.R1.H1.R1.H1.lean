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
private def s36720 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 734170311808974864) (lf 2113546) (lf 2113546)) (node (lf 3288670225) (lf 6420223628153316507676) (lf 3288670225) (lf 3288670225)) (node (lf 14027432137) (lf 17247387686) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955257345633878072) (lf 8560181040999756775438) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 96217938927759) (lf 1116982328389730334) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639157) (lf 9150503889449974857772) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 7305550239107557474312) (lf 14564368585) (lf 14564368585)) (node (lf 1056893) (lf 1108019656671526932) (lf 1056893) (lf 1056893))) (node (node (lf 972878685320454280) (lf 1116992774085738550) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 516129) (lf 9372081006510169096264) (lf 516129) (lf 516129)) (node (lf 761889) (lf 9003056017858387312648) (lf 761889) (lf 761889)) (node (lf 3162407) (lf 108856349179940) (lf 3162407) (lf 3162407))) (node (node (lf 89462576903014139050622984) (lf 7379400270195359711248) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128106595147973) (lf 88520215658510) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788193594314407980) (lf 882782500026875916) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3318163) (lf 137447141654566) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92918464454789) (lf 1116982327450206224) (lf 92918464454789) (lf 92918464454789)) (node (lf 168228903354419) (lf 7895963155152276619294) (lf 168228903354419) (lf 168228903354419)) (node (lf 7852433477) (lf 17247879218) (lf 7852433477) (lf 7852433477)) (node (lf 2056315) (lf 127553416003604) (lf 2056315) (lf 2056315))) (node (node (lf 82209907429036952849055752) (lf 1134999476013858856) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16845873339) (lf 9298276000423524368428) (lf 16845873339) (lf 16845873339)) (node (lf 1810525) (lf 1125974681820758024) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 10067230758) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875768844) (lf 981894680869027912) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1515681) (lf 9372081014206750490710) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 7305550241306580729868) (lf 2105553) (lf 2105553)) (node (lf 3309875) (lf 108859033698340) (lf 3309875) (lf 3309875))) (node (node (lf 7181017099) (lf 9371783738148436525072) (lf 7181017099) (lf 7181017099)) (node (lf 8560262142083443753096) (lf 17247272980) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789224625) (lf 78067741655054) (lf 132506789224625) (lf 132506789224625)) (node (lf 3309929) (lf 127550731649074) (lf 3309929) (lf 3309929)))) (node (node (node (lf 122891) (lf 1080953530968047640) (lf 122891) (lf 122891)) (node (lf 134153036562613) (lf 9372080983420424912926) (lf 134153036562613) (lf 134153036562613)) (node (lf 7986733143) (lf 1157562556476244038) (lf 7986733143) (lf 7986733143)) (node (lf 9372081034554964132026) (lf 3355754516) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 29139004497941) (lf 819750800632234030) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091067) (lf 9298239972726016966702) (lf 16980091067) (lf 16980091067)) (node (lf 16980353237) (lf 1044909887320260616) (lf 16980353237) (lf 16980353237)) (node (lf 3408145) (lf 1098986071285203012) (lf 3408145) (lf 3408145))) (node (node (lf 12819095695) (lf 1117005968225271886) (lf 12819095695) (lf 12819095695)) (node (lf 125907571875973) (lf 88520753479688) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642313) (lf 1044917586318131212) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195205) (lf 1108019656671526948) (lf 3195205) (lf 3195205))) (node (node (lf 33538124849165) (lf 6862900447727854010392) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832738501) (lf 141304022384660) (lf 14832738501) (lf 14832738501)) (node (lf 139104933028053) (lf 82472902443022) (lf 139104933028053) (lf 139104933028053)) (node (lf 3539313) (lf 107759522381892) (lf 3539313) (lf 3539313)))) (node (node (node (lf 112710479093893) (lf 1116982328255512604) (lf 112710479093893) (lf 112710479093893)) (node (lf 135252682408119) (lf 7822230229749414133804) (lf 135252682408119) (lf 135252682408119)) (node (lf 1108007568553853078) (lf 1157562559563251828) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153060609204125884) (lf 137447141163028) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 819742003801809042) (lf 927840490224205876) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8523341871) (lf 9371909859828724056118) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 891787497708077064) (lf 8523603999) (lf 8523603999)) (node (lf 3440925) (lf 134150485868654) (lf 3440925) (lf 3440925))) (node (node (lf 160531650773029) (lf 1117024659922944112) (lf 160531650773029) (lf 160531650773029)) (node (lf 14362984647) (lf 141297311645708) (lf 14362984647) (lf 14362984647)) (node (lf 1925227) (lf 891789696731234316) (lf 1925227) (lf 1925227)) (node (lf 3391821) (lf 1107993268392067110) (lf 3391821) (lf 3391821))) (node (node (lf 7449468943) (lf 9371846792941266337816) (lf 7449468943) (lf 7449468943)) (node (lf 999913480378695822) (lf 2550431777) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1684415537855774774) (lf 78072573640718) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3219847) (lf 134148204118124) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 10872832132) (lf 774708755769425936) (lf 10872832132) (lf 10872832132)) (node (lf 11879702697) (lf 9371765730346996776988) (lf 11879702697) (lf 11879702697)) (node (lf 14027399313) (lf 127550328455201) (lf 14027399313) (lf 14027399313)) (node (lf 136905775456473) (lf 1044913186258354190) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 95668115996815) (lf 783718705078321192) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416622761) (lf 8855392013067104190508) (lf 12416622761) (lf 12416622761)) (node (lf 14564270233) (lf 9002650693891923230728) (lf 14564270233) (lf 14564270233)) (node (lf 2105597) (lf 107762206408740) (lf 2105597) (lf 2105597))) (node (node (lf 12550643859) (lf 918836589504331834) (lf 12550643859) (lf 12550643859)) (node (lf 401441) (lf 9298276018015710412876) (lf 401441) (lf 401441)) (node (lf 1827037) (lf 1098953083654602760) (lf 1827037) (lf 1827037)) (node (lf 3326247) (lf 134148203626532) (lf 3326247) (lf 3326247))) (node (node (lf 128105521160329) (lf 6420178585559972954128) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 78073982910478) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826572574799) (lf 8560181039900245147660) (lf 69826572574799) (lf 69826572574799)) (node (lf 3473761) (lf 891820483057057842) (lf 3473761) (lf 3473761)))) (node (node (node (lf 110512261111941) (lf 756694357796782104) (lf 110512261111941) (lf 110512261111941)) (node (lf 31339638579237) (lf 6641611579735509680158) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400518164) (lf 141304022384690) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827243499579) (lf 135249997512724) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 97316511015049) (lf 819749701120606252) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094124085) (lf 7896026214343152943150) (lf 4094124085) (lf 4094124085)) (node (lf 6241869853) (lf 882787999464062984) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 107762206408754) (lf 3449251) (lf 3449251))) (node (node (lf 12684861581) (lf 1144024267454660680) (lf 12684861581) (lf 12684861581)) (node (lf 2105505) (lf 9298276037806919712880) (lf 2105505) (lf 2105505)) (node (lf 1925349) (lf 82472767488012) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 127550597431332) (lf 3359031) (lf 3359031))) (node (node (lf 7181131787) (lf 5829873772398985314328) (lf 7181131787) (lf 7181131787)) (node (lf 128657491869900) (lf 17247387668) (lf 128657491869900) (lf 128657491869900)) (node (lf 16577896691) (lf 891790796242714638) (lf 16577896691) (lf 16577896691)) (node (lf 3309933) (lf 134148204101682) (lf 3309933) (lf 3309933)))) (node (node (node (lf 24740957921293) (lf 734173611149213724) (lf 24740957921293) (lf 24740957921293)) (node (lf 134153036562613) (lf 7379508369780556333096) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804250415303) (lf 1157560359734657128) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732084845) (lf 7248068628) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1243039678521868309) (lf 927837191689322542) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12684992669) (lf 9150422829054728552500) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 1107960283042971656) (lf 16980353181) (lf 16980353181)) (node (lf 3522833) (lf 108861718380614) (lf 3522833) (lf 3522833))) (node (node (lf 1318945) (lf 981901277938794580) (lf 1318945) (lf 1318945)) (node (lf 1026932878649892996) (lf 88519813251080) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1621361844068098120) (lf 76968364376076) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3342661) (lf 108856349179942) (lf 3342661) (lf 3342661))) (node (node (lf 11812577420) (lf 7822131139562495524888) (lf 11812577420) (lf 11812577420)) (node (lf 121509793800333) (lf 107762945278020) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298276040563618513076) (lf 78068681310222) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3342709) (lf 1107993268392411204) (lf 3342709) (lf 3342709)))) (node (node (node (lf 918820095555379332) (lf 774708756708950046) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135252682399894) (lf 8855256905078282829868) (lf 135252682399894) (lf 135252682399894)) (node (lf 8120901719) (lf 675616919046422536) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186634616894) (lf 1107993268392067092) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1253401) (lf 1080962877555081268) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 8855364999165921312826) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 1098953083654127624) (lf 14967070879) (lf 14967070879)) (node (lf 3359007) (lf 1126034057328541812) (lf 3359007) (lf 3359007))) (node (node (lf 1324087980348211239) (lf 1144050655733727352) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259987013) (lf 88520081588236) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255299691) (lf 1098955282677284876) (lf 8255299691) (lf 8255299691)) (node (lf 3162451) (lf 108859033698342) (lf 3162451) (lf 3162451))) (node (node (lf 11812593806) (lf 6198817663272125448220) (lf 11812593806) (lf 11812593806)) (node (lf 7583965263) (lf 107756703219745) (lf 7583965263) (lf 7583965263)) (node (lf 140204310192311) (lf 1125977980355788814) (lf 140204310192311) (lf 140204310192311)) (node (lf 3375485) (lf 9224480056511715786868) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 107761535877253) (lf 837759150552727568) (lf 107761535877253) (lf 107761535877253)) (node (lf 11879686289) (lf 9298113862040845713436) (lf 11879686289) (lf 11879686289)) (node (lf 22683500628) (lf 17247862822) (lf 22683500628) (lf 22683500628)) (node (lf 136905641238713) (lf 1098956382189502478) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1187857) (lf 900812295390167080) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 8855401020266358947884) (lf 16711622825) (lf 16711622825)) (node (lf 8255152219) (lf 74769340989448) (lf 8255152219) (lf 8255152219)) (node (lf 3187075) (lf 10067230756) (lf 3187075) (lf 3187075))) (node (node (lf 14698143891) (lf 981886984287633466) (lf 14698143891) (lf 14698143891)) (node (lf 1564849) (lf 9298239990318203011150) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 9076897037348888281096) (lf 1826977) (lf 1826977)) (node (lf 3162411) (lf 1044942872669356068) (lf 3162411) (lf 3162411))) (node (node (lf 127555698237576) (lf 7526983229984559317008) (lf 127555698237576) (lf 127555698237576)) (node (lf 128106595131529) (lf 78072573599758) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503584177088541573198) (lf 1044912086612508684) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3162467) (lf 1098986069003108402) (lf 3162467) (lf 3162467)))) (node (node (node (lf 110512261243017) (lf 819744752580083736) (lf 110512261243017) (lf 110512261243017)) (node (lf 29140480991253) (lf 6862999530218191224862) (lf 29140480991253) (lf 29140480991253)) (node (lf 120960776315076) (lf 141300398407748) (lf 120960776315076) (lf 120960776315076)) (node (lf 140204713140459) (lf 107756703219732) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 114908697043081) (lf 927836092177694764) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094074909) (lf 8855274920576303972398) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 82472499789832) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 10067230770) (lf 3383707) (lf 3383707))) (node (node (lf 1288063580436160526) (lf 981896879892283468) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 1459212463857270853) (lf 10805583892) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1925283) (lf 891789696731086860) (lf 1925283) (lf 1925283)) (node (lf 3375425) (lf 1126027458379579428) (lf 3375425) (lf 3375425))) (node (node (lf 1342130966965354506) (lf 7379400274593406222360) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 15705260238) (lf 141302814277652) (lf 15705260238) (lf 15705260238)) (node (lf 2007157) (lf 1098956382188765198) (lf 2007157) (lf 2007157)) (node (lf 3285391) (lf 1126035154961088562) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9887797121270329483274) (lf 810737553593761820) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 34638307680295) (lf 9371846801737359360040) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976533143) (lf 141303619682412) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852675792889672658288700) (lf 137447141064724) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 100615582834835) (lf 1080959579020197934) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228341815) (lf 9372080995515052818484) (lf 4228341815) (lf 4228341815)) (node (lf 6376087631) (lf 891787497707978760) (lf 6376087631) (lf 6376087631)) (node (lf 3375385) (lf 127553416036456) (lf 3375385) (lf 3375385))) (node (node (lf 270353) (lf 1144030864524427348) (lf 270353) (lf 270353)) (node (lf 47834058006599) (lf 141296371859464) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803273) (lf 1044912086343516172) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260743) (lf 134148203626534) (lf 3260743) (lf 3260743))) (node (node (lf 1433647) (lf 7822176175558769311768) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929432590) (lf 10805756012) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298276040562678857908) (lf 78072573624334) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3375481) (lf 9076843028238220197958) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1171471) (lf 837759151492251678) (lf 1171471) (lf 1171471)) (node (lf 3825655833) (lf 9371783753541599313964) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 7231754255613330292744) (lf 5973385241) (lf 5973385241)) (node (lf 140204578889919) (lf 1107994367903711252) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 84628054252200188107194376) (lf 837769597188259894) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325175) (lf 9298239979323086733370) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 882780301003620360) (lf 17114587343) (lf 17114587343)) (node (lf 3490079) (lf 108856349081636) (lf 3490079) (lf 3490079))) (node (node (lf 1384489) (lf 6198790635077291409424) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 882794047046451212) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478797) (lf 891789696731332620) (lf 68726792478797) (lf 68726792478797)) (node (lf 3293523) (lf 127550731649062) (lf 3293523) (lf 3293523))) (node (node (lf 1450033) (lf 7379409283991684235292) (lf 1450033) (lf 1450033)) (node (lf 5436448785) (lf 7248052257) (lf 5436448785) (lf 5436448785)) (node (lf 1144050661371592886) (lf 78072573739022) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 3506557)))) (node (node (node (node (lf 40134926016521) (lf 954852740864573456) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686353) (lf 6420223629252828135454) (lf 16174686353) (lf 16174686353)) (node (lf 5973385285) (lf 141304022384678) (lf 5973385285) (lf 5973385285)) (node (lf 9445854497302812360888) (lf 10066640916) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 26939175854089) (lf 963862690173468712) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094124083) (lf 9371927868729675431980) (lf 4094124083) (lf 4094124083)) (node (lf 16846151899) (lf 74774038609928) (lf 16846151899) (lf 16846151899)) (node (lf 3252619) (lf 10066739238) (lf 3252619) (lf 3252619))) (node (node (lf 119859250954386) (lf 1144016570873266234) (lf 119859250954386) (lf 119859250954386)) (node (lf 1548465) (lf 9298239993616737894484) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 639588115316588556) (lf 1810593) (lf 1810593)) (node (lf 3326251) (lf 1107993268392067108) (lf 3326251) (lf 3326251))) (node (node (lf 3154485259) (lf 6420223621556246741008) (lf 3154485259) (lf 3154485259)) (node (lf 7969930299079227113608) (lf 1157559254183215118) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129856946281) (lf 1107962482066817036) (lf 62129856946281) (lf 62129856946281)) (node (lf 3309923) (lf 108859033698354) (lf 3309923) (lf 3309923)))) (node (node (node (lf 900812294652502148) (lf 927831143637172248) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 64324987297813) (lf 7379535385880762466334) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854716100) (lf 1157562556342026308) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204578660539) (lf 7382269972) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7674638256168252850316) (lf 1116987276527599660) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107741) (lf 9298086850338686091310) (lf 8389107741) (lf 8389107741)) (node (lf 14832853197) (lf 74769341120520) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 891820488425783364) (lf 3211535) (lf 3211535))) (node (node (lf 10551960982613844549646) (lf 1144026466477916236) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 117111747322053) (lf 1157502079175065608) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 82472767619084) (lf 15638241477) (lf 15638241477)) (node (lf 3506497) (lf 137447141638180) (lf 3506497) (lf 3506497))) (node (node (lf 4094009381) (lf 6198817661073102192664) (lf 4094009381) (lf 4094009381)) (node (lf 12249124504285802504204) (lf 141303619682324) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68727329169461) (lf 882787999866716174) (lf 68727329169461) (lf 68727329169461)) (node (lf 3441009) (lf 9076689904751377694788) (lf 3441009) (lf 3441009)))) (node (node (node (lf 95118293082253) (lf 927831143905607708) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512784544570728498) (lf 7822203208151649861676) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 999917878962077846) (lf 141303753916526) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 139105067245757) (lf 7248166932) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 118209782161559) (lf 819754099167117364) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309039) (lf 7896134305132256542774) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 1098953083654029320) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 10067230828) (lf 3490073) (lf 3490073))) (node (node (lf 1319057) (lf 1135024764781297750) (lf 1319057) (lf 1319057)) (node (lf 118211393167559) (lf 88520081440780) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621449384) (lf 1107962482066227212) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3424585) (lf 1044942872669356070) (lf 3424585) (lf 3424585))) (node (node (lf 4228243495) (lf 9297933715856727310360) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 135249997512737) (lf 14966972615) (lf 14966972615)) (node (lf 66528440148023) (lf 78068681326606) (lf 66528440148023) (lf 66528440148023)) (node (lf 3473785) (lf 127550731681896) (lf 3473785) (lf 3473785)))) (node (node (node (lf 43433863553039) (lf 954852741804097566) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639541) (lf 9150485875051465343020) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 639585916293333000) (lf 14564384981) (lf 14564384981)) (node (lf 1153061709118423230) (lf 1108013059601661972) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 828750302635278472) (lf 954863187500105782) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9371806279240076607646) (lf 9372080998813587701818) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 778329) (lf 891787500258377736) (lf 778329) (lf 778329)) (node (lf 3227941) (lf 134148203528228) (lf 3227941) (lf 3227941))) (node (node (lf 57727112241189) (lf 6862873421732043227152) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 76973061971980) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68727060930605) (lf 1098955282677383180) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408215) (lf 134148204101670) (lf 3408215) (lf 3408215))) (node (node (lf 7583703087) (lf 7895918118056491204636) (lf 7583703087) (lf 7583703087)) (node (lf 14027448525) (lf 135247849357345) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955258445950943320) (lf 8560172033800502018062) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 3441023))))) (node (node (node (node (node (lf 1204357) (lf 734172510832263184) (lf 1204357) (lf 1204357)) (node (lf 7583703081) (lf 7379454319987958022172) (lf 7583703081) (lf 7583703081)) (node (lf 16174948557) (lf 107762944606246) (lf 16174948557) (lf 16174948557)) (node (lf 136905775554793) (lf 891790798793261070) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 113810124972175) (lf 1134996726899245086) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639145) (lf 9371864818334892130348) (lf 12416639145) (lf 12416639145)) (node (lf 16711885013) (lf 8559928836122088685576) (lf 16711885013) (lf 16711885013)) (node (lf 1056889) (lf 1126034055449444372) (lf 1056889) (lf 1056889))) (node (node (lf 10671595667) (lf 1135007172595253302) (lf 10671595667) (lf 10671595667)) (node (lf 499761) (lf 9298113888429124780108) (lf 499761) (lf 499761)) (node (lf 729121) (lf 9076842994153359736840) (lf 729121) (lf 729121)) (node (lf 3211559) (lf 127550328553508) (lf 3211559) (lf 3211559))) (node (node (lf 89464347826477860678582280) (lf 9371648630159615164432) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 110514274869385) (lf 141296773791758) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429734148749316948012) (lf 882782500161093644) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3375457) (lf 1108019656671526950) (lf 3375457) (lf 3375457)))) (node (node (node (lf 110510650499205) (lf 1144003925214478352) (lf 110510650499205) (lf 110510650499205)) (node (lf 168229171789875) (lf 7822194193255813709854) (lf 168229171789875) (lf 168229171789875)) (node (lf 5704818709) (lf 141303619682354) (lf 5704818709) (lf 5704818709)) (node (lf 69827377979483) (lf 10067214356) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 79724190736521) (lf 1144006675268616232) (lf 79724190736521) (lf 79724190736521)) (node (lf 16845889723) (lf 9372062976718496792620) (lf 16845889723) (lf 16845889723)) (node (lf 6241869909) (lf 82472499183624) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 134150485868582) (lf 3326211) (lf 3326211))) (node (node (lf 10478164998020239958036) (lf 1080973872671359048) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 2105529) (lf 9298239996915272777818) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 639588120148426764) (lf 1712289) (lf 1712289)) (node (lf 3326259) (lf 1098987168514752548) (lf 3326259) (lf 3326259))) (node (node (lf 3959808011) (lf 7822320286348798918672) (lf 3959808011) (lf 3959808011)) (node (lf 14698537165) (lf 10804838420) (lf 14698537165) (lf 14698537165)) (node (lf 140753663492304) (lf 78067875872782) (lf 140753663492304) (lf 140753663492304)) (node (lf 3342697) (lf 1099005860212703282) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1155085) (lf 1116982327987077144) (lf 1155085) (lf 1155085)) (node (lf 134153036562613) (lf 6420241649148895789096) (lf 134153036562613) (lf 134153036562613)) (node (lf 7986667591) (lf 141302814310504) (lf 7986667591) (lf 7986667591)) (node (lf 9298289549712696230074) (lf 107756703236116) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 46731190542357) (lf 837765199141748782) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058221) (lf 9372062977818008420398) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 74774038741000) (lf 14832803997) (lf 14832803997)) (node (lf 3440913) (lf 1107993270539960388) (lf 3440913) (lf 3440913))) (node (node (lf 14966579343) (lf 1135020366734786638) (lf 14966579343) (lf 14966579343)) (node (lf 125908377247941) (lf 74769206878216) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642281) (lf 82472768208908) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227973) (lf 1126034055449444388) (lf 3227973) (lf 3227973))) (node (node (lf 59926403915789) (lf 7379409281792660979736) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758931085) (lf 10066624545) (lf 13758931085) (lf 13758931085)) (node (lf 139104933028021) (lf 1098960781980893198) (lf 139104933028021) (lf 139104933028021)) (node (lf 3178869) (lf 1098986069003436100) (lf 3178869) (lf 3178869)))) (node (node (node (lf 112711552835717) (lf 1134996726765027356) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974287310998) (lf 8855247897879028072492) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1777753) (lf 1157562559697469558) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 107759387836436) (lf 2089087) (lf 2089087))) (node (node (lf 963857191877664914) (lf 954862087988478004) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8523341855) (lf 9372026953419035902006) (lf 8523341855) (lf 8523341855)) (node (lf 14967070935) (lf 1044909887320375304) (lf 14967070935) (lf 14967070935)) (node (lf 3473693) (lf 135249997512814) (lf 3473693) (lf 3473693))) (node (node (lf 160532187643941) (lf 1135039058432458864) (lf 160532187643941) (lf 160532187643941)) (node (lf 1646665) (lf 76968230133772) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 1044912086343532556) (lf 7449976939) (lf 7449976939)) (node (lf 3457357) (lf 1126007667169984550) (lf 3457357) (lf 3457357))) (node (node (lf 61026049777679) (lf 9372026936926361485336) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 8657354788) (lf 1712209) (lf 1712209)) (node (lf 140204444672215) (lf 78072707858446) (lf 140204444672215) (lf 140204444672215)) (node (lf 3244411) (lf 137447141654636) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 9463472261) (lf 783715955024183312) (lf 9463472261) (lf 9463472261)) (node (lf 11879702673) (lf 9371783744745506291740) (lf 11879702673) (lf 11879702673)) (node (lf 16174948497) (lf 141302814277670) (lf 16174948497) (lf 16174948497)) (node (lf 136905775456441) (lf 9003056021156922195982) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 113260302041231) (lf 810740302842593320) (lf 113260302041231) (lf 113260302041231)) (node (lf 12416622745) (lf 9150539918246993887276) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 9076437670186895654920) (lf 16711884953) (lf 16711884953)) (node (lf 2105593) (lf 108861718052900) (lf 2105593) (lf 2105593))) (node (node (lf 14698127507) (lf 927843788759089210) (lf 14698127507) (lf 14698127507)) (node (lf 96718788214909369626001440) (lf 9372081008709192351820) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 1098953083654619144) (lf 1827033) (lf 1827033)) (node (lf 3424553) (lf 135247849472036) (lf 3424553) (lf 3424553))) (node (node (lf 101166882300040) (lf 6641539514444890226704) (lf 101166882300040) (lf 101166882300040)) (node (lf 128107132035269) (lf 78073982926862) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826572574767) (lf 891789699281633292) (lf 69826572574767) (lf 69826572574767)) (node (lf 3490145) (lf 1044942872669356082) (lf 3490145) (lf 3490145)))) (node (node (node (lf 92919001391241) (lf 774708756306296856) (lf 92919001391241) (lf 92919001391241)) (node (lf 31339638579221) (lf 7379481342685233922078) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704738771141) (lf 1157552660737228868) (lf 134704738771141) (lf 134704738771141)) (node (lf 13946297033705294348346) (lf 137449020801044) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 114908697059465) (lf 837764099630121004) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094124077) (lf 9150404811357684154414) (lf 4094124077) (lf 4094124077)) (node (lf 6241820749) (lf 891795198718820360) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 108861718052914) (lf 3482023) (lf 3482023))) (node (node (lf 14832607389) (lf 927853684363739212) (lf 14832607389) (lf 14832607389)) (node (lf 9445588753034933305504) (lf 9372063014101892137072) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1990885) (lf 76968230027276) (lf 1990885) (lf 1990885)) (node (lf 3424567) (lf 127550731649060) (lf 3424567) (lf 3424567))) (node (node (lf 1342104577880981514) (lf 6346382606463792283672) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 14631420108) (lf 107756703195156) (lf 14631420108) (lf 14631420108)) (node (lf 16846332147) (lf 1044913185855012878) (lf 16846332147) (lf 16846332147)) (node (lf 3211631) (lf 134148204118066) (lf 3211631) (lf 3211631)))) (node (node (node (lf 42333143965709) (lf 756694358065217564) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 9371765736944066543656) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1157562558757945448) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732019293) (lf 7382286356) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1243039680132481045) (lf 954858789453594670) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16980091053) (lf 9371864822732938641460) (lf 16980091053) (lf 16980091053)) (node (lf 9298154428528259072156) (lf 1125974681820889096) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3178773) (lf 1098987170796830790) (lf 3178773) (lf 3178773))) (node (node (lf 270367) (lf 1080980469741125716) (lf 270367) (lf 270367)) (node (lf 1026937276696404100) (lf 882794046778015752) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1621357445551554600) (lf 76969169682444) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3162439) (lf 127550328553510) (lf 3162439) (lf 3162439))) (node (node (lf 103365905588364) (lf 7895918115857467949080) (lf 103365905588364) (lf 103365905588364)) (node (lf 990906280989720716) (lf 108861718052897) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9298276040563618382004) (lf 882783596853886990) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3211639) (lf 9224480030123436720196) (lf 3211639) (lf 3211639)))) (node (node (node (lf 918828891648401540) (lf 783715955963707422) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1515577) (lf 9371765739143089799212) (lf 1515577) (lf 1515577)) (node (lf 5973401625) (lf 630578717038575624) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711704186097745982) (lf 1126007667169984532) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10330428900450345582600) (lf 1116991674574110772) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 17114325179) (lf 9371873833230728282170) (lf 17114325179) (lf 17114325179)) (node (lf 14967038159) (lf 1107960283043086344) (lf 14967038159) (lf 14967038159)) (node (lf 3408159) (lf 1126035156840169590) (lf 3408159) (lf 3408159))) (node (node (lf 161631296618535) (lf 1144052854756982908) (lf 161631296618535) (lf 161631296618535)) (node (lf 40136939708425) (lf 88520081686540) (lf 40136939708425) (lf 40136939708425)) (node (lf 909419) (lf 1107962482066243596) (lf 909419) (lf 909419)) (node (lf 3195219) (lf 1107994367903711270) (lf 3195219) (lf 3195219))) (node (node (lf 104465417232526) (lf 6346391615862070296604) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436465169) (lf 107762944606244) (lf 5436465169) (lf 5436465169)) (node (lf 1144050661371822294) (lf 882783596854001678) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 3391869)))) (node (node (node (node (lf 1122313) (lf 900809545336029200) (lf 1122313) (lf 1122313)) (node (lf 16174686381) (lf 9371900838335818137628) (lf 16174686381) (lf 16174686381)) (node (lf 22683533396) (lf 7382286369) (lf 22683533396) (lf 22683533396)) (node (lf 136905641107641) (lf 1107963581578461198) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9346855575561) (lf 918826693899681832) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622809) (lf 9150548925446248644652) (lf 16711622809) (lf 16711622809)) (node (lf 1558312547588472923) (lf 74770146295816) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 3195139) (lf 134150485868580) (lf 3195139) (lf 3195139))) (node (node (lf 14698373279) (lf 1080966176089964602) (lf 14698373279) (lf 14698373279)) (node (lf 1564833) (lf 9372062995410194464846) (lf 1564833) (lf 1564833)) (node (lf 1810649) (lf 9224470989938833129480) (lf 1810649) (lf 1810649)) (node (lf 3195179) (lf 107759387836452) (lf 3195179) (lf 3195179))) (node (node (lf 1044936280432255112) (lf 7822131135164449013776) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 128107132035209) (lf 78072707817486) (lf 128107132035209) (lf 128107132035209)) (node (lf 13503521126143666798638) (lf 9076842996352382992396) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3195235) (lf 1107993268392067122) (lf 3195235) (lf 3195235)))) (node (node (node (lf 756688309946753156) (lf 837759151089598488) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 64324987412517) (lf 7379508364282998194206) (lf 64324987412517) (lf 64324987412517)) (node (lf 134155184308437) (lf 1098986069003108385) (lf 134155184308437) (lf 134155184308437)) (node (lf 140204713140443) (lf 108856349065236) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 114910844559497) (lf 954857689941966892) (lf 114910844559497) (lf 114910844559497)) (node (lf 8389107765) (lf 9297996778346138517550) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 1098960781578240008) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 134150485868594) (lf 3326217) (lf 3326217))) (node (node (lf 1288081172622204942) (lf 1080976071694614604) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 178125984563269) (lf 141302814277665) (lf 178125984563269) (lf 178125984563269)) (node (lf 1990819) (lf 1044912086343385100) (lf 1990819) (lf 1990819)) (node (lf 3408193) (lf 7382859812) (lf 3408193) (lf 3408193))) (node (node (lf 1342130966965370890) (lf 7600761203478323494936) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 1679437) (lf 17247862804) (lf 1679437) (lf 1679437)) (node (lf 68727597867093) (lf 82472901836814) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342703) (lf 8560181070686570725444) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9887797121271134789642) (lf 819744752848519196) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 65425170161715) (lf 9372026945722454507560) (lf 65425170161715) (lf 65425170161715)) (node (lf 135804653068439) (lf 141303753916524) (lf 135804653068439) (lf 135804653068439)) (node (lf 114852675792889672121417788) (lf 107756703334420) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 118207768879251) (lf 1116988376039227438) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341807) (lf 9371783759039157452854) (lf 4228341807) (lf 4228341807)) (node (lf 8523604059) (lf 1044909887320277000) (lf 8523604059) (lf 8523604059)) (node (lf 3408153) (lf 127553416052840) (lf 3408153) (lf 3408153))) (node (node (lf 1319071) (lf 981902377450422358) (lf 1319071) (lf 1319071)) (node (lf 179225630408775) (lf 1157559253780561928) (lf 179225630408775) (lf 179225630408775)) (node (lf 136905372803241) (lf 76973061996556) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293511) (lf 135247849472038) (lf 3293511) (lf 3293511))) (node (node (lf 3288719399) (lf 6420241640352802766872) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 17248206956) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 78072707842062) (lf 2023543) (lf 2023543)) (node (lf 3408249) (lf 108859034009670) (lf 3408249) (lf 3408249)))) (node (node (node (lf 17043571204107) (lf 900809546275553310) (lf 17043571204107) (lf 17043571204107)) (node (lf 8120639543) (lf 7527172396562072010796) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 8559919828922833928200) (lf 8120901705) (lf 8120901705)) (node (lf 140204578693311) (lf 127550597431316) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 119307280507017) (lf 900819991971561526) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819226783) (lf 9372026955618059157562) (lf 12819226783) (lf 12819226783)) (node (lf 14966972575) (lf 882780301137838088) (lf 14966972575) (lf 14966972575)) (node (lf 3522847) (lf 127550328455204) (lf 3522847) (lf 3522847))) (node (node (lf 26940786663461) (lf 6346364587667236257808) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166948361) (lf 891789696731193356) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792478765) (lf 1044912086343630860) (lf 68726792478765) (lf 68726792478765)) (node (lf 3342675) (lf 1099005860212703270) (lf 3342675) (lf 3342675))) (node (node (lf 3288719405) (lf 7526983236581629083676) (lf 3288719405) (lf 3288719405)) (node (lf 7583965257) (lf 17247862820) (lf 7583965257) (lf 7583965257)) (node (lf 1144050111280234678) (lf 78072707956750) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 3539325)))) (node (node (node (node (lf 40134926082057) (lf 963859940119330832) (lf 40134926082057) (lf 40134926082057)) (node (lf 8855234388183685070992) (lf 6862945487022662680606) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5973385237) (lf 141300398063666) (lf 5973385237) (lf 5973385237)) (node (lf 9445854497302812229816) (lf 10066739220) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 44531361898505) (lf 981877088682983464) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228341811) (lf 9150666019036560490540) (lf 4228341811) (lf 4228341811)) (node (lf 1827035) (lf 74774172827656) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 108861718052902) (lf 3260675) (lf 3260675))) (node (node (lf 119859250970770) (lf 927851485340483656) (lf 119859250970770) (lf 119859250970770)) (node (lf 1548449) (lf 9372026969911710318676) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 639588115450806284) (lf 1777873) (lf 1777873)) (node (lf 3162419) (lf 1126007667169984548) (lf 3162419) (lf 3162419))) (node (node (lf 7181033517) (lf 7379454313390888255504) (lf 7181033517) (lf 7181033517)) (node (lf 8560226109437932765320) (lf 1157562552718147598) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 111225898279995991998988336) (lf 1125976880844734476) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3342691) (lf 1098987168514752562) (lf 3342691) (lf 3342691)))) (node (node (node (lf 900812294652559497) (lf 954852741401444376) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 93091568025198314593337364) (lf 7527109338470707314718) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 1157552660871446598) (lf 1761367) (lf 1761367)) (node (lf 9372081034555501134042) (lf 134148203511828) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 7674638256168252850312) (lf 1135001675037114412) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107381) (lf 9150548926545760272430) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 74770146426888) (lf 16980353243) (lf 16980353243)) (node (lf 3244303) (lf 1044942875756658756) (lf 3244303) (lf 3244303))) (node (node (lf 10671546511) (lf 954876381639639118) (lf 10671546511) (lf 10671546511)) (node (lf 125907840344261) (lf 725157614459142152) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 82472767733772) (lf 16443547845) (lf 16443547845)) (node (lf 3522881) (lf 134148204118052) (lf 3522881) (lf 3522881))) (node (node (lf 3020201997) (lf 6346391613663047041048) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114897932) (lf 135248588226580) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1675407239156768852) (lf 891795199121473550) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3457393) (lf 1044942872938086468) (lf 3457393) (lf 3457393)))) (node (node (node (lf 112710479126669) (lf 954852741669879836) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512784544570728486) (lf 8855220876281263800364) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1108007568621101206) (lf 137447611514990) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1153060609606975708) (lf 7382384660) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 100615985488019) (lf 837768497676632116) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 9150512902146787754038) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 1107960283042988040) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 134150485868652) (lf 3522841) (lf 3522841))) (node (node (lf 29140078370853) (lf 1144031964036055126) (lf 29140078370853) (lf 29140078370853)) (node (lf 117661570236615) (lf 76974471151628) (lf 117661570236615) (lf 117661570236615)) (node (lf 1080992018976014504) (lf 1125976880844144652) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3457353) (lf 107759387836454) (lf 3457353) (lf 3457353))) (node (node (lf 3154436111) (lf 7379508360984463310872) (lf 3154436111) (lf 3154436111)) (node (lf 13893165199) (lf 135249997602934) (lf 13893165199) (lf 13893165199)) (node (lf 69826975031351) (lf 882783596853903374) (lf 69826975031351) (lf 69826975031351)) (node (lf 3506553) (lf 1099005860212736104) (lf 3506553) (lf 3506553)))) (node (node (node (lf 43433863667727) (lf 963859941058854942) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825541145) (lf 9298059827641410191404) (lf 3825541145) (lf 3825541145)) (node (lf 14564384969) (lf 639585916427550728) (lf 14564384969) (lf 14564384969)) (node (lf 1153061708849987774) (lf 134148204101652) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 972865490711134344) (lf 963870386754863158) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 516157) (lf 8855355999663247949896) (lf 516157) (lf 516157)) (node (lf 778321) (lf 9224263824355973709832) (lf 778321) (lf 778321)) (node (lf 3260709) (lf 135247849373732) (lf 3260709) (lf 3260709))) (node (node (lf 57727112241161) (lf 7379382255796850196496) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 141296640294924) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129722466349) (lf 1107962482066341900) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424599) (lf 135247849947174) (lf 3424599) (lf 3424599))) (node (node (lf 3288703017) (lf 8855148809891132719132) (lf 3288703017) (lf 3288703017)) (node (lf 14027448521) (lf 141303753916452) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955258445950943288) (lf 882783599538503694) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 3473791))))) (node (node (node (node (node (lf 1335429) (lf 734173610343907344) (lf 1335429) (lf 1335429)) (node (lf 7583703057) (lf 9371720694350722990108) (lf 7583703057) (lf 7583703057)) (node (lf 14027432081) (lf 108856349081633) (lf 14027432081) (lf 14027432081)) (node (lf 136905775554777) (lf 891790798927478798) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 113811198713999) (lf 1144003926154002462) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639129) (lf 8855364991469339918380) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 639585921125171208) (lf 14564368537) (lf 14564368537)) (node (lf 1056881) (lf 10066640932) (lf 1056881) (lf 1056881))) (node (node (lf 12550660253) (lf 1144014371850010678) (lf 12550660253) (lf 12550660253)) (node (lf 499745) (lf 9150666036628746534988) (lf 499745) (lf 499745)) (node (lf 663585) (lf 9224416946743304585224) (lf 663585) (lf 663585)) (node (lf 3227943) (lf 7248166948) (lf 3227943) (lf 3227943))) (node (node (lf 89464347826477860678565896) (lf 6198817656675055681552) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906183) (lf 82472901812238) (lf 128107668906183) (lf 128107668906183)) (node (lf 13429788191944845393964) (lf 9076680866765797359628) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3408225) (lf 1126034055449444390) (lf 3408225) (lf 3408225)))) (node (node (node (lf 92919001325701) (lf 734172511369134104) (lf 92919001325701) (lf 92919001325701)) (node (lf 168229171806259) (lf 7895981169550786134046) (lf 168229171806259) (lf 168229171806259)) (node (lf 7852433429) (lf 135247849472033) (lf 7852433429) (lf 7852433429)) (node (lf 69827377979451) (lf 10067230740) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 97316511015053) (lf 783720904101576748) (lf 97316511015053) (lf 97316511015053)) (node (lf 137451705696443) (lf 9372080991117006307372) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869901) (lf 82472499200008) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 135249997512742) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998020239958028) (lf 1117002669690388552) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1450145) (lf 9372026973210245202010) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 639588120282644492) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391797) (lf 1107994367903711268) (lf 3391797) (lf 3391797))) (node (node (lf 7181131823) (lf 9372026932528314974224) (lf 7181131823) (lf 7181131823)) (node (lf 15772278989) (lf 8657354772) (lf 15772278989) (lf 15772278989)) (node (lf 140753663295664) (lf 78068681179150) (lf 140753663295664) (lf 140753663295664)) (node (lf 3178861) (lf 1108013059601662002) (lf 3178861) (lf 3178861)))) (node (node (node (lf 42332338626571) (lf 1134996726496591896) (lf 42332338626571) (lf 42332338626571)) (node (lf 16376070325) (lf 8043564134837543878696) (lf 16376070325) (lf 16376070325)) (node (lf 65427317907527) (lf 141302814326888) (lf 65427317907527) (lf 65427317907527)) (node (lf 9372076526007534436538) (lf 108856349081620) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 46732801155093) (lf 900815593925050414) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058205) (lf 9372080992216517935150) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 74774172958728) (lf 16980353229) (lf 16980353229)) (node (lf 3457297) (lf 1044943975268286534) (lf 3457297) (lf 3457297))) (node (node (lf 122606218043535) (lf 1144027565989544014) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111747289221) (lf 88519813136392) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129453998121) (lf 82472768225292) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260741) (lf 1126035154961088548) (lf 3260741) (lf 3260741))) (node (node (lf 103365905588364) (lf 7526983234382605828120) (lf 103365905588364) (lf 103365905588364)) (node (lf 14832738445) (lf 10805755940) (lf 14832738445) (lf 14832738445)) (node (lf 139104664330421) (lf 1107967981235650574) (lf 139104664330421) (lf 139104664330421)) (node (lf 3277173) (lf 1107993268392394820) (lf 3277173) (lf 3277173)))) (node (node (node (lf 112711552966797) (lf 1144003926019784732) (lf 112711552966797) (lf 112711552966797)) (node (lf 135252279746710) (lf 9150395803058917769260) (lf 135252279746710) (lf 135252279746710)) (node (lf 5973401685) (lf 5239505895649074839560) (lf 5973401685) (lf 5973401685)) (node (lf 69827243729007) (lf 107759522054164) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 963870386017198226) (lf 963869287243235380) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819325111) (lf 9372062982216054931510) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 74774038855688) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 137449020801134) (lf 3490077) (lf 3490077))) (node (node (lf 160532187676709) (lf 1144046257687216240) (lf 160532187676709) (lf 160532187676709)) (node (lf 44535120453701) (lf 88520081571852) (lf 44535120453701) (lf 44535120453701)) (node (lf 8255283307) (lf 76973062012940) (lf 8255283307) (lf 8255283307)) (node (lf 3490125) (lf 1044943972181000230) (lf 3490125) (lf 3490125))) (node (node (lf 104465417232526) (lf 9372062965723380514840) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436465229) (lf 17247289380) (lf 5436465229) (lf 5436465229)) (node (lf 140204444672183) (lf 1098956382188912654) (lf 140204444672183) (lf 140204444672183)) (node (lf 3277179) (lf 1108019656671527020) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 13221568645) (lf 810737552788455440) (lf 13221568645) (lf 13221568645)) (node (lf 16174686383) (lf 7822338307344378200092) (lf 16174686383) (lf 16174686383)) (node (lf 6107619413) (lf 7248068641) (lf 6107619413) (lf 6107619413)) (node (lf 136905775325369) (lf 78072708431886) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 113261375783055) (lf 819747502097350696) (lf 113261375783055) (lf 113261375783055)) (node (lf 16711622837) (lf 9298113870836938735660) (lf 16711622837) (lf 16711622837)) (node (lf 9150562459341049888920) (lf 82472499052552) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105585) (lf 127553416003620) (lf 2105585) (lf 2105585))) (node (node (lf 14698373277) (lf 954865386523361338) (lf 14698373277) (lf 14698373277)) (node (lf 1564861) (lf 9150548944137946316878) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 1107960283043577864) (lf 1827025) (lf 1827025)) (node (lf 3506473) (lf 137447141163044) (lf 3506473) (lf 3506473))) (node (node (lf 127555698294953) (lf 6862900443329807499280) (lf 127555698294953) (lf 127555698294953)) (node (lf 128107668906181) (lf 882783596853862414) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129856700463) (lf 891789699415851020) (lf 62129856700463) (lf 62129856700463)) (node (lf 3514795) (lf 107759387836466) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187435657) (lf 783715955561054232) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538661834789) (lf 7527055295275178770462) (lf 33538661834789) (lf 33538661834789)) (node (lf 134705007206597) (lf 141300398391364) (lf 134705007206597) (lf 134705007206597)) (node (lf 13946306040904549089338) (lf 2550431764) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 114910844559503) (lf 900814494413422636) (lf 114910844559503) (lf 114910844559503)) (node (lf 8389107771) (lf 7600896323561772761134) (lf 8389107771) (lf 8389107771)) (node (lf 8389369941) (lf 1044917586049695752) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 127553416003634) (lf 3514795) (lf 3514795))) (node (node (lf 990895282853224588) (lf 954875282128011340) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1613893) (lf 9372081028500401651824) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 76968364245004) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 1099005860212703268) (lf 3391803) (lf 3391803))) (node (node (lf 1342130966965370924) (lf 6420169582758764707864) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 15705161932) (lf 107762944606228) (lf 15705161932) (lf 15705161932)) (node (lf 16846348531) (lf 78072573493262) (lf 16846348531) (lf 16846348531)) (node (lf 3244399) (lf 135247849963570) (lf 3244399) (lf 3244399)))) (node (node (node (lf 42334217707533) (lf 774708756574732316) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772796967) (lf 7822320299542938452008) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 7382859809) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727732019261) (lf 134148203528212) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1243039680132513813) (lf 963865988708352046) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16980091037) (lf 9150666023434607001652) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 74770146443272) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 1107994370051588166) (lf 3277077) (lf 3277077))) (node (node (lf 270365) (lf 1117009266760155220) (lf 270365) (lf 270365)) (node (lf 1026937276964839556) (lf 1044909887320236040) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1621361843598065704) (lf 882782497342259212) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3211591) (lf 7248166950) (lf 3211591) (lf 3211591))) (node (node (lf 12617883788) (lf 8855148807692109463576) (lf 12617883788) (lf 12617883788)) (node (lf 1695823) (lf 108862456905798) (lf 1695823) (lf 1695823)) (node (lf 9150688575524852891828) (lf 891790796242845710) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3252619) (lf 1044943972449714246) (lf 3252619) (lf 3252619)))) (node (node (node (lf 918828892453732493) (lf 810737553727979550) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825655861) (lf 8855274919476792344620) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 630578717172793352) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711701987074490430) (lf 108859033698324) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10330573028833030774804) (lf 1135006073083625524) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819292335) (lf 9371900854828492554298) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 1125974681821003784) (lf 17114587351) (lf 17114587351)) (node (lf 3440927) (lf 3355754532) (lf 3440927) (lf 3440927))) (node (node (lf 161631833489447) (lf 5756068777307456864272) (lf 161631833489447) (lf 161631833489447)) (node (lf 44535120453641) (lf 141296639819788) (lf 44535120453641) (lf 44535120453641)) (node (lf 1007723) (lf 1125976880844161036) (lf 1007723) (lf 1007723)) (node (lf 3227987) (lf 1126008766681628710) (lf 3227987) (lf 3227987))) (node (node (lf 104465417232526) (lf 6420178592157042720796) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436448841) (lf 108856349065249) (lf 5436448841) (lf 5436448841)) (node (lf 1144050661371822262) (lf 891790796242960398) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 3416479)))) (node (node (node (node (lf 22541666230281) (lf 918823943845543952) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879653521) (lf 9372026939125384740892) (lf 11879653521) (lf 11879653521)) (node (lf 22683533398) (lf 17247879206) (lf 22683533398) (lf 22683533398)) (node (lf 136904835801273) (lf 1125977980356378638) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 26939175854093) (lf 927833893154439208) (lf 26939175854093) (lf 26939175854093)) (node (lf 9150418326558640242840) (lf 9298122878036193493036) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16846135515) (lf 882780298318872584) (lf 16846135515) (lf 16846135515)) (node (lf 3219847) (lf 135249997512740) (lf 3219847) (lf 3219847))) (node (node (lf 102265185861778) (lf 1116994973108994106) (lf 102265185861778) (lf 102265185861778)) (node (lf 2105535) (lf 9372081009808703979598) (lf 2105535) (lf 2105535)) (node (lf 1810641) (lf 639588114242846732) (lf 1810641) (lf 1810641)) (node (lf 3244331) (lf 107759522054180) (lf 3244331) (lf 3244331))) (node (node (lf 1044936280432255112) (lf 7895918111459421437968) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 128107668906121) (lf 78073983516686) (lf 128107668906121) (lf 128107668906121)) (node (lf 13503584176538449985582) (lf 76973196804108) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3228003) (lf 1044943972181000242) (lf 3228003) (lf 3228003)))) (node (node (node (lf 900803498022609028) (lf 900809545872900120) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 64324987412501) (lf 7600869293167915466782) (lf 64324987412501) (lf 64324987412501)) (node (lf 134154915848388) (lf 1157559257807093828) (lf 134154915848388) (lf 134154915848388)) (node (lf 140204713140411) (lf 127550328438804) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 6493974569610265067656) (lf 963864889196724268) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4094009373) (lf 9371783754641110941742) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 1107967980832997384) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 135249997512754) (lf 3244301) (lf 3244301))) (node (node (lf 1288081174635479071) (lf 1117004868713644108) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 178126521434181) (lf 725156514947497992) (lf 178126521434181) (lf 178126521434181)) (node (lf 133056612303010) (lf 76973061865484) (lf 133056612303010) (lf 133056612303010)) (node (lf 3440961) (lf 134148204101668) (lf 3440961) (lf 3440961))) (node (node (lf 1417261) (lf 8855139800492854706200) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 17247879188) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867061) (lf 82472901853198) (lf 68727597867061) (lf 68727597867061)) (node (lf 3375473) (lf 891820485607211076) (lf 3375473) (lf 3375473)))) (node (node (node (lf 86321394720901) (lf 900809546141335580) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424633258023) (lf 9372062974519473537064) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 141304022384748) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792886373586534460) (lf 108856349179924) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 100615985504407) (lf 1135002774548742190) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341791) (lf 9371846809433940754486) (lf 4228341791) (lf 4228341791)) (node (lf 6376087583) (lf 74774038757384) (lf 6376087583) (lf 6376087583)) (node (lf 3424537) (lf 1099005862494503016) (lf 3424537) (lf 3424537))) (node (node (lf 1319069) (lf 1080981569252753494) (lf 1319069) (lf 1319069)) (node (lf 179226167279687) (lf 639588115115261964) (lf 179226167279687) (lf 179226167279687)) (node (lf 136904835670185) (lf 76973196214284) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342663) (lf 137447141163046) (lf 3342663) (lf 3342663))) (node (node (lf 3288719375) (lf 7527046284777389129752) (lf 3288719375) (lf 3288719375)) (node (lf 14027448463) (lf 10805756014) (lf 14027448463) (lf 14027448463)) (node (lf 69827109511255) (lf 1098956382188896270) (lf 69827109511255) (lf 69827109511255)) (node (lf 3424633) (lf 1098987168515063878) (lf 3424633) (lf 3424633)))) (node (node (node (lf 25840603766799) (lf 918823944785068062) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639465) (lf 7896107278036934131756) (lf 3825639465) (lf 3825639465)) (node (lf 5973286937) (lf 630578721870413832) (lf 5973286937) (lf 5973286937)) (node (lf 1153061709118619870) (lf 127550731649044) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 119309428007063) (lf 918834390481076278) (lf 119309428007063) (lf 119309428007063)) (node (lf 17114325167) (lf 9298276008120105762874) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 9002893888271801679880) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 7248068644) (lf 3178789) (lf 3178789))) (node (node (lf 31338833174565) (lf 6420151563962208682000) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 1044923633632083980) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930564993069) (lf 76973062111244) (lf 59930564993069) (lf 59930564993069)) (node (lf 3391829) (lf 1108013059601661990) (lf 3391829) (lf 3391829))) (node (node (lf 3288719401) (lf 7600770212876601507868) (lf 3288719401) (lf 3288719401)) (node (lf 5436416017) (lf 17247879204) (lf 5436416017) (lf 5436416017)) (node (lf 2039929) (lf 1098956382189010958) (lf 2039929) (lf 2039929)) (lf 3359103)))) (node (node (node (node (lf 1188989886728896521) (lf 981874338628845584) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 32439284441139) (lf 7379454321087469649950) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241820741) (lf 141302814277682) (lf 6241820741) (lf 6241820741)) (node (lf 9445854497302006923448) (lf 107762206408724) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 82209907429036952849072140) (lf 1080956280485314600) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8254873651) (lf 9298239971626505338924) (lf 8254873651) (lf 8254873651)) (node (lf 16846151899) (lf 1098953083653881864) (lf 16846151899) (lf 16846151899)) (node (lf 3285391) (lf 127553416003622) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 954873083104755784) (lf 1286173) (lf 1286173)) (node (lf 2105533) (lf 9372081013107238862932) (lf 2105533) (lf 2105533)) (node (lf 2105561) (lf 639588116256112652) (lf 2105561) (lf 2105561)) (node (lf 3195187) (lf 1044943972181000228) (lf 3195187) (lf 3195187))) (node (node (lf 3959791627) (lf 9371720687753653223440) (lf 3959791627) (lf 3959791627)) (node (lf 8560262138234951729288) (lf 2416189460) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 111225898279995991730552880) (lf 1107962482066833420) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3178857) (lf 1107994367903711282) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1006739467) (lf 963859940656201752) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593222676) (lf 7822257243650597011486) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401671) (lf 141300532609094) (lf 5973401671) (lf 5973401671)) (node (lf 9372081034555501134010) (lf 135247849357332) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 7674638256168252833928) (lf 1144008874291871788) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107373) (lf 9371909855430677545006) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 882780298319003656) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 107762206736452) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 963883580894396494) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342661) (lf 88519813005320) (lf 112713432342661) (lf 112713432342661)) (node (lf 134155989721284) (lf 882787999732498444) (lf 134155989721284) (lf 134155989721284)) (node (lf 3547567) (lf 135247849963556) (lf 3547567) (lf 3547567))) (node (node (lf 7315234853) (lf 6420178589958019465240) (lf 7315234853) (lf 7315234853)) (node (lf 14027432133) (lf 141303753916436) (lf 14027432133) (lf 14027432133)) (node (lf 1675405039931916340) (lf 1044917586452348942) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3482023) (lf 1044942873072304196) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112711552868493) (lf 963859940924637212) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669463) (lf 9150368781461153497132) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004270018969750) (lf 141304022384750) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445872513900345000124) (lf 134148203626516) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118208171532435) (lf 900818892459933748) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341879) (lf 9371873831031705026614) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 1125974681820905480) (lf 8523604047) (lf 8523604047)) (node (lf 3375389) (lf 135249997512812) (lf 3375389) (lf 3375389))) (node (node (lf 1315079681447624741) (lf 1117012565295038554) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13826064583) (lf 141296639574028) (lf 13826064583) (lf 13826064583)) (node (lf 1117020815994978472) (lf 76969169698828) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3490121) (lf 107759522054182) (lf 3490121) (lf 3490121))) (node (node (lf 7449468967) (lf 9371765728147973521432) (lf 7449468967) (lf 7449468967)) (node (lf 14966972559) (lf 141303754178678) (lf 14966972559) (lf 14966972559)) (node (lf 1684415537923154006) (lf 891790796242862094) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3539321) (lf 1099005860212752488) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9961593105863934074890) (lf 981874339568369694) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8120639529) (lf 7896125292435443646508) (lf 8120639529) (lf 8120639529)) (node (lf 16711885015) (lf 639585917232857096) (lf 16711885015) (lf 16711885015)) (node (lf 2105473) (lf 134148204118036) (lf 2105473) (lf 2105473))) (node (node (lf 972878685320454294) (lf 981884785264377910) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 516153) (lf 9298077857433082495048) (lf 516153) (lf 516153)) (node (lf 1056863) (lf 1044909887589253128) (lf 1056863) (lf 1056863)) (node (lf 3309861) (lf 137447141064740) (lf 3309861) (lf 3309861))) (node (node (lf 26940786647049) (lf 7822104113566684741648) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614661) (lf 76973196189708) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792233005) (lf 1125976880844259340) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359067) (lf 134148204118054) (lf 3359067) (lf 3359067))) (node (node (lf 3288702993) (lf 9150296715071022415900) (lf 3288702993) (lf 3288702993)) (node (lf 16174948559) (lf 137449758998564) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445950812216) (lf 882783599672721422) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3506559))))) (node (node (node (node (node (lf 1335443) (lf 756694357259911184) (lf 1335443) (lf 1335443)) (node (lf 11879702701) (lf 7379508363183486566428) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 108860308766758) (lf 16174948553) (lf 16174948553)) (node (lf 136905775554745) (lf 1044913186124136462) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 113811198828687) (lf 774711505823563816) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622839) (lf 9371873825534146887724) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 639585921259388936) (lf 16711885001) (lf 16711885001)) (node (lf 2105599) (lf 10066739236) (lf 2105599) (lf 2105599))) (node (node (lf 14698143901) (lf 900822190994817082) (lf 14698143901) (lf 14698143901)) (node (lf 466977) (lf 9372026965513663807564) (lf 466977) (lf 466977)) (node (lf 106390194915959185433296928) (lf 74774173548552) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309863) (lf 7382384676) (lf 3309863) (lf 3309863))) (node (node (lf 128104984289417) (lf 6346391609265000529936) (lf 128104984289417) (lf 128104984289417)) (node (lf 119310502125705) (lf 88520753528846) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826572574827) (lf 9224254819355742208012) (lf 69826572574827) (lf 69826572574827)) (node (lf 3440993) (lf 1126035154961088550) (lf 3440993) (lf 3440993)))) (node (node (node (lf 110511187370117) (lf 734173610880778264) (lf 110511187370117) (lf 110511187370117)) (node (lf 1482805) (lf 8043555122140730982430) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 141303753916466) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727731871803) (lf 134150485868564) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 114908697059469) (lf 810742501865848876) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548349) (lf 7822230230848925761582) (lf 1548349) (lf 1548349)) (node (lf 8389369947) (lf 82472499298312) (lf 8389369947) (lf 8389369947)) (node (lf 3416479) (lf 137449020801062) (lf 3416479) (lf 3416479))) (node (node (lf 85837127663781805736230924) (lf 1135017068199903304) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105521) (lf 9372081016405773746266) (lf 2105521) (lf 2105521)) (node (lf 2900074) (lf 9076437672385918910476) (lf 2900074) (lf 2900074)) (node (lf 3424565) (lf 1126008766681628708) (lf 3424565) (lf 3424565))) (node (node (lf 7181033483) (lf 9372080975723843518480) (lf 7181033483) (lf 7181033483)) (node (lf 15772377295) (lf 17247289364) (lf 15772377295) (lf 15772377295)) (node (lf 1153054011328954544) (lf 882783596853755918) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3244397) (lf 7382859826) (lf 3244397) (lf 3244397)))) (node (node (node (lf 42334217674763) (lf 1144003925751349272) (lf 42334217674763) (lf 42334217674763)) (node (lf 16376103093) (lf 8855220874082240544808) (lf 16376103093) (lf 16376103093)) (node (lf 12618104422856315822150) (lf 1157559260223012968) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 2072701) (lf 127550328455188) (lf 2072701) (lf 2072701))) (node (node (lf 46732801187861) (lf 918829992434565166) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091061) (lf 9371765743541136310324) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 1098953083654012936) (lf 14832738461) (lf 14832738461)) (node (lf 3490065) (lf 108861718364230) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627843072142) (lf 963886879429279828) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 954875284611965060) (lf 74769341095944) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 66527500509225) (lf 1107967981101432844) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293509) (lf 107756703334438) (lf 3293509) (lf 3293509))) (node (node (lf 12617908397) (lf 7600770210677578252312) (lf 12617908397) (lf 12617908397)) (node (lf 114912724033677) (lf 107762206408737) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298276040563618513108) (lf 78067876003854) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3309941) (lf 1098986069003452484) (lf 3309941) (lf 3309941)))) (node (node (node (lf 774704907479523460) (lf 756694358199435294) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1107989974287310998) (lf 9297969755648862617644) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973401673) (lf 630578715964833800) (lf 5973401673) (lf 5973401673)) (node (lf 69827243728991) (lf 1098986069003108372) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 963870386419851410) (lf 981883685752750132) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819325103) (lf 9372080996614564446262) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 74774173073416) (lf 17114587355) (lf 17114587355)) (node (lf 3522845) (lf 1108019658819027060) (lf 3522845) (lf 3522845))) (node (node (lf 30239724216359) (lf 1135043456478969976) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964805) (lf 141296639705100) (lf 48933166964805) (lf 48933166964805)) (node (lf 893035) (lf 76973196230668) (lf 893035) (lf 893035)) (node (lf 3359055) (lf 108858899480614) (lf 3359055) (lf 3359055))) (node (node (lf 12752126127) (lf 9372080980121890029592) (lf 12752126127) (lf 12752126127)) (node (lf 5436465225) (lf 17247387684) (lf 5436465225) (lf 5436465225)) (node (lf 136905775308983) (lf 1107963581577871374) (lf 136905775308983) (lf 136905775308983)) (node (lf 3342715) (lf 1126035154961088622) (lf 3342715) (lf 3342715))))) (node (node (node (node (lf 13221601413) (lf 819744752043212816) (lf 13221601413) (lf 13221601413)) (node (lf 11879686313) (lf 9298077833243826683932) (lf 11879686313) (lf 11879686313)) (node (lf 185823505596500) (lf 8657928230) (lf 185823505596500) (lf 185823505596500)) (node (lf 136905641238745) (lf 1098956382189486094) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 113261375897743) (lf 837761900606865448) (lf 113261375897743) (lf 113261375897743)) (node (lf 12416524441) (lf 9371900847131911159852) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 74769206771720) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 10067214372) (lf 3162371) (lf 3162371))) (node (node (lf 12550660243) (lf 963872585778118714) (lf 12550660243) (lf 12550660243)) (node (lf 1564857) (lf 9371909873022863589454) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 1125974681821495304) (lf 2105567) (lf 2105567)) (node (lf 3522857) (lf 891820483057057828) (lf 3522857) (lf 3522857))) (node (node (lf 127555161366664) (lf 7379409277394614468624) (lf 127555161366664) (lf 127555161366664)) (node (lf 119310502109321) (lf 1157552657113350158) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438094895) (lf 9224263826554996965388) (lf 69826438094895) (lf 69826438094895)) (node (lf 3539297) (lf 107759522054194) (lf 3539297) (lf 3539297)))) (node (node (node (lf 110512261177481) (lf 810737553325326360) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538661834773) (lf 7822203200455068467230) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098999269854716100) (lf 107759522054177) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204713140467) (lf 3355738132) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 97316510998665) (lf 918828892922937388) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094074925) (lf 8043618181331607306286) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 82472499773448) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 10067214386) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 963882481382768716) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 9372081032898448162936) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 76969169551372) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 1108013059601661988) (lf 3350935) (lf 3350935))) (node (node (lf 1342130966160048138) (lf 6862891440528599253016) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 15705260236) (lf 141300532297748) (lf 15705260236) (lf 15705260236)) (node (lf 137455464251635) (lf 78072707710990) (lf 137455464251635) (lf 137455464251635)) (node (lf 3260783) (lf 1108019656671526962) (lf 3260783) (lf 3260783)))) (node (node (node (lf 42334217805837) (lf 783715955829489692) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508519) (lf 7896107275837910876200) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068487) (lf 17247879276) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852675792889672658419772) (lf 135247849373716) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 87421443301523) (lf 981880387217866798) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564735) (lf 9372026952319524274228) (lf 1564735) (lf 1564735)) (node (lf 6376087639) (lf 882780298319020040) (lf 6376087639) (lf 6376087639)) (node (lf 3326229) (lf 1126008768561102918) (lf 3326229) (lf 3326229))) (node (node (lf 270361) (lf 1135023665269669972) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 1157552656710696968) (lf 1630279) (lf 1630279)) (node (lf 128108474212521) (lf 891789696731217932) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227975) (lf 7382384678) (lf 3227975) (lf 3227975))) (node (node (lf 103365905588364) (lf 7379454317788934766616) (lf 103365905588364) (lf 103365905588364)) (node (lf 61028197523471) (lf 141302814654568) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298262528114529304756) (lf 1044913185855143950) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3277175) (lf 1044943972583931974) (lf 3277175) (lf 3277175)))) (node (node (node (lf 918828892453707908) (lf 819744752982736926) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3825655849) (lf 9297996777246626889772) (lf 3825655849) (lf 3825655849)) (node (lf 8120901717) (lf 630578717978099720) (lf 8120901717) (lf 8120901717)) (node (lf 140204578889951) (lf 1098987168514752532) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 10330573028833030774792) (lf 1144013272338382900) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819292319) (lf 8855419042361449857082) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 8560172030501967134728) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 107756703236132) (lf 3473695) (lf 3473695))) (node (node (lf 161631833538599) (lf 5829855753602429288464) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729259986953) (lf 882782497342234636) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056427) (lf 882782497342373900) (lf 2056427) (lf 2056427)) (node (lf 3277139) (lf 127550597431334) (lf 3277139) (lf 3277139))) (node (node (lf 12752117902) (lf 6862900449926877265948) (lf 12752117902) (lf 12752117902)) (node (lf 7583965261) (lf 141302814277668) (lf 7583965261) (lf 7583965261)) (node (lf 1117028513516011702) (lf 1044913185855258638) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 3473789)))) (node (node (node (node (lf 40133852274697) (lf 927831143100301328) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686377) (lf 9372080982320913285148) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 141303753916454) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812360920) (lf 10066624532) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 44531361898509) (lf 954855490918711336) (lf 44531361898509) (lf 44531361898509)) (node (lf 1531963) (lf 9371909854331165917228) (lf 1531963) (lf 1531963)) (node (lf 1810651) (lf 1044909887320129544) (lf 1810651) (lf 1810651)) (node (lf 3227907) (lf 137449020801060) (lf 3227907) (lf 3227907))) (node (node (lf 119857371906194) (lf 1135009371618508858) (lf 119857371906194) (lf 119857371906194)) (node (lf 1548473) (lf 9150666041026793046100) (lf 1548473) (lf 1548473)) (node (lf 2105565) (lf 675618018826502156) (lf 2105565) (lf 2105565)) (node (lf 3309867) (lf 1098986069003108388) (lf 3309867) (lf 3309867))) (node (node (lf 3959808045) (lf 8043492064049366286352) (lf 3959808045) (lf 3959808045)) (node (lf 8560262142083443769540) (lf 141296774529038) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1974385) (lf 1098955282677858316) (lf 1974385) (lf 1974385)) (node (lf 3260771) (lf 108858899480626) (lf 3260771) (lf 3260771)))) (node (node (node (lf 900812294115631236) (lf 918823944382414872) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 64325255864341) (lf 7896017198347805163550) (lf 64325255864341) (lf 64325255864341)) (node (lf 134155184283844) (lf 1157560357318737988) (lf 134155184283844) (lf 134155184283844)) (node (lf 139105067032763) (lf 7248052244) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7674566190327676371080) (lf 1080958479508570156) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107757) (lf 9298077843139431333934) (lf 8389107757) (lf 8389107757)) (node (lf 14832853205) (lf 1125982379342512136) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 137449020801074) (lf 3293453) (lf 3293453))) (node (node (lf 10551960982613844549646) (lf 1135019267223158860) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 178126521466949) (lf 630578723279699976) (lf 178126521466949) (lf 178126521466949)) (node (lf 16443580645) (lf 1098955282677137420) (lf 16443580645) (lf 16443580645)) (node (lf 3473729) (lf 135247849947172) (lf 3473729) (lf 3473729))) (node (node (lf 3288703013) (lf 9371648634557661675544) (lf 3288703013) (lf 3288703013)) (node (lf 12249052440094493409292) (lf 134148203487252) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 66528305913909) (lf 82472901951502) (lf 66528305913909) (lf 66528305913909)) (node (lf 3408241) (lf 891820485741428804) (lf 3408241) (lf 3408241)))) (node (node (node (lf 112709673787525) (lf 918823944650850332) (lf 112709673787525) (lf 112709673787525)) (node (lf 65425170161703) (lf 9372080988917983051816) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108007568621101254) (lf 141303619682414) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 139105067245789) (lf 127550328553492) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 118208171548823) (lf 1144009973803499566) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341883) (lf 9371864823832450269238) (lf 8523341883) (lf 8523341883)) (node (lf 6376054863) (lf 74774172975112) (lf 6376054863) (lf 6376054863)) (node (lf 3473689) (lf 1108013061749260392) (lf 3473689) (lf 3473689))) (node (node (lf 1319065) (lf 1117010366271782998) (lf 1319065) (lf 1319065)) (node (lf 179226167328839) (lf 725157614727577612) (lf 179226167328839) (lf 179226167328839)) (node (lf 1117024664621449416) (lf 1098955282677268492) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3375433) (lf 891820483057057830) (lf 3375433) (lf 3375433))) (node (node (lf 7449485359) (lf 8855211858086892765208) (lf 7449485359) (lf 7449485359)) (node (lf 114912858267791) (lf 141303619960948) (lf 114912858267791) (lf 114912858267791)) (node (lf 69827109511223) (lf 1125977980355772430) (lf 69827109511223) (lf 69827109511223)) (node (lf 3449251) (lf 1107994367904038982) (lf 3449251) (lf 3449251)))) (node (node (node (lf 43432789811215) (lf 927831144039825438) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639449) (lf 8855337969871575646252) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 675618018558066696) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099733975230) (lf 1099005860212703252) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 119309428007049) (lf 927841589735833654) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114325151) (lf 9372062984415078187066) (lf 17114325151) (lf 17114325151)) (node (lf 778333) (lf 8560181037701221892104) (lf 778333) (lf 778333)) (node (lf 3195173) (lf 7382286372) (lf 3195173) (lf 3195173))) (node (node (lf 22542605918217) (lf 6641512492847125954576) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 1157552656979132428) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68727060930637) (lf 76973196328972) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359063) (lf 7382859814) (lf 3359063) (lf 3359063))) (node (node (lf 3288719377) (lf 7822131141761518780444) (lf 3288719377) (lf 3288719377)) (node (lf 7583965201) (lf 141303619682340) (lf 7583965201) (lf 7583965201)) (node (lf 66528440393833) (lf 7305793436785970806798) (lf 66528440393833) (lf 66528440393833)) (lf 3383707)))) (node (node (node (node (lf 84122371432581) (lf 1080953530431176720) (lf 84122371432581) (lf 84122371432581)) (node (lf 1378133375436881971) (lf 7600815249972386922526) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 6241820693) (lf 17247862834) (lf 6241820693) (lf 6241820693)) (node (lf 9445854496202495295672) (lf 108861718052884) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 82209907429036952849072136) (lf 1116985077504344104) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11585104751533025091634) (lf 9372026947921477763116) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 2056411) (lf 1107960283042840584) (lf 2056411) (lf 2056411)) (node (lf 3293443) (lf 10067214374) (lf 3293443) (lf 3293443))) (node (node (lf 10478020867438799912972) (lf 963880282359513160) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1515697) (lf 9372026971011221946454) (lf 1515697) (lf 1515697)) (node (lf 1777825) (lf 7231763265011608305676) (lf 1777825) (lf 1777825)) (node (lf 3277107) (lf 108858899480612) (lf 3277107) (lf 3277107))) (node (node (lf 7181131821) (lf 9371765723749927010320) (lf 7181131821) (lf 7181131821)) (node (lf 8560262142083443769480) (lf 10804822036) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 111225898279994892218925104) (lf 82472901705742) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3211625) (lf 127550597431346) (lf 3211625) (lf 3211625)))) (node (node (node (lf 106507) (lf 981874339165716504) (lf 106507) (lf 106507)) (node (lf 12617973941) (lf 9372026940224896368670) (lf 12617973941) (lf 12617973941)) (node (lf 6376054855) (lf 141300532625478) (lf 6376054855) (lf 6376054855)) (node (lf 9372081034555501002938) (lf 137447141048340) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1237139) (lf 810743601377476654) (lf 1237139) (lf 1237139)) (node (lf 12685107357) (lf 9298140893534214635566) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 891787497707962376) (lf 14832804045) (lf 14832804045)) (node (lf 3375377) (lf 107762206752836) (lf 3375377) (lf 3375377))) (node (node (lf 14966579351) (lf 1080977171206242382) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853765) (lf 141296371138568) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 891795198987255820) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 137447141654564) (lf 3178821) (lf 3178821))) (node (node (lf 7315234829) (lf 6641539518842936737816) (lf 7315234829) (lf 7315234829)) (node (lf 14027432077) (lf 137449758998548) (lf 14027432077) (lf 14027432077)) (node (lf 1675407238955171892) (lf 82472902426638) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3506545) (lf 9076843027138708570180) (lf 3506545) (lf 3506545)))) (node (node (node (lf 95118293049477) (lf 1080953531236483100) (lf 95118293049477) (lf 95118293049477)) (node (lf 104465954168982) (lf 9297942734051098345516) (lf 104465954168982) (lf 104465954168982)) (node (lf 9076798002144061472918) (lf 1157560360539963508) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609606779068) (lf 135247849472020) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 118209782210711) (lf 918833290969448500) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243487) (lf 9371900852629469298742) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 882780298319118344) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 137449020801132) (lf 3391773) (lf 3391773))) (node (node (lf 1315079681447624741) (lf 1144034163059310682) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14362935495) (lf 88520753512460) (lf 14362935495) (lf 14362935495)) (node (lf 1117024664621220008) (lf 882782497342275596) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3539273) (lf 1098986069003108390) (lf 3539273) (lf 3539273))) (node (node (lf 7449600047) (lf 7822320290746845429784) (lf 7449600047) (lf 7449600047)) (node (lf 122609439662223) (lf 141304022614138) (lf 122609439662223) (lf 122609439662223)) (node (lf 1684412239320891446) (lf 1044913185855160334) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3187075) (lf 1108013059601711208) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9961593105864873598986) (lf 1080953531370700830) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120639513) (lf 8855355984270085161004) (lf 8120639513) (lf 8120639513)) (node (lf 14564384921) (lf 7231763262812585050120) (lf 14564384921) (lf 14564384921)) (node (lf 1056895) (lf 135247849963540) (lf 1056895) (lf 1056895))) (node (node (lf 7969822190145161576584) (lf 1080963977066709046) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516145) (lf 9372026963314640552008) (lf 516145) (lf 516145)) (node (lf 778273) (lf 1044909887723470856) (lf 778273) (lf 778273)) (node (lf 3326245) (lf 107756703334436) (lf 3326245) (lf 3326245))) (node (node (lf 57727112224777) (lf 5829873768000938803216) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125765) (lf 1157559254048997388) (lf 119310502125765) (lf 119310502125765)) (node (lf 13429788193594314408012) (lf 8560172032700990390284) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3391835) (lf 135247849963558) (lf 3391835) (lf 3391835))) (node (node (lf 7583703085) (lf 9371657643955939688476) (lf 7583703085) (lf 7583703085)) (node (lf 14027448465) (lf 141304022384676) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445145505848) (lf 9076680867865308987406) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p36720 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42402180a10d82193e353876107710426343868d15c61a24573857716f6012c56940298d0e1a34571868b15ca2b742a18a4b005e267c01889dd005243e4084864f0e2a29ac0248ad3a196282238ac327063a073a327c6890d0e2b9c3468ae3064e0c745bd8579038a29aa084c6870d1a2b8c1fb814f0d122b9c482867d0086028436086a70dbe1fac5a88a0900ca29ac00481090af20adc38a8c1f15a60a743274b518d121a1c86d8ae695bb1a1c3468ae30d122b9c290851715ba15e42bb8a6b15ae43f487a90f70796010c02e8065133e28240a88205096a0ae45a886c121ff1a9c36f8124a1fb1a1c3458ae50a3a0ca4191827f21fe439287ac6870d162b9456f846f0d122b9c2d9868d15c62b742bb8ad70af229ac33e8327063a18043ea86a90d8643f4871899f040a43d287ec6870d162b9456f846f0d122b9c2d9867d0c021f5435486c30d1a2b8c56e857715ae15e45358327063a43e487ac1cf16a3010c02e899f02a243d256ec6870d162b943468ae30d122b9c33e8b5118860e241c890f915ba1ee435487d521fe43f456f85b308de180287ec6870d162b945a890ff18860e241c88c2d187a0d8c20b90fd08d20d5419a9101a02a1d2a87fc27d04fe292c01889dca1fb2d44621838907221a1c3468ae321f22b743dc86a90faa1a2c572867d0a3a145c30090fb8b6210e256ec6870d1a2b8c33e85210a2e143c2cf83ef07d20fdc56b8add133e0f2c05183e0a1f3080c1028a4b005e267a87bc6870d1a2b8c3448ae706722b5c2bb8b510722310a87ac3f7014143ce19c8430a1e30acc32a50ef9412019409647158d0e1a2c572868915ce147428b85b10b661c52876c2b9096a180432a90eb8fa643a63f687eaa1cf438c4cf801521cb04044ee50e38a420ca4193805d01791bfe3a4905902c905765f78c2b0dfe0572870c6fd0e8f1e043a3506d84922b1a37fc6ff20da0cda863cc23218e2fda86fc6af0db543760148008a1b712d415c8124a1b3307414e8c4aa1af318414e8c22a1ab41f43e950d386664346293873f219f1f7c3c850cd96f606ec5f950cb8a2e0ca418e812ca1932dfc3438327063a2fdc0e281bb14d5431e1188bb8a18b313c0ee8c10a0770a7481d50c3854a046a860c13b022d1c7e290851d001e002c1d047038e0605ba384c7090e3e0d5285fc23902c942f634384f10a4942ee2a9861ea1730c2c2ff90970e6942de84a8126a16b042400450938a0e424c21450b38cfe128c31490b18a0e19a48458782a157055425e90aa8feb1fd43fb87e8a15f055415f82e5065542b618f830f03c942ae2728524a153120421950a787f613948518525074612041a645a78d1a101c2d350a58d1a169a851c4b709720d325cfcba1173e0caa850c73306153fce2938ff3035d427e2cc8592a11b4234185509d8b5217b284dc5ad0bd5279633f868313c94266357878e94ab19fc3418a54a12f1aa43ea50958a0e1b7c3f68784974f2e9c08f50938f0a1e2e3f687748d5b1ab43c585068ecb1e343b2509184da176c847c30b0cda4236398908b8fee1fd2392c7ed0e494226243861ca10f14e41a550858aaa187a5b2cb6716ca0caa5ffc20f058607125fecbfd17fe0caa393c127047a1b843eb8726a10716b429a40f982ae03e2840c40106720e825d3c6e506161ab439c4ba397462e9c195507f898a198207fc15701fd1c1638286bb8f9a1aea336c67f0cd941f63f686dea0f71a142ce907986161eec3de87368edb1db483bc7cd0fc51dde3fb87768ecf1ed43fb8766a0eb1c443d2c7df0f492c46381816a8f271e4c2934ab78d1a1a243438b150b162c4252dc68914b62ada839c327063a003c0e7469d8d3a0d4a3a9c7810ea541c602081db036541be81287008d4b1a9438c506d8d4a1d22835c69f0e2d41a63528708a0cf1c241ab871f8d4a1d5235cc7e10d711a5634a816e8d3b1d4c3c087068d371c7c34e869b000141960068008a0c70d5c20a874d8e9a1f843b55061866e417e39f86910d1f1a3c000505d8ac6149a38ac43315bd1a6638a81610d321be282dc421207d416635286fea0af15ac7fe50559fea06b2829c699037a1c540d65051801e0f0c1a6504f864e0c7400783c3209b071c037504ba02a1da2806c001201a0592365c7df0d9541262da85b3208f088c81c8412a08b1e043b850438f2e149a820c5b9207f149c20987978f2e1dbe3d8876ea07b10cc1a547038a4e1c0c3f08792a077105411290398ee21e04390503783c605ba81ac2552033149c80c8224a067003c00446958e061a5438e8224a06303145dc421f843e05bc7f7871ca05f1c74816c6950e0605b2815c255044940a63cb8526a04f1c6c812c7df0de9408e80f90190a4d408611f85c8a03f08cc111501d846a406e293822320331e5c80bc7b10e3d40167fa81b09587176c5614b138bb22c4a52dc68d0d12401452d46978d2e000280ac7df0e7d404e051808ca00b1a34344857b0afa2b0252fd0050e05296e52f857714b51a8629387990d3f1a8434f8000a023058c807c001201b1bd43ef868ea01706f45fa500986ae401e3a690058d2a1a4e3498000a007149c1ab90018f263ffe3f0874c9ffb149c7f981b29ff71f3438a4ff98d323fde3ca85269feb149c7f9c7150f9a1e527f8c7131fdf1f843814fed87e6080c2a2859c9fd7148428e8359072d) (ReplayFast.packedGroup 6 0x1a1c34690ff13c60c8c18e800f04a52b2e11f8ad681bb1a3434389650d122cb43458b2b06460c7418a80dd1596098c06d8009001e08fc56785b515ae431a565c6870d1a43fc4f1896506460c74565903304a708fc34586890a3a145c56a825295971a1c34685d30d162cac87f89e304fe11dc0a780430d122cb433e8103142a094c25a82b90b62049486a85fc81bb1a1c34690ff13c61a2c06e85ed0b52094e34486870d1a2cb43458b2b0a3a145c191831d048610cc56540dd80521a1c345868d165625943448b2d06460c7406e8009001e08fc56785b504a64422354ca15096a030487886df01d9094e34486870d1a2cb418e896501ba0024191823f159e0acc5de800b0d162cac87f89e304fe11dc0a7867d0a420ca4193813b0176269458d80ed17522e0c59f86d504a60264354910b8e6a0c2a58dc68d0d0e259406e8009063a0c8c11f8acf001e43fc4f1851d0a2e03142188b1aa2132b5c5eb40dd8d0e1a2c3468b2b0a3a143c88485d9163e037422d5109817e2f725decc270d1a1a1c191831d047e2fec5de8231159d2b2e58d8acb159d441e29c8556a20b053c07880a122071b543eb86c2a1ff43f405f90ff0d1a1a1c4b28008982b078460a47298fee1ca287fc51d06520c8c0058100a1fb0ca4191851d01f943ee0a684d5212b425409250f984fe17f407890f78fb643d63c686d8a1e7036407f50f18572049a877c5b521e1310e13c860094a31a343438a510a82310a528c68d0d0e294457f50e7a1b61e0a872c6d50fae1e1a355c6ab0d89438e3da90db8fee1ba2865c0f10dbe049a3e5c7e10f95432634586890d0e16a42f585ed0b9210ec1258227082240e411050738eea2c1a836c68b0d0e0c8c18a825f04c216a422a85eaa0631a2c344852d0a6617225f9c55703192c1e34686890d0e2c1c5f98b2c958f307c6298323062a2b1a621c54714a529462a18a50987b1a2c3448687165e17645904bf38af62a92583c68d0d0e15dc2be8a9e959716d48184a838d0e1a34583868916162b2c2bc8a829597307c5f9868718222b2c1188bb298230c8c18e823e96a30e441a44ae5866e2b8e870816295071dd45414adfa002149a56ec49f0c752b5e34586890a3a145c56ac4310b951c9e0a68726958f30441308255005129ae868833694971e442934a09884630aa36fc6df0fda1b4a4eec6ab0f75267e191831d0b6209223dbc323063a09223bac327063a071a3adc60106f61cfe3ec85d18f7a1d6a2e5c5d10a56172a348c00b0011064e357870e805300a40c9815d8a3a145c219402982ba14dc345868d0052155a0aec5b10326105c343868d15c61a2c572802915aa1504239868915ce148428b8c430af215dc5358ad70d220f2c021805d00ca267c50489dd04fa09e40ae46918d0e1a34571868915ce1a2c572802915aa1504621857715ae0f0c343868d15c61a2c572802915aa15043448ae7188615e438a8a6a83271a1c3468ae30d162b940148ad50a821a245738adf0b66064c39f800f20e6432453586910af2310a39fc34b210e14ec62341938d121a1c573868b15ca2b7c2d9868d15c600a456a85410a42145c191831d03262b5c1e580430e7e1a44628857914d60174032899f14122b7413c906c8e7f145c29086870d122b9c3468ae300522b540c98ad70796010c3458ae50a820c8c18e8c430af229ac02e8065133e282456e8279047e2b1a348c68d0d1614dc2ab41938aee0cbc61640298d0e1a2c572868d15c61a24573869115ae15dc0148adf0b6631440848c2d08462eca084c68b0d120c8c18e853b047e1742014c5210052004c28e8193073e14fc39f832d0d0e1a34571869115ae0fbc3448ae70aee12c43458ae50cfa0c8c18e810900860eec3b087630d4e1aac3db87ef0b3e0c0c32a85b10b6a41b20c9c73f0d0e1a34571868915ce1a4456b85770052004c3458ae5064e0c8c1c08c430a86064c52541098d0e1a4456b8029002614841948327017a04244cf473f8a3a145c21846918052004c346868b0a42147428b873f0d220ce41d085590a6e10e2348c6870d1a2b8c39f8a4b0052004c3448ae70a3a0ca419186910af2439c53546918d121a1c573868b15ca2b7c2d9868d15c61cfc52585430766310c62885370d211cfe01480130d0e2414290851d0eea1cfc29f83a1067a2f4c570c0bf00111cfe3ba8b5118a20ecc621854f21961a461b186870d161a2428e850f0ba2171c11385a918a6307c110871b0d221cfc1998c2d070230f422b844315c1432e28e851721e52d46343868b15ca1a24573851d0a2e16c42d98adf067210e23bac02900261a1c3468ae30d122b9c290851d0a2e15e487e8a6b21c6267c3ba83cb0742010c032853f14122b7456f8b5121f627725a8c02900261a1c3458ae50a3a0ca4191847721c92776344868715ce0ae425a81510d162b9433e89dc95bb1a243438ae7057212d40a8868b15ca19f42d9846f13bb180487f87d28eeb1a1c3468ae30d122b9c2bc8a6b21fa00a4009868b15ca19f428e851706520c8c18e832d06722b7c2d9846f095a2b7429f86010fa61a9c3ba84290202277406190ee95bb00a40098ad3864e0c8c0ca40298d0e1a2c572868d15c60c9c1918add0a7e150c52581950d0e1a34571868b15ca2b742a18a4b0d122b9c87c8031005e27744cf814f07ee00a456b84b10aee)) (q (ReplayFast.packedGroup 6 0xe8438f832d0012042c05f8b2701ba174c2d485fd0b8e1f4c19c87ed16161d841f784a5076d0bf618e85170652033c09685b10d121a1c3458b2f12d619f428e83230016002485a8103021602fc57c8a41164e03f406e82d5029613544f385d304fe11dc2fe87d10fee1ba409a40cf8d0e1a243458b2f004e148428e82fd019e0e842fd40cf85fa1a1c3448a170d162cbc01385210a3a145c00986b104fe11dc22085410a862c0452b8397005e033c4d38043040a0fdc88280c308622c72220c2fd08811ac617e86890d0e1a2c597802713ce1ac40188a570a861102358c6870d120bf43458b2f004e17ee580854108831a24343851d0a2e10c438a8b1c85fb1a1c3448a17029a16c43458b2f004e19f4194851d06460cb42fd8b0107e6150423987d500261ac41bd82fd04e609fc3ab875d15ce279c3fb878d01fa1ba43ed80d901aa17e45908a41088204d23eac0270d121a1c3458b2f0a820ca428e8327064604045a789e70036065452b45fb865a1a1c3448a170b621a2c59780270cfa0ca4290851d064617ec080839f13ce033c13f847700860f0c58583ef09662b4c52b85430c021f4c3adc7ed0ec20eda2fdc6890d0e1a2c59785fb04fa09fc52b803113cd17ee1c180130b621a24343868b165e009c33e85fb13ce11dc4ce854314ae00bc4d3820507ee1f542fe89a516160ce458e80c30eb62eba4d2c14d0096267e05086c50f7a1b5c07747d5804e0fdc10286890d0e1a2c5978477029a1f543ed87d70f1a1b0c36c80a101e2012c0618b0b06722c724cec6890d0e1a2c59785fb13ce11dc009814d0b6219f430087db0f1a1b6407745fb8706004c0a687eb0b621a24343868b165e009c33e802d0062269c52b820507ee150c61d875b189217ec2d487d50b8e1f5c19c86c31616012c050475b8d121a1c28e850f0ba6110c22b8b208d630fcc2a084730eb5098e13186b08fd714ec399c6890d16147428b8323063a10c44cf471594122ec2358c6b115cd1bce2d486e58a6e14d21a2c1bd17dd037634486870d162cbc28e850f06460c5422d826316421b9401440cf8e2a1a1c290851706520c9c18e812d0de602fc1a28a83019e037405e8733133a0022399c00d0fd50d161a28732819f033c54143458d161a24191831d133a00241a2899f847e172a4cec323063a08fc81846f38de641b40144983801a0e0c1a447eb960e2ecc343851d0a2e10c461684231426013c54747338a42145c1e546f384962c6c28e8715004e143c22d86b10de615e45e946f38d161a1c5518a970dcb17645ee46b1987a2f72357c14f04fe11dc07690f70c011aa63f886a78f1a1b9227cc3830071094e35786f2826741e42cf40dd81ba260c027899c81bb012c0268a0481a7302c62482551839009e34686870a2e0ca418e80dd004e04b450a40cf960e2dea04bc14d012d0266237814d04fe030c04bc0f10dbe048a04ac2b9096a194487585fc804f03743468687064e0c8c18e8315039e2a7c0138095037a2d9204ac0270d0e1a3406e831d064e073c04a40278d0e1a3401386a70fd61a2459682b9096a1a2c595867d21de19544cf8ace812b06fc54f40278d0e1a340a680dd0d162cac2908329064e1b4c3e98095159e009c4f1847704fe03bc00980bd134a0054529867d064e0c8c18e8249032a16c429f8600804f1474194832301fa1f4c06e86870d161a34595867d0a420ca41938099163e11a401389a5017a04cc015802d14a6157c13e8b77012e17fa013c6870d161a345958099163e009c13e80cf14a5009e343868d012a2b3c04c8b1f0d0e1a3433e87d30d162cac234851d06520c8c18e810101a6009c12485b10c01034e19186870d161a34595846912ca19f418e800901a6090c2d885fc819f0ca4191851d02021a1c345868d165611a43c28689165a12d40a689650cfa00c40128aff07ea141c26d8a3f019e002204cc6870d1a1ccc3448b2d057205343458b2b0cfa035c06c8a3f005209cc16d830b0d0e1a3404a8acf0dd6053406e852106520c9c04c89a5017201c4098409981ba1a34343820103fa294c5ff8a9e812b1ccc37586d30d121a1c3468b2d0572053406e868b165619f42908329064e09e412989e30d5213e42348473163e2bfc87e80d701b228fc01482db061604e403880b9134a026434686870a3a0c8c17f8201012a294c09c8031147e035c07f40998d0e1a343458b2b0d5211cc57f8469163e13e4369825313c609e439986eb0d122cb415c814d01ba19f45b080d701b228fc01482db061604e4100809914a600c459c46a98d0e1a343458b2b0da6094c4f182790d122cb42da87d312ca19f428e8329064617f4300810101fa009c0698008826700ac0168a50812f1e1437586890d0e1a3459684b5029a03743458b2b0cfa148419483270bb200a406a8a3f09b6141c0998071012e02e44d240d38d0e1a2c3468b2b01a6034458f85d90051009e013802514a1094e13c814d08ee030407640dd8d121a1c3468b2d0d162cac02190ff13c6053c23b827f18222b3c35482530d0e1a3406e8a3f21fe278c0a78965216a42740048af30fd2042c16a86b1164a1ba426a8134a13b1a24343868d165a1a2c5958c11159e16d4159825312ca19f485a800915e6042c59284a70c4e19425dec14f21952c6e345868721392b5e18580ef0e6a1b563eb86d484a7) (q (ReplayFast.packedGroup 6 0x1a1c34586e90052176455e4a098276023a3d5c7e10f552816833816e8f371e6c29349e78bb618b24f1c6290c4e017a4d3c58f0b1a009a4d2c52720020d4a4cfcafd14e615e457d499d829a030c13d80f08e2b03c41bc86db8e2a1b6a3f5c01703fa012488247d58d0a080c2a2859e825b147c28982c502591eee10880b88f6f13b422b46e995562b0c55d439d8816086405d439b8736146c1ce4303859a197a09bc1370dd21fdc35f86dd013a0c0c0924761880212e4292459d8d0a16723afc40901711d5e0fc859a8e3f1714260865c8e13055409646d98422072a363c2b90ca5140628084f7065204d4362d0db0da11ac6006853916a119f606c8285019d17ee23d84eb07f61492220c5510aa600da21cc50721ce04e21bbc46d065e0dda194c46b01d909260a682b50092049a0f6c233047239520aec50721ca03b2067c47f01f9017e0f680cf06460c7434386890a3a017c28b8439163a1a2c597815d0d0e1a24067824912d62b845eb424980be002c33e41ed80be033c3448687064e0c740e285fb154a2fdc0dd8b7e80bf017c06786890d0e1a2c59783290a42147428b832706460c74006800f025a02f41248101142e269c56889e701822ee459f85b7002e2c7419f8b00832b1c240b6405f80be11020aec5b703d9017e02f815d07221ac20aec05f0a72033c28e85172079017e02f8071019e1a24343868b165e009c290851d06460c740ca815d163a11bc36c85410a862c0452b839f005e00c400986c7134e279c0a883f7013e09fc36287bd0dae03c406281ed84862b420aec0cf02b9065601386890d0e1a2c59781951602150436c419587061a24343868b165e009c1938323032a295c2a186d880bf1a24343868b165e009c193832300be07b438f8733171e15042a18b0114ae0e0c0ca47338d1a1a2c1c091068e3f033c0f685fb173107b602f81ed0e3e0e241c0867d819e1a2434383290a3a145c191831d049204042fd843915a2279c33e8bb88e3f07b402f80cf0d121a1c3458b2f004e147428b832706460c7412486d915a2150c52b8195070600c4220843913ce19f60628b1c83db1a24343868b165e009c580854103da19f436cc0cf188e2fbc344868706460c7438f467d804e1a243438b0107e61a2c597847300be0d3c2a083790eba1e343ed80cf0d1a19f4191831d0aae14e412485fb18862b420f6c6890d0e2c041948521064e004c05d89a7012607b21dbc27d030907b6343868906520c8c28e810113ce033c3458b2f004e005c3998b530db22cfa02fc6890d0e0ca4290851d064e0c8c0f680bb134e017c08089e7076e2d7459f809317051c3e1e1806880bf1a24343805f142e1484193832903da02ec4d3904f0e1d1cce23b83f7040a05442a0801701420dec364c6c90e2b1cf43af470f8d0e1a2419483230a3a04044f380cf0a42145c1cc843916022c7400b80c3167d017e344868712d61c3c004800f00c2017c3998aa48e1f000c06786890d0e25ac28e85170a1e2b84085843308b22c9c58e840d16411ac606786890d0e0ca428e851706460c7408089e72152090c58e80c515a107b634486870d162cbc013801303da15042a18b0114ae1b1c018802f13ce269c0a7827f08ee0fdc4cf8043004e1a1c344868b165e07b42a08b010a86295c01889e7076e110606786890d0e0c8c18e8bb904922e84568823317510ede06786890d0e0ca428b8323063a04b41248a1701822b420f6c6870d1207b435884410722004c06786890d0e1a2c59783290a420c9c05c802f005a010c52b89e704fa11dc1db8715163a1ccc5528059142e1c3c15887b715a11cce34386891616033c013857b18a230b436c8bb28e2b033c28e851708710ede34486870d162cbc23b8043019e147428b805d00b62a9450b82b5076e1c3e06184af1779110635886c7004e1a24343867d0652148428e8327171e0e5c61d84410e1e16741fb83ef134e2c2c1e180b88e1f1ac40678c470d8e004c34486870d162cbc191831d0f761f043de873d0e1e1c544f3803114ae09f40c2871f9762092411c8ad08e2b1b5c59986890d0e1a2c597827f08ee03ba363c0270d121a1c101820514ae00bc4d346b18026033c34486870d162cbc013867d16020fcc23986b113ce1b1c6238b8f18762ec436c837b0eba1e343df84410b3a3fb41028a570056269a220c6890d0e148428783cf08811b6606786890d0e147428b832d084e0eda363c6870d121ac44f3868b0d1a157c01581ed934e14842878327062a07b2358c6890d0e1a2c5978b0108e6009c1f980130cfa053c13f80ef0db21b6c3c6873d0fb61d7c300837b065a17ee06786890d0e1a2c597851d0a2e0c8c18e824908722b442db8b1c88830f8458a43b788722c720f6c3e103da1a243438b15004e2b142c686890d0e2c545628079172d0bf63df82638f1a1b1a06ec20507ee0272067c323063a2b2c06780dd04c61a24343896b15c1098e19f8108819f0374067826307021cca131c51d0a1e1164345868704c616a42f542638d121a1c191831504c5037634580cf0fd61a342ab40cf8d121a1c3458b2f12d6009c194851d0a2e0c8c18e80cf025a0bf408089e701ba2c042a08b4f002e269c5e7805515c1037634486870d162cbc19483230a3a0bf408089e708ee09fc18e8517019e04b402187eb0b6225ac013867d0a42) (ReplayFast.packedGroup 6 0x1ace81686f6803b00741a986b30ea9448601f869ea23f07747f9511d93ba1fea542c9a70d1a1a1c542858b150d446e01f81aea2330da48185101a2020d4a818c35320621d2a88bc36921a544562b589a4a2271664888d05d0b05443e1b1855aa21b0bb4884c28504c1441e10580bca1ff110c1ab50fd8b3215242ea8590a1f70f443b3859ca1f310842df50f188064292877c4211c9943b624280fca1cf084c2d250e581c211fc22b50d59d5a0da4754435588860d52867c3fd06b94236846866aa197123c20950c7837e014285dc411216f0d8c21d835ea16710ec1ab50a98d4a1eca608c391182142768078160a133191431d82c10cc142460058038a1130a1c30d5079a0f201a2842c33304d343840b0426584d20c3c132507f86d20cca83cc2c9038d41b60bd816ca0bf0954653505d8f4a292a827c53b069140f68128c3aa06340541995027a0be0cca803c3fd0b49400611385ca9ff316642a54fed840e071a621c42508211b962d586e498831af438b4c3f86c60cc261ec20b03cd19061be835c87030e041ae463f8c8214bc31f4c3b82ee0582616c1e1035d30560f08ff2982300348434c0b8de20c2a5ffd0970ff1095e0ed816e849f095c127873a97bb2b7c1aa4bd7891e10525e9c29714a12f3e29c8534977b08cc1104bb184c22ebe14280e297530c5c0e34ba786c6105c1a54ba182ee2c425ccc5df0a8e05b25c7c1db035d2e0e0de816496f7028c01b4b778bee16f23fbc7f70a4d2d861a4834d06c6105c1aa874d8e9a10425a9c421066d0a8e15082a296a308840628410969f101405d42a385460caa59fc4c916730b3438447d38fa643a4328471b8f121c6a599c3c906992cbe0de8b24965b110c7454b2b884210947184b279e2e108c71d4b2582fe0582591c17102c12c8682286fc963f1adc38b4b1d85961982587c231161d2c6e1e6835c962b1a640d746578b56195c3214b1388220ecc20b83468fdb108c3f64b0f8442267681381648fef411420847ed88221fae82583368fc308740b24137829a04da3efc2dd21211c5623a87148faf053485b47cd829a2e9a3e2c2d721651f0e1fa87ea812b1a0404a472785621c9a3dec68121d91ec634190f88f4f12a487d4099895e02623cfc47113391d5e34287568d5f1a0c357437787da0dda27cc00d09f10ca60a783288d8f1a04363478d8d0643ba3c0c68b21751d76141825e8e7b1a2c84246018d0618022ffc6830bfd17e634185f8824b05340924123829a048a08fc14d023d04860a68120824f053409346698cfe19a2335c67f0cd517f634185fc81430544050409d82a202722cfc6850b3d03c60a780f081db053c07640eb829e03aa077c14f01dd194634086508cab1a0432a46538d02194a2cdc6850b351b9e39e86e68e5f1e343ae46f18f1a1bc2000c72f00011c8e39787228d9f1cbc36746b38e5e1aca35bc7810d6d1d8e3de87628ef71f5c3bd47598fae1d62395c7d70e551dfe3f6877e8e5b1fb4396477d8fee1df23cec7b10f891b363d886cc8f331f343d346b58f9a1ad23c7c7e10f3d1e263ef87c28f0f1f7c3ce45278f32149a283c78f0a0d1e163c485068f071e1c28347398f0a141a39bc7830a0d0c2e39c830a8d471cdc18540018d46000209ac14b026904c60a58130813f054404f4139829604e257cc56f15f11f561f987d48e3f1a2438f4b0d8d164222181c68906051eee0ac87ba8ebf05643af470f801e1c3a067c157019d03760a880dc96171a2483f4ab7934e2ada05ec159017902de0ac80b6816b056405a40bb82b202ea05cc1590171051e0a981468b4b1a342d245a38d1a168a583c6851fd904060ab810081f7055c07d40fd82ae03f2330c6890cc1187e345861e8cf71a1c33d461d8d16187230dc68b0c35186634586188c2f1a2c30b46798d0e19e233bc6870ced19d634386748cbf1a2432f465d8d12197232dc6890cb50e760ac839c8cfb055c33e4a1383061cd618587350e171f5c38549e78c8e190a39dc30b0a0e426439d47918a4e2aa43c847318e620c2a3f1c30b0e7a1cea3cac13b01151dc6051806a83df149c80c87990f2a1e043e687710fc6279c20a41e983d20c440f746e98ad2284a014c029134e1ba252bcfff0ded285634586870bda092c50a402980521a2c3438a56942b149c3cc90190f02278c50a4aa38ad219945514b018c92311a57fc665004d2bf62b28569189d2bee0058ae095f31a24343849f0b5a18ea579c23517812bbe803835295d708cc0af4adb849610ec50246bd8f021af2290c5210a3a0cec1cb40298d161a1c56d8b1300512b6e2ea85db15b52ba632485ba8f9f1ec43e747e58f621f92573c56b1621295e52b8b0e959f2b3c62c4ad99882110c6314ad39fea41c2568c1db18291c4e1ab8fff0e252b3e2218c3e9597059437ac527219e1bd2562c68d0d12009c591862515dd2b0e2b19028957b0d5c2c98abb8f5a1d3a555c5690c92417431590770f291eb63e687ac95531f7c37a8160954b3fbc3a0455f86c605c42af4aa38c5a3fe43f14797882a1e5c82e4a9f8ac61e6a539c7cd0f5a165252bcad90bae2c32529c0bf0276039a528c0bf0276046a520c9a70d1a1a1c574858b15d51f9e12590188e331c64316872f0fcd28fe8218414942f1e0450ac7710829284e33285948dd31a2c34386e91426175c2ea8aa89427)))) (q (q (ReplayFast.packedGroup 6 0x30ea50ac68b0d0e40b23d2c0411ff91e4685f8bc08a431484582477180161dc2364c6c906f11dd681281628a431a2c3448b090af22a021d4d0970f050d06814833ba02e0882134c775068209a462c833b075214e429d912518890ea6294852106821e945368c4f0ace1a3461883a90f2229fc54890290ede0eb41d78359091e29dc197840e8f231a241a085290a42313c3d28a6d075228546188567075a0ebc24783590f221a242bb8a7b20520cbc3b7840e942b2a542bb8a7c87530d0461887a507661e4219dc3410f4a29b4627868d0d161a245508a9b0aee28541a08c4f0ace0ea4525902514da1a2c3468a9b0d122a842bb8a81188a0cec5fa8a7914bb15140b0426994da0d0462785670d1a1a2c344826915422a6c2bb8a8114ba14ec1a18bf518ae44cc5454a5d8682313c13487a514da1a2c3468a9b0d122a842bb8a1598621e463f68bb4875329b41a0868b0a3a145c29c8537186210bc62b8421151509a61a087a514da1a2428e851704d2311429c8537186210bc62b8bf50842104454687690b6a458a134c3410f4a29b4627856704d214ec62b87f70d120c8c18e85b30b6e09045334269868230c489183411862313c2b38a6d17ea14fc13483a90a8e1e421d4c529068230c429586870d1617ac3d28a6d189e159c3468a77066a3fac3a187450f321dbc2c1840f0766123c1d442698a82150c13483348f4b0d04627900b0a5214841a0843b0a561a1c34585eb18b20d841ed8b970082313c2b386890f4a17548398a831fee0e8c7fd863b153206c44f18c5c8f4b1484193831508760d04345836107b607ac5cb8ad114b914861a0852b0d161a1c62785670a4217ac57c843b1842285462e452186821a346278567153a14742878457159e292c80a87a5152215dc53e85210a7214dc6188b5318ad14863458a930d1a2a4462285210a8229d254ec34114da1a2418e8315153a2be461082a518ba0a745374a9d8d1214742878457159e2a52536c3410f4b402c627455f808201f21a2ca6d18a50d062af8341158e158c29483450b321e947fb87990f5a41dc2bf83b3075e0eb41e6848f0b26065c31547a586822b1c1a28599004e19942af87a514db06f45fd47a58b32009c3119000868b0d042af8ac70a561a2c34383450a7214dc53685790c9215f40138c350cca317c2f5843b0f4929b61a0805f0cca145c1a285370a3a14e4217855f158e158c346868914da317c61b84211632292c2bd8aac94db0d042af8ac70ac614ac34586870bd610ec50a81bd17cd161e02f868d0d122b0455c43458abe0d14563455f86822b1c2c3907316020d04563858700be1924839852b0d0e1a2c2af85eb087614e429b8c350f4b1fb45dc45878abe0d0456385630f4a161c311914c8b0f1a2c343852b0bd610ec2b185872221285e3cc85828f4b0c9c18e81c706821884563868d063a0c543d285770c4a0a9453647a58a520ecc1d7848f0a561a1c345855f0bd610ec3468689153a161e50b85868abf0d04563855f20e619942b186890a3a145c193831d0f4a317c3248ad50a7230dc2178421038e2a3256ac5631892166482e85808f4b1a2c344851d0a2e14ec5fd8acb044e2b522afc5630d1a1a2c3d2866500be192458085390a6e30d45fb8a4b204a40540b0855f06652c0601385990ac61a2c3448a890a7630ac5f78a4b204a40540b28337151f089c20b85ca9513009c02f859916011e962b18a4b22261e9462485850a6e192462f43418a561a1c3448529068218ec5638327063a0ebc1d990cd151e071c5444a8f8ac614e45474a898d0e1a242958529068218ec56383af076643342b18a890a6e2a3e8898c4a951330e434686870a3a145c630842f08422a3c544913d066d0d068b4848f158e158c296916718c6292c3c990290f0e1eac3b78415082610ec56c8bdf017e00241af836106820d8c1e68c3921fa1084625853718c145a62478ac72003158c295868b0d0e17ac21d8a3e958f2b1c8b38c54958f2bf42958c1f158e177450a8c528bbb2bf434586890cca1e4c3cd902900be1f2c391876f0bba105420885b313c6105c628900104452b1e295868b0d0e10ec2f58c530cca2b1a8b3c52b0a524596344868715b9458e8128164a2c3071c0364c41988201fa556d015066d29065208aaca2bf0f0c1d6515d802e44122a7c0330a9e00d28adc1c700cd456614e90188bbf1e4c3e58bdf06be10ec22a85df18c5455e5798c28a2ab06f454d50cd864e0c8c18e831518aa06f45fe4b67a19a06f40df8b66a2a71f448458668a2a31c2408a5095829a0ad40279094a29f10ec20a514da0ba16128a5c255140945260bc816aa28f03f401a506ba0d6446a8a2c23902c5450e19990150e2141be0bc816120de05aa3d1c16b20d21e8a8a0c74d06ad44fe1b489a4a27b1d1c2c3513b8ad6446a89cc5270e8e2d4a89bc3690ada269289ac75306a51c6638c81b2a26716e4565513188421fda897c1e302d542de85b8334a25b108420750d1a1a20cd2895c89d1146162c4444ac591ae16244684abf83ba05aa34cc69903612abe3448ac50b162afc5575129804602f2893d0e90e712afe2c58abea24b17dc62b50c98b8e105c8644c1983ba05ba560c58915812afe3128abe95633064631825518512ab6556868d0d0e2ad42c48ab08b0f161c293512388462ed2816c4550be1) (ReplayFast.packedGroup 6 0x159c01386890d0e30740f7c1ef20310c5624f83b08487090c60f8c4f0ad6009c01485ab18a240a480b850f0445090e01386890d0e07be14b849f0c7d017e0de8aea8053009c2b79164804f15243438327063a0c540f7802700be0a940148c4f184215e414e857e805307bc02f80270a921a1c193831d0fce00a454085790486071c54383a3081d090e2a481ef00be009c01485dd0c9619342bc8a81063a0c541528687064e29c40e5805d00ca078402189a101ba282a014c029048616a42a48afd18a61e6c39185868fcf269c2eec029048616a42a48afd1fee1e6c5258ffb0e4640542ee858718a517760f7805f004e152457e82690d1a1a2c8398a810b3215e40d6911b053a43645b6855707860d8c1998c1a8b0f0c7418a82a503de15243458687183e0a742ee82250bb22bda121c31d062a0a942a481ef00be161c0138afd04d21a34345824318a215e4544855902e21e6c82c816117ed090e2a481ef00be090c324829d183d1e4619c83ac8b0f1e44627424383de017c0138687064e0c741218c510af215fe0e38a7084871a2c34381ef15ee017c28e85170b6610cc57641ef8a922bf4014868b0d120c7418a81ef0b520a942bf8c1f18a20a742c3857f0a9200a40f78c1f053a16a4628831d062a0a9457e868b0646188c824904104862b222bfc54915fa410c01481ef0b5215242bf86491846188c3128afd0d161a1c20a843b0fce17c23e3c3b30b030f341d6457f8afe10ec50a854913c62bf451f457f805228542a487c715fa14bc52090d90b323fdc3cc87ad0afe16041d983ad079a065c84f4a4183de1a1c34585f100520c5429982690d1a0c9c19185590aae097c05f90dd031528563e3831d062a0a943468689064e2bc42c581e715651f1e18e8315005207bc15285a90a922bf43458689189e315c6108649053a161e57a868b0d0e40643cd824b0e4617c4111843b0b6e1fda0f7c7c718b207bc2eb8a150a922bf480c858683df28543458689063a0c5415281ef15e928562a487c7053a30820f7c7c70a92188c0f747c78a9219943e381dd182d1f1e2a48665068a152457e8587053a41522c3c58718411e463248c568b0f199461341ef95fa31640f78c20807b00f434f450f846a2eca014c50f0052313c2a48327063a0c5460f82a5053a079c5204535853a15b47fe450f8052152418e8315183e0a9414e8c4f04d21a243438327062a079c8628ab511862acc3118535074e2aba207c68713c6189454c43a58b7e104c82287c682132c84209402980521524084864918ae308434582690d1217241138549053a159480d410980521524610829d063a0c54152900b0d120c9c0e38a6e80531524134868d0d120c9c18e83150052278c0848535038e0a9445589130af2245a084c5490052278c0848623004e15e454083a50a921594193831d038e2a1482a41098a9200a44f18565064e0c5420781e702120e9452d81b520a9103e2a4805f0052278c3468689063a0c542c582a515e1042655b858680531524014864900be19942b2868b0d0e2aac14e8c270bd617b421d81090b32162c60e82690d1a1a2c2ac81710a920a74125879b20d205a460041098a9219242b282691fee149c3cc9045225a16042078c1b037e105c8288108805315242b282690d161a24343850f0bd628542e482270052309c399c29d203500a6343868b0bd609a41938323062a1994540826103ce00a41d283a312be14d2287c2690d161a243c88a150b8e172420b82270a921594547850f053a29da287c51d0a1e309c60d8a7b0e663072547c5490aca09a4346868b14ee149c14e8747184e29ec3328c1d20e630fc2ab47338e66115a53bc54915461e6c6138723044528562a48c5f21ae2a8a3c8c43b0a921a2c34385ed04961e4481d8c228f231a2c13486890b8e105c21d85490aca1fda2efcae3066915261938323063a0c545fe8c550ace1524630879b20b206f43c84549863a0c9c0e390cd18aa159c2a48527208a1e6c3918c290d161a1c28e850f142a29dc2ef845718c62a4c2eb8a96942b29dc56c45af87861ac22a4cc550ace09a4346868b0d120c9c191831d062a152462585590aae1ccc0b8836318721e6c29390590e8e0cd420b85af18c2172c113816317f916be3998c39084e2f022a4ca1518aa152462e8599004e14bc134868b0d1230a42d78c630bee175c63085c9044e31542b38340942b315462e85990ace2b3a2d7cc2918aa152429785670d161a1c2f6824b14ee1e6c630872322ae08822a4cc550ace30a42a48a770f3631843918af3185208841258a1517bd15266148c5518ba1664013856718c616bc2a485d50bae1e6c2938723208a177e345868908222a3c110454998aa31742cc85670f261e3c2a483631562177a2d7cc6318aa31742cc82690d1a1a2c63085f712c216bc29a4acf9fee1e4c3d6878f0a920d8c1ae8b1b07b6427c0f08b9a958f123c8a745218d1a1a2c2904ac1914222742bc88869573138417190b095430b8c335473b89c20b8c39d4a9d846a0d0254ac7930f1e3fe2546d08b0cd52a2e29885330c76044c31e4a83814600d206ec12501ba1b8e35586e2950341cc5414a7f84fe11dc2ff8a7d8b3a27743ec4a7b8b322bfa53cc17b02d529de134868b0d1216a48644109882e04245bf842516b929d60de816094db0d8c1a94a67a01e)) (q (ReplayFast.packedGroup 6 0xc6c192915a8dbb10c42e7468f82b2054c28cc3db011514464ce822280770dac01d43218c061722039c123026a436c36e403b82b205540ab89cf00e626044bd803b01862bdc4d1409b8daa442a01dc32100760c6c1898325173e002c59e8073013605dc5d1416989c20b8c09c409b82b20c84192818b133501ce001815302aa045c01d800b02d22cf404d801506420c944e7815300e6062c50e4073975a0c6c190832506262e7c0ac815302aa14440398b810116146484281b5074601b228cc15902aa0c6c19283b322c114460ac81550d1e409c81283b31406058220cc2b90ca1026e0b4815702aa26c44e7803b0a3e146421889df095e048483e8bad0832000c0a98115052e045c24789c31662002c59e8149093e2efc2b6851100ea01cc04d871909c21ce2288c15302aa000c0b48117093e04540ab89c30a2205641898b810116278433c8b0482d3273c0b489da940f0494371809c93c3055c0a989c306261b7486d813909c2278431c8a76940706d403649db82ae05544d8832106362bdc4ef80c7047e276a0b4c1690076002c57a4169807605640aa8003001605a450380c101860cd43a4905902ca06d40368a03002a05640a98155142a2cec04583a3022d292629b86030ab9281e01d800b140600540b4832102aa0c6c5038b48940705a41908155064a2c045014a07847e08c45034169864205541928b45002a280c5a2801506420c940608a4906420c6c11f403b939e0c840ac815302aa0c6c192831316e22c240b4898f13e200ec57e8b5882d305640aa8169149a26020b4cb591612273c5b8832106360c941898aff00762da457c824b02d21c045b29015204a0cd40628162807705640ab8171002a00ec59a4b17879a022a584c15702aa29344d84b0585c62782580c0c30182177a526ca4d16b12bfe0ac8153160929365268157139e2dc457b842313bd2bde28f85190861293657b815902ae00ec59a89cf0a3e14640618aff002a293257fc51f02b2146421889a295ef2da4001815302ae2d6457f824b15ed2bfe0b8815902a6055c57f897b13862c04582c1d100ea02245ab4b01939e2dc4190831b064a0c4c5b281690e0e1c043a39025066a031c0b14aff82e2273c5b8832106360c941898afd818603042ef8b6495f3055c0a9800315ef03845af49cf864205640aa832502ae00340078b35139e26044d880151407062c50149cf801a003c59a8af702e2273a57bc00d001e2d64190831b064a2bdc060823f1493062c5244af7801e2bda4e7c00f06260c94190831b16ca148c4e7817f16ea14e42d2855a95ef2d64189832506420c6c5b28157047e2dac11889da939f2d64190831b02ae273a57ac32102aa0c6c192831302ae2bd40078b6503162d6459a8b6902ee280c4e7c9cf018208fc5244af58a3e0c840aa8519064a055c6018b4b17d6062c5d681771406273c0618a4d8862293254cc3ff15312bce08a8af1897a1c220e6c38906b907260e4831903992bb601c803308f610241214aeb840a0fdc2ce4ae384fe11dc230c0ef2206027a22ec4610a16117256cc07515ab0b7c09c4ad187e212ac3c14acf84fe17f2566c4f5028d2b26240847906bd2ade208904b06692ad617884ed0bd219ea38fc2c70e3d2ace1ed83ac9563169c852840b006d2abe1fe85a2955712ec32f4aa386d640c254dc65f0b9d2a66105808501712a5e27386390ced2a4e17a8a6e951f0bc433b4a6589c62992544c5990b052a1e2638708950b130c3844a819f2a0dac7c54a7b897e090a53bc4f10cf129c61b5833294df13c433d473589ce19da0c0c7350301299623d832294c70f041bf824294b70bbc06f84ef028d290610782bd03dd28fe5058336942b01040004a0ba096104a4f1c2a50229269e0bb816b207a1c024d0c3b300d11f9e1fe820d21491d861b4854b06a61d4c3d0473d880e168a346c4eb04851a2e2b691588d13179c844468788f2116a326c2910e79192e06083288c7f0b4413690a08bf712d4027857d024a1aa432945f781aa03f22eec2790b6a17f22d5c4ed05e217a433b45878ace446a2bfc48b052604022a4c47b09120392292c48b01f9148600587088a3b11541b045178dbe03b2287c1bf218e2c7c88d440f8916187a1a2c38d0ab90cae2968558864f01bc034821101750a8e2108ea8804f009c1514323804e1d8218ec0270bf509a601390a6848f009c8554245804e42ba121c0270a4907be013832a81a7091c18b82448053002c0798a82804f1a2c3468269004e00a42d582430ace034c5fb81bd14960c7481281ef188d0c7601380290b56034c62b82430ace15bc88983b3075e127c01340d38486009c01485ab0d1a1a2c344851d0a2e0c9c191831d038e09041a280d30bee103c5fa859915362b345948b670afa16e42908b17078610ba207c40f068a034c2fb8323004e00a42d5831d04820c9c0e382430d1606f41198a64881f0d1406985f7063a0c9c0e382430d1a1a2c6108be70b324552069c2430ace292c81282690d1a1a2c0698be7183a06f40f7cb230ab1034e01382430ace1a2434380d303de090c2b38a4b204a1a2c34682690ab205c402f834504aa2f92069c02715f2034c20743458646009c01485ab063a090419381c715f2090c2b38a4b204a09a4346868b18b2309c1a28bfb15d608cc0b88a630ab21664624440f8486) (q (ReplayFast.packedGroup 6 0x108c76051639d822b941188eb28d9b1b348b19165884238728b1ce1d15ca08cc70d46cd847210943665161964e385c7498e8922b70cdc3a48e870d9e08d4065411187460444045415f80060ebc0858068821302fc6d9902d000614a42b9915f17f20f0c5ee8159015e0ebc24784e50216125c121806f071e06d41a38417090a2ccc0b8810902bd15ce62a8db8874b104c81f83a50ed215cc8b1454f8006153a808c17f20211b3606586cd2289447e592911f06654566211833499eb108c2128cf4a2af0dac1a949a586de2692605cc0b006d45568818032942f15ac3504743942e1d0a8a7c20b03dd45362b386a094bb29742c1514b837a25ea89ec3c30a79308e21283af091e104c3b486cb204a000c11c8c22a2670f34627512d8c8e18ea892c423224714a451f511f8af6152a88dc211038d444e2118daaa223159c703510381f203f42448036a1fb11e421850dd8a12144c22c50bba1760cd286ccc2b04860f4c1d650d78426086403550cd87b230aa5a7c067169e01ba161c2c3038d432615d82408e77052c39d458582ca16143cc86f8a18f15b452550c5949643068128b8294af295c1a950b9a07210422efc36b0bbd1bfe37f8336a16f159c61350b1816201aa857c56b0f3542ae1c98036a14f0b940f74c2b877e30aa850c30f028d42663a38a028d1b0ec4580868c8d371a6c1115095850a03f2848c2f3028d41de2b18526a0e737cc82ec2331c2140b68168db1046237d282ac2bd00d9412e0b1833b86761bea824c2f50cf1410e12987dca07b0ffc1f0502d846608e46d24a0b94160cd2813c747208a406619b8bfd08251c6e38d85bea0170cdc3a49001a0b22e0a600c5270e8e14a46008bee98ab308462a4feb8bfe16ea7c5c36b0669318e620835e98c3149c3fb8747216d317e22187f698bb0e1462cc44b06bd315e0bb816c98ab309c2b58c270ace3832629c56b1ba530062478c0098a312dc25f83ae97af0d5c1e68bd70761313e8808334988f311c5884c4b83360582624c179188a311c0cd81a72139311e3cd86a120b206640b04c4582f2452458887070e021a7c81281a102c1310621d87f6886f0e241af4435886e144c21a4b19988a310419b87490e8a41643ce8b1902c931062ba857102ca31042df4c45a0521e6c535879d20b216fc2be816498831e7437d4b1f853a2c7a61fc1670d1530e614e856d204530de2de843b049630d62fa85ee986318242f54c2b878a090a614ca650761309e2948c24947f0eb41d883b3091e28fa612d03f14d62ff62478bfc9847033485f811d036a01ba610c421084636c239dc67f0e752d960a78b64933b158c4ce47df8cfe1f7a214c47108512b5e0a78ad6826705440994b75829e2dd2582c0411609143e01f850e9573052c55c4a958ac62a5260fc4b321291c560a787148f8b134c3e24c03897e300a394c26f0e512da60a78b6895a30544568463f855218fa531c37d14c52fee01f90c68f8711d43e147b1829e1ec25eec3f917f5166e102859a950707e45ee464b84ee192a2fdc2b70bf50d1629c83448f17002c541441988ee1e2a0c8c4b50831063e0c8831f031d2b3e23b8ace8bef0a142fb468789c61a1a2c3c1bf0b0d1b1e25a86c68f030a443c04c1d85da1d725d9c2eb17652cc61648b30949b0bdc5264acd85ee2b32326c4870c99103e149840e8d1311f434445258526149254bc2eb152d0c0e264830298370ecc1d6474d86aa110c3a64c1786ea0cd2605c28f01f930261ff80b8980710c428d83ca98030cdc5fec3b3075d2fee28a851b07f60d241a3853b08652fe61e1870f02160eba5fbc72f0e192fd6188831f04bd166e1fb809d05fa166a5f7c425207d2fae23985410bfd2f9e10381e497cb053c13b90a097bf07e42ce4bdd8b1a16725e0c209177f0bb40f24bb9863e2ed618c823e8e530b8423585db02ce03bc12d87290da12ece31c8bad89ce19e23c5c27f0bfd10a606180f108521e2c3694ad788ee09fc56b4133840a0fdc099464f8c9e1ce25d1c44316c12e7e2b5911e97373fdc7fd8b4a8c5f18bc5e7459b840a166a2f0c6650bc11b8e37180a0972f14dc3018556971f14dc30185589703110c8a04b7f8886452a5bac27f08ee42e2550c4e115412dc63e98600839f010c0e74b6d8bc619ea5b5c04301410966398872904b12da6341827f08ee0ea42ff4b678d561a8a5b2c271181604e25aec3c3001e457c1d7826906912d662218c4296af2b241214b53818e0cda32bc4b90cad2cae1ae836106c610ec55b4b2796562c9a5a6c1bb02c12d2e0208b8e93e305340a8814b12fe00b44f84b4986d22f725a3c48502012d165a28b4d02f22d1a5a2c17702fe302259ec1e10ad6164a59cc4c116712cee612823317f12cd623785b30bf92cce05c909101752cc60328a869653084405e442b885610b41214b1f837a144258dc35f07f60d8258cc5730b7d2c26161823e960b31040d94b01875e0fe41d84aff86ea05fc592854b0f1f1e3c37b4afd87060d7a57cc1c9115d2bde00190c095eb108c19a87450ede26c2526c4f50ced280e2b5852693c3003c59949df87860eaa4edc56f2131273e1bf834a9363108c209476d8ac6292a366c6cd0df518ae209876d0c55268e27283ae933b3fdc3d6909e9337079c044498182b2055c005803492f7158c8894719807e2d7a192c15902aa) (ReplayFast.packedGroup 6 0x741e183af091e457c1e6856714d9007657a801d1a123a247548dab1d7934262b3856b1f8133d60208a16989308c458f4b838a6e3c5a5b4c23117052bd62948af522be0f0c1e683af091e29b42b38e2294db000c3c9903f1ffe105c5364415a072105257ac01d1c391d16051803282af028c03340cd8c9243e200ec529019a0ebc1d684e5069e00740388156822302fc70d40cd822244f429f83b3069e007457a8c49084644941e68c01189e0d9405f8423066e1d143b789b10f3a1d2436787ed087e110c749915b046a03342de84a916d131261a7801d02222bd4613c0bf1c2d2bd61d98af508460cdc50a874895eb2a5405f8e231416386a54ac0bf1c4d29c61b48423152a313a3cbc0010eaa1dcc5eb4573817e388a088c537069e0074088857306d21dd605f8e8c8ae714dc1a7801d02220ecc19987411ffe15cc1a94111876604443ba832d017e43523bac3b302220da41b187970662000c118842315ca0cdc0b8874900721b3c2a7c0e901950cc605f8e2082230ccc3a08fff06a60f341e79125021302fc7124029817e3ac200ec01d0a9e14a419881090a6e00a41d891250eea04443cb47758a6e0ecc19987470a4e159c7398c490ee926062b5856d1fc504460518110805314dc1d983cd005240c43cbc36b06d233d467e40298a6e0f341d9802920611dd62b3856b1eed1b362b3856b1f4d00a605183dd07860ecc001836306d2260401b8c2b02e200a486a8ae51c410426198801d076614a40848a7107621dd424786cd0f2e0ccc3a391250a4e39f42b18e7a8f2f0dac1a88d090f2e342a538c3b3079a1b3655186cd14e2341c68484210ad6309a538ca0b1a16158c53584231939282e210823316311b368058ce919ca158c89c4331803a0ecc2a786cd0a6e282c76083310ae70f3457a43319d8215cc1988fc719850cc6760910114e20cc46608cc5081a158c5a44fc7a20229c2794c5671d1d3b061b58c9986d23302600c0bf1d0d282e29480a3141604441d84af58666449480a8e390eda38da505c53714160f341d9903094170f741b18369130230ac0148e8c8d9b00741d9810914160dac19987411ffe0d4c3668a95879a448a505ccc71986331421085631802323a3bac42122451d4605f8e908aeb295c0b045659e0605ec77643a58ac643120afc15f0ac615a479c415f9e66159479f401d8a9e14a41d683cd074a14dc29d801d02be15d43a88ec11f763e34678817f0eea398a3a8c75106de269605f8eba8ea302fc6544575997a3c547898f110ac6269200ec3a50a9e14a41d68537079a0ebc0af87510a520ebc247857514160dac57a801c941733f41b48af5193115d629483ad079a0ebc2478a0b06d62bd41a9874b1ffe409480a87930666158c2ba8b251ce9282e29483af091e33d41b48a0b0846326c54a8da782f2324267accff0ac6309c2118c968ea3123c2b9c5731b4e2bd471b45738ae60dac57a83531ffe1e4c2b18e388ae733142b1903f0846323a0afc5290146057a1d2c54f021214a41d7848f075a0f342b98751074a33d479485391f8e3ea47ed836f02fe39ec3bac35304621dd27e3c529184600761d683cd02be39cc048836f02fe0072794c529075a15cc1d7848f079a1d441d28fc30a52308c7314cf58a5234246118c98874b14a41d683cd075e123c2b9875119ea0e94760c3531ffe37e62b38792874b14a41d7848f00060d8c1b783a50ac640fc20b83471bf202fc7604df98a52308c6d4c0bf1c390e9629483af091e000c6d48539068e3f747d0841704660e926d4cfc71846399267ac529075a0f341d7848f000637e42b18527207e1d4c20b8cf514db29b41a34cf599ea32523a8cda91e520d4c3a8876f08263cd42128e369e530d4c3a88fff0ede1e4c20985631e76109471c4da986c6430481f8da919860dbc78985391e5136a61b18da90ac60dbc84250c18006105c1a38b26a10b3c5429c8f2a9b53000c65e8cc5068e158c20b903e8ae714a41d7848f075a0f342b98a0b084244546d445738a520ebc24783ad079a15cc84290c106d60cb429483af091e0eb40af80d3086a021464c82310846411c55381a5207d4306860907f141543061b58ce4a10b42148608da90ac6309c29384230ea6455c64e4da99a160dac6d450c1846610841d25085a016158c613907f884640f62108e5ca017339c7d5836b0842313a6fccd0b1846326a6d4caf51cf915ce2b986cd082640fc3b48563202a0cd46d3c36b19851b361968b268ae73cec662842106d6282a2a7c54f1bda37342b9853b1bee380c3668da897f30dd40bf908494bb149c7fb8a4b0e8e1e648128a5d06651b36294823108461b344d8848f075e0ecc80546cd846243043b445738a9e14a40848c551bee0f0c366454f8a9e14a408486cd078602fc2b946cd80060ebc1d6815f07fe042c193454f8d9a153a3bac7750e951b361d986cd0a520ec41e6853b17f2372c6f58da71bf636b62b38dab846243125fcc53717f21d1c29391190a6e44425fcd07f22260cda366c3b3074614ec29b86cd17f237e46fd914b1bf92fe629b91251b5636b483f90150eda36ba366cda1224a372a2a7c529075a0ebc2728157a07a057a084c0030a5202fc08480a317f2057c1d9913d0a9e03a40ab811107620f746158395006e05c43664ae5884608c457246cda2c21b34713916322cf))))) (q (q (q (ReplayFast.packedGroup 6 0x318c3ba40c9829e032285cd1eb16563b1c62491f0a057110c85c902aa3e302fc7454ec7817e3b1a8f7c4790bdd47b68f5856d236147ae2b68ff71ff6452c088829d0ada15cc08481dd035a06f4613519d8806479a631c603233a318c240851b172e47a62ae91e7842e16928f2c0bf1c3d478e221841097fb108c0008bfca0331d243b99018a3c3051404551df8b52180c2e34fa78ada1a82595d19916563e9c72c51dd8ad615b47724fa7965645bc7d351cf8352069c34a510f82e2443a8ccd199239d476e1418260a3b30bdc33d51d7807200d410a818c8bc315a42f047a583c21e922c9c5970b25475605f8e8ea3a702fc71547eb88460eb41d883b3091e1faa8e8c03f20c140de52f9036a39f2cac2b947eb8fd626c28e6c0bf1db9472e14e869aa39316a463141b383c206ca8e3c497075d1dde3bb8446a18b41643918165218a088a569c56d15a547160ee8ffc95a70a7456951c384220b0a8e0c1e11bd146fe276867898c7180c8ce85c9098210c219dc33b1f8d2cae6318b2aa37b41645b44b2b96560442563cac7075546e61ed836096572cac8a58567237146ee1198e4c963f08cc58f51b9837a04243f0c1dd1fee1e4c5258ffb1fde40940d687e102dd45a68b485eaa36f180c5cb855d042e401a8dac5c7058e08fa8d9c0bf1d6946c62118c24a2d702fc71447cf817e3a522f0d0290f9e1782595cc271656464c8b58a151ba52cae1ed8b2aa35f130c19351ad9df616a477c51ab817e3a5a8d4c5a92339469e2aa8b0ca34b28548c951a38cda04e48d0c2530ffd2cae2118b2a9d6f02fc75b519f8ade420a8cec6030b99318e2b38c62a31f180c2f550d99856090c85dc4970755409e1ed81cc9e4715bc86c4331817e00741988e1f017e00741988ec7017e3c8c00e8331084614a48138eaa9e4702fc00e83311d15297611a8f2286630cc408880bf14ba0cc47574a5d86622972800c179225d29768b58028866302fc8cc8573233a466452e83310a6e389c2108233200242ea52ed19d233214a452e83b322fa0eb41e68d9f231e38928cece172333466411891930e46088c82c8165033e318a8cdc2f514ed46668b78750a32f02fc74951958cf217ca8c9c4232175464603383caa31f07844ce473f8bfe1cfc1bc5075a0ea160a8c6c563213d462e0de81aea2f7159c8bd4ff9862e03f23c7c78f1ff146265d2830aa25f297c897518787be0f5c1215185889e0f7c1b051838622071a8c0c49f075d45be8b78a02a2ff127c3224bfd8ee641845fe89b08e871d0c19b517d8a5230a28bdc1bd182945e60518068a1b3433424c849521b145de33c85eca2eb0a7411250cd876243341d75173889245c61c3835e98531a3c61450bb8ee61d2485d516f884645b63a39045217545ae2b18c638846318c8995027a04e1bf45b44c6386c6318a5abc52916ad45a62f782f114ed29762b381bd14b9458e224835e96af31445ab4c2995660f6c1ae8c2906c145862128412a13b05e484e515b817e3ab2768c0bf1da1402e805879aa29702fc70c4a6d94da14ec29c8fdaa27b0a742b6901aa273198431e513388464342892c419224343dc07750b7837e06c2859cf130a763cd27cfc42720c1300601f81bb20192c661e690b28e031c048128fc686871ad4029401d803a0d0c6004a71817e3aa2390c23915e900765388343003a2c6429d87211f3e02fc01f914d1d5d3e7e6ba81bd0ace34bc37ac6f5217d1c867cf87211f513e7e6b7853b1af1284e0fa8a12988b05e45a64bf797ee060a58ccd6f0e423e32538c34314e214dc83f8b19188934a611c8fa8988b42dc72c4a71988a0d0c6948a7122420d0c85b8f9ea24331141a184231a53395c7178e590376159c1da8a5c988b0d0c62285371a51311600e834318892c662118c011e5208e458c8fe3817e3aba794c0bf1d6534a600e90cb1a5e352c6ba8fe31af1311669784231ae60da469447218ace14f601f86a0868731148908721224a309c06991230a7200740e4853d017e14a47498e8f1e5208d421281bf06862fba892c53b224702fc7444c45a24200fc39091250a7e448c62251258e4202fc70b8e8d08460da419a90991d21448e1968423164e14dc71a51218e42007405f8d38a22b0854604511380661d7c01c51118846108473d50df84264292865c423084234da694d13322493116294906100020ecc3b990cb075d1c863909121188a159c6944d33a1be1fca694c01d1a51311600e8a4b204a31145b48d29817e350a622c0bf1a511c8600e86fd0e42149c62285370ace34cc0dd8165046608c473d4d338ace34d46cb901f033e42fa622cd3322261bf42938c452221312e1188d36988b31140bc8c4aa227149c2b386fd037605941188572a223149c2b3801d1ac934ce37e801d1a6606ec0b28231066134ce6998b691b214406583818314c3064c3e0434394c2123c1a183aea1f31c8411150d580824532862c19d000143062b381b0a10b127c321503980821a7a3d1c1770d671acc7e3454b8b3205ec3d1854aa063158c350500ba0b23f1a7f1c23916313f1e11881629f770a0411f4edb84620e92760c0410d4116061d9858106a52af61e78abc9ce71aec03f401d817e0072611c6430bde3f2a4f3c48f13ce16fa57ac567218929b67e185371f7500762948af5003a14ec1e18a6d1d1e308c76d4a6d8a52) (ReplayFast.packedGroup 6 0x40c1ad8009215a1b66415819710590d6e4198008804b002c01182ef029e05240a8897d006625cc5e08975032e04144bc4023829e00940a5815112de008c02c89bb0146002c41390b517322702011c14b029e009441387d506b626ec5b18023130a0afc16289c1137e065c4de86d915c230724c2c0250296053c3ea835b1376008c41390b5004a052c0a787d506b626ec5b1815112de05244e08197137a04ac1408283137e1b6687789b886b70b240e240238296053c0a8896f004226e401189c3001a000c0a4801316c628ec4c282bf058a270408d89bf032e056c4de8b9d0db22a644e689c70816108c4e491f513960d6c1a88bec930b053c0a5815112de008c4e18521150e26123eac1510296053c012896f0632084410589bb137a065c4e087d5001a008c2908a3b150e270c4c2c4c3138a0cbc4e447d58296053c012882721691b6618483070a8a1f54530818482570bb48a74025804a007c4c4898502560a140a58485098603f438480d1059247f2095c985004a007c4c4867d029604ac38482c910d2042c4c5412b8cfa12f409586d91317052c4c88a24930f15dc5c84985850a313c012802d0056262433e814b13160afc4c38a33146e28c40cb8a29153228d41ad8984931700944c482850e122a1c28984c301fa034451c4987857e2d8c0a5898721de286a4c3cb63032e43bc0a58a1d1432288454c835b143e26161a88b7303762fb2012c9890cfa0a140a8814b132a263409582c9058a261c012848501fa26140068430930b052c0a8880515c100960a58151100a264c01289970217042c0044025829605444c5802516c643bc4c2498d829605444ca870909862edc4c94989850a19f44c78a23001605440a58a27100a2b8485a9103131a30740cb8988944f0a1433e898f144604a40a480a3005a02bc02d824503de0bb40a58a2b145a002c1428a27145e121407e80d115f621c451ec19710d5289e0a58417065e0d1c5c68a2710d62b845e34a2783c230ba511c00b029621a45128afb0012042c8768991944e1034511498f80160a140a8814b00ca01644c8880515f603f42448485131e0d1c4c9832f178d28e60a5801f005a0d1c51d8a39147a0cbc43a8008947b21e40044a3990e60022515ca39032e28aa51dcb6f03762fa2517ca3d032e28ba516ca2d032e28ea5b1c1bd037e2d8a8fec869001121c64388008972330340ed8b90a3ef082c0f551d180b21eea5ccc14f02962e640cb89bc973305440a5814f12de082c5df497d80660a0c5cc45cb8b962eac4be50eba1d61802877c15b17e1429e26487089867102c8fe4bb782a2052c25e8997881a265a5d5cbb7175610946194bb78842108c5db4c4f858a08fa5ccc2c903de083c10880328ecb0b143844761829e05340a8814b1352007c4bf4757850a43ba023c17906d244643b08b9906a6313c3aa84ab20d205ac577804707de0ee43b287bf03ba1d5a5ccd1190af61d823e5c281214d19963e58fef1ffe110c12a8b9906a918b637486650c5941d683a81aea1e70ed48e850ef88fe43ca3f2c4b709ce090a3d7cc5123ed18b631687e50f5d3d7e8778f5f084a390a877c42321dd116e22e845b08f60d723dec5b50f7947fe15491fea407102c85252018bb23a528ffc2750e6147f610c80b8a3f70bb410681eea3f3121c30b51f788f21a328fac4b708f2138c1214af9926e2be48f9c579126547b621188b2a3d70ba415251e58aba477e2ab91d3842e062a8e7c6130916039407191b185de09828cbcb01217a0ec28c0c5c90bde3eee1628fbaa2d70a941748116a21f0aec11f50b981a6236284fc283031540fe2968289051a157281ac8dd11c20d444724f29858e090253dc34b069211e453d4ec787860d2275bc8d1114a15e446a4c63837a41ba62dc0412001309e0ee8df2982b0f6c18a4bfd898e0f2a5c0c6c502712d9616d8b648fbf13643ef4429895e10a2099c6850265143e2b3850e957319fc55c41118a6e04425bdc53723bd26062b3898095070fa45414b2b80162dea3f5c1db1ba51c0e0ee856b0e051f8614b811a8f5b0a2c1204797852e04bc08d45938ad63052208c49b07610d9627585f286430f6c1ae41118b520c82084c5930ac100a6084836523662cac85c84430222108c208876b1ffe00a42b78c6306ad04263cb80290ade04243f583cd08462e0408480290ade46c42b391cd06cb0d940144797821200a42b78b2b2362159c76341098212309a2c0c7530b0104268a58b2b23ca00a42b78331000e420c8b5825508861e5c8e79035021206743f0477da13e2aec1a945918ad606ec56545619ffe3fbc1a9910f02d50d9e2b79180862b15bc18a43658ade0cc4003908280532ff42b08b2b00523ca48e9842322661fdc525903f1fee0d9c1b28351087e1b2c80a87ad01920cdc25284930efa1cdc342867f0b22316a631c3cd0fd52ff601491ab0052474c2118eb704622ff48d8901920b2318a5fec02917fa474a794c0bf1d9d318e0d0816495d30da40bc819480532cac63190b923d6108c198856d236214bc7f180291406292c3fb903f0e8e1e2421d8443091e0cdc19a91b307660d8c1b483ab22b645a48db85f515d23ca285cc0bf1d55318e8f591ed0ac242e43cd829d0e46088c1188235044e15842118331065a44cc3fb83690886318a064c14d0191318e29791970f9e)) (q (ReplayFast.packedGroup 6 0x176476b49d38a6230a24e6c18f110e151c00d89cb99a6340c12a8ce2804714fc0118b4517c205ec5a149c984fa150c2ff49c7840a027a4e2c3611636139412149c38276038a4e0c1bb02c91dae08b82bf05491c7638e876b16a126fe4de8cbb198e08d464749bd937a33a411c8c92937b08cc1188c9c93773404660823319c526e6275834907f226d24dbc1db16091b6636c835b0d5e245236cc16b0db2065c35788b882d720b435788d28257419c0b5403b807604aa4dac03b14f5130601d84c0936700ec8fd47af80761eba4d7c03b232d1a3601d868c8fcb00ec3f249ad807647d23e5c03b0f9526ae01d90d8935300ec8c3499780762d5a4cac03b1e45264e01d90cc932300ec615442b807610aa4c7c03b16b9263601d8aec930f00ec5324985807629024bfc03b14c5009e01d8026864700ec191431d80760c72134c03b04d125de01d90bc848700ec12141ef807607ba4bac3bd075925ce02e8b288e33038c14281008e1f0e8c1a4468f901e059c40543258ad64712189c36b15dd055601f8ffc82a7076c452403b862600ec38c831317aa0c4c0a98b8703c20c4c0aa41598d3e1c5c2c34153862605640a9808903a2055601d897316bd00ee189804302aa0564387832500762f343478b8717aa07842b58041178a2f440de8ff292e71a7c38b858717a100ee1898b5f1792002c01d8b4082631b1409849718b5a17ba3bec5630ef925be119904a92db108c55b47d582ee058a3ddca5f02d5148e33d89da86270c4c0a981550f75147e3ea9070862702fc24f83128077147c291834f073200ea382c1bb20090cee118833a80fb01f4382816a8bbf10842ef431b8a861aba189c15302aa0c6c18989e28197006c06547f5837608c445347d59fe2095a3ddc0bf022d1ed62b58c2c8ec3062c2ad472f83b641ba386c21d02dd033e14780ce8d93121407d467d897e10ca2e5c5390ab9130623c84c1048516761878521861a08fa282c2c70cb9140e26e867f040a162484743098c6a2932183c28b01f90c0626c86250cd21fd432842678862413c21940db88e600642a386c9013d03462528739004b1dfc2494023804a0a1401182ef12dd008e06d8023029a05440a5897f0152043c06841eb86a20de2087c2ed03cd03460a68023029600940a8897f005627a406d80ab015221244f887610026043c4fd826703d6174c00480d104c907ae0a5814d0046004c01280db0ec227c40a8897f014602ac42482850a0a140c183800901a243b44fb81eb06f60cb419789f3212a144c1e541eb81a21cbc3ed81ea84cf14fc85241eb8bfe14944fe410f829a052c4f688490a0a140c1848307060213fc2a2810f030607742ce87b50f72422c84b800903ba0a1406881eb13fe19ac336856d0ba6099c35082e5034627ba0f5c2f104ce174c2f28beb13f9043e2a288490e1a1c2c39787b906f22a0c58389f50b1627fc00482f109e219e400e919f0cf5036e01280230a0a0c240a681510296004c06d810f12fe27c40158c3313d227ec2a281eb13ea302454c821113da27ac290870b0f722c1c2cf81e1037e2d52290c309060e060c0c281db03762d520f5c54502a2052c0a6897f0a0a140c0f589ff05e2148454191f713d9148617882850f7e1cbc1bc835113f203642f4826683d715140a5814d0a0a140c1848307049616240a4859d0ada1efc3e0872f03260de40c183510f3627e483480d904ae2e120a4c50506120c0427f85890b3a447433540db804a036c0a482ef01aa13cc0a34149804a008c0a68151029625fc4f8802b016202bc4f481490a7e151485289fa82930534011814b004a05444bf802b015e27c4005801302922efc4f681db03ba2e4a0a4c14d029627a442485050a060c2418381830e1a1cbc1bd80290011036e0a4814d0296008c01280db0cfa27e20a4c43b06c20094011814d0296043c4f889f506a2008c0a5814d10922bec5e5410f804a036e17780d50faa051a012c023029e05340a8814b135225b4177802501b6051c566850d09d213cc290810f135601741d5410f829e008c0a6814b1352009417780db159a051c28684f30a4205444b680af021e07ac4d6410f8292053c0a68825029626a40cb89af021e0022290c14d029e26cc4db815112da30cc3dd89b5135616245be81bf1899036e011814d029e052c4d48149104a036c0044149829a053c00581c9130a26aa012c14d029e008c0a8896d004a26ac0518984804b05340a7802302a225b405181c88047008c0818fbb00460bbc2e580250276097a012c98f131a0094011814f02a2052418c82bf177e25d408380b9181210141d541498046172c4c7898d004a0bbc0a78149020a07bc4b88521150e13244b9812b043226144e989d513b2261c4eb4973829e05444c2897292e30d6c36c820b041200ca2e5c98f131a0094011814f02a20c7c18b8287050625c4889800d0a42145426184c90172172a4b8c13b020e25c4041897692f30d6c36cc6d9001125de54383aa92e3053c0a8897712e225cc0ad8bc292eb25d44b9819712f1263e01281c8931b008c177897c9317060c4c4c1930fb926165b18bf103762de2012c02305de00944bec28512df035412f47d581aa142c84a40258016008c0a78151004a028c40081030011009601182ef0292009405787d5025207ba3eac023004a041402c800b029e) (q (ReplayFast.packedGroup 6 0x253c4a584a1116612dc2bb81c909730f1449644b7881e14cc32b852d0b9e125c79a44a18af23cd224bc4950942125c1e284ca8943125425b84a10792103c0e488b3098606fc11a8f04896f0f2420785b910c6031c0e484c3117512861e4840f1a5608d46a544958a6212f426383ae879327c420786570a66001429684950b9e238c1e484c7069a2c9a1e4c657092a238c299852d0b9e103c00284a1092a12dc25c86210cae001c42888e30a6614b42e788ed081e239c2658b270792072445384c3018620bc08b840f0cae144c2fb84bf11b209ac14988eb0b6611bc04a8ef904aa3c22261ce37037e34aa25fc6570a2603f406b840d11c912e632b88e30a6614b42e788ed081e12e44738a1d061a12fc71f84251e8512fe32b862313e623ba25cc40f000a14b425044b78cae001424a88e30a6614b42e7840f143212868518b26892b12dc2618a190cae23b432b84c310a212fc46f840f000a287c453806f0afa013c6a9440f8a62314420784b90cae06f445381c9092a0f1446f44958a5a103c25c865713e206f445381c911c614cc2e7804311da125428a851309420ecc2bb88e9042642940e3853f054e0b2415e885111b60a7409286e10d4e1d643f881910b6623ac3c0855111162374197846d07da0dec0bb89fa897312541188233081e195c28985090a6614b40de84b9098a12fc4fc85cf132234dc01f8b9f1cf9125629884c9145e1252264c40f0cae13240de88a7078a0722264c40f0cae15c426481c9037a229a2b8c65711be103c29980050a5a23b42bb857d0ae223a445382130392071c18b82c9057a21440348a19096e428c2e788e3146228e681e8e529463195c45381c90a26030c4178101014600b446e832f1e8e2e6c6f54a29847234ba264c005099201bc03482cb2235275645980c71099125624a8239081e195c28985090a6614b425c84bf0b9e06f41e089911f2207248f644b98a62471a24ac6570a6614b44ea85cf081e39740de84b90c9216e451288b30392144c2848531132212541d744b98cae14cc29685cf1cba253c45d81c913c21084729440f881e14cc261852d0cae13242e78a27081e131c29984c30a5a00141a686570992173c47191111f861094731440f8cae0014296840f146228e44ea88e31452083c0e481c713c20c5c15e818b143212e446f8069148200bc41788dd01860cbc7314a298cae28e44ea88e30a6614b44f885cf11da103c45381bb1452365c73d842313c23f0a514c8e3000a14b42d988eb0c9a0d2c2128a2894c7083c530c2bd03892906147800500de01a41078a3b8056062a51cca2713e2195c299852d0a6231442e74a37946e08c411c8fa2946f39dc1198e56946b11cc3c64a33818a03c23c6c2790f1a16d48754a318cae21444f8853118a214cc29685cf144d103e298840f145f12ec26283ae945b0b2c515c213038d28a68888e62944f289c1188d28944f39641198e7a944b39841198e82881f14c4628840e943f001415e81c9223601a250ec00722d5245e002806f1ae9103e32b8a1d143e103c47182331cb1103e50f8e59143e287432b85330a5a173c2078513094208cc476885111161a0415c85b302e605d40bb88eb122e236434490890bca23944778465029a195c28984a10246025c353882f061617dc171886c922f05d40b9814d05721a041288916943f287432b8239084a238a50ec40f0cae287450f888b1096031c44b4a1f8cae05cc0ba8a1f144a23b4063894e944b053432b84a10d020ae432a87f30fc60764512823104a20a6c10f4a258a6614b42e78fa89447081c0f34a1f8cae14cc29685cf10a208c47d44a1d8cae14cc29685cf1cf5103e32b8e49143a08e44768851143e16c432b88e30b66030c475882f0afe103c6088f5e943f195c00384bf096e288c08c84b7097e195c4288007057a045c50f91ea9447001403788a7144306ec6b24a1f8cae237c47682b9094218842fd86c7114e1fc40e486a70086049250ece49143a08c47a64a1d8cae12844768851057219543f886a7024a010c0dd81c9114d27ee32b85330a5a173c002834d1ebd27e6299852d0b9e393232bc5330a5a14c44ea89f101a6171c14689fb0cae27e250dc1db02ee222250cc007023127e600389f913f612e44ff81188d531aa40c849ff800e27fa32bd10f0cad27fe15d916a93fb08642d249fb93aa27c44fc8497099527e629989f113aa14b406985c7051a313a48bc30b0d4e048a484c9170afa24224fbcd9b053a35d24fac917122a16cc48649f38a1219e24f8c4bb098a27ba018c031031527be29883ae93db012402588ae93d7084c0e249e982ee223a068c4d107ca03424f1c00500d2470c03749d58a6231424e6c533000a14b4289850b159222cc4ea847d08f611fc2258449117222b44158265115227344c68035042a063414488a70b9a16dc0628e2693ab14b40028ac9139e14cc00388b506be121c1c384891172063c44389d913c615242f788a913aa17642a18ec3196a2bfc74a49e386be12244158487117209fc1c38361159222cc231851b000e0a044f180e305de09842e989e91012005407790f50fb62cd456788bb0b623ca24f4c083176a02ea4f1c53304ca097c17885ea93b3063c443882b117222cc299852d114e17342db80c5137e38ec0bf8e7693ab121c45c88b50a66001c2a485ef1152) (ReplayFast.packedGroup 6 0x2254448835111312df600a801b10252de6276863a96e72d5c5408b50823f0ac408f4b6f88e211d448e4b6384aa340a5afc29d19b92a065408b5d86de0dd47c44b5799763c041b78f0296ab332412a8cb896a333340bc8ce2968b22240ad88a49653184c1e48531077610141218b29168713a41d84b4184aa38a259ac88d003623ca594c18107761014187831f160f08f405d4a9189ce26ba534c3c9072e090a4ebc4e30761268e26488dc925722c41a888b48993224448f891d0476031432a84c88fdf22b4062815b09911c9e39387399d723b141ba8caa8e4f1174448891f04763a2c0bb8caa8cab05dc64643ef90aa21741a8885887cb0314060885a877714c41d6439789de08f60f3808e8303181c30886130b620f24003800505220a34143829304d60c5c18f8013006600e42048243099a06042e0823d0e4e0e5c1968339156e03944d187390776256442288a108d608ec07781670da2235486d90ad010201c444182db02710eee002803900660c5c18f82b312560fbc41b883909620f9449889d70caa0eec3b187ee93af15dc2be85a7038e275a498c3c900860714384882b009e2092495c3c9062e0c7c49e892f09620f9449586550fde1d8c1dd8043038a1c2445a804f10b924ae18b831f0aee15f42d381c715210fbe0a7801304d60c5c18f846b047603bc36a83ef0962129c25a88931262215c0b38af1118e028c85643ef8d021e0c2d383ef12560fa449943ef87ca0fbc49f4739906223d448188fb11ee053c25883e50d020acc235873921d219542bb857d0b4e071c53449a38a62268a576c08521591c9e1e484f9086108f61e48005007200cc2048243002609ac46c882f111623b411e8397096e22fc0b3872706c22394278872911dd1c9e45f88ed0a6614c427584e309da238431d88e711de163c3118f80896f0c7c214c30f03cd08f6340882f029e23642668013000e0ce41c188df156e12c407288e508d603bc36a823b0f06059c1f283ef117e23843f388e884773a6c2218ea48303184c1498005052200cc30386110b6214cc296828d050e09ac18b831f061e173c214834d096e028c85681810e4e08ec11e88d9117e222c428816700b23d1c453819b032e406a11ec0050066004c5768831047a2232576caed15fe031473482551ca52bfe414816710592bb67778e4304623d1a393c005023a413211dc005007200cc2d880070476236445f888b10a2059c02c88a7032e236c15281050c6a03842d388ef11d21c962c58ea08477001401980130e4e223441488891096053c23880c505b2016407888870da643d415781f30e4a0c2c11d8ba504aa2eea393c23d10622094416816700b220ac0ad84231c5908f60a78471018a03c436990f50e4a08f4157875f1566059c720822d1c5908f611e815b0ebe07d43938ab391520164429475f914a0164427472782ce0b648c4418180860014019801311f2238c44b883b125a232c0a781f502ce0b64393885b00b222cc0ad82af17c60602393c2b1018212cc0938ba520fa2f9225bc61105260014148803900661024309852d050e0a343038429069a0e5c298831f15661d7a214c007000a0f2401c80330812090c00985b104d60c5c18f84b70ebe07145438727065a0e0c5768ab701ca10a447188b31076216c060815b1c2d10a600380e515fe10a4426885102b6195c70b4aff905e20ac41e865702b62cb471e47278a6230a41cb44b78792001401c80330812090c2d8826b0086017402d80a3215a12dc00380050072004c196838315da2adc0728727119623e4471883b10b6059c0608e188e4f001c0728727109e214c42881670cae3862393c4af085220bc415865702b61c9a576c897105210a44254ab789de038422e429b8536138414e8a99826a46843344a7b8d0a080c3984a6589b613844ad4a318b6e09e42fe4a2f85ca44223b5c00705ce1daa336d1a10cd928661e4835f089626a22cecbb90b3a079a4fdc28505e209824f9c8fb06a223ca4f8c20903c9278600380e3221a039a4eace95000a06d40dd806b1a8d26860bb87ba932706ec83547818026005c00a88dd111615540c7465387e212c404e865321d21b0219ac16521c20cd23a1c18f07920014015828f01e60634121820f07f201aa370c01302ee063c4454657818e031441245f7800a14c41df83ad0ae30ffc034451592ce253c2db88ec8a2714cc29680d3051646d225bc401096e0e5a284c52d0802100c2ab44cb831e14b4244828f23bd13267168e31191e38d41ba817b1121131600380e5129a251c90088f887370e6c25e84c5197a32fc1b484be898b12f40bd8eef06ea12fe4928543124512f644e889f0a82224225cc20f031512de1e48401048614c41ec8993130e0d82250c94106a2249224bc2c105490f262988c51079112567828f35046a38da207c9190b1e230a1e4c9f10792103c32b85330a5a173c24a84971c76128425b89d5164e27840e444b7892e195c299852d0b9e103c79a86570a6614b42e7840f092e12840df8d5713c22c9a250c40f0a66195c29685cf092e253c2508f35037e15f425c8d568943195c299852d0b9e103c24b8f35116612842cb83c90cae001424a85330a5a173c20784971c76216c060883b1df2144c2b381c914562e6c4f083171baa3c5c080874301462682250c6570a6614b42e7840f092e)))) (q (q (ReplayFast.packedGroup 6 0x90c4bb84f309d6228c0708899039f176c0c0ceb51d2a08cc773417d879214cc003853105220a1c1498317061e184c303817d0742198c0e7888d10520604308824309ca13cc275889b01c2219c44c85db1d6a0a6c206888f112e0a942e0863a8c230ffc1fd84fd900e133600b889083030a4414981cf074205f40c086070c260f2414384fd04860ffc26644fd911a001c27984eb01c222642ed8cb4899b073c148817d03020c5c18f83fd07f2071c1efc893113a201c002806b110e01342bd8c74839f0e840be81810c0e18443098291051a0a1c149826b062e0c7c27e83df07c60ffc1fd83fd099a2df439d8b7d170e203c47988ff040211d42a28cc102b608c445481cf22090f7e1e48007048613cc07083df0cca20c21efc3c9048619943708015166a203c1cf83df01751b863708cac8ccb19944e586e1994605e46524665883613fc742856582fe3a7227fc1770ac913f61e4800711b220bc27e824309e613ac07088e50bb63a9474a86e1196913f61ff83fb07fa2df446e84fd11d10e860be81810c0e18443098291050e0a4c18783a109fe0f24003824312ee13cc2758847120a03844ad8665073e08ec494801b170e095465a466589e6221418f830f07be079c05d88d71046059c03a801518f513fe187828705221844303818102fa0e8428683ff07f60ff42668b7d0cf624a44b2890509fb15144e544cd82fa0fe41ff82930cca20da1d0ca6f114505f63038613079214cc2968291051a0c3c1d084cd048605f444a84dd09ae13444518899113619dc31985cf08ae1904218417d8c260f241d084cd048613fc27e84f70c0e16c4146828704d60c3c0be88d911c2137426b84d111de23944738677152e18cc31088db11da0b44156865108ae1fcc1ae87e308120804406417d861e09ac1498287051a0a442d886110c0e06041d0817d0c260f24266824312421c7439d88f68e3b18440c082870522181c1d0861307921334121830f04d60a4c14685b102fa248453484090e3929a61d084d7050e0a4430886070c260f242668243061e09ac149828d0b6206040be892106ba1cec22b88fa9243006c00a841b0f2213742688a6908122cd44948921043a2a5c4834a69901e208c40e821d152e20423c8c91b0812205a2b2c17b04aa3cba20dc56502ee05fc7a5417d89fe13f427b84cd000e0014418882f105220e426e84d1108e20fc33b8a970c6618841ad8845043a0b441548b870ca215943f9817d0fc50e861498317063e0e8420d87908faf006441a441b85260e8459488010cca20dc1488829051a20bc14388310302181c30886130a6614b40ad841b0b9e42041ae883500322d545ab441b85220a4c1d08829051a20bc0ad81b51652200414388310302181c308800504d60c5c18785c110761f5c0338a6908361cee3f78b86883720ec157815b040220e41f58831000e00142b2821d06b60a940868635020a20fc42388270946106c39d4a69991e24c6716817b1c691f5e1e48709104a195c0248d2a8ccb0a4c1488829051a20bc1e48005062e0c7c1d986650b8220ec49881c7105601ac0ad87090cae34aa332c801062e0c7c42286650f23071c4154665876600140da815b009a15f40358d5287432ca40c086070c22184c148828d050e09ac18b831f0cca1e44446888b112a201c1f58a69038a221c15781fd0742224c02687d70b8222842be8d651aea09546cc47d791160f2444b870908e20314255884b16b61f5a1d0c3c90802090c1d0839f06720d8444b898709de13b4238889b10ce228c251873a94d30a443c8889516520a344458287111a19940c086110c260f2418b831f061e2d8c449840104860e7c1b085a7038e29a4277889d110e42b4433868503fe0abc5b2888896c7001418b831f07662e423c8c7910cca2ca40c086110c2600141468287062e0c7c1878015101e20345b18b6b1723071c0354b6b902e203c1e48317063e0c3c2008243073e0d842d381c714d213bc40f8809215a20143428203055e202c5b2c07b16c92d8e40681c51012056c2b2821d10220c5415247918cca2ca438ec1810c0e18443098291051a0a1c13583170f22170438e888d1116225c3f780c519251c765c38b630fde1c7447c80c5192e05e46474b63970e0f2440688e11722238c1f58201192211c406180ef10a21b5c38486ab16d51e46299852d0f22173a5a8c40107591e461e485310f2210c23f7c71d04aa2e74664471d997208c464846659652060430386110c2600142968291051a0a1c1ae87ef0696105c2e0871d11e622445be8b63139619940bc8cba8e3b1c7400d87b7802e201a38ec35d0a6614c45b1866516ae33ac6708b510886317c44c856d0f6e115c271863b19d919965c88665173a08c44468179192d19966478cbf1992330412a84430cca1c725c8c8d91116272c12a817919912d8e1ae85330a62333466d8cd1197232441188c5f206a15b43db845709c618ec66e47ef86ba2ca40c086070c220a4414682870fde2d8c5c8888d100e005c5c689cb174a08c45ce8c90974b337c1b48ce0973b08c412a8c9e96c723644458b7d16e62e345cc8b6319a52e660bc8ccf06d233425c8cb7d16e62e341188da7192d2e3665f8c9919792e1e5a88cba8fdf0a3446e8291112206043088613062e0c7c5c385c1123a071c3f74b87879214cc29686dc970b) (ReplayFast.packedGroup 6 0x23fc0f388c1024e05e41cb858d0fd50e5e18f830f03ce14cc1cb808f09ea17ca1c4c31f21490616143828d11b208f45ab4145847a1cec0be83c9000a0a44146828705261854305824315fe05140c28551007207141b2c9bf11b1071682f8cb4830b1a3c1498287051a0a440be80d1047a051429f826b062e0c7c18781848327080c0fd88b6830b0f240f3839f0992049c0b388d104060fa40c981850e161ee42cf8661038e3ada0c9c167117e060e0e38b44824f236447f88c104062a0c3df87c10d4e064c0c2815b1152071402e8043156623d415880c10966049a0a2c53f047a03440be800505220a34143829304d60c7c187814511b223dc1b280390aa223fc10181830e161ee454181e711810516347873b07921854121860b047a03440be8007000a0a441438293063e0c3c0a2803907220e2455b8b6496d7232449f858b12892d960f383c904862d54273872892f3001c00289788e530f243944b558a620ec2394c42f1ebe20ec4a888cb0e52251a57fc00701c213bc0724145800e02ec652814501c11a3e39d83c90c2a090c11e80d102fa0014148828d050e0a4c019868f06ca23645aa90ad23c23292347c73b0792185412185310d1e2d0c045468f81a20a1c856868f050e034485684c905260a440028033047a05f41468aff11b2230403c8c8918f208cc63e4aff937e2d52264c8f702ce23221cfcaff106108f639d80d102fa0f2414882870526004c2648243047a2d9441888391002006441a839f0aa221045e190ad15fe2daa5e1c31f061e2f060f3808c96d742b45b5858d00f2378a5b2c73b07921324121823d16ca004c068817d000e0a1c149801516fa203c40b839f0c16154440f8bc109da13bc1cb882301c242b42c48b6b02ce3a825e0c015101e001c1b080e5103606042ed882309ea022c11d90ad02ce2daa1cfc617073e13fe227836089932d9400980d102fa001c002852d05220a1c149860d08fa121c241861506c203941a584ff0036132227fc41b106220ec27f8f5e847b0c7c39d801301760c3c11e853116852d96009873b01a205f41e4828d050e0a4c18f882f0f02006c40688dd0176121c1218b65178215444744bc191c22364003831f061e0e5c07281e7177722fc0b3858d1d412ede8718138872f0c7c187839696cb121c30b9185073d1cee068828d05262d9439d882f0f02006c406840911b92d962988b65176b10141d64b6585260a3414887b716ae0a1c46c80d1063e0c3c0f38b55901a238445f808d02ce01e463d47b7800a00cc20480388e770a4c143829101a21edc0be831f061e079c39d8b55083608745b18b65173a2ed441688350b1a0064420840b10012ed600d8b7d118a102c2c68922973b20e400d891a96cb2d8c2b5841b081202345b28b6b905a00544054b6583c2371c8118de496c73dc40bf8ef696ab0a442988b510a5a14c42ad8b2988060eb23dbc831166a0054204880e8e772bfc0b3801b002a2314204880a8c2707744604365999a33641198cb881a305f41e4800505220a341438293063e0c3c44580d10f6e0d9444a86130a1a1cec4c681e70cf62224451858f198a2d54673461385220d943db817d0c26185c0688293051a222c143888d0792001c2988243165215445b180e5113206042ed83a111452d8e44e8895111a001c27684ef114603842c48eb11d4209540c04b29800a275e01c89be86cb184c3db828d0522222c0be852d050e0a4c4eb83648c2703441468291111605f40028287052611f424380390c25275e28d83fb07fa156c30b47b781a20a34148888b052605f400282870c1a275c1b283ff0f6d275e30682910792001c0028293062e0c3c5948b630072102412189d70cde139c27a90c293af18341e48b29052600141488b630072102412182870a6614c44eb85f296c70344146829111162d5e0be89be96ab08cc6854b2985220344146888b02fa001414987b7806626fa38ec807000a00cc44a800701c2219c045807718ed184e00380e504b3328c65382331965034614882931052053c146888b050e22340be826b062e0c7c18786130e3a184444a87b70ba6182c59484090802101c4038893113a08143428b550bc6226423580d1111e087416882a904b1034615286390c42034444d4b55913a201c44a88a30b12079c444808d00f241cc6e94b299052184444a850d029e22342998007000a14b41ae889108ea005c403840b080a227444983490d0a2a0410e888f054a1884068889b0c72044c2f980e108b11ede148829310521c74308861302fa14b430b8b290ab6224420587b6965314c45a8473b8a1a2234003830f01ca22640c085db0cf6228a38ec613051a0a444458293050e22340be800706ca1c7439d836101ca22640c08b07847629be12a8a6988863aaa39dc61302fa1c7430b829105260a1c146888b06ca22541e4824310522234003831f061e13bc27680e111461cec4488551113a16247718eb112430954750473b802614b41b180170ab6201c11e839c8e3b0a4c143829102fa0a34445861306ca0f24121801310520c7c187860b0e3a113c277839f1122005c58388068e3b0f2412185330a6217cc1d0c4e707610d961e482430a6625dc1b283a08c27004c1488293000e0014296828708fa121c241861501ca22441af834b0c0f1ce41b5836f1d750e8644683c9000e)) (q (ReplayFast.packedGroup 6 0x5fc51b4fbb9d263a1c11a8e168ef71fe43bd8446960710948b24a118106051a507c3510e7128365088a0d095a12bc5074a0d9422283425a8b02942312ac25884b314213ea6150863c9f4305443564f91846208e47594f4d991226fa146c2c705193d2e47788e110da22fc5dbc2df176d2a4654882429347056c75d40e981d2001424380390a5a120c1a5847d06be001c0688f4b0c32473c370801b13453d2e0748005090e00e4241800708fa179430280e50dc20014296834b0036322448e4b7d96fa325a38ec0c10186238a27ec0e909fa1c7279ac21703193ca64348ad910113c8e5a08e1a9d8b0994494891d11ba23cc41a891f018a176c7144ebb9b4e2e341ba836b1e39182e238860a9b4f32f4788817b1ddd325e64b8da7191d3a766358c7302f231b2519c3ed095628ca74dc67f21192746236847513a10a4e24582930c390a46148818c99530da46544d0b99e62d8c66b4cf382ee05e467f4c9b9fba109473a4c4b99e6326c2138d0a9557355c6258d78951b19fc16b8a8d23fd170e31b8aaa851b0a342e182408d530b8c33441258d52049224cc499064539ee286851b08b139de1de8242867315bc8af8ec720a20fec19c4e698792114c226824313223322731c6030a522e5c8e9855c9cc3078c4ce4e3d87a625d271bc5ef0bda0bac8df424983fa09226cbc3c1077a0f644bf9163048534a61ff83ac9a032ee436f452f8a5214bc2e64ceb87f610240454cd186962e5c201842a99930f541d64cb3a0a20f0c29483ac940f1ca452882bf0e1126262bf85ee876f151c2398a0713120eda58cca091632294a55dcabb06ad073e1b08641039d327e2b48526993308c42118f908c7f0aa410e863f0e5a0a7a644cf5f02ee2c9a628c1fb055e0c2a626c27101d91f2e17389848dbf0aec3e5412381820ac432586df024530be27283f9048530b6243861a985713ac4da4bff890647ba19cc56f08560ce424c83ae97e30c3418c81e4836701040d94a878236045c15f8a8697db00242968ac906952fa60ee913a97cb0a04130830d04812c9612a906c94af0dbc52b8b2484bb034412e85ee97ab0e4c01a4bd1822e1cec08c4bcd86320c7c1204bcb889645c23e3c7530e8e0d4c3e38332979304fc08b4bc786c22c6c4bb47eb89b21faa30bc4d90c2d2f1619482d509b62f0e36890db02691b8e10b828303dd145e06184af0a2e048a124c24900921b8a0aec14f095e030c0ae4bbb8b6e281a4e4c0831599262e2a1898b13912ede270807b0b1e468a5b2c28f03152d5e541807b05be2eda3b3c3e921f50f461f4858d15061d9c1e842b989a60b742eb866917fe17fa092c4b50572049257fc2db09be04e257bc35f07c12bb65a08e1895d70bd433b4ab782d2438c57546b384aa1aca559c47b048518561fa8475002e09dc060910485fb2bac17e86148d8f053425a91270d8d28ce236832f212515462a88b0c94630e348434a0784f218024ebc5c10c3d1b9e28386e70245271e3048242897712ec3198677172e196a4b9c2d502711fae2ea86688faf170430d47c18b8210ca3dfc07503ee027a3dcc27101dd11be2378a3087d7052c1f5807709be10e23d2c4db183d1e3e149848b01fd0dde568875906ed1cee17481468e532bdc57042ff85fe0bec503470b8802090a353c40512e51a3e15f90548c2f176c334461587ee271a306c60d1e3e06fc6a7460d837a06ec6c5460b84ee28ca217c6c501dd0e5e23f824286ab03141a3c3f504ee4572123c3b30afa0cbc1a38d80847b0fe412341cfa0a226b44ef417d82fe1e3c597414584d20eba093cadf06a90346148828d050e0a4c299817d01a2049c0a2850d0a1613c42758aff0be6185c11e81cf10622cd42a88396839f14cc2f9842f0c1600544178847039e20f2305c8231036073c406442f80260f2418f8aed017626a4217817702ce3a5446b84c98bb62332217c23b1d0a3a64751823311c90e5e00985330be60f2418f8831120a23ec47f8015101e2bb405d88c11352162c11d81771d2108f60a2850b02fa0a1c09384f10a6613ac2f9861709ca0a4c57f80d107920014148828d047a00cc01c839115da10bc1cb88fd11f60e8620688f8872f14cc2f9872902ce22fc46b81cf119908f611e8259838a329211ec25911b1051609383c905220a1c149814510620e2459a823c8713121c1fd8242847b0a34143814511b20a4c0be80050522275a0a2c12701a205f41e4852d05220a34149814504860ffc1fd83fd0f6e156c0c189bf11d208f42a288dc847b334c25b8167117d060e5be87d7100105160688007000a0a4414382930c1a11f4243861501ca00e4332412781a20f24003828705261cec11e8145024e060c121847d01ca1b820c1c23d028a0344093828705262bfc3704127824e051439d80d102fa0f240028291051a0a1c149831f0072121c8fc8243214a2bfc18b831f061e0e5c0f3818311c22eec474418383ce0e241d0818302ce07846ec82331bc90e861d08eed1b8e15ac10e87a4874314c40b384c911a216241d088d687133a440c2c18502f23f741198fa0830b06147be4127828a1cec0be828d050e0c7c18788d911ee049c1c488ff03ce23042c68f7d1dee06161198f4e824f0a4c143883111ee0a340a2823d0e7603440be83c9000a0a441358317063e0c3c0c280330072121c8fc82430712) (q (ReplayFast.packedGroup 6 0x3fca24cc88510f6008c29980070a6218f4441849901a23fcc073886f0bb6182c2d885b9219221b2305c4170a6614b4773910f0b9d1266441841710f614cc003852d0b8e22042d985d509323b9c51780e68933001c0718ee680e7001c43d8465110a0014310863710e20b5c03988810baa1fac3fc90970daa11bc4368499104e2b3c13f842501d9126620b851280e7221400380050c6e21c443d802301a212642ed807310dd1266146886d000e001431b887100461264073886f043a3ad224cc007000a18dc43880d1004601ce132826113c20c34188886b038e065c4344023879214cc00380050a5a18842e985f32136034424c828d004601cc43d888510da136433f86a910f211943e0863709ca21c41c482d7069619a43fc87fd0daa1fec24586090c0a038c4138b271ebe2fd43058177031a219a3fdc4e5079230bc121887507c60ffc2558fa110091f06206887c8d53126484d83c90b8208a6241843280e7174c29985f32136034424c8073000e0bb412f80e309161aa41e48621153208a2354c5d30c421aa454c895b0ef710344af46a9800e14cc84d85f301a201cc176825f01c6122c01183c909ca090c0a4c3d503d101ce53280232136126414680d10a6617cc2e983c9000e0014298862102920c3415382cd0582097c32280e309ca122c1c48c2f04ce2a6448c88ef10ca254416a84af018e01ca0a4ca650932426c06885330be6174c003862102921aa431b82e503de045c0f88a9912be235c45182df0dc6085409a896510461bac377807507ee1dfc355809d0926010c2518b3912a11aa6299853122fd12d6232908d123d0f461fc836684531f044a84149a1361264011814906ce29940a580232136126414685d3000e18841d18117153223bc46b896504ea0b7c34281350de2314459888bc82930f241fe85a30c061982011c5310762426c24c828d0a6617cc2e98007000a188431b8023059e0c44176808f029221c443d888510ee21b443584d90cd2163c3fd89dd0452219c0fa8a8d1726076c609422981a2063429f8553150621fa0a4c0d114ca05240c5818d002614fc2aa8553158a08a435487f90ff61ff43ac89dd0de20f44464891b127e0fcc5ef43d187a22334462846707ce07aa1e8c4b51506244a114ca6512b6251446b892912ca01ec1e8414994ca052c14681491232251447788a311ae07d403d822923fe436c4b9422997122e2c5ca815b03462e7a0a4c14b0cfe1aa43fe908b0de205240fd807b0b1e12d46e98de31be6236c447822d02e608a439841fb917e22244d9820303f6234451688a4896b01ec4b941499216238444a88c903ea47fa011c4990c6e426c14680d10a6617cc2e98621096a008c0a58a6502921dec33f82e30d521ff484586f1027201c40f4904f1e960b340f781f113662edc48591ff112926ce46191ff11111dee48c88ef10ca228c16a82a9059a09d43bd8a2d136613ea3bdc9450296259453d90db027201c403d81e911ad052601184992136034431081491232219416681ef041e082427dc8bd09ef065c46b41498ba62a62011d09b09320a3406885330be6174c00380050c4221c443d8885109221dc43682d709b20b3433481ef2116008c433820f041228f4434402383e219fc16b91ff02a2008c0a48805043221fa25ac4990c6e001c08e8114893b0f243304499a136034429985f30ba60f2400385310c4218f431d82e504be038c2459089185e1274086849909ee13ec25a892712b2220c4a1846706a21dec35444fb9092217427b83ef10aa1aa4233877a89ef13dc27d44b5893a0f2429885330c76426c00385f301a218f4172825f01c6122c8448c2f0ba6188425a8499212613ee27d84d909ba2ae448f5093a13614c4299863d0c7617cc172800701a2097c071848b21120f246178499096a053424e867f0ba6188454c877790f621dc39b8872893b14c4299863b2136001c2f980d10c7a0b9412f80e3091642242e9895b110a25ac26d814b09391cde233835107ce1cda24ec681079230bc4a2849d021a0c8c121886512520f8c25a846706a21cde3bb8736a11314cc298863d0c76174c3109089021a42a48498a99117a21942fd896aa15321d449c8a9994ca0b8c54c4a278af615f44b14495944e12524d1c89d124622dc4d188e896d70ffc01b4ac596d62b142c7858d12c92ae649e8877128a119c55c5095901601dc464509390d2220c2fd8848a11f14c480383aca11b11b42338946a113043450f50878d0a1a0c4b050818a261732839cebb20e605fc0bb8f58a0e733bc836cb991719137e26f8b5695ff01dc57f46559c32195470b506b8b1a01e46d743d186a20f427f9c2e504c1325e0c186e09263325c7f98930a0bf217c1f78855109e21642c685451f9d415603a8e08a09f21944278bb710b128ce2708a328b3f07fc1f9859ea09b369c6778179199d106620c8477200743dc0764569879e15a48014a898ac62a2280fcd19037e374238dc2330e36407a316c5690c5918c65558235046634aa317c6310c5d412e0018c2b06bd40f600183af0a520d327f8c28b21d916061b491170b02149a4b8c5452201043e104810e8be3126c4ef451d8a3a11544b88a770be12aee55f8ff117d11ba655d86e8a03701048c5500583c21ed4854918c9fe705dc0bf8e469c3f387c2218e289fbb2c0c8b38e269f87) (ReplayFast.packedGroup 6 0x103c13cc279184e376213cc1db03c23d3a018c87b0046001c01280e705e2038c142826106ae233416f85e512ae188427b890f0c6a18e4680895912a6239425382b30b6a135413c803089ef004c1f189570d0621ec0a5829705aa0a640cb88b51612239413c84f703de07c405986a310361aac3df44f7800e0b2408a435786ae079a20ac1e91199103e055808886af02cc00281e9041233ac01b41d58a624212012c025093e0752171c63302350b3e6278114845b07d40f388cc83ab001c08d4073a1da251a018c681029619443f487f321b61f8c09c81f100e20754018402590f6008c31c89530c6a256403988fb05b613542538621004908867c88e1a80e718e44a9863512b2129c175814b0a6614b4310826517ea097c2f286df03ce09ac4ab88e50b9223342da82b305be3a8c34086511dc21fcc0ee87e3119a07c40f34025826a0094375403183de2fc446640238a6614c40118221045a00c44ad807304ca23ec2eb8957059e2394146863d0c760a5c247841504450b3e13288fb04aa103a039c0730062256c1718a65004614cc00385310c42278407380e3119a0a147f9863d121e065c09a88b50de228b43fe89550b1619aa0fdc8d70baa234a0c8c9190baa2452018c22d0442008c01882650d52107416783570bb607ec0c886370b820e861d088fc83230994354841d06ae176c27b822703f616c406885330a5a14c4310863b0b9e240c24180fd021a20c442981911a66192a27bc5db0d521074068910f11b10d5e13286a9083a14cc298890504aa103c477828d0c760d5c11d440f8ff63a12167c221004600c413286a9083a08b429985310c7a0a3416789051232087447742cf8442008c01882650d52107429885330c8a0d5c31e828d0bb607ec2e0852504ca23e446c8831018a387a0fdc0d104ca0014296861b185a120c1a58fdd11f100c6110807314ca008c29980070a6218844f080e701c60a147f982610c7a0b3c1868311038e13dc14984fb03f60a3401888da83f713ec0a582270062230c45581f3055e07ec5508e9b0ffa09d4378888f15b2062c015881083f7230c207858b1216401c48940318cfe14fc0a581350dde436c37886ab13ba1ff4335858f03f622940c580310056154c00988c5101623442cf81fd07ea06fc050458f832e163c2c588b1200e22da27dc4fb123113de38d877b0baa13dc48c477b922a065c469472d8e5a08c41198e6e8e5b2974719429f91de1754475422d84420a7c221822c8e3722f42ea88b8845b0a7c1108023079208b41328eab06be0d84354841d07b20e22354c5d50bb2241220ec9690bb62402116c0230a66001c29889e101ce038c1428ff304c219141868311045a3c043548f97038e06f4452429f8442008c29980070a620a7c20e89e101ce038c46682851fe6191411686a99e9207747cc441d92b60f24299853104ca23ec2eb8eab12ae0d7c1b0835701a2121c2a88b0d0c761f5c4d48955086e0a344a381e901fe2394466883d0b160314712435786be121c3e0429f80e6256c1108023000e1aa414f89e101ce038c46682851fe60984487830d0622065c0e388b4853f256c13288fb0bae255c068861b053e256c2eb895705c619fc53285330a620d5c2e08adc86af3a64743814b000a14b44a384711d5e06f42b388b50f261e6c09381c91ffe1a941b18ec706ae2d2c75483e7083a10e2354c0050a5a126413288fb0bae255c2418487128e247c1a58ea905460da4759860f1d5912662998007000a14b40718485091203cc2458513128e0d2c26588e50b9a3d3444c429f81fa20f2110c29f0442008c00380e71d690a7e011822100e61884003826501c60a14130830d059e3fcc5328a99026a2464375823f0e5a23bc154829e844301cc11086211532127c4ad877b12a108b61af84890f810886039822d09320884482829b11e119a611985fc844314c429984990c8a123c31e822d082e01cc01180070c4209944f080e3050a121413087d7059e29940a58a99026a256c46b891912d21bb486d868308d2425c20987730e46088415482790e6217f40e982331df5126601180070932182e30580e6893308b403980230c42099454c8904845b01cc011800704960b6c07384991d4a0934334829712b6105c53281350dd61bb487490970d5216c438d85c1045a25a238dc5330a62188431d896b021a064443246a99d2a14cc2988ee70302411c38d848f225919a629985310c7a246410e866911dd12663108a98845b11a42fe41b7861e08fa039c0230c4221ec442849904ca21bc16e85db0c2e1fe436a86a90fd601cc413846b04e231340778ea51d2a05dc118886710da0a24887407380462214039887909321aa43f5887b0c42099443782dd0c2e1ffc2ed867f1fe221b4132886f04da2f647528e95045a1f8c0e981b702e621ac4348867051e1f2a3fdc23115d91fae43d826510de176c75a46a990f62214011849904ca21bc2ed807310f214cc29886a90c791f061e489c48d53001c002887104ca21bc75a821d10da19a62e280d2893301cc43c88850cfe21ec0118533000e0014298862113c2039c071886b04960a1424282e11fe618f432288710fae123c44085d508d21fac3fc87ff212e12647a981dd1f59126620987730e46088413c82a90bfa2cec11987e303a63bea039c87b093201cc3e0460b975e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe145e3407d871e008c06d802f01da14fc012800701ce14b4151855d0aae085c1d0842f08d201f2217c3a1071e00bc151802301b603b4012800701ce13dc217823a89ef00bc01180db01da009400380e714d23ad2217c2551d9a128454988d3021f0774771407d82e217641398eb51d4a3a5476685ff04a21f4486d810f104e20d426d83510272159402081db00f9043e2ff87db21ea1f4420c80ef0462004c087818b051221b21d0c0db10620e3c480827f004a11ac43784db054623cc017852d0aba155c10b8171004603b429f800701ce08ec1d0850b09ee23dc54988c10cf60f8416f830f00e2062c09c8013085d13de1a88eab1d1625bc19d86ae87430f24121897709ed0a8e1c7802301b600bc076853f004a001c07383c9000a18841d086330c72139c1218463090228c41ca82a31062240447c890311e209fc15684ad098b16cc5b842a38a6614b42e3823b038a13ec151894d098a253c2ec81770b6a3b342ef8ec285470a8c21082551d8513ee75982551dcd0e8601280db004600bc076800701ce08ec1c7853f0792001429889af07620ebc2408a31072a2a4c1d983a1038a1534206883f12ba233c13885d902ce3ad427d8e948a9b2534262883b0bb209cc0bb8eb509f710645728ec289ef23dc437867309322304047807b094f07746e0438f8046036c01780ed004a001c07383c90a620e3c548449983ce07a4105808a871f001424384831462183c1af8e1f01a63f744718f911f7503b61e485330cde271c2f7402f804a036c00380e700460f2429980050a5a00bc06880ed0cde090c3028bff090e0d2c1268fdd031e0d5c44b40ed81a2001c07380050a5a2c3430e835f090608ec1a5824d031e0d5c07688911502329a126c00523ad03b60c78357111a22440e282550e4e0dac761402f804a036c00380e70a6617bc1c7802f031e2234433889f10520b6c23485d904e632d475a8ea51d2a043c36887d101da17f411885b101a6222a087c4db21b604e402081db134100be29980db0bde009400380e7005e043c1af823a805f004c1c7853301b617bc012800701ce001425384f71d6a00bc01c8035042a06341358289093211ac07790f50fb613ec12689010cd2236227dc8810cd221b224cceb5105e08c4714424d89b611ac24c402f8a66036c2f7800701ce009427b8ed71d6a0e3c2538013004613ec766843d087e00bc44688671052093424cc55901dd00be21f843d06c6004c0178499049a1534440882701de43d43ed85fd0b6208cc2c7886c8a9b093421f843d0b3e153442188210f4203bc3a986d106a6436c57f459f849a09442ac80ef1002159437690970bfa16c4119882f0b1f0a245e6818c8acb04e456c8077105a2a4c41c455984a22f0a24cc8311202126413f842e89ef004c1c7853301b617bc012800701ce008c27b84fb14d2095443788311202223426d846b04fe03bc01786c5093113ee1e48387178d13de06d838f094e009400380e7000a0d7c01c8035042a06341448a6904aa20c448088f311b208c411986af0a82480c47f44a7802614cc2f78025000e039c0118e951d0e095443788311202223426d846b04fe03bc36890db093200bc1af8b2c893321bc4078ad911820bd45498209011607921c7c53301b617bc012800701ce00140b88357006600e4087838f1d2a3a1c74682551202150c47f821915610e3e00380e706ae004c29985ef02f205d476b8ead04aa20c4480846b01de43d43ed86010b6208cc85c410f800e036c073802500460f240878bc70475043e1c3823a81b7008c1e4800705e2036c18f826b01a20a0c140828501c609942e9866f0486079c299852d021e0d142ae8481072a17347ee88e3112e3eec7c88654821f0014852810f06ae00e41c784810a5a14cc2e68fdd11c625344a58fbb0a8628da1abc3570dc205dc2b243578dc23a140bd8e8c821f22240878e9103ba3a12087c8291116227c299852d021e12f424085cd112e3e44116c5b71c4d043e75682310831036e01182f1079214cc00380050a5a097c13080e30cde17941218489090a03cc1af85130696132c2e6855d015a227c4458897112226fc59385b7146e32641ba8e66815b14b429985cd000a0d2c0568b271d762472056c9310a5a14cc2e68005069602b446e8fc3137d02b65b99073006308c421188e2804b008c1e48007004a039c07182f1050a098433780310932090a018c023000e009407380e3050a00c443d82f104c2174c2f2895701b6233416f83e30d06052c05681ef03160a9c44c827d045a1a8c3f186ab0fba06541ab8955021e2fac2538ceb123d0d5e90185a71036247c00c87be832b14b42ae8407065502b6466819506ae226405684a70b420caa253c40f03b607845b1440f881e05ec0bf8dc6815b02b4044440f9b9e05dc6ef43578632233443d80050dc60854107818f12aa206c04488b50a1201d4497806b0af6013469141958632233458d824b10f614b41ab81710dc608540c7881b0112155c03a836318f606546404357919a2c6c43d80050a5a226408785a10e7a0ff4201891f127a023c1a4906d00f6320a087c89912ae14b44aa85590a8633fc0ee8cd281b70f8c12581d103d2043c0f3820b041a01c4675808b113207c440d8955123e0f3413e80db08e60064502898a8063008c003802501ce0bc41ab88cd0062) (ReplayFast.packedGroup 6 0x476a04dc2f30135036e29883070f6e075431c80db02e705cc4b08545124905ce2a185471245036e0ea87b70c72060c19585330bd6340c06d883d108e175442140db9982334c0b9853303aa17ac68189cb07c6008c31f895710422404177826101b612dc0ed81fa8c7f340c0ea863f1046175440d463f99a6340c4e583e3004618fc47d82ef04c212dc57181db119918fe58d844319ed18e619585330bd6228c44f8807113220a425e88910baa005c681441984fe1062308ccc519e6335a27ec0050a5a02341fd855709f9036e13d8201013e2b8c36189570daa036c07743df87f218441ef463783d224c4403889d111241ac44a461b87921c222fdc007000a1b622f2c0070bf50ef61de85e48bfb24ac45645fb8c6618d408c45e5800a14b41a483fb0775177e42688a7018220aa027c4c3009e21322cdc531080a34a2261c4c30092166a261c803009a215a17ec4c3037606f469a41d58a620bf40ea45dd901e087440845a78792170433045a186d605dc7b245418a6614c408385408b3f3f341b58cfc8b37013c40a424782e2001401b852d0ab6094c27d899f048e205227dca2709f5094e6b28d5302ee31d2027c9ed009e20220eac53104a614cc0ea40dd93da03722c7c1970afb202400b882a8acb085451d43ef909a0fbc306425d8a6609722b0c1bd19f90c2644c8887112a0c24448420d841a079a2acc08d1599154e20183ba8a9b01342bd859a8a0f00142834541820a190a283c28f09fb00d40c744fb916e15dc45d442f888636621e8c81b1012205c409830986a2183217ec63316010b4653e860083f3001c0728357100d069600383090c66046203ec8ed11be229c2fd885080f70b4431f404b806e0402017c25116cd00960bb82fc8047008c017851b163601f402581a501a2009430e8ecd00f60b546e2830510d607e41fe840b212907e67528e950a5a07e41e683f907f60ffc2b089d50ab61bdc59141f991920f3c771407b8a1a0bd433d4025834a0344025802f1636009401186710bca119421783d100f5026e10481e680f7126416a807b10ee232449f868503f2026c40b8075094f129c6da409b91ee232416c814b012208543c8818b03de119c009802b054e20e43dc8271013501ee24c82d507c613ec03b8409042a062c0c681ef002600ac29f82a709fa01ec46088c5105a119c0f586db0f7113f6437886b10fe209c16c81f90b1a053c138907a80ef01dc4358079100913ee2988dbb1b6a37041a881dd09ef2d44462407780f601dc405442f8096069401780251636008c2f28465085e14943db442f800a14b43c7842f081210141ff855b06920d5c4488a0f112910be2988307085d135e7508e9102ee32c2217c0050a5a156c64b8829100e2244217801707f232b4655834919511196298844187fa2ca2217c4fd10510fae06883ea85f7102c068800505f6110479a43eb8aa63cd2191c531060f0fec5a842fb800a102c2038036859f3bec0bf8f74834b012c017850d0046069416a82f505f506960f482cf009601f4017851b004a06941328eb51d2a3a946e2830500822304461886b11a60b6c139821d09b611a44d088bf026a1bb418386d501de20b20d2c2cf009600bc01280230a6619c42f7825f050609ac1408285032a1edc1ab88671052223c445888904f206940cb8bc504623a145cd8db2860b3a940ed8dc485f714cc33d81e717ea17ba16ac08907fe023a167c02f0a62008c129c6391601012e017804b0a622c02123c0191d39053625484a510ad036e23484671249029e82f884a8097008c00380e705e2038c14282610bca01f401783e3004a14c431086330c72029c21782cf01b604741d681490bee0ff41fd83ff0392421c0258883126e1e9445d404b823a2834002814d09b621e443a8873100a21a40258246829b053428386c704a63adc794857d23e50b3e217851b0a1a0f8c19183f90806101424c82fb210e0b3c232814b07d60b544a683051281119643c8805095a05443bb42d582960fac16a894b060a24fa1f5c91d118a246c40984ad05be0faa16ac14b0a820b5446588c9060b12b439b42d582960b7c5ab893b102e12b403a8438859f220c4b389271286258c46a854116ad036e217800701ce038c14283e301b6220c4a7886312ce24dc0a584db0956313c341878311da425c23740db885e001c07380e3050a036c16784db05f62204424887507fa0fec627887f10e621b42bb85410f190b3e00380e701c60a141f18007059e036c16a814b060a220443c886d0bba16cc3e9442f88d211944a642fb89b6135c43b42d58d02036c28387830d5a094c84b87f105aa22042ee886c85ab04d417d82d513ea194206dc4ad096224b2053c51b07920014298843117ba25d203ec023000e174c03e80e713f6038a03ec5d304ca00bc58d8025004608ec537886f088601f447b80db0116029c30682a3839222a206dcdbb03b601dc460880f05ea47da03ec26515260ffc460808903b636ea017c025004614cc00380db01ce00bc03e835f0546122c2f78031074308ec53780050a5a12141a5848b11f214cc2968443081a3ae447e84210c66171c76540318a66122c2f7835f000a14b4242834b1d6a3a540188ec2871f0dac44840319c3e144c01842a380460f242988a9080fb00bc01183c90a621224548402f80460f24017807d06be)) (q (ReplayFast.packedGroup 6 0x60438e885083d73b340c09034834b0d8411d8a6f1d9a3a5475a84fd1e4501f6053831f0b4a01f418b8023079206943308540834b01f401181a507be14b429980d105121734003828301ca0c5c0538023079213d4566824309021c242ab878b031d069603e80d1061e008c29981a5050217bc1ef84f50cf50696068832b0b6201f418b831f038e14cc002852d0b9a069418d803903fe05cc0c980d104d60d1c1cd82530c022554491893f10821f6400d83e70ba207aa1cdc46908e6247a1a3c36112ae249442184a1003633da129c253123623844588b9d02b60eda129c26b0c021f644ee85d1063e0c3c1f48a8303ce2314466882d003607aa0ffc0d104d620a444a8887113e227425e83e903fe11dc12982d08637029c01183c90902090c27a83de84a70c7c187858d03ce22220d2c52d0a6603442e68417065601f418b831f038e029c01183c9000a13cc121842b08c62b242408709007218dc021806b13460ecc0758829110e222c25e8891100e07fc00b8347171a08c467140eb800a00e4195818301d633bc67e856714d503ae195839b173212fa03ec317063e071c06880a700460f2429980050a5a01f40d28281062a13cc12180eb151619842e6842b090200e42ae8637214a019c31c81830796013c74e40eb862a0694140807d063e029c01186210c26401c1e484f30486094c24083170cc2118c18f81c701a209ac07588a711d6214444588ed11c623a415a854307c903ae068832b062e0f24330831f038e09ac002849515820d1449880130066020c05c80430af203ac369907d023e218442f88630b6a0c6a2bcc841105615e44224253862e0f2433084f30486118c002831f038e034429680390aba4294318863704a6060c4df463781062cca318c0d104d6227c445884b114212f456087bc8c27069414080d10a6614b42f285c8898b18cc1d843e5895e13121a2c65707ca20ea129c00500ce229c428888b11d223b440680490af2094a0d2c0d1063e0c3c05380230a66001c2f780e5034a13cc27a841d028607942d28ac51dc5069618a830f0046034429985ef034a19ec54541a580fa034414a80d3000a001c072830f0046051c0418033062e0c7c0e38067010e0f3405383c9048614cc2f781a50b8a10742468363068a0f2c2fec04f1a8d0d1618b831f038e0344002852d068a273c85285fd0c263bec7928f3d1e6e07743be46138c2615d40de866a8c2736747eb803f15dd17f63378fde80fb0c3c01180070506039403e831509e628422cdc8e5160e2362184c35f0a6617bc20e8ac50c9501f6002800705120a0c072853301a217bc18b831f038e029c0118067062a13cc184804f00fa10746a3430981a20c3c1e485330a5a0e8c1e5867b13b610ac2e6407d8a6614b431081a500fa17240eac631155628a46a540a788ca166c05340db9a16184477b817b1e55029e1b3802303aa146c06d80d1061214fc30f85330c3a17cc177825f01aa2c6c002852d07f21004126818f15160a344eb8659069607bc2fe82071662023405386370e3a20d44008829003241b22fec53f031e086c09d81e886130d9c1df830887df14cc2988985041e18f416581ee87a30c348c1430986ce10041fc802303aa036c0688b1b0a3614cc002852d03920f442fe861305e6026c2ad8037061218742f983df04be0fbc06a8049030622f445b88b10b1233fa309c023163607541b383f9080217f40e483d10c2601241ef83ee8c272b1445e88b5116e22c445688a509b2081449580790ecd17f60e4861301362b146c6857b0bf9184e0e480050a5a156c01b83091aa231cc0bb8d628af735540de8d94898715ec49c858b118d12de6cc8d651aea0954309404f8986013c45743df8a6614c408381050c8909ce1fd800507fe00dc1ef882881b7075401180db0a6218841398b51096d19ae79b8f7b1b3205e433546739282150c49f44b78046075429985eb01b613dc20e859b096e18841398ac501360bcc0f3831f03d2146c002803714a603fa337cf751e5e340c6c981770cd706ec55d42738a6617ac27b841d0b3612dc58d83cd07f20fec1398669810e07a2139c52d0aae00141a4841d0a6617ac1398f751ec23dac1b486559252248c328c58b118909ce002852d0692107429985eb04e6194478c8f2506d2077446242738a5a155c20e85330bd63e940ee88d7119a234c46888c1118a1364139825122a62faa328c52d0aae00141a48179097a0a3c0c6820f00d615d430680471f8a06fc6c24575917a22dc2c588a4896f2c6c002852d1e7a3f5c7bf8651096e0f341fc83fb0692155c7e48fdf06d2011c0bc85748ca33dfc79e82f303d2288c04d807106563f7c0bc8807113a12f444384010a9a224a25bc08d096d13de1779108896f2c6c2988e131fae3dfc0ed88cd11920d4427b441d896e10744ab464b9f5a3cf47eb8e7f09fb08c481a40db8a6607542f58b1b0046001429680db081210141ff8557069213f43db864b158a18fc451889f113212f42ea8fde8c970bcc61e463f9a1618fa321c00701ca14b42ab85330bd6227c25e84b71dad18fe1cd8f2a89fb14340038307042a063c072818d0156428206dc53303aa17ac2868023000e001406d830701ca18fc01a8393013613f40a3830f0622063231fc50d013613f40a3830f0622062a25bc6a912b6175c47d430785de) (q (ReplayFast.packedGroup 6 0x37c52d82ef17ea0a8418e847b048610245e042a18046037c13282ef04be0a14002828109de0a0c1e4898d0bce296c116824308b209261eb835c845b14b42ae853308f211240f6c5cd024702b403e888a823f1cb47cd81ed1e0103de13f9003159d03ae296818b031e085c2ab40e98026006c00b888b101a08540c540c78b4a155a053c5f904fe448203ec18f01a60014296834b137e1744396807d123a184c44b407d964e322451b836f1121008e091802316620d9a011c023014e0f2407b824301d212042968533090e01f40918b090b9a0c541f0838506fe0e1c0c790e7076d008e05383c901ee090c0748481090e01f409180c71612008c09d82a081d3031c0918315014e0f2407b824300fa008c002835f01d2105c241811f045a19a48d88141010600d425c867b1516195c1b3864307662c7421580ea823f0c5407b80a701da008a074c35f062a029c07b802301d203b609d83e081d301f40918005018e2c2405383c901ee090c2468315004614cc33481410106097c01a84b9023e17cc0768605063620bc074888a823f048c03e80c7000a0c540118669010600d425c8141014e0f2407b8243091a14b408f86190ab619ec32b411f824601f40638005062a008c3348083006a12e40a0825f00e22c2405383c901ee090c24685330a5a183c2e781f90392179416580431d8a07bc1fa81f1013a1b04361907d0daa09241a28931023e212a124c82f11c6214444587810f3d031e091807d1612029c1e480f7048612241af848b0246008c06384850a5a14cc24585cd000a12241a5813d027603cc5f384cb0aba02b444b839b1115048e07b8023049204ec053831502460f8218dc345137e24c41f4884b095e0c6a091c249088e029c1e480f7048601f4299852d06be2b2462e837f070e1224243818f0612173409180988493111c05383c901ee090c03e85330a5a09241af8ac9070a0dfc1c38489090e063c18485cd01320d144988fdd112d0c26299852d0611092622380a7079203dc121807d0a6614b41248489090e1204150830981a608fc32c85c6854308b403e80230cd2050412f80f70a6614b42e681ff0cf61072124c07d0046111c334814104be001418a808300ce029c1e480f7048614cc296824917fe0d2c1e5836684930c240028447062a008c334808300ce029c1e480f7048601f4003852d23620e84241834b093e0464150823f04920f2c0274249800a019c3638d470492166c1a28aed1a5d092642988a911e623e440783f5018612bc00b82488cd303dc003849f17a10e8601183a100fa46c420e8309014e0f2407b8243091a111c18a800500ce19a411f8d471d2a3ad43fa8e288cd720944158049100119a600380050a5a0a8433581190e1e10d21d0c0f723b2008a184c447014e0f2407b82430916031e063822d80fa14cc84d867104be17ba063c0a7079203dc12184850916144c03e80232362031c01883a10611031e29685330b9a255c42e894711ca031c1164447814e0f2407b824300fa008c299852d0a8219bc223848b090a08fc249c5cd0cc1111e01183df05ee01f40828107062a029c1e480f70486118c00386210d4612043688acd0d5203941a78c5d139a09842e986690926065c487890d088e2442249c8cd119e232c223c4cf0946111c249877f0ef11b4605383c901ee090c351848700460f7c17b807d0a6604ec12f85ef0cf51b1e41e88310c97192c11d46c582a21b12351c02307be0bdc03e866f0a820c5405383c901ee090c1af86a90276097c35182f70a662ffc33d46a380460bdc03e825f014e0f2407b8243091a1c243c586a30b4603b433d46a380460bdc03e81ef014e0f2407b82430d46063c30786608d8b053c40046a981ee029c1f046a38106021c10d466f859a1502335c5330a6219647d446578a6614c45168213004e18f2325ca6f1a8d0f965dc90a4876f12040f483b707c918e64458ac1092918de1a2871d105d13de1b08533000e001429680e50a92122c24280f30696132c289855d0b9a02b444c888b11222254425889706a2031c3968a388613174c24584f7083903de011853109e62d0a03ec0a700460f2403e80f7091218e207bc07d051e0a2c14280d1063e0c3c0538023079214b42ae86370c9603dc12184f309ea050c0f290a50611192e068852d051e15741af828b050a0c7c18783c90c96090c24280ac8c9714cc2f784f309ea050c20e81e5214a2b146858f3c8c6f01f40538023079218dc31cc24309e60c5231bc28f11320a1444680d1113e176407a8030899b060c40384cd1051184e00d8ebb1f8620ba2e8ca810836224227ec8db114e065c45f44bf9ebe2434459819711950fa641d8897002a2062091c481093e048c44c8897081a226a091c48107d2251c41d885b129212a4091409991d620bc44588a711c6214464482b5013112861a28931113e225c403884b0b6e012469b446984623cea1f4cf5f164e32240bc89bf072a28da1f2c481111622fc4718c89164e3d7c0bc81dd19360e5462543b786560e6c44b894d1196252c2a18a371de6076c6e7439b964e3d7c51b902d02f20d1e0ed8888863720a444c888b0246212a129c52d0aba001401c88291116224425e8807002e26ea0ffc00701ca14cc2f781ff108620bc41d85b7068a389a0ffc1ff1202236447c85b7018a3a020ffcea51e46) (ReplayFast.packedGroup 6 0x20c1ae80d3012a03ac2ae8122812b008c0c9847b0a5a11f423f807b0f1611e429985c701a60a8414a818f0aae00bc052821280f70724011819308f214cc23e852d0396171c277847b000a146c4da847f08c60a84310854104a606dc03d882b115222ec45988b9109a229c13885b51ebe095404a407b8046064c23c847d039611fc2a0825300f506de299852d0b8e094c0db41cb815200bc0418531098906de1a281ca815300bc0418023032611ec1ae84ef000a14b428d89b508fe11f423c8081054210ec1e485330bda06dc4c680a30152155c562824d062e0a2454590a7068a39d473f8e5b1c9638e47368e650493095457440a9805e06dc05481930427146c2d241cb8b2e28e445941b7805e020c0408023032611ec27780050a5a146c4da847d054227f429985ed06ba14b42ab8ac5031e18fc446889f097a228c2eb8fde832700bc041802309de0f242988bb5048504b6296855702e6167c839402f80460e1c01780d7019e008c23f8005006e03ea060c5e308bd00be0178193036e030409641b781a617142a0412d832600bc16281b7005e0f7c002852d070e0d2c01a819304da063c2668227004613bc1e48531025a090c0e58249088205cc109424989de0f24121824923b211540a342139982063c011853108b2115c31f8c010ad631cc35080411cd2320a0e5c0050a5a0d2c01184ef0792090c0e5818f054214c444889d10882084a0e5c18f170e338c44884bd219e2e92096c0050a5a0e1c1a58035032609b40c784cd044e14cc0e585c70c8e04b46728cdf170e32ec0de8891112e159c197858484db14b481f91e4825b00bc0c982c5070e0a84096823e8427063c414888d113e12f413f826c825b001401a818f08c6146c011843b063e09ac16190a5025a01ac1d982131052223444f84bd04db0edc6694213926205cc3f68cee8397034c0c9c02f00460f24299852d03960b341ef82130326124a109c0230a6200bc08387ae83971504017c387000a00d4150802309de0f24299852d005e010c034806704da0ac415a85cf0396084c20181c721e2090c18b847d097215720e5c345039607c410782a2856b008c1e4847904860f1c87e42b184da0014017806700d2010c1c382a1004613bc51682cb038e07c410782a308f22642151c52d0ab6001401a8345126220a4446889d1122201c4e8827107e64572136c005005e019c5dc82c284a714cc29685c701a5072e00280350a5a072c2ab8049031e0a520e5c52d01a211f43b0861e83071284445407b868a0bf2024c005006a14b4075855d1262094a017c387000a00d4150807b01a20304017883110022094417826d0562072c0da81fd00920a8c0c1882907d6062c0c7820910820c6429f882d0d0a0b643e68133068a169c2bc41cb805e0724415402f800a0e1c03d80c1004611f401a82a1005e072c54582b5070a17041a282b8870b034400280350a5a187c1c28a2d0972156a1c2c005006a22b4453857d137d0ae630181c9031e2df444342b5804611f406882a10fae2dbc0e488a9114e213445982710562145a0e5c023032713bc17b8b6c8183008c06884ef051a08fc545830d16d900be27783c908fa090c1f180d1000a00d436280c111ba2364428880d01d209c40248b37005d03060688005006a064c06088550092204a060c4ef079211f412181b5009e0fe420182af04ee0f8c362851d08ea030400b804907d2111c3f7885910be094412a85e30a062192060c2af1006207c40b80c10d0a165c2ee8113103a12a426886e683270abc13b8005006a072c28e82a30036005c4038803031603040f8819285470fa4635823118cd072e157827711e6215440980c103fa064e5ad85971a5a09443e6407b870e001401a82a103260a8c15a80eb031e085c18b82890a7e072c1d0807b124a20d447988551026237402480c10b2e1064696407b85420e1c0c982a3056a001401a80eb0512063c29f8217062e072c1d0807b10862084430839b11d607f430a407b85420e1c00280350c42064c15182b501d609ac144818f0a7e085c18b81cb07421474362868308e612bc2e888010cd620bc0fe807b1066044c41f82b9108e17941c285b51089174600b8803101a03042cb84191a5a06ec71645979a5e06ec717441984aa106228ec831101e214c46c80c10f8512be22383e908e61a0c36283b7100220941fa802e888f32e40dd8c6c87d332ec0dd8c6e876f095489243a1800a00d445c88ad0bbe229c415857d191e324c11986ae856b001401a86c5113e22344488829100e212c341827f002e0fd401781c9110d00be15a81fd00920284636802f18dd0a8e1c38005006a14b40b881830aba3a74151839b0a8e21544098049039222b21cdc82110c201240e488b885470e1c00280350a5a05c42ae81831d3a064c2cb82a1198206ec1518387000a00d429681710aba060c66982a1004610ec29989cb02ce17b464b82f70c22147409d856b19ee2af46414193870e0a8400280350a5a155c0c781c9032622444148887100e12f44258017009231ca0c9c1c90a5a155c00280350306064c5c38e9d0cd605cc6698cfd037e22e445688b711520fcc12a8a7f037e00fc5cf4153839234942bd81531acd0d161a2863710a10e1e011853107920c74277847b16a2090a1c2c845024a209218dc2f303cd0a8601184ef0792)))) (q (q (ReplayFast.packedGroup 6 0x22cc465887911f220ec4a68951055e07cc16d85d70d062dd2165c00701c23f7447142c3810a07a215cc1e103ba346a15ac2090852062a033c06706cd0ace0ed8ef6818f00dc4c683ff072d019e18a802f000e019c1d18a8680cf019c003802f00460c5427583c907f2090c23f80e108fa11e418e80050a5a016c01a80c7061203ac266855d045a26fc46c86651115031e017830f063e266c15a406780460f2418a831d09d60fe41218007005e11fc07082b3000a14b461583cb004613ac1e483f9048611f418e8025000a14b4033821505720c3c15a80a3018d0ad601184eb079214cc15a83a30a450ae610a852d031a401c2ab42b388f211fc00280d3068a11f41e4852d131a1574116893105962232058c1dd1bf9017613c823300b901de04e8dd280bb01dc708402580460f2429985310392009402e8059016211ec20482c28163009410882b3057202c45d4824c85972bb470d40b18392009402e82b30162008c1e4853108fe090c27583ac8573072401282b301620174296805900460f2429985310572155c23e82c38486138c2768a1f0c890ae60e48025056602c410885a48567081c0e4802505660724012805900ba00bc01183c90a5a0b5404784eb048611e423e847f057204842ae82c31262278c1a242c3800a14b41a4884b112e20a4448889301860cbc72181dd1cc90ae6002805d0a5a0d240da875f118e231446588d3105a0cbc0618e311c863254729801b111241bc25c841905062302159c059042217dc05d427d8a5a063c25c80d10aad08160ee8ddc836f077463d4025805e06dc0e880890046009423d800508fe00d4296851b08fa04842ae84cd040a084c86f81728427076c64142058046009423f847b000a00d409084cd0a5a11f42ae8cd302e6008c012847b0a5a11f4002847f006a04842ae851b21bd06de011802508f6001423f80350a5a146c23e847908c60724021802f036e083c063c0c7031d06de0da8205036e081e1e88a22840b14b42ae8185040e42940b9c173097906de296855d099a001401a8cc10112202c46288cb105a2224641820100820d548064185918a234c2a38888824311ec23e852d031e12e42ab8317145502760ee8dc680ef07746f24025804601dc516852d013a0f24012831d059604842ad4025813a14fc03b82cb145a00bc1e4808b03d2072c0c28ac51ba6378c6f983d1038e2c7418f820f171e09847098255101e23fc012888c830b027403b8a2d004614b42768185036e155a0c2c3c9004601dc2768243013a0b2c5168393030a008c27684b9065606de1e88b6c830b0c7c0e3409d80ee0b2c04e8121841e071a04ec3d1013a01dc51681c9036a00bc0118007000a288c0908125006e06140328987022d06165118077145a06d404e83bb024300bc04480230792001418e84eb006e090c06d83f9030a048420781e1101600644624121800a14b41a48089024205cc06889d7036e21fc40f8933124625944a584e120da19fc236834f06ed06de2a28651125104860908cd30ad62e6a0c2c3c9004614c4319868c813b01dc1658a2d0392010c4038fed113a0fdc102802f10ce18844448075013a1afc84590db030a18cc44d84d515a906168958aa1114501de0e483c9000a0a8412180770806435c83c4125811607a406d81b7081e048463c817918f501de1e482a104860724021802f00460014296862107a201dc032821307f2022c5f3818501a22db41f78ac5006e156c06d861f1142212c2d88124830b0fe428482a3041e141c0c6407783920a841e883c904860f8c021802f0046001431080690592071c0f8831f041e081c0578b6d189e01da057c5330a6218ec086863c80ef0b0c04485330a5a0cac2e48077015e09f415c893511be150c0c2427da10e21fc4b0881f11d2258c0a582df04fa02741598b66857314cc29685c9057223b447585770a86381a15cc1850a86208415c8966830b37bc6e782331c1502be45f88d111aa202c15c88c680ef14cc29685c9079201dc05781b703c20c7445f88d111aa231c46988c502e612c42bb8a34815f0cac1e480af063a0612161c867100e22244508893113a222c03a82b9856615dc3294213804611ec10942a3854602ba15ac3f907c20ac622482428547001401b832b011206dc1518889113a163444a42a382e60482150c0230a6614c42718b78852b0c7c080421380460f2429985310802261c5bc8242839701dc43b881700ea23220dbc07703c223220c2c8e10ce606147954121881e320a057c52d0ab6001401b80af02e6342c79540af8a5a156c0448867100e222425e9054813300bc003863505c501ee36990f520fa1f6c090885110c22eec42d402f893e01ec017802309de0f242998007000a14b45aa83ff063a090c615847908fa11fc05481b717a202bc22580bb073a0c9c35382151772155c2e6807d013106de00283c9004613bc017807b16aa0ffc05485310327016c1d740af800a0f2401184ef005e01ec5aa83ff015202bc0c9824308fe263423e84790a66001c296853102320b040138289075e173458541938792008c277802f16aa0ffc1218a8b05ee2724226867a8153090c23f80a88247062485240a9817202dc10a898c80f700bc29880830152131403d40959fba238c10e890c80f7008c0c984790a6611f429685c708fe11ec03d878b005e) (ReplayFast.packedGroup 6 0xe0e25481bd00be0cc42578c9307060d741e6917d1cb60fcc6d244af895206f402f83310a761c84674838315fa12d40b086fd095e1be225ac33100be14ec0bc8f50895f411421d83310a76000c3cc8b1315123eaa24ec43b093912a602f83310a72456c02f8b2f0dfa40948be90390eda37ca24ec4250472310c24e876902e21b2c2a784f8893b45145908c4286ff0dfc8b1405f80be08cc57a849c80bf0cc429d853900be02fc76a405f80be1274198853b02f212a48058563017e3b82254c3310a762a52250c3cd1cc11276198853b093a3de4198853b003a3f5429c8fdb22fa3f8462d8e0e893b128402f8179093a092c12a84a90ae5104e295852913ce104a254c2330a5610947e386fd0df641143ce8c430b7a12f48e644a1866214e4768444186aa00da1d2c3c306cd06a63cd81a90342144202fc3310a760e9472682330a72391c724801d1c8a392c3b69025088232441c1835d079a26740f0859100be368c696817116550e96198853b0a7212841d28f791eee3dbc212856b20161fdc0bf843b15fa33521d2c3310a760e9476d8f7c874b0cc429c83a51db63dc21d2c4a108e208c425083a504620cc42948e3d07b2265c21291bd0ee61f248b08b77091e3dfc6cb903c894300747b48f67153e00748de8f66892705e42504331897612bc020849306621a7c29385671f8112868078fc6892712a425084bb095e0cc426284d10ac6124c6d58eee8927158c25a84bb095e0cc40f18ff71ff613545c18493133a0f3423844d589760f8c25744d194da42cc7ad81e302f21c048a444c5846a13142b58340898b0cc429585290ad6092c212823517de1e6c81487f7091e1c8c3ce843b044616fc2de82970c8e189c2fa85d9184512d62548331003a3ed478784b50ed912f621d8c34897745f4198801d017e3ae225ad02516d21282257c331017e36e2254c4af066212a46f58f8d037a159c5cd8f46896306f41f944af86623bfa254c331003a45f47c444a1866236a224ed02f1779124e19889a488e311c41ae44738082415a238c52906c20ec44c383ac88d315748ce855688af47a42ab40b188ae02c46ed445783b607847ae44558c060f1c2f782f11759114e24087e4888f003457e8383088e30ac1ae444797ba1902220c17f02c50576238815c8867139c25d4429807e264a20cc56720e90c060a88502855b0ab4180440f8a6e472203bc0410b25017602e807684e70ff413943f3808240121f7c37f17d90fa65ae8ba487cb14dc8db4067882e019a1f1c56720350f7e23580ee87a3105c25a43c78b52463a0d9c56b03650ede02087b4874302fc4e1439b85ba185a1cbc00f1d8d0e1e29b91a885ff0b042e1413785fe04da1c2c6030b5214dc2e382c723510dde2f784ed0bd9038e05f80e286ab0724107907885bf0d246688b970c0614348f385ca85a317cc2f690dd1cf613bc161c47d04850ace1188dd28093070c61d402585e60bb407040238a5a14cc0118049056611e423e85cd0b3a0092096c005005f0b0c01a4025809214cc01182b308fa14b423c85c70cb21734012850b08f611fc01788a5047e231441683c9000a0a2481f898d1112061400d812c805f01242998023056611f429684790b8e19642e6802f051208fa0f9c14f104e20d441d89e5108e28cc41b40af80b60f2a04cc27104fe2402017c02f00460acc23f814f08f611f4231850b009216c401283c9000a14b42ae898d0132112c4e681f3015e421c0b9835710ce227c41482df04fe18043ee8e8d03721f8a096c561198102be159802308fa14b423d855d0a66012423c85cd0a360f9204cc023056611f4296847b0aba00bc23f814f009214cc23c85c7004a118c28d85b10b46421c0b9809910ce221c448889f1052227416f81f304fe18041f987dd05a21f8c89582ab015d0266159851b0a16008c23e847b0a5a157402480250b46001423f83c9131a14cc23c85c7136a18fc09680990ae904b60fa8023056611f423d8173000a11fc28583c9131a14b42ae851b136a0d5409681bd1d750d5601182b308fa421c017847f029e0124299852d08f2171c23d84630b6221cc4918925106a0b7c2c5827f0c0224a43ee86350fc60aac483432ba0e6168475d4327a15a08fa184c08f05ce1262171d01f037606f469142b380460f24298849f0d190a860f082b28307229c41580c51165053e0a5814f104d019e03385150b6623aa05ac2e713e102be31a888e80cf16e428a4049804a008c1e48533000a14b429880670d120b8c55a8049063e0a0c14280b503060a84057863b131a090c4d6846308f60d142ae8931214a18c20c1c049062e127205ac049062e0f24330802f00920c7c18781e705aa008c03386890506065414287b70a362ad41718025079200140578b4f016a10cc1a289d91262060a024c02300ce2ad41e485330a62012418c866115b9012602483c90a6214cc03381ef05ca44e217ec23508d1012603382e300461a241e48531061a097c130845301b2113412182fd059a10cc1a28309075a0c741ff83fd00910bf6033830d04c2008c12f84530792113412180d905c61a240578433068a0bf4184c4050802100c02442fd80ce0984011825f08a60f24226824301b20b8c3448531075a423c18e83ff00910b8e01185330a622f341408be50dbe09042f482c70c790b6611c8c98855f)) (q (ReplayFast.packedGroup 6 0x17b4231847904de09ac7918121030509ae1e48317004614b406885330b9a19740a6826b120223c446c890511f2240c15485b70c4a12b45b8426f9d3204ac47888db121a0314576412b9d32008c14e8ea681bb008c2998561118a03740958169105a1184460826f08ea0c3c0688289029a234c45f88c314ee087446b85ed0b4909be46284eb0792001c002852d005609bc00d847d04860ff4468855b0a8a334a23ac02303160c4418c8215054a202c461801716be3332230c26517ea179c84f826f918a001c002852d005615740c2801b19a508360a682e504bd04ae2b088c500e20014009812b0a8600e4416886b08ea04c446085ff05ca1d72098c2db02621ee2095c4eb0792001423f824307fe083206ec0dd09d610ec1e683c9000a04ac0b880c708760f3406e812b02e228142b088c509d60f242968169105a09bc1ff824308fa15741ab426f803611d4137807110160fd410084608ac309b424780dd08760f34831402f831e082401782d581a2062a0b4c75702d109b6043800704da046a0b4c4eb00460f24299847f0f1e03fc4d4845f061e45da06ec531185205a430080050b56230c06e8039006a1e2c10a8a610c1a22920a6c0230ac1037603884eb00460f24002847f04860b541fe83f907fe0504089810511a200dc40582a5119e213c0a6828f130a0a9c06e45ab800a021401a820d819e00da0b4c60109d6008c2998169041a146c1eb83ff08be16ac8cd82b50bda1e3c2668caa8b57008c29988c3118a202c71b8cab0f1e005c416420d8a6230a41064561861e0c5c152426d8046021c3b5420d879213ac121847908fe11f4300820d118602142b0420d879213ac121847908fe11f42968005185609b40c785ab010a0b9c10645ab8e722312136c5330a5a09b20b4c023079209941ea82b102d20b9415284db862e097a0b4c5ff17ea09942f380ab004616ac27583c90486118c23c81690c22136c176802f041b133410685f88c2309942e988c511a620b4044880b04fe05041fa801704be1cfc141818482d301c40038085010602f446288d710d6232c08a804300b605a446385970dd60fb4255875a8bff2fd413285e70156174c01185ab00e2001c0028543007200d408d8c1d050606341ff89ad11a620b446b886b0a7e2dbc13f8169208617fa055c4eb07920014296847f0eae0a1412180ab07fa2fcc01b460193a616222fcc17319ed16260118eab053a3b3a2b0c533000a14b401a8cab099a063c136c26d005e22fc2e6811e89b714cc2f585ed089a3072194c89d1146162444a42c7858e094a0a5c3fd0ac104e626d814b02721bb486d86d50e6208bc19445f7890a144a2fac007176209922f4c08f05da126216ac3c9011e0b5427582428bcb14c466483d5080a02322f1c4830c0a3f7448645df879214cc002852d17fe17bc06883890c1218141a5824d01a6177603e82ca82db419c0b6435b86b6241c00b8810864f2fc419345d18b5603822e2c023053a3b922e1cbf5177d16fe56281cb190d16f64f988f68307060c0e8819712f216ee48680c511b516e62968557000a00d40c78173099a338a2d3c1bd037635d22d2c5d71ea500be002852d0aba00bc15a45a18a5a11a22cfc5d71d69165e46388cb065e23122c9c8c9119a0d444624591921625143128942869b0f24002852d06960d3423d870a8b1b047c46d4145800a14b429881448b0b0dbc34e8a788afb0b9c0f34579827e090a1bec37d07a60d722bbc3fb12ed0cc61ea83308ac3102c046454f8e32039a2a1c08300690fbe00683ee839f073c819444f83b6318a158c44f05610ce629d800f0671150601186e48a570f0473b45238b562934070451f95c22824045820b225114763fb8ba7024d145e83b83cf226914468268da709fe05fc7ac45098ada2c42283cb11149606645544503876a450c2c344ff82ee369a27ccdeb03b63d1a276cc7d03b63332228c35d06c2114438544e18e2e1c4435b8747204a0144199801902c103be13f80ee89ab0d2c33e8348866b108c19a44d18ace06f434c44c5983629aa25ec1d11411011e0238a56897710ec52941b3879e1c4c0d944b58ada095414e851e895f127c08d44a98d021a0c2dd44a1a0b2464a238c1bb14cd00ae444800880430084015882f0011106623a846b149d104e20280b687e70ecc544869f0f510e0e02081db0f750dfe0df8418839f007400183c320a20e5c0e783ab13062b241be83db07b246bc12141cf803a263c1d381ce828b0e5c1e1814522bd0cc61ee824280bf0dfc00e800306ba13fc4bf824321460eaa00ec3310a72017c3ba83f3003a017c783401d803a11c41e6917d00be0fcc1c184a91b910fce1c1805f07e6158c3a843f3803a12bc1c1805f066214ec3c987ab07e60bf411a859922fa11c46ea83cd16790fce257838300be0fcc00e838300be0cc429d8f3b1df245f423884a11ba90fce814901704460a5c3ce876f084a2ddc1f985bf082619247a2401d80be00748f844af80be38e4198805f003a38cc29c8e35070638b48be8471079a39846d044a99cc23bb224ec17b157d0fce2958235084a2a7461b8c428707017c00e8f1f070645f46e8438380be28548578f3280bf0e0c02f801d1caa0e0c198801d00be3e5c2b381bd0a761bd47cd438380be3f8c02f83310a7614e425483831cae3e8c671849d15f9) (q (ReplayFast.packedGroup 6 0x1f7a05ec6c5118223cc41888f1120a203c47f83f504ee0b4c154858b20f5005e002803511b22374417880d002e0962055c09f004203441418023061e053405485330bde19dc20e82891c523ad47758e9504620a7446d409f813e08345fa82650156001401c80210a66001c29680bd018e046c136814104be03442ae845f0bd5031e01080ab013e09945fa820d017a001401c835f00460f24299852d07460cc41a491690c12181465680d3137e222c83688dc817b02a4002803906be008c1e48533000e13341ff8083017a090c08a812922d2034430484830c0a08fc03e88dd01d220ba04fc0ab00e2001401c802106be0f24299809f07fe020c0788357105222344338419026204e42f785f3018e177c4bb413980422264448835f160e3b5c1b78ecc81e30084055809f0106053c04283ff00e2001401c835f004614b42ae81c501e20f5c0ec823b073e29bc138846b17b63b3475a8eeb1d2a10fc128829d02ee2244444886706da074c21c81390a02124420f904683b3226441e801b123d03c66558ca501e20e7a0e2c3c90a6617cc304897681e3329412c8cb5111a230447d886f088a09ec0ec8b8107bd027e0558005007200841e680230a6614b4266809f0aba156c078808903a2466c1368ca7196e17cc2478cb1053a18b465a40f187fa008c1e485330282050c53b80f0813f13340558071000a00e401080230a6607e40e280890282027c53b85f2813f133436280050072008c12c8a4d111a2304479890510622e1c0fa827b07ea19fc170809f04c60c2c15382a5053223c20e2c00500720084011853323361f9c2f9825908ea32b2055c005007202ac2668023194e32dc6528ad318ed03c612185f30c1e09640698364819f13340028039192e32941a38c76818f0344299850b09e202a430e820d0be502ae010835f00460ffc05d831106320a941f080a9800e1394279811a8043008c1e48533000a14b427580ab004202a4121847d08fe11e42ae8039018e02ec1ce831904222ee42e6865d06ae18e2063c0ab004200141e484eb0152090c23f80390a5a11f42ae84cd018e1f9c65681850046033c63d8cdd01bb01047d340cf83b631da063c4cd000a00e4296855d08c102a628d80a88043033c01040a9879213ac12183d308b101ee27d8af8804302ac296800509d6008c1e480070042090c1fe83f907fe00d40c7827d0aae01ac068818b06220c640a382a50a890086063847908fa146c01080ab0a5a00144dc84eb0792001c06e80eb0026093401a812d0a7e155c054807b0e76051c186823f01e22f441d18a2b00dd03c629685330b9a474402d845d097e0d3c07880c5830625e446580c5117d03c6791897911e623d404c83ed0e2901ee01184eb018e14b423e80dd01d6093433a83c9000a02ac28d80350152010c0c3853f025a004c23c8021137214cc0c481c5061a08fc2e6865d00f647441658fdd055d01ee23c847d08c6001c08b8345074628340f9807b013203c20e2c007000a07bc4c282bf022e0e8c0374189800e045417c826e81bb146c01080ab000a13ac003830f063e0c5c0a681470236045457880dd017604841d1806a82d323144168017101503761e48317004611e4296847d0a660a242e6865d000e053408a811b15e242b418f851b000a26e427580350312474402d90a507c2273416584951d6e13ec4848279043a23d2063c51b015613ac22483e0804305c4055852d000a26e4275843b079a008c1e48533000e092c2e18a5b04ca2fd42f3820d0506046c08a85d303160634009853f0aae0ff412182b1135a118c23f83a3006a474418185c7189e12fc0b6811f11ba008447588df07da09fc39f40ab800e0014063826517ea179c10680ab01ba0a0c0c5825f0a861e2c2b040dd818e09942f38bf5015613ac1e480dd0486052c140852104bd052e002803904590376296855d000a00e41fe83ff02e6133465640c789d60f240028169018e05a413580dd03a213ac01183c90a66001c00281c502960fac12185ed08fe29dc2a1878b1c6e1586186854595e6046a0e2c169038a13ac1e4852d0a8a090c23e847f0aae09322a2c169038a001428d83ff228d05a61e4816908fa0cc223ac8f3111a151447f416984d6071406e81d10a6614b42f680eb0aba05a422fc45f08c305cc656445f8046052c852831114ed106e5c3802319a630fc68241698a5a0714075855d02d209ac00289b9079213341ff82b106ae181c44843d7966a20c2167c2c7047d09be09481ee83e720ec03381f284d714c4614845c838b13ac1e48007000a0c3c18b80d1029a0714137826b048611fc2a1878b22a1071620d80d102d207144218831029a20cc18780dd03a213ac01183c90a6614b433b826b108e090c2eb847910760b3c144882f0b9a08742db8fae859f14b42ae839f10520b3c66d412b9262223c4468f23025509ae275851b07ae117a0e2c26b083605a427581c488370344187826f804614cc53b85ec838b0714068852d0aba0c3c011867704de09641ab888c84df0344296855d029a133459a808306ae219c447889f1146175c14d41c581a214b42ae830f0a663a6423085ed038a106c59a826f113d07160e28b8711191186187802314ed09be01186770b3e228a135c169029a034418780dd03a213ac01183c90a6614b40c782890a7e155c0a58a770486) (ReplayFast.packedGroup 6 0x1072010c3c9002e0fec4bb831d00e610740688551048602a4279802309ca1dac5868045004201d447f89051182162c26b843708863b2203ac0a909e6008c272876b0bb6235c0b383d9047501ce0228021002e0f241b18023013e03441c48b0d09ca13cc054876b00e601d48ee88cf072210348688ec2813f011400b809f1d4a3a5403a8179072a3b5a04fc045002e0fec1e480230486139427980a90ed60a5c04f80731d4a3ad47758e95105a234c2b6817908ee408c0bb80a6813f0f2400b83fb026101d67528e9502ee32d2022c01707920c7404f888d00ea011420e80aa808b0fec01183c909e225dc0228676815701cc061409f80420f2400b831d0046027c087919b0156030e01180c2821f008c0038005005601d446985d901873a942848eea813f00841e48017063a027c2788073015710742ed80751145027e010801707f60f2418e80230712090c039841d0bb219dc022889e80e7043c7524045861e0c440224021802e0f2418e80230a6600844ad84f1071202aa022c18b072a0632010c3c9002e0c7447d80230a66198c2f98021008a2264039841d01a20e242a884f3015225543b588cd02ce1c92039c3c9002e0c740228899004214cc33185f300e6254c0118007023227fc50e88e5057a0b0445a895902b6188c7a24045804214cc1e48017063a198c2f9804500ea1074039407581a2469a039c9530a66198c2f9802300e6243c3148eea80e7254c26985330cc617cc47d82dd004604143b5887b1d4a04d446681dd0cd901161fd80230792001c08c8a1d022e053418c84f3031606341ca8242804314cc1e48017063a198c2f988fb07f613941c48243083a1224240883d128e008442e80c31cbe2d0472740218a66198c2f9810d020e243c43d829b1d69005e0108017013e04e41478565029e01140a48a6302a201cc40d892f116a0fc402689ef0226043443d885d14ca12cc09b807100ea1052039ca630a6617cc147856506be01cc4828939104622f4026864a80e7298c29985f3051e159403985db13de04342fe407389b219fc29888f311ea22a423383ed183e01cc42941518272005c14781508293005c09c828f0292054607e814f002e04e41478565013e0084231848b090a10741d185130062247c40d895b12ae251c472895307ea054433f846f0946134c1d44149808a005c09c8531148201ce08683ae808b005c09c828f0aca0014039804506aa01aa039c0a9029e005c09c828f0aca027c01083c90a66001429683f90486118c2458485083a0e8c1a585130062254c2e6891f1036256c487894717560fd43e24045813e14cc010814f0be6005c09c828f0aca0d7c002852d069201cc0c4814903260114409880f065e176c7614193847624144948a6f065e3b0a022c3d1008a064c483404582a20f441f884ab0cfe136435687fd0a6617cc0c988f307360a74022419389b219fc568875907e214cc2f9832f0326107476141938f1e0a4c009853f06f5052604f85330042053c2f980a9002e0f2447a89390bb600c4121833102920c144634189802e04e4147809f031243b44a84189829e005c09c828f031243b447c418980e600840a7801702720a3c2ed803101f901162ed80231af63ec40228fa680e7027c2998021029e17cc00b8139051e159447d895b121e01cc40d891f07ea24bc296800506920f44255832f03120d5445a41898cfe0544011804d03fa0aac6c28d5f1b0e199c127414f802e027c0108533028b099429285ea8273027c010801701d203ec0108017013e03a41e48005006e0ffc098c2430152053407e40e98a660014296848b090a15742f5834b04ca1074018889912ae247c4a385130a8e17344728f2f05b239e204fc017004213c405e82f1013e122c27880230a6602aa04fc01709e2027c05e830f079200141218b6b01fd031e142825e813f13c400b802100460f2404f8977091619e427880230a660bc4055c5ef0ce9027e00b828f0a3603f200bc0c7002e13c417580bc802f031c04f80ab002e08540c583c9000e03a427284f3022e0afc098878b0e1104c607484f309ca001c08b8017013e14c40c9911481d3031c1068533004217cc14b80ab013e005c10a818d07fe05c41e4824301d21cec078841d1dba3a546e2804109a103a6063820d0a6600842f982970156027c00b8215031a062c01180050f16150c078841d1dd63a546a3803f0ada1c12063c0ab013e005c10a818d03160ffc01083c9000a14b40548243018e04c413280e90272150c22b80f182620994002852d0906183c1a580d301e104e60548215028e44540f28188826314cc61840e9861a031c1e4801707fe02a412180ab013e08540c6818b0042008c299852d04ca03a40968557091a0be40a08c33028a197c810843481d3099418680c70792005c1ff80a9048602ac04f8215031a00841af80050a5a120c307834b048203a4042909101e30b2c7ee8181128e23e42ed895081d302a417c814107c1031e1e4801707fe02a4121802106be008c4e480bd05e2177c33a40bd804619e200bc0ab013e00840118533000a00d40c5831106322fd415280a9232a02ac04f8005006a062c188802306320a940548bf5042e07c40c7853f097200bc0108677017a2ee400b40bd800a00d400380bd04b205a41ad8005006a096436282a90b1e24a448f89230b16))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec13385cf0242125402640f7879200bc245803709d6090c1ff83f901a2001430d806b08820402054c52d0ab6224432a80da810b0f24017848b006e14c4086868c806f00bc24583c9006e090c02cc0a900b20afc0414037810a00bc2458023079214cc002852d07fa0fe41ff8349006e03dc181835500d61d94384807b057e048402686dd0929013640688a7009a237a090c0231aa635d44fb8d350462236a07bc017010a00141fc83ff00d200dc1fe802f00460f2400381c9009e03bc32f865b061a0c6416085c10522045408c8385027603542198bf102a612dc15c857509862342077c1c9004601ec69a89171aa6366c055c2310ada43143cd40858afe00ba041c017000e04fc272811680e704bc09d89b71a45016600b8023000e04fc05480e705ca0a92025c0b101b604dc64383751121011e002852d0696001c462802b0b2e41ca017c073009600bc23f835f008d00be042802f0432012c28d8073000a020c01c81230096005c041800500e600e4042802f0432008c1e48533000e14b40c6812d0a7e016409e813b14ee07bc88a81290156039423c82c7068a173432d80eb00cf019c03a88e281d705ac6d881db1c9902ae2998a5b0bd60c1a02cc02f002e00140398083007204b40b8804b17960f341e48533000e14b407180e1087626e423c844d0496476c7f9830d022a08fc2e6870900b212fc27e816d023d020e0178085009601cc00b8007073a020c50c83a101c211e405080ab0261028614180ea805f012c0398023079214cc002852d01ee11fc23c80350142063c01780eb0a7e40fc18b814d0b9a197409084fd137e01d40b481830bf5028600b804b01ee113401180850a1619d4039800508fe00d422584790a5a26e421d8463079a157426687e702620b1c0508511026a03bc65f9137199504d66698cf71396106c50240ef970e008c8368179124a24a466e8cdb0bae1a2a050c4cd0a5a157400280351122227c41488071112228c52a8b8d01de0fd40fb82e10dae2b5c35580a1008607044f58886826314b42ae853303d903de025850b0a3601cc00b835f008e030e1d083e0814f14b42ae85330bd60d7c01180a719a634146718cf71a060a7481540a7830a13b40538c7903b632e2053c52d0aba0d7c01180a720da05e45af8906814f226444f88291116228c19d82330baa03da023c04b00e6005c1e68533000a14b407984850bee132c1a585cd0aba02b444f889711162c9c7af811f0b6e26fc16c8a37008e399a042c04b00e614cc002852d0aae029c0b98085006e04c41af80c3090a17dc1a585cd015a225c4458a37164d030e098808500e6005c1e683a101c604bc061413180e600140538085006e05cc29685570096005c011847f089a16e42668d0513961a2a042c04b002e008c0038085026211fc226852282630214025850b002e008c0038131151e29340734131804614cc8b440858096005c2998085089a17aa042c073014e05cc29685570096005c0118007000a04c40418085143204d401c83a101c210ec4dc824b026e44ac32a832b1a0a1784681413781b633fc7de838f1f9d04d60b9852d0aae14cc07984850bee02b42e688972256326a098c04b0a16146c039813108fe2bda098c01700e6012c05380ed0a16146c0038b33062209841f0844b01c903b628d831f01ea2cca053c52d00e6155c025850b0a36005c003818f01e62f2c126828301da0382025c073002e0f3401183c90a660014296804b025e04f409d813f04860ff41fc83ff0692030c06b80d506be19e42f7841d021e0a3c00b852d00e60f24025813f04860ff42ab83cd025e04ec1ff80c3000a0fe41a480d706be14cc06a85ef027a008c33c841d021e1d0c053818d041e013c6cc8d931b3a349c2588d58821f14b42ab800502e600dc7978f751f7e3f446818177071d030e29685570046001401a85b9031e05cc2668cd31a0a320c109856d053a2c12025c3c9000e0014025831f062e053405481150236090c11e83ff17221c22025c073002e0f2400380050a5a012c054811504860ff41ff8557014e00dc0808005006e05cc2968557000e046c247802301c603842dc84cd0876092c81d8d04814f01cc00b83c901d6063412683190e861c22025c073002e008c1e480070a5a029c275824307fa0fe41ff855701860384025818d01b30c4418c82a48097001402540c38a5a155c011800501b20b9401a82a5031e0afc15e868f02e613340278c72814f005c0118533000e029c0734073802e0f242998007063a0fec0398977048617ac09f860b015101ce00b80070a92120403980ab85020b3a04fc02305760a92039c3c9063a001c00b854909120e84071813d013e008c2998073029a029e8b48ff2813f008c299919b215a17ac13040738a5a120429985cd002e0f2418e848901c604f4003854904960e840118a770bd646c418b865d00430084039807580ce14542da894c80e714cc2f5852d0b9a01d4022807303f6233203ac5330bd614b42e6890f032220cc2dd8e8080e7065c0398f5103b637d2039c023053a3d0c5878e82808b008c7d7829d1fd1008647288db11c622fc14f88ef11da019c16984ad0559005e01183c90a66005c18e802104ca0834054838922d100861e48017063a14cc01085f30bde13c41c44021802e0f2418e802300e6008428584870cea) (ReplayFast.packedGroup 6 0x19c05b812b068a005c298826517ea052c60e80a1011e00d405cc3ad00b602e2095c24b0876008c741903b1cb902de03289ad003614b429985c701a6019c00380e11c4e006c03289ad000e038429685330b8e034c0338345021a030c05b8123853a3aca090c29d1ea1030e2dd8832816f008c77440758a6617b429685c701a6008c03a8f231202240c478890511b216d43128e8280eb14b429985c7004639347208e51053a27d2032c01b0a66038c03280b7018617bc090841d00ea38a46a38eb51d2a0a5c01f82310d35048629985ef0046001c54b84e7022a19e41868a84818714cc003820d04ca04542f580c3150902de00d806501c614cc00380050a5a02dc106826517ea04542f5918102520bc422981ef050603de2ae803906ae03be069801706c2222c5c2811e816f006c03280e3002e0d841e48533000e17bc05b8115029a2a5c026841d04863b347148eb51d2a1204118910f206902de29985ef00360194071801706c2008c296810d025201d427384530cf20c3c11f85c9016e16242c640b7802e16f481a8fbb04423e445764097802e0d840f540758a6617bc071801706c2006c01183c9009a10741218ecd1dd63ad4240829d0b22241c1a8890e80cb038c00b85330a5a171c069809700ca17bc05b8075083a06047738cb31606238a03ac0d3002e008c29884e715d60eb4659808f00b60b2c0e5902d1f75019629685330b8e034c00380170a6208341328bf5022a17ac09482f103de0eb4032805b011642b40e584fd00ea40b46ea409781c614cc0038097041a099408a85eb15e2030e17884da812f038c01185330bde02dc578810d061a0b2404b40b78a6617bc0698007022a07fc54b841c812f025c39a841c814f138c5594099802e02dc883808e812f008c7758eb51d2a351c14e81bb1155020e299847f12fa17ba03ec89711220cbc449401b804601f400d867909ea139c04b401b80fa030c00d801700460f2429980ef014e17b40908123087613bc1a6824308f611fc1ae812b027607a404180991f2637fc7dc8fcb1f920a740d940998a66006c05385ed02460f2407784ef048611fc03e812108f604ac09d81e90046030c041809901bb384c06e8fe6813314cc00d80a70bda048c21d80ef09de048400b83c9048611ec1ae807d08fe04ac09d81e90186020c04c8ac501ee07742cb40f782460f2407784ef0486006c23d85a10b4502660118f871ed6379c2b48f7e8107008c0418279013203dc12a829d23823e0204cc017004623dc4188901120a23e447983e701321a0c26e815d0606214a095c01709de14cc2f6845a82470134053801b083a048429983c90a5a090c091812b0b9a0f2401182c70cbd04ae01183c90cba141416681fe8247008c1e480730cb50486053801b01de04ac20e80230e3e14cc2f6804d002e0d841e480070486120424280e501da3b3481a8eb515da08c474a40ed802e0d8446c85bd1ce23e741188f24814f03bc03e80c30036008c1e48533000a092c091831705060a1414081210cba105c09585eb04ca04fc09d81e9048610ac2318481007203b426680a6825713bc26041238a66098412f80df0bd5048601183c90a6614b418b82810b9a197207bc9150bae2462077c023000e01f406183030229030e0118496812f008c003811702360b341524085800e139c175811a8107235c46985d7118101f61e48023061a197a039c5330a5a12148404069827e008c00382a504c2046c27180e680370f24011801b0cbd01661598dae809b005c2988410806f005c1ae82590b7a32aa017c0170286022a00dc01b0b820a3406883c9000e0b341608115023213a4121848708fa122c302860f068a473c8d8824d031e04aa00dc0230792196a00bc02307920164041801b005e090c00b865a805f01cc0268037000a0164017801b051a034401183c907f20ffc0348035009e196c32f85c106320d140c584cd18cd005e0178017000e11f430291ce8037006c039c0590106013401b802f002e0f240e48069048611f41af80c280d3016400283f90ae1006e03480590106013401b802f01a2005c1e480070486118c23e848306be038c07291b10c121814126818f00fa034c46e882f114e23b442888e311160d1413d801b056e12b404b406980b2013401b802f01a2005c1e68023000e00141fe83f907fe01ac01a804f00f6091c6cd89f71aca09cc2b680730316038c07083110bce476a02cc069009a00dc00283c900b213ac017847d04860ffc01a83f907fa0344296831902520b24166818b00f6156c0268037000a0ffc01a818f099a09cc66a8cc302f233f2034c04d006e00141e4805909d600bc23e824307fe00d41fc83fd0a5a26e406880230a661c2411f806b04fa156c30f8431153501660268037005e034400b83c9000e14c41af80e301ca04fc08391b11602090c30484830c0a0164126807d04822394473840d11c50166002804d005e0f2400b803701c604fc08385311602090c24180d1000e03948d886050c1204141d0835f063204a416482c517e2302401a807d09f9013601783c9063a01641c44037802e00dc06b8007009a045c08a83c9005e122c275824307f20ffc50f82ff009e00141e484eb04860fe41ff806907fa03ba026c3c9005e122c01b84eb04860ffc1fc83fd0a660014296808501ee04a416482cd058a)) (q (ReplayFast.packedGroup 6 0x90c01dc13f0a9d00c60178533002e0d84010801b079214b4018831106320c7c0348243091600de2fb84cb0aba171c0264031800a14b41a5802d00422d9405d857f0a5a157400b802f06c200b4010802303d24294151810f149a035420e402f8792008423f80a6805b008400b80230792001c016847f048613bc271808f0ed6046a016c0210792001c01884890486050c017802d0a9e03ea018c021002e0f2400380370062122c12181430236023c273803b13c2149201dc0170a6617a42f94031806e008400b83c90a66001c01885ef0bd60a14178825f14a204ec504879509ce045401d8243025203cc04c4031802e02040188141011d00c604082ed05ea00c2040c037004201d40188285236217d2018c41d006101d60118007149a19dc273811a8063006c5298075006e0084299852d0062243c4ab80811fe2171c4a385b3008902064ab85330a5a172405b403194a600841e48031014d01d600b836112862564493890300ea259a01bc065006d01d61a885d91d9900de01b814d0042005c01183c9011e023417481430aca090c03a8083149901d60a685330bd63fcc52980e880cb00e400b82e706361262026c0ad01dd00de01083c90916026c12140218036005c1e48005004203440328075006e0fac01c818b031a15540e6804d0f16026c530824308fa120c3078a310c120e8486483cb1fe601ec24a859b1fc901360108017079214c402680a1076101360408017004200dc1f58075016a034401c818d00ca0f2417582e9009a2b1407182430c1e3b82040c075004200dc00b83eb0a6202d401182a5057e020408983b08103005c0118533000e038c08b820d176617cc5628ee31dca3a8475884b51b8100e601180d8806f01d4032802101a2006c00b83c9000a14b4040835d00720134121847d09060d2c05480af01c6023c10680370c0a182486485dc815f02a4002803900460b9c3b5809f021a02e2054c0050072008c082811313fe02e201bc00700420f24026824308fa01d40688ff301ca00140408039002e00dc26681d907ae02ec5dc81a48137005c0a1830881030f24061802080eb005c29883b100ca0084068801b002e0f240508075020e13a412184870906020427b91b10c0a1824069824d031e02e2040c075020e001401083c909d2090c241848700ca006c05490910102167404d8035099a02ba054c02100ca0f2403a810709d2090c0028483090e034400b80230152093401c860f0c120fac0698a4d068a2b1473e40a98036008403283c9014201d408384e90486005c2988483075a0014243852d06960344054818b097208548c840a9800a120c243852d0696005c1b080230172034c5dc86050c1e43c45268ac5015204dc06d83e90b8a223a05cc5330a5a173c1a280af01de39340bb8e3a815f14cc29685cf068a327203ac3c90042028407180d100ea001c08a8017004614c424c808f009a090c33c848701e20eb4126818f019e016c2094075800e045403a804d002e022c1e48021000a14b42988243090e120c1a580af075901d61e480210142038c032802300ea139c1218675000a121c29684830696008c30285e302463ba203ac1e900e9028627182c280eb0c440038115002e14c403a80b9039501d600b8531062200841e483ad0936090c243847d01c603c46e090f11589019601085b100ca01d401080a10b62034c00d88ed018a238c21080eb0c9239642d880d3018a238c21080df01d7034c0688023000a14b47358e510696121c326861f111630440bb8ca081bf30e4062c0231c7e44f471740a18042001403a801b079214b405080df018a38c206fc3c9000a14b41198e53018b0d2c061c487014f013412140a18b62008c00b85310842253c0508a250ada1312050c0231c7e15b4050848f208101d62d880210036008c0698065084a253c471823504723c34324849480cb0f24114402180360f2429980050a5a019403a824b05de0084106826504be0c5c14182810b9203140a18243014e037c03340a788c614b429985c90ba6001406180a701bf11e424080f68187008c72e8e4d1d0638ec14e89151066223c0bb87b0814f0f241a280c30e12029c0028744814f037c05380231d661e8c14e8d1281bf008c784829d1e850316132853314b62b342f540a7804604847c240218046019403a82ef027e14cc06f80210cf217aa010c3c900ca04fc121807501be04ec125801b002e008c29980050a5a293418391b103d20c7c0a682810b920084240855d007203bc8528ac501b501d6032801b002e0f24003853100ea04fc09d80e5048610ec23c844d08960d340f480a7020e0ec2053c52d0a66171c0698067068a27e47378e3b1cba399c740824901d501d6032801b079214cc29680a1020e13a412180a70b9201d45ff8067068a389a03ac0a70792019405084e90486041c089801b0046293406289ad068a01d2062c52d0a66172420e81ff0902025a05bc8e50b6a0112053c3c900ca028427482430036005c01185330a62034c129842b082e26b45ff8a4d083a28fc76140a1802e2d52032c0170a620ec400d8017079214cc002852d0a62123c03284e3135a029c12185c706ba034c03380b702560d1408680a1089a0eb459880c505da476c01c8130818b034c06240a18a5a14cc00d8065135a171c069848f000a0f2405384e30486) (q (ReplayFast.packedGroup 6 0x6f45fc4075852e415a039cadf22ad01c62a4839880d70a747fe406984960d02033c1bd00cb1e6c35290c080bb05e4588405b9496409453a4005800a073a027c0050a3d01360028a06809700143944047800a4192022c005021500ee0029082807300148cf4037800a2f3a01ac00515f500c600286f2805f0014570402d800a40ca004c005001100ae3d581088047110c28e4021800a16a430186f31cc6172c187828305120ddc2f681110c5e19e200dcc17154a29e200bc0050d2100560f08472800f18241ca8556800b00bc00d80170a5a14c4002804b000e2d442ad40078096001401d853f00360ad4003840900b5001e01688d1002a006c286801700460114405808d028e19e443581cb158a2adc46b40058036005c2988b29031e00b400a801b0a36143400b8023000e0014010803101b600ac4038895113a07a4032904900e2022c0a0888f11460c6c51182d7063e2fd444380ff111a15341558829112609c42008301099a24846734031831e00b400d850d002e008c0038005006200ac8248328806300840c780150036146c2868017004614cc09280350636412418f8bf501fe00c4200835d099a32b40b982d10c3900d600a80170ab22b12016c01b03a217940e8802d006a013401b8039008e00ec00a801b0a1a005c027805b039601140a3405b803614b4205821505aa155a027c01b0a5a156c20584cc809b00540f084a68097005c2a9801a8077005400d851b01fe1e3c1478194806b005c00d853116520084016852d00360e4c2ab8017039a074400a851b0a1a008c002803500762b140f082050cea19e40608603061a1eb402e90348077005c0e8801b04f20054286803903961cec2e28017121601e44084039802a129a016c02d005f005400d851b000a00c42008405181600d2016c01b002e14c45a881d1005e00b40c780150036146c28680170062101426680ff0f1e0c3c0a382a2805b063c00a801b0a3614340118533000e001429684070816100c266834901fe1e3c187814d050a051c33c811b0bda00b4343803a805f00bc01bccb1002b005c298801b16520052017c1e1036d005600d80170a622ed400a4021802e14c45da801a802b00bc010801b002e14c43ca81e9158a005401b8b51000a14b401a827d0ab500de0f48017000e00140238035031e036c2668807112a00ac03c8c86802b005c3ca81e9005e2b14010801b0046001400a80370072063c01a840100d6054c027830300f638347998f771fb206ec397403983d2008c002852d008e00d42ab8c8719ae339c68780d103b60a740c580391185011e191801a808b006c002830f0622062c5ea818c805f006c28680230cf20bdc0174037802e1e540f48ac5006e37cc0118e151ba638346248dae806f005c3ca81e9158a008402281db006d01160f4801b000a05a44058401012601ac0a94015802e1e540f48021003614340118005008a133400a840100d60b8c0e5813d0cf22b142bd81bb01260a8440540458042006c3db80170f2a07a4022813d005e16fa022c1e90036143400b80230cf22b146438cd7198a339c687829d03b6230c5a2809f117d00564158809002a221a017c0210046001c2e880e28043011400b8021003600c4202808b0a360f242288403080214340f481cb1322072417188b110d2229445688b709be02c41b4802e808b0ef400d403b802e022c296800506920d74092804700fa02c2018c017077500be1028e04805b005c0e5808b06c2001c002812500562e14102804a8043006c28d8021052a008406b80d50a66262409d80d501ae00845b2813d03ca008c526802d005e00da016c02d005e00c40ed88d709922302018cd0d14363cf2017c017003614c4018402d802e006c2988031190e384c6e98df302ee09544464021802e035c1b0813d01aa04ec00d85330a5a00842f9802d03ca00bc20e829305f60e4c562855b02e200dc01d8e051be609542de403b802e0d8401d8f211cda1acc7cc403b802e076c2c9403780463d3c7258de31dee3e040208231239500be00b801b0a6200bc018cb29158900be01180dc805b14cc2f9801b002e008c23281e9158a00b4149841d01b900b600d80b3000a061c85540218036143405e401b8792001c010802f006200dc00d80e701e615e200dc037002e00bc1b0802d0042008c1e48533000e001429685310a4a17bc00d804d159a00ec1218677090a12240398045061a0bac289834b0b3604541d6811f0e122cc402d85bd097e072c12a8db68077142c7fc803a809b00bc01b80210a4a0f2420e80a7008b00bc2998037004214942f78485091201cc2898096803700bc2998037004214942f7802d0036008c002852d215a0c9c07e90ed0b92142c244806715d603a41a5841d016a03b404a8fae8077008c003808509ce430a01bc02f004214cc01b8145079200c401080f3014d00de010828500620f2400382f104be03cc06a824309ce046c08b8039048900c601780210a6600c401b878f0bd617bc17880c6806f00c4017802104ba040401785330076005c1b08021003614b42458489006d00ee017803104ba2d1c0104031805e00841e4800700621214121803b0d9100c6010803101f214b4299801b004200c43c785c704ca00bc187814d05160a3c03a8067083a34447a0804513d23e0a018c02f000e00841e480310912) (ReplayFast.packedGroup 6 0x2da470e405786ce127c02683b3062a0f340148aa3002e329c6578cb10ace06f404381dd20d21a94862816f043a06b201bc36707860ecc18a83cd00ae02bc2b7911900b200dc6df8dbd0ace282c29380bd016d00de0208037229a3b6202ccdb700fa3aba02bc367077e0f0c01a80bf00ae01640bb83831bf6159c283914c80b331fc03e8cf080af0c541e6836707662a8c1a7849f07c2020427980410236321c64282970ac63fdc0ee9052804f00041b383c3093e0c5401383db009a3ae41b3849f009a0c541ed8029002e32ac0428ec8809b00bc030804a804f00041b383c3004e02bc1b383c307660c541e6856f0052005c026854100ae05dc02c8ae51c4238946cf8e611c4501660bb83831b6d015e02b8c77191a32b4020849280af31f46718c5b19cd0136026817707060262026c9bd009a43147ee9018809b31f46748c9300823e7a013c00106ce0f0c18a83cd093e010c01a8059031e009c0568511132a00bc0f48aaf0162118c031805700c229145238a431332280434281b9037a0fdc3d380cf1bf5009e02c80bf006a0d9c1d9849f062a01344ca802f089607a4557806300ae018410d8119004e03d4072824b050e01d43a087471fde095c62b8a03190d013602681770706380c03c8e0080eb0ccc19b8363082e123202cc035007a01340bb80a107063812026cc8121aa33e201ecc5d132900de2b58b9b079e06f42b581dd00822e6c0678a1507061a4c800903703720b6c3d981750d722cf4099855e8003000401b8367093e00f41e0804d1a7200fc34f87171d223a3c0df8be8807b000401b8367093e0c541ea803d00f634e201ec3d5007e0f2c263804b1d1e40c47484037807a00042b7805900ea34640ed8315079a352c6a98b7f1ab216b401b8d51133a355203ac001007e02ec02c8315079a127c00081db007e1a7c34b87170d76161c2af91d51d1e024c02980dd198900f601e8001062a127c1ed8d4f1e4200fc0ee8e8b00ea294201ec00100b20c5424f83cd007a34646a78d550082020a01ec03f000200f40598dd2807b000402c81db007e0c541e6849f007a1c5c2c38f331e3e020e06d805280b3000418a849f06ce0f341d980591b96374c6d0842301a10166067812f150e00a4891405383b6415c3cb80ce8003000402c831506ce127c1d983c10106013402940878ace1e6a029c3cd0ade014c04385ad006e350c0de8d4512f63502043cd3b010e159c29380bd1a8d021e6cc8d9503ba2dfa029c3cd0ade06ec01f90090d3e110c37e8717188a2fa476980531dc5020e0008c150c1a020c6c68d711b1615ac3cd905916d234c2041cc15007e027a040c69f1406453468340598002127c1b38059010602fc0404083950e04ec040cd3d037600fc34f871717d23afa02cc05906ce0ecc18a83cd093e00040149119150e04ec04380811a82012486581d50dfe432c0ea80d3086a41840cc8aa6810306ec01f90610d3e108c38b8be91c4901661b38001062a0f6c1ea849f00b234fc03dcbfd00950166000831507b6016405a8fb680b30d9c1d98001062a0f6c0dd803f20c21a5c2118ffb17d239b2024c56f0a81000603d8001062a0f3402c80490082348c2b385071a2e05dc06e8c64809301248a68d2301063642024c56f0a7200ec8a6842f2011000618a800100f600fc1e6869f20121bf438b84430376035c6228be91c121a7c38b81bb17d2035c2b78e1300624174600400180f615bc18a849f079a000401f869f20121bf42218c4500923ad475680538a7200ea024c1bb017e037406a804880030c541e6849f037600046db8ea900520352000c1bb007e0d9c1d986970d6a014c08e869f0e2e1bf40008749062a0f3424f80bf01aa04646f5829702ca2d4c8608e5880f701640538367062a037c03d83d901b614ac1f780d91a2e01046a2808118d101ee6c5860d00f6348206fc36707660c5424f80df07b2036c06c8bd1023a06ec01f83430d2d03661b380d90629037e306803f01ae2e7c70240dd817e011a06bc03f037600f40ed87070e2e05bc0d5821d2019029e02c8315093e0f3405380db01ae34746bb85a700ed036e1b3831507b225fc1fc801d2095029e30680a681b30f64295897f18b1035e01f81bb01aa2e7c6f940d5807e00f40ed80cf0e2e04bc3f081aa818f06ec03b405980b2031c68f8041142e360a063c03f0376031c5cf8dfc818f06ec6848b9a80b3031c18a8367093e0f341d98029150e04bc06780591a2a108c69280d1a1320cda02cc0cf037600fc5cf8daf00b2108c37f40cf8082076c7398696818f031c6b784f9085215ac7c740c78ade00a40e4831506ce127c60183f90796169c2638119052e07a406384232032296450a8c26818f369400a8e5a80cb06fc03240c58ace3cca061c5871e6d030629380bda08a1d4c2218bd68177314c35040b79b8600c46e240af815e02dc75e40af9d7a02bc6dc40b583ba02d205cc3cf1cc1012663e80491be102de2b38ff4813340b4610809902c502d62b5842881670b8c5cf40af83b60f8a056cdf71f66113c7da409f973e027a054c00f0786457c1d7853904d20d22053cf9700f637b2050c1dd15cd027e8a68fd2813706ec84e4099a0b2406202dc56700b5025e0148016812b004400440858ad607745d0408382f20e0a040c177225d01f62b381bd173501ee2b38b9a80f3)))) (q (q (ReplayFast.packedGroup 6 0x3ffc020803f1ba63554026806480df00f478383151e7e0a740af8ef715a6374c504805303a205546aa406582be1e4a01ec021007a0192035c56b01b501960328e8880d315ac7428d391d2e077401f806a80cb15ac651836b2266385a030c13b21ca294a01ec021007a0d3c004809500ca0f340348367093e0efc0308bc907c101a6022806906d6455c577874b008240548ac8da080d3332c63c80af1975019618a80450ad63b0463c8da1009f0dac89940459dfe3c6c0578dca807b00840278053079a00f40278b27009a01142b5914100ca10ec65d89bf00d2294a022cb271dde3bfc78b8e311e3645040ee8235053a10ec05b821e807b0f541e6804f009a01140328cbb191e32e401e842303ba1a548a0824b097501962b58072808b0f341a78eef1dfe32f478d81dd053a161402286951e22092c03883e480a700bc09d808f0f2a0154052857d0229013e008802e809b0d9c24f804c808b01143748f18808b110c78c403d852e0a74528849f199500c601f90b6804f3c1401e8d4a8043008477b800102be14f46aa87510059008602780211dda00c42b5853b004e3bf42b7803b01823bea013c53b0b62188414e80451a920f0c013800f20a210b45b080af0876110c6e38efb235a0cc422a89de808b3bd42b5803f00c900c60108e2d00423bd47798eed009e00c477e83391a9200fc0df8ef507e60d9a018c56b053a1a2c8149017044608bc115856b0f361a9477a8be317c214ec01881df03ae442c395803d1a920e5c1b1812704b500f601f903080633bcc2b580ad133a06b46a483cd036a0f0c00789df008a01ba010c04f0002024c0108f3903ba000429d80ad1ab60f0c007839720a20d8c1c5841708561d345b08f45087616a430191690be100860278093007a0a7404981dd009e14ec018869500420954013839720a20e2c216842b0be20c742bb83c70f9e030a018c03f20ad0086027829d0126077469c80bf01ba1a5412a80af018634640188020807b3c140ee856b0a7602b46a5839720a20d8c1c584170e9a10ac7858053007a3722056c03f02b1024e00080931e6200042b580a10a7a05ec6ad8ccb006a3a5a049c34f01be0a740ee856b0126475401681551aa5024e1a780df03ba15ac04980ad01ba3a344ce853d079a34e480983c3040e1dc2056c1dd015a3a340598ca2815b02fc01681dd014214d401f80ac81270d3c06f829d009e14ec04980dd1d1a02e46d9409383ba024c6e78c7901670dbc2a5409383ba15ac1e7907101721c5c0498cc0809f013c77b80e31e0d013e059804f1dda3be47168ef50ad614e480e8ac3053a1dbc77e856f00762d6477d40e7807e0c92027c0b301ce00042b580e9009e14f46ad91ab0059013e0ee856b053a013c05f829d0ad6407429a803f005a34aa074c1dd000215ac7a1829d009e02fc82b803f005a355a073cf0503ba15ac29c8df91ffe1e6c35285871a96009c1cb83630716145c1a98dc9079a039a059c34f01be02cc77b80e39c720bf4000815f0e663cfa059c56b069e037c0598e2d1df23bd4779901d1bf22fbc2cc82970f56123c0718e8514a2371a059c56b069e037c00080b301d238fc7988f3917de02e480e848f1bae2f4c74b40e98ad60a7402780dd01d224c405040e9853a15ac80e40b38ad63d0c14e90af009e41a406e80b2809f385c80e8e9280630e2c018802f027600b419f804f16f60e9c59f8116807b16a41e781e306a600f43a7866314e5039e4d5805387ba17c2006c539001a0e44358805308d2182426a40c39df63cf40ee80c3005a3562061c03f0d3e1c5c06140e5879e43fa071c3cf1679037e06f80e30ace3bd2071c0df0002057a06fceed1e023c0c78381dd01be3bfc5a4913f0e0610ec74383cf0496294c6e440df81be0dbc2a58f0481bf32ec06e8e8681271d4c35e83530abe0d8c04983971aa1036e29e8d4c81b3441c3ca40d78f8e149a06acec11bd503467608d1c819f06ec0d840bd8b320dfa05dc4231ca102de1258a5281673cec796849d198d02b66a8817b18d5029e0538231015901b6083806c816308c472540af853a0052056c2351df1029e8dd8e2c813f080c4b8409b808245ea04cc2311b45020e6b7801719bd02066b8801719c101f60bc85070342069c837407b807e026a03ac00b0146455202bc07500ad01e601f8470809f04ec027407582ee141c0d381a1134d018e02c86a10d3e40340cf90f880b343140d440578d42299c0cd89a080a714dc1c8800d05bd00f630183c715b617b201bca5f1649009e29c838d072d0006000831506ce127c1e683b30786009c01b803d009a3a2401480171546328a01ec037069e009c0008367077e0f141e18315079a127c2b7803d1b963bfc0ed8b7f1e323a242d68035197a1614788803107c213c44ed403d804e00f40008037004e0d9c1d98315079a00d4029856715461e6c50a8c7880a737446618041062500de013800106ce127c18a803707b601347454037804e00041b383c3006e3a240138037007b0c541e6849f005236cc02080531d2100de000802706ce0f0c01a80371e1e372c7898cbd007a076c2b384ff162100de0138001017e00d41b383b3062a0f3424f80370ace149c3cd8747142a0ccc6e68c7906ea00f46e740379ba201040298f32804f00041b383c3093e009c01b804d00ae3aa475e808720b2) (ReplayFast.packedGroup 6 0x1c00a80410046378a00ac1bd0049001e0068007002a008e8c291b907b611241ae89ab1322102467583ab017a01b200ac015037a159c03b8ddb004600a46f28c55163e00e46f44029809237a46248da2804702746ef4015999e32442508b68800f45cc00b8007000a26540148ddb1eba02bc7b1400d802a008c006800f005d0096058900c803b06f403b801c801b00347b38f69037a01dc6ee804d1c8a31247b6400d804a00ac7bb8f5b0ad60032015c1bd00563d741b580a51c9500ae0de8045153e36b402d905902e2059411380a71c8e103c5248481070d009666a8dad1921008e74f8dad1c3100560038015003b368c6d68de0802b00547b4809b1ecd005600a90d51eed001e01a800b0012007405180250046404c04483dd07aa040c0ab917921ce001a011c0250016002400e80a30046079c186830f0282071c03a808b0ee202dc8f383dd000f001c4c8402580160024051802b0112040c0ab8025063e083c03a4025838e0c5c012402b8046079c1878025831a01d2011c31f041201d2006ce490f361b3c11884232016032c868400380561e6c82c8003001a02143ea80231be5003629e8003001a00a401280171d8231f2012c0d10007000c00680290056009429e807100c9003602e80d5001a000c025800b0189012e02e802b0096337a02ec003000a000c00d80cd00550036015800300ba003400d806b037602d45cd8dfc80d7003400d8ec11a3d0176001802b0a7a003400d8d8303ba409c02e8d7e801b00340358079001a01ac0bb805b1b0101ae29e8c70801b0034035807182ee311a035c53d00d63b04632406b98e600f61ed83808057000c015806f004a01aa015c02b000a01a2015c01100e1000e00180530f364164014802b0a7a3e5c0de8c3b010100ce0dd8b148057000c0108083005602541968ec100ae1a84039807d007a3692015c6a10a0e05c404b85270056002c0518b2b006600d41b18525220643443e3828b082e14ba015c6a100fa015c0158c92812f14f4350807d0a0e35cc0b88d2f0846434462f8363149235ea041c0030106010c2938747000241fc7c5809720fe324c67680b919d1025676080a88107000429e907f1afa35e405c8d2e807b149c82286a10846141c86891e302e20d8c01e8a49002e322a01ec017190500ae3c98fef0a4e411435084230a0e434461287f723c605c41b1852908760d4401e81dd183200ac1258a53195900f667f8a491a19008e0ed8b9b02b62c42006c07d0d41000e01e805314e2000c0508ce1001a00fc03e8d710b5e3e52006cf97037a2e7c7cc4003817e025400e800300fa008c06491b3001a3ab201ec03d019e015c29e8082814305dc05040cf808e00b4066c53d00ae31ba064c057194d00f601e8f00809705dc02540c5802e0f6c051808b017a040c0ab40a181423e62061c36306b902e62b680b9218e44c482d8c5f21a21b2c3c4843f087a12441f68369019212a43c18785212e1d8c1dc80cd0c9208dc7f5405f87b6017c00440bd87b6146404682f3144502e68638427155902de1df90b0815b005c67b4031853a00c202fc37d00bd00c62b3803080df01bc05680111ded02b600080ac8167004474840ad82be3b02054c53d1a390296118833480cf15b4033407f8ade02a200ac0410d261ae450a87b30eaa0f3c2b581e1002a03942ca829b00fd019e14e806680a3070c1da8050813b05fc1ba85270f36292c3a390590f0e447a049c3b50125025634f86cd0a4d024e02081e10179023e02081bb09c20eda039c0291bd501be0088dd280d7004471c406980223c52029c02100a501966978017192500ce051800b0065018601f80ce80a70044790404b80b63e32022c36f02f900962118024804f0df419e90bb0561009662091b8803f034c21a80a7154d004600f80110002371c02090311de9007e00f8c150021007e010801100023bc200dc447003a011a008c01102be01bc00d8021004a057c037801f053a00140358064803f001400f40259e023c9c7788ad31b99006e010801b004a011405780691b4100966eb8f1b234a38fa00fcdd71ab607840568f3880373c0479380af1b990046013801b07b6004402580bf005e28243ca820b003e00940f3401180360f6c008835d23720d8c21d80728023006c00880bf23323a22008c01b07b60024008805300973a248b78e168037057c0108f011e4e3bc48f8829d03ba006c00b80e71a9d006e7878f011d1638cc2118f27053a32fc025801b091e126c34a8f1d208e18ac12582270e5a191c088806080e738bc4b68efe80d3108c8b68c9e804f008403480bf23e2001401340698042011c039808f07b600141be8093004f01a4013409381b22822047cf011de20a740ee9057007e00b46a740739e4e00146ad803f20623ce2010c03d00520084891803c809700bc025801080ab0dac06b404b8276294402582bf00aa0a94173808880cb15ac057809d1ff900f601e8065018a1a8401f80171aa901c629e8d5480cb019401e8a17007e005c69c406f8d4201046e4406b808200fc68c406580ca00f400b806b1a9638bc21190f31e0901ae0048017142e010401f8d191a5604ec211806b1ab60a746a481dd0d2a092c52980e10876007c58b914080d70d9c24f8a8680cb008401e801700d500f601e8e91007a331403783cd00423c541b5915715de)) (q (ReplayFast.packedGroup 5 0x74403981bd1c9100ae6d68e42802b003c03f80390e8e01140008d5d1c82005c2118f8b1999003e0078013808a00b46ae400f8002003c0098d2d007e45347244013801e08c4052400f801e0f0c009806d1b5a007c29d8ba3000e3dea009c3c306ce392400581bd010e0a74033868b00721a94039804104961d4c0e8803516323862006c23100c500060008045001900060008013001600541d28f56802b0004009800b1c8a15bc0154013800200cc04c8ef0801b3584000c00d00a6015c0008cfb011233e2006c00d005e00040098003002a3c7402380a6802b0004030801500a50186793807b002e0272017c075005e3d5a006c02f0026005c05480030a7e30146038d611eae3bc4722803f084601843a3800d066d02a601780a900ea3d5a054c017005e00040538f0f1c66353c21190f31e3d029e0228d8f015634c2052c071004901d600b8e450846003404140618e2e1bf45a689c100c201d413a82a905a6284a044c1bd00060a74033868b010e022435280a382ce01ca050c0451ac90176022805d19b502766b08d8f002a362204dc065004641a486281a30e190216044802280eb06ec03a407f80063d1a02ec0171ad5011e03f80ac805f01fc023400d9ac20ed47b3400b801601146b6400b801a002c017400d9dfa00b47b18cdd00ba3db41b58085001a3e1a017c02f1d4d003602e800d1ea9017605d805c802f01fc00b402786b2009a016c07f0059002603f800881333d9c6248e44812f390c6d68f5a80ff02fc03f8e8500fe3a6474f8dad229501fe05980010006025c2b98e2b1c4a06f4043829d03ba01fa04bc231227a36b476f40958846017203fc6a500e5013635a80788067000c7a4401d807e007200fcf7d1d46007c7a88f851df239346248f78803f00cc01a81e9009a3d440f08f5f003d01360198f5101ba336477c80350082029c80880c71ee601fc6b440339df204ec05f8033009a35a2019c0791ff6018414b84ae803b0074019408b803a030202ac01d00a9018600e8060811300742834085803a049a041c01d14d5020600e87f680fb00748144079803a3fda03bc01d0b0501d600e81ae80e700740d64071837a2882036c01d2046292c3509025033a42fa035c01d2265013e00e804e80cb00743cd405f8082008a02ec01d18c1012e00e90d2808b00fc0114039803a149a01ac03500dd00ae211802a806b00743508dd901320162015c01d184900a600e8580800700740014025803a2b2a011c6a1003b159c2b5898100023dda00ac07d1f4d001e00680071eee33d40118de0800f0034003800f003a0054020805f1bc500760068007001e017c00e4007801a) (q (ReplayFast.packedGroup 4 0x1404280030002001403286a50e46008c04d8059044a056c051400380060016002800180a6001c004806f00020c8401391b88003001c010800100de00f40108001000e00b40088ef71aaa3cf4795803f0016006c662400b806e000a003c06900a601bc03e876f07b60c841b1804b07662b1c8dc40058016001c002802d1eb50016003800b000a000400b8cd5009e3922005c0070141001602280071aca01140038e49000e005c66a8c0f181a01f43b780051eb6108c03589b1010602041b88373094a133c32740078016001c015807e801701e47fd81bd005a004c6d6800b006a0edc725400b801a000460a8d2d0062002a006c34f001d001e0de8015001a00645058dad00b601e4032801f1ff61c8c696801712620124725800700160edc14e9175006a01cc57683db0979006600680951c8100560df8015076a00e403c8065004a012c35b879920b201dc0b08275013e00645fd401580860034038834f007e005401a83db003a07440468091009a014200ec0c30a0500561da81e1076e024c047801d0a1e140c38b871104020fd43a39025066e0594236827517ee0de2006c001001e005404b8065001a4314119801f005e002c2b7802900aa022c723805d0a6e00ea017c0150002017c01a800d00721d4c03c8ffb053a1a2c1258e191632) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36720 : (runProg 6 (evenMask 217) (s36720,get4 s36720 0) p36720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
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
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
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
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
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
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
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
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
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
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h11 h21 h41 h50 h51 h57 h67 h74 h77 h82 h83 h85 h89 h101 h115 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u105 := (R u41 Z2083 41)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s36720 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3974,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1218 32),Z5074,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2067 112),(R (R Z6408 u83 83) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3078,Z7139,Z3078,Z3078⟩⟩,⟨⟨Z334,Z4242,Z334,Z334⟩,⟨(R u96 Z1440 96),Z5478,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2279 112),Z6739,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7290 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z617 u74 74),Z4502,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1630 32),Z5788,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2464 48),Z6871,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3498,(R (R Z7513 u82 82) u89 89),Z3498,Z3498⟩⟩,⟨⟨Z1010,Z4758,Z1010,Z1010⟩,⟨Z1847,(R Z6102 u74 74),Z1847,Z1847⟩,⟨(R Z2756 u50 50),(R Z6996 u118 118),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3756,(R (R Z7629 u83 83) u119 119),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z179,Z4038,Z179,Z179⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5202,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u41 Z2144 41),(R (R Z6520 u89 89) u119 119),(R u41 Z2144 41),(R u41 Z2144 41)⟩,⟨Z3105,(R (R Z7182 u11 11) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z379,Z4306,Z379,Z379⟩,⟨(R u77 Z1502 77),Z5506,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2348,(R Z6763 u74 74),Z2348,Z2348⟩,⟨Z3326,(R (R (R Z7328 u11 11) u83 83) u119 119),Z3326,Z3326⟩⟩,⟨⟨(R Z693 u13 13),Z4570,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1653 96),Z5862,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),Z6892,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3560,(R (R Z7535 u82 82) u119 119),Z3560,Z3560⟩⟩,⟨⟨(R u21 Z1052 21),Z4858,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z1870,(R (R Z6180 u74 74) u82 82),Z1870,Z1870⟩,⟨Z2885,(R (R Z7039 u74 74) u82 82),Z2885,Z2885⟩,⟨Z3799,(R (R Z7719 u89 89) u119 119),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4106,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5312,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u41 Z2201 41),Z6600,(R u41 Z2201 41),(R u41 Z2201 41)⟩,⟨Z3155,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3155,Z3155⟩⟩,⟨⟨Z471,Z4374,Z471,Z471⟩,⟨(R u96 Z1549 96),Z5582,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2386 112),(R Z6800 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3393,(R Z7359 u11 11),Z3393,Z3393⟩⟩,⟨⟨(R u77 Z764 77),Z4638,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1754,(R Z5966 u11 11),Z1754,Z1754⟩,⟨Z2645,(R Z6926 u11 11),Z2645,Z2645⟩,⟨Z3633,(R Z7564 u82 82),Z3633,Z3633⟩⟩,⟨⟨Z1112,Z4926,Z1112,Z1112⟩,⟨(R u101 Z1955 101),(R Z6232 u74 74),(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2984,(R (R Z7064 u11 11) u119 119),Z2984,Z2984⟩,⟨Z3832,(R (R Z7759 u118 118) u119 119),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z291,Z4178,Z291,Z291⟩,⟨(R (R Z1408 u83 83) u89 89),Z5436,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R Z2241 u105 105),Z6708,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R Z3210 u118 118),(R (R Z7247 u74 74) u89 89),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z559 u67 67),Z4438,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1581 32),Z5697,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2411 48),(R Z6830 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3454,(R (R Z7392 u11 11) u119 119),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4710,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6040 u11 11),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2681,(R Z6962 u83 83),Z2681,Z2681⟩,⟨Z3672,(R Z7595 u83 83),Z3672,Z3672⟩⟩,⟨⟨(R u21 Z1164 21),Z5020,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2028 u119 119),(R (R Z6349 u82 82) u83 83),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7102 u83 83) u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3868,(R (R Z7843 u118 118) u119 119),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3990,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u96 Z1232 96),Z5137,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2074 112),(R Z6425 u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3086,(R Z7159 u119 119),Z3086,Z3086⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4258,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1450 96),Z5490,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2286 112),Z6745,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7310 u11 11) u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u77 Z650 77),Z4518,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u32 Z1639 32),Z5814,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2472 112),(R Z6875 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3506,(R (R Z7519 u82 82) u89 89),Z3506,Z3506⟩⟩,⟨⟨Z1035,Z4770,Z1035,Z1035⟩,⟨Z1854,(R Z6115 u82 82),Z1854,Z1854⟩,⟨Z2795,Z7003,Z2795,Z2795⟩,⟨Z3761,(R Z7688 u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z183,Z4058,Z183,Z183⟩,⟨Z1309,Z5222,Z1309,Z1309⟩,⟨Z2162,(R Z6532 u89 89),Z2162,Z2162⟩,⟨Z3121,(R (R Z7186 u11 11) u74 74),Z3121,Z3121⟩⟩,⟨⟨Z385,Z4322,Z385,Z385⟩,⟨(R u32 Z1520 32),Z5526,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2352 48),(R Z6769 u11 11),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3333,(R (R Z7343 u11 11) u89 89),Z3333,Z3333⟩⟩,⟨⟨(R u77 Z705 77),Z4586,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1657 96),Z5869,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2507 113),(R (R Z6901 u11 11) u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,(R (R Z7552 u82 82) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u21 Z1062 21),Z4904,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R u101 (R Z1918 u97 97) 101),(R (R Z6192 u74 74) u89 89),(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨(R u113 Z2921 113),(R Z7044 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3816,(R (R Z7724 u89 89) u118 118),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z261,Z4122,Z261,Z261⟩,⟨(R (R Z1359 u74 74) u82 82),Z5342,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2223,Z6668,Z2223,Z2223⟩,⟨Z3163,(R (R (R Z7222 u74 74) u83 83) u118 118),Z3163,Z3163⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4390,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1559 96),Z5605,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2390 112),(R Z6804 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3399,(R (R Z7366 u11 11) u119 119),Z3399,Z3399⟩⟩,⟨⟨Z777,Z4654,Z777,Z777⟩,⟨(R Z1761 u97 97),(R Z5986 u89 89),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6946 u82 82) u83 83),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3641,(R (R Z7579 u83 83) u89 89),Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4930,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1968,(R Z6254 u11 11),Z1968,Z1968⟩,⟨Z2994,(R (R Z7084 u82 82) u89 89),Z2994,Z2994⟩,⟨Z3849,(R Z7764 u119 119),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4194,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5450,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2248 48),(R Z6715 u11 11),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3234,(R Z7255 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z565,Z4454,Z565,Z565⟩,⟨(R u96 Z1601 96),Z5728,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2431 112),(R Z6836 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3460,(R Z7396 u11 11),Z3460,Z3460⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4726,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1821,(R Z6050 u83 83),Z1821,Z1821⟩,⟨(R u49 Z2692 49),(R Z6968 u83 83),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3697,(R (R Z7601 u83 83) u119 119),Z3697,Z3697⟩⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5057,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2038 48),(R Z6361 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3044,(R Z7106 u83 83),Z3044,Z3044⟩,⟨Z3873,Z7852,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4006,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u96 Z1241 96),Z5176,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R Z6432 u83 83) u118 118),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,⟨Z3093,(R Z7167 u119 119),Z3093,Z3093⟩⟩,⟨⟨Z353,Z4274,Z353,Z353⟩,⟨(R u96 Z1457 96),Z5495,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u41 Z2301 41),(R (R Z6751 u74 74) u83 83),(R u41 Z2301 41),(R u41 Z2301 41)⟩,⟨Z3318,(R (R (R Z7316 u11 11) u82 82) u119 119),Z3318,Z3318⟩⟩,⟨⟨(R u77 Z657 77),Z4534,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u96 Z1645 96),Z5833,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),Z6881,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3517,(R Z7525 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4775,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1860,(R Z6149 u118 118),Z1860,Z1860⟩,⟨(R Z2808 u51 51),(R Z7022 u118 118),(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3765,(R Z7694 u89 89),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z187,Z4074,Z187,Z187⟩,⟨Z1315,Z5236,Z1315,Z1315⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z6556 u119 119),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3133,(R (R Z7205 u74 74) u82 82),Z3133,Z3133⟩⟩,⟨⟨Z392,Z4338,Z392,Z392⟩,⟨(R u32 Z1531 32),Z5538,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2362 48),(R (R Z6775 u11 11) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3341,(R (R (R Z7349 u11 11) u89 89) u119 119),Z3341,Z3341⟩⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z4602,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z5887 u74 74),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2517 113),(R Z6908 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3614,(R Z7556 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z4911,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u101 (R (R Z1923 u69 69) u97 97) 101),(R Z6212 u74 74),(R u101 (R (R Z1923 u69 69) u97 97) 101),(R u101 (R (R Z1923 u69 69) u97 97) 101)⟩,⟨Z2946,(R Z7050 u74 74),Z2946,Z2946⟩,⟨Z3823,(R Z7732 u89 89),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4138,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1371,Z5381,Z1371,Z1371⟩,⟨Z2233,(R Z6680 u118 118),Z2233,Z2233⟩,⟨Z3181,(R (R Z7226 u74 74) u83 83),Z3181,Z3181⟩⟩,⟨⟨Z541,Z4406,Z541,Z541⟩,⟨(R u32 Z1573 32),Z5652,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2403 48),(R Z6809 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3432,(R (R Z7383 u11 11) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4670,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,(R Z6012 u118 118),Z1770,Z1770⟩,⟨Z2671,(R Z6953 u82 82),Z2671,Z2671⟩,⟨Z3647,(R (R Z7585 u83 83) u89 89),Z3647,Z3647⟩⟩,⟨⟨Z1148,Z4945,Z1148,Z1148⟩,⟨Z2002,(R (R Z6274 u11 11) u118 118),Z2002,Z2002⟩,⟨Z2998,(R (R Z7090 u82 82) u118 118),Z2998,Z2998⟩,⟨Z3858,Z7785,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z300,Z4210,Z300,Z300⟩,⟨(R u32 Z1419 32),Z5463,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2255 48),Z6721,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3250,(R Z7263 u74 74),Z3250,Z3250⟩⟩,⟨⟨Z591,Z4470,Z591,Z591⟩,⟨(R u96 Z1605 96),Z5748,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2435 112),(R Z6843 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3465,(R (R Z7492 u82 82) u83 83),Z3465,Z3465⟩⟩,⟨⟨Z989,Z4735,Z989,Z989⟩,⟨Z1831,Z6062,Z1831,Z1831⟩,⟨Z2742,(R Z6983 u89 89),Z2742,Z2742⟩,⟨Z3704,(R (R Z7619 u83 83) u119 119),Z3704,Z3704⟩⟩,⟨⟨Z1201,Z5063,Z1201,Z1201⟩,⟨(R u48 Z2045 48),(R (R Z6381 u82 82) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3050 u115 115),(R (R Z7123 u89 89) u118 118),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨Z160,Z4022,Z160,Z160⟩,⟨(R u96 Z1247 96),Z5194,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u41 Z2138 41),(R Z6448 u83 83),(R u41 Z2138 41),(R u41 Z2138 41)⟩,⟨Z3100,(R (R (R Z7175 u11 11) u74 74) u83 83),Z3100,Z3100⟩⟩,⟨⟨Z359,Z4290,Z359,Z359⟩,⟨(R u21 Z1471 21),Z5502,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u101 Z2335 101),(R (R Z6759 u74 74) u118 118),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3322,(R (R (R Z7321 u11 11) u83 83) u89 89),Z3322,Z3322⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4550,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u96 Z1649 96),Z5848,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),(R Z6887 u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3525,(R Z7529 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u21 Z1045 21),Z4785,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1866,Z6160,Z1866,Z1866⟩,⟨Z2841,(R Z7029 u118 118),Z2841,Z2841⟩,⟨Z3773,(R (R Z7701 u89 89) u119 119),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4090,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1327,Z5258,Z1327,Z1327⟩,⟨(R Z2188 u74 74),Z6568,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3147,(R (R (R Z7211 u74 74) u82 82) u119 119),Z3147,Z3147⟩⟩,⟨⟨Z403,Z4358,Z403,Z403⟩,⟨(R u32 Z1535 32),Z5564,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2376 112),(R (R Z6793 u82 82) u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3384,(R Z7353 u11 11),Z3384,Z3384⟩⟩,⟨⟨(R Z749 u11 11),Z4618,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1749,Z5956,Z1749,Z1749⟩,⟨(R u113 Z2551 113),(R (R Z6918 u11 11) u82 82),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3618,(R (R Z7560 u82 82) u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u21 Z1100 21),Z4921,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1948 u37 37),(R Z6224 u74 74),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2965,(R Z7058 u11 11),Z2965,Z2965⟩,⟨Z3828,Z7739,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z287,Z4158,Z287,Z287⟩,⟨(R Z1383 u11 11),Z5424,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R Z2237 u105 105),(R Z6696 u119 119),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3191,(R (R (R Z7243 u74 74) u89 89) u118 118),Z3191,Z3191⟩⟩,⟨⟨Z548,Z4422,Z548,Z548⟩,⟨(R u32 Z1577 32),Z5681,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2407 48),(R Z6815 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,(R (R (R Z7388 u11 11) u118 118) u119 119),Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4686,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,(R Z6034 u74 74),Z1796,Z1796⟩,⟨(R Z2676 u115 115),(R Z6957 u82 82),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3654,(R Z7591 u83 83),Z3654,Z3654⟩⟩,⟨⟨(R u21 Z1159 21),Z4964,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u101 Z2014 101),(R Z6285 u11 11),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z3009,(R (R Z7096 u83 83) u89 89),Z3009,Z3009⟩,⟨Z3862,(R (R Z7833 u118 118) u119 119),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z310,Z4226,Z310,Z310⟩,⟨(R u32 Z1426 32),Z5470,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),(R Z6734 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3261 u119 119),(R Z7281 u74 74),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z612 u74 74),Z4486,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1624,Z5752,Z1624,Z1624⟩,⟨(R u48 Z2457 48),(R Z6851 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3491,(R (R Z7498 u82 82) u83 83),Z3491,Z3491⟩⟩,⟨⟨Z993,Z4740,Z993,Z993⟩,⟨Z1843,(R Z6081 u118 118),Z1843,Z1843⟩,⟨Z2749,(R Z6989 u89 89),Z2749,Z2749⟩,⟨Z3718,(R (R Z7624 u83 83) u118 118),Z3718,Z3718⟩⟩,⟨⟨(R u32 Z1210 32),Z5067,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2058 112),(R Z6393 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3073,Z7131,Z3073,Z3073⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3978,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1219 32),Z5078,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2070 112),(R Z6410 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3080,(R Z7140 u118 118),Z3080,Z3080⟩⟩,⟨⟨Z335,Z4246,Z335,Z335⟩,⟨(R u96 Z1444 96),Z5480,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2280 112),Z6742,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7291 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u77 Z645 77),Z4506,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u32 Z1633 32),Z5800,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2467 48),Z6872,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3500,(R (R Z7516 u82 82) u89 89),Z3500,Z3500⟩⟩,⟨⟨Z1014,Z4767,Z1014,Z1014⟩,⟨Z1848,(R Z6104 u74 74),Z1848,Z1848⟩,⟨(R Z2757 u50 50),(R Z6997 u119 119),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3758,(R Z7630 u83 83),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z180,Z4046,Z180,Z180⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5215,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u41 Z2145 41),(R Z6524 u89 89),(R u41 Z2145 41),(R u41 Z2145 41)⟩,⟨Z3108,(R (R (R Z7183 u11 11) u74 74) u118 118),Z3108,Z3108⟩⟩,⟨⟨Z380,Z4310,Z380,Z380⟩,⟨(R u77 Z1508 77),Z5507,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2349 48),(R (R Z6765 u11 11) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3327,(R (R Z7329 u11 11) u83 83),Z3327,Z3327⟩⟩,⟨⟨(R Z694 u13 13),Z4574,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1654 96),Z5864,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),(R Z6896 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3561,(R Z7536 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u21 Z1056 21),Z4861,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u101 Z1899 101),(R (R Z6182 u74 74) u83 83),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R Z7040 u74 74) u83 83),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3800,(R Z7720 u89 89),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z247,Z4110,Z247,Z247⟩,⟨(R (R Z1356 u74 74) u89 89),Z5313,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u41 Z2203 41),(R Z6656 u118 118),(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3156,(R (R Z7217 u74 74) u83 83),Z3156,Z3156⟩⟩,⟨⟨Z472,Z4378,Z472,Z472⟩,⟨(R u96 Z1556 96),Z5585,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2387 112),(R (R Z6801 u82 82) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3394,(R Z7360 u11 11),Z3394,Z3394⟩⟩,⟨⟨(R u77 Z765 77),Z4642,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1755,(R Z5973 u82 82),Z1755,Z1755⟩,⟨Z2646,(R (R Z6927 u11 11) u118 118),Z2646,Z2646⟩,⟨Z3635,(R Z7565 u82 82),Z3635,Z3635⟩⟩,⟨⟨Z1114,Z4927,Z1114,Z1114⟩,⟨(R u101 Z1957 101),(R (R Z6237 u11 11) u82 82),(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2985,(R Z7065 u11 11),Z2985,Z2985⟩,⟨Z3842,(R Z7760 u118 118),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z292,Z4182,Z292,Z292⟩,⟨(R Z1409 u89 89),Z5439,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2242,Z6712,Z2242,Z2242⟩,⟨Z3211,(R (R Z7252 u74 74) u118 118),Z3211,Z3211⟩⟩,⟨⟨(R Z560 u67 67),Z4442,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1582 32),Z5704,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2428 112),(R Z6833 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3455,(R (R Z7393 u11 11) u119 119),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4714,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1818,(R Z6045 u82 82),Z1818,Z1818⟩,⟨(R u49 Z2682 49),(R Z6965 u83 83),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3675,(R Z7596 u83 83),Z3675,Z3675⟩⟩,⟨⟨Z1167,Z5053,Z1167,Z1167⟩,⟨Z2030,(R (R Z6351 u82 82) u83 83),Z2030,Z2030⟩,⟨Z3031,(R (R Z7103 u83 83) u119 119),Z3031,Z3031⟩,⟨Z3869,(R (R Z7845 u118 118) u119 119),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3994,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1235 96),Z5147,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2076 112),(R Z6428 u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3087,Z7160,Z3087,Z3087⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4262,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1451 96),Z5491,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2287 112),Z6746,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7311 u11 11) u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u77 Z651 77),Z4522,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u32 Z1642 32),Z5816,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),(R Z6878 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3510,(R (R Z7520 u82 82) u89 89),Z3510,Z3510⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4771,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1856,(R Z6119 u83 83),Z1856,Z1856⟩,⟨Z2796,(R Z7004 u118 118),Z2796,Z2796⟩,⟨Z3762,(R Z7691 u89 89),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z184,Z4062,Z184,Z184⟩,⟨Z1310,Z5225,Z1310,Z1310⟩,⟨Z2176,Z6548,Z2176,Z2176⟩,⟨(R Z3130 u57 57),(R (R Z7187 u11 11) u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z386,Z4326,Z386,Z386⟩,⟨(R u32 Z1521 32),Z5529,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2359 48),(R Z6770 u11 11),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,(R (R Z7344 u11 11) u89 89),Z3335,Z3335⟩⟩,⟨⟨(R u77 Z707 77),Z4590,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u96 Z1658 96),Z5870,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2508 113),(R (R Z6903 u74 74) u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3575,(R (R Z7553 u82 82) u119 119),Z3575,Z3575⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4906,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R Z6193 u74 74),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R u113 Z2924 113),(R Z7047 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3820,(R (R Z7727 u89 89) u119 119),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z262,Z4126,Z262,Z262⟩,⟨Z1360,Z5362,Z1360,Z1360⟩,⟨Z2224,Z6672,Z2224,Z2224⟩,⟨Z3166,(R (R (R Z7223 u74 74) u83 83) u119 119),Z3166,Z3166⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4394,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1560 96),Z5624,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2399,(R Z6805 u82 82),Z2399,Z2399⟩,⟨Z3412,(R Z7367 u11 11),Z3412,Z3412⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4658,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1762 u97 97),Z5990,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6948 u82 82) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3642,(R (R Z7582 u83 83) u89 89),Z3642,Z3642⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4931,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1976 u118 118),(R Z6257 u11 11),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2995,(R Z7085 u82 82),Z2995,Z2995⟩,⟨Z3852,Z7768,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4198,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1413,Z5453,Z1413,Z1413⟩,⟨(R u48 Z2249 48),(R Z6717 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3235,(R Z7256 u74 74),Z3235,Z3235⟩⟩,⟨⟨(R Z586 u11 11),Z4458,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u96 Z1602 96),Z5731,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2432 112),(R Z6837 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3462,(R Z7397 u11 11),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4730,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1822,(R Z6058 u89 89),Z1822,Z1822⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z6969 u83 83),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3699,(R Z7603 u83 83),Z3699,Z3699⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5058,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2039 48),(R Z6362 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3046 u115 115),(R Z7118 u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨Z141,Z4010,Z141,Z141⟩,⟨(R u96 Z1242 96),Z5177,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R Z6433 u83 83) u119 119),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,⟨Z3094,(R Z7168 u119 119),Z3094,Z3094⟩⟩,⟨⟨Z354,Z4278,Z354,Z354⟩,⟨(R u96 Z1458 96),Z5496,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2319 u13 13) u37 37),(R (R Z6753 u74 74) u89 89),(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,⟨Z3319,(R (R Z7317 u11 11) u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u77 Z660 77),Z4538,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1646 96),Z5836,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2477 112),Z6882,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3519,(R (R Z7526 u82 82) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R Z1040 u83 83),Z4777,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1863,(R Z6153 u119 119),Z1863,Z1863⟩,⟨(R Z2810 u51 51),Z7025,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3767,(R Z7695 u89 89),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4078,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1316,Z5237,Z1316,Z1316⟩,⟨(R (R Z2185 u74 74) u105 105),Z6557,(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3134,(R (R Z7206 u74 74) u82 82),Z3134,Z3134⟩⟩,⟨⟨Z398,Z4342,Z398,Z398⟩,⟨(R u32 Z1532 32),Z5540,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2363 48),(R Z6776 u11 11),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3359,(R (R Z7350 u11 11) u89 89),Z3359,Z3359⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z4606,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5930,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2519 113),(R Z6911 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3615,(R (R (R Z7557 u82 82) u118 118) u119 119),Z3615,Z3615⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z4913,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z1924,(R (R Z6216 u74 74) u118 118),Z1924,Z1924⟩,⟨Z2958,(R (R Z7054 u11 11) u82 82),Z2958,Z2958⟩,⟨Z3825,Z7735,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4142,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1373,Z5414,Z1373,Z1373⟩,⟨Z2234,(R Z6684 u118 118),Z2234,Z2234⟩,⟨Z3182,(R (R Z7238 u74 74) u89 89),Z3182,Z3182⟩⟩,⟨⟨Z542,Z4410,Z542,Z542⟩,⟨(R u32 Z1574 32),Z5662,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2404 48),(R Z6812 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3433,(R (R Z7384 u11 11) u119 119),Z3433,Z3433⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4674,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6020,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2672,(R (R Z6954 u82 82) u118 118),Z2672,Z2672⟩,⟨Z3649,(R (R Z7586 u83 83) u89 89),Z3649,Z3649⟩⟩,⟨⟨(R u21 Z1149 21),Z4952,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z2004 101),(R (R Z6276 u11 11) u118 118),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2999,(R (R Z7091 u82 82) u119 119),Z2999,Z2999⟩,⟨Z3859,(R (R Z7787 u118 118) u119 119),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z302,Z4214,Z302,Z302⟩,⟨(R u32 Z1420 32),Z5464,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2259 48),Z6725,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3253,(R (R Z7278 u74 74) u118 118),Z3253,Z3253⟩⟩,⟨⟨Z600,Z4474,Z600,Z600⟩,⟨(R u96 Z1606 96),Z5749,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2436 112),(R Z6844 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3467,(R (R Z7495 u82 82) u83 83),Z3467,Z3467⟩⟩,⟨⟨Z990,Z4736,Z990,Z990⟩,⟨Z1833,Z6065,Z1833,Z1833⟩,⟨Z2743,(R Z6986 u89 89),Z2743,Z2743⟩,⟨Z3706,(R Z7620 u83 83),Z3706,Z3706⟩⟩,⟨⟨(R u32 Z1203 32),Z5064,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2047 48),(R (R Z6384 u82 82) u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3051 u115 115),(R (R Z7124 u89 89) u119 119),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨Z161,Z4026,Z161,Z161⟩,⟨Z1250,Z5197,Z1250,Z1250⟩,⟨(R u41 Z2140 41),(R Z6496 u89 89),(R u41 Z2140 41),(R u41 Z2140 41)⟩,⟨Z3101,(R (R (R Z7177 u11 11) u74 74) u89 89),Z3101,Z3101⟩⟩,⟨⟨Z360,Z4294,Z360,Z360⟩,⟨(R u21 Z1477 21),Z5503,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u101 (R u77 Z2336 77) 101),(R (R Z6760 u74 74) u119 119),(R u101 (R u77 Z2336 77) 101),(R u101 (R u77 Z2336 77) 101)⟩,⟨Z3323,(R (R Z7323 u11 11) u83 83),Z3323,Z3323⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4558,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u96 Z1650 96),Z5849,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),(R Z6888 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3553,(R Z7530 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u21 Z1046 21),Z4789,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1867,Z6168,Z1867,Z1867⟩,⟨Z2864,(R Z7030 u118 118),Z2864,Z2864⟩,⟨Z3774,(R Z7702 u89 89),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4094,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1330,Z5259,Z1330,Z1330⟩,⟨Z2189,Z6580,Z2189,Z2189⟩,⟨Z3152,(R (R Z7212 u74 74) u82 82),Z3152,Z3152⟩⟩,⟨⟨Z404,Z4362,Z404,Z404⟩,⟨(R u96 Z1546 96),Z5574,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2377 112),(R (R Z6795 u82 82) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3385,(R Z7356 u11 11),Z3385,Z3385⟩⟩,⟨⟨(R u77 Z761 77),Z4622,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1750,Z5958,Z1750,Z1750⟩,⟨(R u113 Z2556 113),(R (R Z6921 u11 11) u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3619,(R (R Z7561 u82 82) u119 119),Z3619,Z3619⟩⟩,⟨⟨(R u21 Z1101 21),Z4922,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1950,(R Z6227 u74 74),Z1950,Z1950⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7059 u11 11),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3829,(R Z7754 u118 118),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z288,Z4162,Z288,Z288⟩,⟨(R Z1385 u11 11),Z5427,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R Z2238 u105 105),(R Z6699 u119 119),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R Z3205 u118 118),(R (R (R Z7244 u74 74) u89 89) u119 119),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z550,Z4426,Z550,Z550⟩,⟨(R u32 Z1578 32),Z5684,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2408 48),(R Z6816 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3439,(R (R Z7389 u11 11) u118 118),Z3439,Z3439⟩⟩,⟨⟨Z894,Z4690,Z894,Z894⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6035 u74 74),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R Z2677 u115 115),(R Z6958 u82 82),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3656,(R (R Z7592 u83 83) u118 118),Z3656,Z3656⟩⟩,⟨⟨(R u21 Z1160 21),Z4981,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z2016 101),(R Z6287 u11 11),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z3018,(R Z7097 u83 83),Z3018,Z3018⟩,⟨Z3863,(R Z7834 u118 118),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z320,Z4230,Z320,Z320⟩,⟨(R u32 Z1430 32),Z5471,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2273 112),(R Z6735 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3262 u119 119),(R (R Z7284 u74 74) u118 118),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z613 u74 74),Z4490,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1627 32),Z5757,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2458 48),Z6855,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3493,(R (R Z7499 u82 82) u83 83),Z3493,Z3493⟩⟩,⟨⟨Z999,Z4741,Z999,Z999⟩,⟨Z1844,(R Z6084 u118 118),Z1844,Z1844⟩,⟨Z2750,(R Z6990 u89 89),Z2750,Z2750⟩,⟨Z3719,(R (R Z7625 u83 83) u118 118),Z3719,Z3719⟩⟩,⟨⟨(R u32 Z1212 32),Z5069,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2061 112),(R Z6396 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3074,(R Z7132 u118 118),Z3074,Z3074⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3982,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1221 32),Z5101,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2071 112),(R Z6413 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3081,(R Z7141 u119 119),Z3081,Z3081⟩⟩,⟨⟨Z336,Z4250,Z336,Z336⟩,⟨(R u96 Z1445 96),Z5484,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2281 112),(R Z6743 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7307 u11 11) u82 82) u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u77 Z647 77),Z4510,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1634 32),Z5811,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2469 48),Z6873,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3501,(R (R (R Z7517 u82 82) u89 89) u118 118),Z3501,Z3501⟩⟩,⟨⟨Z1015,Z4768,Z1015,Z1015⟩,⟨Z1852,(R Z6105 u11 11),Z1852,Z1852⟩,⟨(R Z2759 u50 50),Z6999,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3759,(R Z7631 u83 83),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z181,Z4050,Z181,Z181⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5216,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u41 Z2146 41),(R Z6525 u89 89),(R u41 Z2146 41),(R u41 Z2146 41)⟩,⟨Z3109,(R (R (R Z7184 u11 11) u74 74) u119 119),Z3109,Z3109⟩⟩,⟨⟨Z382,Z4314,Z382,Z382⟩,⟨(R (R Z1514 u85 85) u89 89),Z5508,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2350 48),(R (R Z6766 u11 11) u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,(R (R Z7330 u11 11) u83 83),Z3328,Z3328⟩⟩,⟨⟨(R Z695 u13 13),Z4578,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1655 96),Z5865,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),(R Z6897 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3564,(R Z7537 u82 82),Z3564,Z3564⟩⟩,⟨⟨(R u21 Z1057 21),Z4900,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1900 101),(R (R Z6183 u74 74) u83 83),(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z7042 u74 74) u89 89),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3810,(R Z7721 u89 89),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z251,Z4114,Z251,Z251⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5335,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2206,(R Z6660 u119 119),Z2206,Z2206⟩,⟨Z3157,(R (R Z7218 u74 74) u83 83),Z3157,Z3157⟩⟩,⟨⟨Z475,Z4382,Z475,Z475⟩,⟨(R u96 Z1557 96),Z5586,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2388 112),(R (R Z6802 u82 82) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3395,(R Z7364 u11 11),Z3395,Z3395⟩⟩,⟨⟨Z768,Z4646,Z768,Z768⟩,⟨Z1756,(R Z5974 u82 82),Z1756,Z1756⟩,⟨Z2647,(R (R Z6928 u11 11) u119 119),Z2647,Z2647⟩,⟨Z3637,(R Z7566 u82 82),Z3637,Z3637⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4928,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1959 101),(R (R Z6238 u11 11) u82 82),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2991,(R Z7066 u11 11),Z2991,Z2991⟩,⟨Z3847,(R Z7761 u118 118),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z293,Z4186,Z293,Z293⟩,⟨(R (R Z1410 u83 83) u89 89),Z5440,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2243 48),Z6713,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3222,(R (R Z7253 u74 74) u119 119),Z3222,Z3222⟩⟩,⟨⟨(R Z562 u67 67),Z4446,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1599 96),Z5706,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2429 112),(R (R Z6834 u89 89) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3456,(R (R Z7394 u11 11) u119 119),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4718,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1819,(R Z6046 u82 82),Z1819,Z1819⟩,⟨(R u49 Z2686 49),(R (R Z6966 u83 83) u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3677,(R Z7599 u83 83),Z3677,Z3677⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5055,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2032 48),(R (R Z6352 u82 82) u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3032,(R Z7104 u83 83),Z3032,Z3032⟩,⟨Z3870,(R Z7846 u118 118),Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3998,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1236 96),Z5158,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u41 Z2084 41),(R (R Z6429 u83 83) u118 118),(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨Z3088,(R (R Z7163 u118 118) u119 119),Z3088,Z3088⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4266,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1452 96),Z5492,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2292,(R (R Z6748 u11 11) u74 74),Z2292,Z2292⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7314 u11 11) u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u77 Z654 77),Z4526,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1643 96),Z5825,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),(R Z6879 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3514,(R (R Z7521 u82 82) u89 89),Z3514,Z3514⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4773,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1858,Z6129,Z1858,Z1858⟩,⟨Z2797,(R Z7005 u119 119),Z2797,Z2797⟩,⟨Z3763,(R (R Z7692 u89 89) u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z185,Z4066,Z185,Z185⟩,⟨Z1312,Z5226,Z1312,Z1312⟩,⟨Z2179,(R Z6552 u118 118),Z2179,Z2179⟩,⟨(R Z3131 u57 57),(R (R (R Z7202 u74 74) u82 82) u83 83),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z389,Z4330,Z389,Z389⟩,⟨(R u32 Z1523 32),Z5534,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2360 48),(R Z6773 u11 11),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,(R (R Z7347 u11 11) u89 89),Z3337,Z3337⟩⟩,⟨⟨(R Z723 u74 74),Z4594,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1712,Z5871,Z1712,Z1712⟩,⟨(R u113 Z2510 113),(R (R Z6904 u74 74) u83 83),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3591,(R Z7554 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4907,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u101 (R (R Z1920 u69 69) u97 97) 101),(R Z6194 u74 74),(R u101 (R (R Z1920 u69 69) u97 97) 101),(R u101 (R (R Z1920 u69 69) u97 97) 101)⟩,⟨(R u113 Z2930 113),(R (R Z7048 u74 74) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3821,(R (R Z7728 u89 89) u119 119),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z263,Z4130,Z263,Z263⟩,⟨Z1362,Z5375,Z1362,Z1362⟩,⟨Z2225,(R (R Z6673 u118 118) u119 119),Z2225,Z2225⟩,⟨Z3167,(R (R Z7224 u74 74) u83 83),Z3167,Z3167⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4398,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1561 96),Z5647,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2401,(R (R Z6807 u83 83) u89 89),Z2401,Z2401⟩,⟨Z3417,(R Z7368 u11 11),Z3417,Z3417⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4662,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1763 u97 97),Z6005,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6949 u82 82),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3644,(R (R (R Z7583 u83 83) u89 89) u118 118),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4933,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1977,(R Z6258 u11 11),Z1977,Z1977⟩,⟨Z2996,(R Z7086 u82 82),Z2996,Z2996⟩,⟨Z3854,(R Z7782 u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4202,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1414 32),Z5460,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2253 48),(R Z6718 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3236,(R (R Z7261 u74 74) u119 119),Z3236,Z3236⟩⟩,⟨⟨(R Z588 u11 11),Z4462,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1603 96),Z5737,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2433 112),(R Z6838 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3463,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3463,Z3463⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4733,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1825,(R Z6060 u89 89),Z1825,Z1825⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z6970 u83 83),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3701,(R Z7604 u83 83),Z3701,Z3701⟩⟩,⟨⟨(R (R Z1199 u83 83) u119 119),Z5059,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R u48 Z2041 48),(R Z6365 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3047 u115 115),(R Z7119 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨Z158,Z4014,Z158,Z158⟩,⟨(R u96 Z1244 96),Z5189,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R Z6436 u83 83) u119 119),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨Z3098,(R Z7169 u119 119),Z3098,Z3098⟩⟩,⟨⟨Z356,Z4282,Z356,Z356⟩,⟨Z1463,Z5497,Z1463,Z1463⟩,⟨(R u101 Z2329 101),(R Z6754 u74 74),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3320,(R (R Z7318 u11 11) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4542,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u96 Z1647 96),Z5837,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2478 112),(R Z6884 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3521,(R (R Z7527 u82 82) u119 119),Z3521,Z3521⟩⟩,⟨⟨(R Z1041 u82 82),Z4778,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1864,(R Z6155 u119 119),Z1864,Z1864⟩,⟨(R Z2813 u51 51),(R (R Z7027 u118 118) u119 119),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3769,(R Z7699 u89 89),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4082,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1317,Z5239,Z1317,Z1317⟩,⟨(R (R Z2186 u74 74) u105 105),Z6560,(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3135,(R (R Z7209 u74 74) u82 82),Z3135,Z3135⟩⟩,⟨⟨Z400,Z4346,Z400,Z400⟩,⟨(R u32 Z1533 32),Z5541,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2364 48),(R Z6777 u11 11),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3375,(R (R Z7351 u11 11) u89 89),Z3375,Z3375⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4610,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5954,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R Z6912 u74 74) u118 118),(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩,⟨Z3616,(R (R Z7558 u82 82) u118 118),Z3616,Z3616⟩⟩,⟨⟨Z1095,Z4917,Z1095,Z1095⟩,⟨Z1943,(R (R Z6220 u74 74) u119 119),Z1943,Z1943⟩,⟨Z2959,(R (R Z7055 u11 11) u83 83),Z2959,Z2959⟩,⟨Z3826,(R Z7736 u118 118),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z284,Z4150,Z284,Z284⟩,⟨Z1375,Z5416,Z1375,Z1375⟩,⟨Z2235,(R Z6688 u118 118),Z2235,Z2235⟩,⟨Z3184,(R (R Z7239 u74 74) u89 89),Z3184,Z3184⟩⟩,⟨⟨Z544,Z4414,Z544,Z544⟩,⟨(R u32 Z1575 32),Z5671,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2405 48),(R (R Z6813 u83 83) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3434,(R Z7385 u11 11),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4678,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6029,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2674,(R (R Z6955 u82 82) u119 119),Z2674,Z2674⟩,⟨Z3651,(R (R Z7587 u83 83) u89 89),Z3651,Z3651⟩⟩,⟨⟨(R u21 Z1151 21),Z4957,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z2007 101),(R (R Z6278 u11 11) u119 119),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z3005,(R Z7092 u82 82),Z3005,Z3005⟩,⟨Z3860,(R Z7788 u118 118),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z308,Z4218,Z308,Z308⟩,⟨(R u32 Z1424 32),Z5467,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2260 48),(R Z6726 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3258 u119 119),(R (R Z7279 u74 74) u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z601,Z4478,Z601,Z601⟩,⟨(R u96 Z1607 96),Z5750,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2437 112),Z6845,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3488,(R (R (R Z7496 u82 82) u83 83) u118 118),Z3488,Z3488⟩⟩,⟨⟨Z991,Z4737,Z991,Z991⟩,⟨Z1834,Z6078,Z1834,Z1834⟩,⟨Z2744,(R (R Z6987 u89 89) u118 118),Z2744,Z2744⟩,⟨Z3708,(R Z7621 u83 83),Z3708,Z3708⟩⟩,⟨⟨(R u32 Z1206 32),Z5065,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2048 48),(R (R Z6388 u82 82) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3052,(R Z7125 u89 89),Z3052,Z3052⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4030,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1255,Z5198,Z1255,Z1255⟩,⟨(R u41 Z2141 41),(R Z6512 u89 89),(R u41 Z2141 41),(R u41 Z2141 41)⟩,⟨Z3103,(R (R Z7178 u11 11) u74 74),Z3103,Z3103⟩⟩,⟨⟨Z377,Z4298,Z377,Z377⟩,⟨(R u21 Z1484 21),Z5504,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u77 Z2337 77),(R Z6761 u74 74),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3324,(R (R Z7326 u11 11) u83 83),Z3324,Z3324⟩⟩,⟨⟨Z671,Z4562,Z671,Z671⟩,⟨(R u96 Z1651 96),Z5852,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2482 112),(R Z6890 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3555,(R Z7533 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u21 Z1050 21),Z4812,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1868,(R (R Z6177 u74 74) u82 82),Z1868,Z1868⟩,⟨Z2865,(R Z7032 u119 119),Z2865,Z2865⟩,⟨Z3793,(R Z7703 u89 89),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4098,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1333,Z5261,Z1333,Z1333⟩,⟨(R u41 Z2191 41),(R Z6584 u118 118),(R u41 Z2191 41),(R u41 Z2191 41)⟩,⟨Z3153,(R (R Z7213 u74 74) u82 82),Z3153,Z3153⟩⟩,⟨⟨Z405,Z4366,Z405,Z405⟩,⟨(R u96 Z1547 96),Z5576,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2378 112),(R Z6796 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3388,(R (R Z7357 u11 11) u118 118),Z3388,Z3388⟩⟩,⟨⟨(R u77 Z762 77),Z4626,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨Z1751,(R Z5962 u74 74),Z1751,Z1751⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z6922 u11 11),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3620,(R (R Z7562 u82 82) u119 119),Z3620,Z3620⟩⟩,⟨⟨(R u21 Z1102 21),Z4923,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1951 101),(R Z6228 u74 74),(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7062 u11 11),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3830,(R Z7755 u119 119),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z289,Z4166,Z289,Z289⟩,⟨Z1396,Z5428,Z1396,Z1396⟩,⟨(R Z2239 u105 105),(R Z6700 u119 119),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3207,(R (R Z7245 u74 74) u89 89),Z3207,Z3207⟩⟩,⟨⟨Z551,Z4430,Z551,Z551⟩,⟨(R u32 Z1579 32),Z5686,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2409 48),(R Z6817 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3451,(R (R Z7390 u11 11) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4698,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6036 u74 74),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R Z2678 u115 115),(R (R Z6960 u83 83) u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3658,(R (R Z7593 u83 83) u119 119),Z3658,Z3658⟩⟩,⟨⟨(R u21 Z1161 21),Z5001,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z2018 101),(R Z6288 u11 11),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7098 u83 83),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3864,(R Z7837 u119 119),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4234,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1431 32),Z5475,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2274 112),(R Z6737 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3264,(R (R Z7287 u74 74) u119 119),Z3264,Z3264⟩⟩,⟨⟨(R Z614 u74 74),Z4494,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1628 32),Z5759,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2459 48),(R Z6869 u118 118),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3495,(R (R Z7500 u82 82) u83 83),Z3495,Z3495⟩⟩,⟨⟨Z1001,Z4744,Z1001,Z1001⟩,⟨Z1845,(R Z6085 u119 119),Z1845,Z1845⟩,⟨Z2754,(R Z6991 u89 89),Z2754,Z2754⟩,⟨Z3733,(R (R Z7627 u83 83) u119 119),Z3733,Z3733⟩⟩,⟨⟨(R u32 Z1215 32),Z5070,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2064 112),(R Z6398 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3075,(R Z7133 u119 119),Z3075,Z3075⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3986,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1229 96),Z5117,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2073 112),(R Z6415 u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3082,(R Z7158 u118 118),Z3082,Z3082⟩⟩,⟨⟨Z346,Z4254,Z346,Z346⟩,⟨(R u96 Z1446 96),Z5487,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2285 112),(R Z6744 u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7309 u11 11) u82 82) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u77 Z648 77),Z4514,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1637 32),Z5813,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2471 48),(R (R Z6874 u118 118) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3505,(R (R (R Z7518 u82 82) u89 89) u119 119),Z3505,Z3505⟩⟩,⟨⟨Z1034,Z4769,Z1034,Z1034⟩,⟨Z1853,(R Z6106 u11 11),Z1853,Z1853⟩,⟨Z2789,Z7000,Z2789,Z2789⟩,⟨Z3760,(R Z7632 u83 83),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z182,Z4054,Z182,Z182⟩,⟨Z1307,Z5217,Z1307,Z1307⟩,⟨Z2156,(R Z6528 u89 89),Z2156,Z2156⟩,⟨Z3115,(R (R Z7185 u11 11) u74 74),Z3115,Z3115⟩⟩,⟨⟨Z383,Z4318,Z383,Z383⟩,⟨Z1519,Z5514,Z1519,Z1519⟩,⟨(R u48 Z2351 48),(R (R Z6768 u11 11) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3331,(R (R Z7331 u11 11) u83 83),Z3331,Z3331⟩⟩,⟨⟨Z697,Z4582,Z697,Z697⟩,⟨(R u96 Z1656 96),Z5868,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6899,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3566,(R Z7538 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u21 Z1058 21),Z4903,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u101 Z1911 101),(R (R Z6184 u74 74) u83 83),(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨(R Z2892 u118 118),(R Z7043 u74 74),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3813,(R (R (R Z7723 u89 89) u118 118) u119 119),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z257,Z4118,Z257,Z257⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5336,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R Z2214 u11 11),Z6664,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3158,(R (R Z7221 u74 74) u83 83),Z3158,Z3158⟩⟩,⟨⟨Z478,Z4386,Z478,Z478⟩,⟨(R u96 Z1558 96),Z5597,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2389 112),(R Z6803 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3397,(R (R Z7365 u11 11) u118 118),Z3397,Z3397⟩⟩,⟨⟨Z775,Z4650,Z775,Z775⟩,⟨(R Z1760 u97 97),(R Z5977 u83 83),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2648,(R Z6930 u11 11),Z2648,Z2648⟩,⟨Z3639,(R (R Z7578 u83 83) u89 89),Z3639,Z3639⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4929,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1963,(R Z6253 u11 11),Z1963,Z1963⟩,⟨Z2993,(R (R Z7082 u82 82) u83 83),Z2993,Z2993⟩,⟨Z3848,(R Z7763 u119 119),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4190,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1411 u83 83),Z5441,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u48 Z2247 48),(R Z6714 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3223,(R Z7254 u74 74),Z3223,Z3223⟩⟩,⟨⟨(R Z564 u67 67),Z4450,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1600 96),Z5707,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2430 112),(R (R Z6835 u89 89) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3458,(R Z7395 u11 11),Z3458,Z3458⟩⟩,⟨⟨Z941,Z4722,Z941,Z941⟩,⟨Z1820,(R Z6048 u82 82),Z1820,Z1820⟩,⟨(R u49 (R u21 Z2688 21) 49),(R (R Z6967 u83 83) u119 119),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3680,(R (R Z7600 u83 83) u118 118),Z3680,Z3680⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5056,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2035 48),(R (R Z6360 u82 82) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3035,(R Z7105 u83 83),Z3035,Z3035⟩,⟨Z3872,(R Z7851 u119 119),Z3872,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4002,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1238 96),Z5163,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),(R (R Z6431 u83 83) u118 118),(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,⟨Z3092,(R Z7164 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4270,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1456 96),Z5493,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2295,(R (R Z6750 u74 74) u82 82),Z2295,Z2295⟩,⟨Z3317,(R (R (R Z7315 u11 11) u82 82) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u77 Z656 77),Z4530,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u96 Z1644 96),Z5827,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),(R Z6880 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3515,(R Z7522 u82 82),Z3515,Z3515⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4774,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1859,Z6148,Z1859,Z1859⟩,⟨Z2807,Z7008,Z2807,Z2807⟩,⟨Z3764,(R (R Z7693 u89 89) u119 119),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z186,Z4070,Z186,Z186⟩,⟨Z1313,Z5228,Z1313,Z1313⟩,⟨(R Z2183 u105 105),(R Z6553 u119 119),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3132,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3132,Z3132⟩⟩,⟨⟨Z391,Z4334,Z391,Z391⟩,⟨(R u32 Z1530 32),Z5537,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2361 48),(R (R Z6774 u11 11) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,(R (R (R Z7348 u11 11) u89 89) u118 118),Z3339,Z3339⟩⟩,⟨⟨Z724,Z4598,Z724,Z724⟩,⟨Z1723,Z5872,Z1723,Z1723⟩,⟨(R u113 Z2515 113),(R (R Z6906 u74 74) u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3613,(R Z7555 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z4910,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u101 (R (R Z1922 u69 69) u97 97) 101),(R Z6200 u74 74),(R u101 (R (R Z1922 u69 69) u97 97) 101),(R u101 (R (R Z1922 u69 69) u97 97) 101)⟩,⟨(R (R Z2942 u89 89) u105 105),(R (R Z7049 u74 74) u119 119),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,⟨Z3822,(R Z7730 u89 89),Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z267,Z4134,Z267,Z267⟩,⟨Z1369,Z5376,Z1369,Z1369⟩,⟨Z2232,(R (R Z6676 u118 118) u119 119),Z2232,Z2232⟩,⟨Z3180,(R (R Z7225 u74 74) u83 83),Z3180,Z3180⟩⟩,⟨⟨Z539,Z4402,Z539,Z539⟩,⟨Z1572,Z5649,Z1572,Z1572⟩,⟨(R u48 Z2402 48),(R Z6808 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3420,(R Z7369 u11 11),Z3420,Z3420⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4666,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,Z6008,Z1765,Z1765⟩,⟨Z2670,(R Z6950 u82 82),Z2670,Z2670⟩,⟨Z3645,(R (R (R Z7584 u83 83) u89 89) u119 119),Z3645,Z3645⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4942,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1996,(R Z6272 u11 11),Z1996,Z1996⟩,⟨Z2997,(R Z7089 u82 82),Z2997,Z2997⟩,⟨Z3855,(R Z7783 u119 119),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4206,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1418 32),Z5462,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2254 48),(R Z6720 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3249,(R Z7262 u74 74),Z3249,Z3249⟩⟩,⟨⟨(R Z590 u11 11),Z4466,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1604 96),Z5743,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2434 112),Z6842,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3464,(R (R Z7491 u82 82) u83 83),Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4734,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z6061,Z1828,Z1828⟩,⟨(R u113 (R u101 Z2724 101) 113),(R Z6982 u89 89),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,⟨Z3703,(R (R Z7618 u83 83) u118 118),Z3703,Z3703⟩⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5062,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2044 48),(R Z6380 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3049 u115 115),(R Z7122 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨Z159,Z4018,Z159,Z159⟩,⟨(R u96 Z1245 96),Z5192,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,(R Z6444 u83 83),Z2136,Z2136⟩,⟨Z3099,(R (R (R Z7174 u11 11) u74 74) u82 82),Z3099,Z3099⟩⟩,⟨⟨Z357,Z4286,Z357,Z357⟩,⟨Z1466,Z5498,Z1466,Z1466⟩,⟨(R u101 (R u77 Z2330 77) 101),(R Z6758 u74 74),(R u101 (R u77 Z2330 77) 101),(R u101 (R u77 Z2330 77) 101)⟩,⟨Z3321,(R (R Z7319 u11 11) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4546,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u96 Z1648 96),Z5847,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2479 112),(R Z6885 u11 11),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3524,(R Z7528 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u21 Z1044 21),Z4779,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1865,(R Z6156 u119 119),Z1865,Z1865⟩,⟨Z2840,(R Z7028 u118 118),Z2840,Z2840⟩,⟨Z3771,(R (R Z7700 u89 89) u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4086,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1323,Z5241,Z1323,Z1323⟩,⟨(R (R Z2187 u74 74) u105 105),Z6564,(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3141,(R (R (R Z7210 u74 74) u82 82) u118 118),Z3141,Z3141⟩⟩,⟨⟨Z401,Z4354,Z401,Z401⟩,⟨(R u32 Z1534 32),Z5557,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2375 112),(R Z6778 u11 11),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3378,(R (R Z7352 u11 11) u89 89),Z3378,Z3378⟩⟩,⟨⟨(R Z748 u13 13),Z4614,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5955,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2550 113),(R Z6914 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3617,(R (R Z7559 u82 82) u118 118),Z3617,Z3617⟩⟩,⟨⟨(R u21 Z1096 21),Z4920,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1946 u37 37),(R Z6221 u74 74),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2962,(R (R Z7057 u11 11) u89 89),Z2962,Z2962⟩,⟨Z3827,(R Z7737 u119 119),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z286,Z4154,Z286,Z286⟩,⟨Z1378,Z5417,Z1378,Z1378⟩,⟨(R Z2236 u105 105),(R Z6692 u119 119),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3190,(R (R Z7242 u74 74) u89 89),Z3190,Z3190⟩⟩,⟨⟨Z545,Z4418,Z545,Z545⟩,⟨(R u32 Z1576 32),Z5679,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2406 48),(R (R Z6814 u83 83) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3436,(R Z7386 u11 11),Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4682,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6030,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z2675 u115 115),(R Z6956 u82 82),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3652,(R Z7588 u83 83),Z3652,Z3652⟩⟩,⟨⟨(R u21 Z1152 21),Z4962,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2010,(R Z6284 u11 11),Z2010,Z2010⟩,⟨Z3006,(R Z7094 u82 82),Z3006,Z3006⟩,⟨Z3861,(R Z7792 u119 119),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z309,Z4222,Z309,Z309⟩,⟨(R u32 Z1425 32),Z5469,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),(R Z6732 u11 11),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3260,(R Z7280 u74 74),Z3260,Z3260⟩⟩,⟨⟨Z611,Z4482,Z611,Z611⟩,⟨(R u96 Z1608 96),Z5751,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2456 48),Z6850,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3489,(R (R (R Z7497 u82 82) u83 83) u119 119),Z3489,Z3489⟩⟩,⟨⟨Z992,Z4738,Z992,Z992⟩,⟨Z1840,Z6080,Z1840,Z1840⟩,⟨Z2748,(R (R Z6988 u89 89) u119 119),Z2748,Z2748⟩,⟨Z3716,(R (R (R Z7623 u83 83) u118 118) u119 119),Z3716,Z3716⟩⟩,⟨⟨(R u32 Z1209 32),Z5066,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2050 48),(R Z6392 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3054,Z7128,Z3054,Z3054⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨Z178,Z4034,Z178,Z178⟩,⟨(R (R Z1275 u9 9) u17 17),Z5200,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u41 Z2143 41),(R (R Z6516 u89 89) u118 118),(R u41 Z2143 41),(R u41 Z2143 41)⟩,⟨Z3104,(R (R Z7179 u11 11) u74 74),Z3104,Z3104⟩⟩,⟨⟨Z378,Z4302,Z378,Z378⟩,⟨(R Z1489 u13 13),Z5505,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u101 (R u77 Z2341 77) 101),(R Z6762 u74 74),(R u101 (R u77 Z2341 77) 101),(R u101 (R u77 Z2341 77) 101)⟩,⟨Z3325,(R (R (R Z7327 u11 11) u83 83) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R Z692 u13 13),Z4566,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1652 96),Z5859,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2483 112),Z6891,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3559,(R (R Z7534 u82 82) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R u21 Z1051 21),Z4848,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1869,(R (R Z6178 u74 74) u82 82),Z1869,Z1869⟩,⟨Z2866,(R (R Z7037 u11 11) u74 74),Z2866,Z2866⟩,⟨Z3794,(R (R Z7718 u89 89) u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4102,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5309,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u41 Z2200 41),(R Z6588 u119 119),(R u41 Z2200 41),(R u41 Z2200 41)⟩,⟨Z3154,(R (R Z7214 u74 74) u82 82),Z3154,Z3154⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4370,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u96 Z1548 96),Z5579,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2385 112),(R Z6797 u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3392,(R (R Z7358 u11 11) u119 119),Z3392,Z3392⟩⟩,⟨⟨(R u77 Z763 77),Z4634,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1753,(R Z5964 u74 74),Z1753,Z1753⟩,⟨Z2628,(R Z6923 u11 11),Z2628,Z2628⟩,⟨Z3632,(R (R Z7563 u82 82) u119 119),Z3632,Z3632⟩⟩,⟨⟨(R u21 Z1105 21),Z4924,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1954 101),(R Z6230 u74 74),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7063 u11 11) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3831,Z7757,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z290,Z4174,Z290,Z290⟩,⟨(R (R Z1407 u83 83) u89 89),Z5429,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2240,Z6704,Z2240,Z2240⟩,⟨(R Z3208 u118 118),(R (R Z7246 u74 74) u89 89),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z557,Z4434,Z557,Z557⟩,⟨(R u32 Z1580 32),Z5692,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2410 48),(R Z6829 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3452,(R (R Z7391 u11 11) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4706,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6038 u11 11),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R Z2679 u115 115),(R Z6961 u83 83),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3660,(R Z7594 u83 83),Z3660,Z3660⟩⟩,⟨⟨(R u21 Z1163 21),Z5014,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2021,(R Z6292 u11 11),Z2021,Z2021⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7101 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3866,(R Z7838 u119 119),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4238,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1432 32),Z5477,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2275 112),Z6738,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7288 u74 74) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z616,Z4498,Z616,Z616⟩,⟨(R u32 Z1629 32),Z5785,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2460 48),(R Z6870 u119 119),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3496,(R (R Z7512 u82 82) u89 89),Z3496,Z3496⟩⟩,⟨⟨Z1005,Z4751,Z1005,Z1005⟩,⟨Z1846,Z6092,Z1846,Z1846⟩,⟨(R Z2755 u50 50),Z6995,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3735,(R (R Z7628 u83 83) u119 119),Z3735,Z3735⟩⟩,⟨⟨(R u32 Z1216 32),Z5072,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2065 112),(R Z6400 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3077,Z7135,Z3077,Z3077⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36720 ok36720)
