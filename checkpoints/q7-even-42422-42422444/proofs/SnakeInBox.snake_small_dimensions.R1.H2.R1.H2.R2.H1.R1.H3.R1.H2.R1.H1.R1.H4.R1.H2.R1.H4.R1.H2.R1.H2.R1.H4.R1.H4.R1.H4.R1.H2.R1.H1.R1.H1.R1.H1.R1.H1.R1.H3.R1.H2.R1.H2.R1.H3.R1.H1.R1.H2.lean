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
private def s30647 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 1144003925751349272) (lf 2113546) (lf 2113546)) (node (lf 29140480991253) (lf 9298239971626505338924) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 1044909887320260616) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298289549712696230074) (lf 1098986069003108390) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 113811198713999) (lf 927837191689322542) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124061) (lf 9372062995410194464846) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 76969169698828) (lf 6241755165) (lf 6241755165)) (node (lf 3490065) (lf 1107994367904022598) (lf 3490065) (lf 3490065))) (node (node (lf 1286173) (lf 1117010366271782998) (lf 1286173) (lf 1286173)) (node (lf 178126521434181) (lf 141296774512654) (lf 178126521434181) (lf 178126521434181)) (node (lf 1908841) (lf 1098956382189010958) (lf 1908841) (lf 1908841)) (lf 3178821)) (node (node (lf 1342104577880981514) (lf 9372080980121890029592) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1679437) (lf 891820489163980868) (lf 1679437) (lf 1679437)) (node (lf 139104933028053) (lf 7382859796) (lf 139104933028053) (lf 139104933028053)) (lf 3277173))) (node (node (node (lf 110512261111941) (lf 774708756708950046) (lf 110512261111941) (lf 110512261111941)) (node (lf 7986421815) (lf 9298140893534214635566) (lf 7986421815) (lf 7986421815)) (node (lf 135804250415303) (lf 891787497708077064) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089087) (lf 135247849947174) (lf 2089087) (lf 2089087))) (node (node (lf 114908697059465) (lf 1080962877555081268) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980091053) (lf 9372081032898448162936) (lf 16980091053) (lf 16980091053)) (node (lf 8523604059) (lf 8560172032700990390284) (lf 8523604059) (lf 8523604059)) (lf 3391773)) (node (node (lf 270365) (lf 9297843639466133225488) (lf 270365) (lf 270365)) (node (lf 179226167328839) (lf 127554154201108) (lf 179226167328839) (lf 179226167328839)) (node (lf 1117024664621220008) (lf 1098956382189502478) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3490121)) (node (node (lf 103365905588364) (lf 6715371534432717832222) (lf 103365905588364) (lf 103365905588364)) (node (lf 61028197523471) (lf 141302814310504) (lf 61028197523471) (lf 61028197523471)) (node (lf 1684415537855774774) (lf 135247849373732) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3244411))) (node (node (node (lf 24740957888523) (lf 783718705078321192) (lf 24740957888523) (lf 24740957888523)) (node (lf 3825655849) (lf 9371783759039157452854) (lf 3825655849) (lf 3825655849)) (node (lf 8120901705) (lf 9076842994153359736840) (lf 8120901705) (lf 8120901705)) (node (lf 1056881) (lf 108859033698354) (lf 1056881) (lf 1056881))) (node (node (lf 3691241497) (lf 918836589504331834) (lf 3691241497) (lf 3691241497)) (node (lf 12819292335) (lf 1044909887320236040) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 78067875872782) (lf 17114587295) (lf 17114587295)) (lf 3211559)) (node (node (lf 161631833489447) (lf 6420169582758764707864) (lf 161631833489447) (lf 161631833489447)) (node (lf 99135754527523827993837576) (lf 127554154201124) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13429788193594314408012) (lf 127550328455188) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3318163)) (node (node (lf 1450033) (lf 7822203208151649861676) (lf 1450033) (lf 1450033)) (node (lf 7583965261) (lf 5239505895649074839560) (lf 7583965261) (lf 7583965261)) (node (lf 113643749955257345633878072) (lf 1126007667169984548) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 734173610343907344))) (node (node (node (lf 918820095555379332) (lf 819749701120606252) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416524441) (lf 9372026955618059157562) (lf 12416524441) (lf 12416524441)) (node (lf 8255168603) (lf 76968364245004) (lf 8255168603) (lf 8255168603)) (node (lf 3350935) (lf 891820485607211076) (lf 3350935) (lf 3350935))) (node (node (lf 118759605141657) (lf 963882481382768716) (lf 118759605141657) (lf 118759605141657)) (node (lf 2105535) (lf 882794047046451212) (lf 2105535) (lf 2105535)) (node (lf 1777825) (lf 1107963581577854990) (lf 1777825) (lf 1777825)) (lf 3227955)) (node (node (lf 101166882300040) (lf 7895963151853741735960) (lf 101166882300040) (lf 101166882300040)) (node (lf 128107668906121) (lf 141302814277670) (lf 128107668906121) (lf 128107668906121)) (node (lf 111225898279995991730552880) (lf 107759387836436) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3309929)) (node (node (lf 11879686289) (lf 7896125292435443646508) (lf 11879686289) (lf 11879686289)) (node (lf 185823505596500) (lf 9002650693891923230728) (lf 185823505596500) (lf 185823505596500)) (node (lf 2056315) (lf 134148204118052) (lf 2056315) (lf 2056315)) (lf 734173610880778264)))) (node (node (node (node (lf 10872832132) (lf 810737553593761820) (lf 10872832132) (lf 10872832132)) (node (lf 64324987297813) (lf 7822230230848925761582) (lf 64324987297813) (lf 64324987297813)) (node (lf 134154915848388) (lf 1107960283042971656) (lf 134154915848388) (lf 134154915848388)) (node (lf 68727732019293) (lf 108858899480614) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 113261375783055) (lf 1080959579020197934) (lf 113261375783055) (lf 113261375783055)) (node (lf 8389107765) (lf 9298239993616737894484) (lf 8389107765) (lf 8389107765)) (node (lf 16980353243) (lf 76973062012940) (lf 16980353243) (lf 16980353243)) (node (lf 3293461) (lf 1099005860212752488) (lf 3293461) (lf 3293461))) (node (node (lf 10478164998020239958028) (lf 1117024659922944112) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 112713432342661) (lf 1157559254183215118) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500509225) (lf 882783599672721422) (lf 66527500509225) (lf 66527500509225)) (lf 3293509)) (node (node (lf 1342130966965370890) (lf 7379454319987958022172) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 100344827939109294114897932) (lf 107762944950340) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298276040563618513076) (lf 135247849963540) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 837759151492251678) (lf 110512261243017) (lf 110512261243017)) (node (lf 65424633258023) (lf 7896026217641687826484) (lf 65424633258023) (lf 65424633258023)) (node (lf 135254830153943) (lf 1098953083654127624) (lf 135254830153943) (lf 135254830153943)) (node (lf 115457138711704186097745982) (lf 137447141654566) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6493974569610265067656) (lf 837769597188259894) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4228341791) (lf 1157502079175065608) (lf 4228341791) (lf 4228341791)) (node (lf 6376054815) (lf 9224254819355742208012) (lf 6376054815) (lf 6376054815)) (lf 3522845)) (node (node (lf 1319069) (lf 6715326490739862650896) (lf 1319069) (lf 1319069)) (node (lf 13826064583) (lf 134148203487252) (lf 13826064583) (lf 13826064583)) (node (lf 893035) (lf 3355738132) (lf 893035) (lf 893035)) (lf 3490125)) (node (node (lf 4228243495) (lf 7896017198347805163550) (lf 4228243495) (lf 4228243495)) (node (lf 114912858267791) (lf 1157562558757945448) (lf 114912858267791) (lf 114912858267791)) (node (lf 135805995245751) (lf 127550328553508) (lf 135805995245751) (lf 135805995245751)) (lf 3416479))) (node (node (node (lf 42334217707533) (lf 900812295390167080) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639449) (lf 9150512902146787754038) (lf 3825639449) (lf 3825639449)) (node (lf 14564384969) (lf 1098953083654619144) (lf 14564384969) (lf 14564384969)) (node (lf 2105585) (lf 127550597431346) (lf 2105585) (lf 2105585))) (node (node (lf 152835740385304) (lf 1080966176089964602) (lf 152835740385304) (lf 152835740385304)) (node (lf 17114325167) (lf 88519813742600) (lf 17114325167) (lf 17114325167)) (node (lf 106390194915959185433296928) (lf 1044913185855012878) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326247)) (node (node (lf 31338833174565) (lf 9371648634557661675544) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502125765) (lf 141303619682340) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826572574827) (lf 135247849373716) (lf 69826572574827) (lf 69826572574827)) (lf 3473761)) (node (node (lf 7583703087) (lf 8855247897879028072492) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 630578717978099720) (lf 7583965201) (lf 7583965201)) (node (lf 136905775456473) (lf 1098987168514752548) (lf 136905775456473) (lf 136905775456473)) (lf 810737552788455440))) (node (node (node (lf 1171471) (lf 927836092177694764) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 9371909869724328706120) (lf 1531963) (lf 1531963)) (node (lf 16846151899) (lf 76973061865484) (lf 16846151899) (lf 16846151899)) (node (lf 3514795) (lf 1044942873072304196) (lf 3514795) (lf 3514795))) (node (node (lf 12550660253) (lf 963883580894396494) (lf 12550660253) (lf 12550660253)) (node (lf 2105533) (lf 141296640294924) (lf 2105533) (lf 2105533)) (node (lf 2900074) (lf 891790796242862094) (lf 2900074) (lf 2900074)) (lf 3391797)) (node (node (lf 1044936280432255112) (lf 9371720692151699734552) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 8560262138234951729288) (lf 17247879206) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1153054011328954544) (lf 1126007667169984532) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3211631)) (node (node (lf 16174686353) (lf 8855364991469339918380) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 74770146295816) (lf 1744981) (lf 1744981)) (node (lf 69827243499579) (lf 1126035154961088548) (lf 69827243499579) (lf 69827243499579)) (lf 810737553325326360)))) (node (node (node (node (lf 107761535877253) (lf 927831143905607708) (lf 107761535877253) (lf 107761535877253)) (node (lf 134153036562613) (lf 8043618181331607306286) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973401671) (lf 891787497707978760) (lf 5973401671) (lf 5973401671)) (node (lf 114852675792889672121417788) (lf 1126008766681628710) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 44531361898505) (lf 819754099167117364) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685107381) (lf 9372062999808240975958) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 882782497342373900) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 9224480056511715786868) (lf 3293463) (lf 3293463))) (node (node (lf 1302559) (lf 1144050655733727352) (lf 1302559) (lf 1302559)) (node (lf 954875284611965060) (lf 10804838420) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 136905372803273) (lf 9002902898769591320590) (lf 136905372803273) (lf 136905372803273)) (lf 3227975)) (node (node (lf 7315234853) (lf 9371765730346996776988) (lf 7315234853) (lf 7315234853)) (node (lf 13758931085) (lf 1107993268392067105) (lf 13758931085) (lf 13758931085)) (node (lf 9298276040562678857908) (lf 1126035154961088532) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3408249))) (node (node (node (lf 900812294652502148) (lf 954852741804097566) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7986405415) (lf 7896161325630509187124) (lf 7986405415) (lf 7986405415)) (node (lf 1777753) (lf 882780301003620360) (lf 1777753) (lf 1777753)) (node (lf 1153061709118619870) (lf 891820483057057842) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 7674638256168252833928) (lf 954863187500105782) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341879) (lf 88519813136392) (lf 8523341879) (lf 8523341879)) (node (lf 14967070927) (lf 9224263826554996965388) (lf 14967070927) (lf 14967070927)) (lf 3522847)) (node (node (lf 1315079681447624741) (lf 9371765723749927010320) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 44535120453701) (lf 137449758998548) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056427) (lf 7248052244) (lf 2056427) (lf 2056427)) (lf 3277139)) (node (node (lf 7449468943) (lf 9372026940224896368670) (lf 7449468943) (lf 7449468943)) (node (lf 122609439662223) (lf 141303753916524) (lf 122609439662223) (lf 122609439662223)) (node (lf 1117028513516011702) (lf 135247849472036) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 3359103))) (node (node (node (lf 112709673787525) (lf 963862690173468712) (lf 112709673787525) (lf 112709673787525)) (node (lf 8120639513) (lf 9372026953419035902006) (lf 8120639513) (lf 8120639513)) (node (lf 16711885013) (lf 639588114242846732) (lf 16711885013) (lf 16711885013)) (node (lf 3219847) (lf 7382859826) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 954873083104755784) (lf 1253401) (lf 1253401)) (node (lf 516145) (lf 88520081440780) (lf 516145) (lf 516145)) (node (lf 2105567) (lf 78067876003854) (lf 2105567) (lf 2105567)) (lf 3162411)) (node (node (lf 26940786647049) (lf 6641539518842936737816) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906183) (lf 17247387686) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826438094895) (lf 127550328553492) (lf 69826438094895) (lf 69826438094895)) (lf 3162467)) (node (node (lf 3288670225) (lf 9371765739143089799212) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 9076428662987640897544) (lf 14027448465) (lf 14027448465)) (node (lf 136905641238713) (lf 127550731649060) (lf 136905641238713) (lf 136905641238713)) (lf 918823943845543952))) (node (node (node (lf 43433863553039) (lf 1116987276527599660) (lf 43433863553039) (lf 43433863553039)) (node (lf 8254873651) (lf 9150666036628746534988) (lf 8254873651) (lf 8254873651)) (node (lf 6241869909) (lf 76969169682444) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 1098986069003452484) (lf 3326217) (lf 3326217))) (node (node (lf 14698373277) (lf 1144027565989544014) (lf 14698373277) (lf 14698373277)) (node (lf 1450145) (lf 141296773791758) (lf 1450145) (lf 1450145)) (node (lf 1990891) (lf 1098956382188912654) (lf 1990891) (lf 1990891)) (lf 3350935)) (node (node (lf 7181033517) (lf 7896017195049270280216) (lf 7181033517) (lf 7181033517)) (node (lf 15772278989) (lf 141300398063666) (lf 15772278989) (lf 15772278989)) (node (lf 2007157) (lf 1098987168514752532) (lf 2007157) (lf 2007157)) (lf 3375473)) (node (node (lf 168228903354419) (lf 9298113870836938735660) (lf 168228903354419) (lf 168228903354419)) (node (lf 6241820693) (lf 74774172827656) (lf 6241820693) (lf 6241820693)) (node (lf 140204713140443) (lf 7248166950) (lf 140204713140443) (lf 140204713140443)) (lf 918823944382414872)))) (node (node (node (node (lf 40134926016521) (lf 1116982328255512604) (lf 40134926016521) (lf 40134926016521)) (node (lf 134153036562613) (lf 9298077843139431333934) (lf 134153036562613) (lf 134153036562613)) (node (lf 7986667591) (lf 1098953083654029320) (lf 7986667591) (lf 7986667591)) (node (lf 1153060609606975708) (lf 1108013059601661990) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 82209907429036952849055752) (lf 927840490224205876) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058221) (lf 9372081016405773746266) (lf 12685058221) (lf 12685058221)) (node (lf 9298154428528259072156) (lf 76973196328972) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3473689)) (node (node (lf 14966579343) (lf 6420151563962208682000) (lf 14966579343) (lf 14966579343)) (node (lf 1630279) (lf 107756703195156) (lf 1630279) (lf 1630279)) (node (lf 1117024664621449416) (lf 9003056021156922195982) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3375433)) (node (node (lf 12617908397) (lf 9298113862040845713436) (lf 12617908397) (lf 12617908397)) (node (lf 990906280989720716) (lf 1157552660871446598) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 66528440148023) (lf 127550328455204) (lf 66528440148023) (lf 66528440148023)) (lf 3506553))) (node (node (node (lf 122891) (lf 1116982328389730334) (lf 122891) (lf 122891)) (node (lf 16510288055) (lf 9371900851529957670964) (lf 16510288055) (lf 16510288055)) (node (lf 5973401625) (lf 9076689871766028861448) (lf 5973401625) (lf 5973401625)) (node (lf 2105473) (lf 1098986069003108402) (lf 2105473) (lf 2105473))) (node (node (lf 46732801187861) (lf 1116992774085738550) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325111) (lf 74775448141832) (lf 12819325111) (lf 12819325111)) (node (lf 17114587351) (lf 1098955282677858316) (lf 17114587351) (lf 17114587351)) (lf 3260709)) (node (node (lf 160532187676709) (lf 8043735258429244735504) (lf 160532187676709) (lf 160532187676709)) (node (lf 44535120437257) (lf 17247289380) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930637) (lf 137447141048340) (lf 68727060930637) (lf 68727060930637)) (lf 3424597)) (node (node (lf 11812593806) (lf 9371765736944066543656) (lf 11812593806) (lf 11812593806)) (node (lf 5436465225) (lf 141304022384750) (lf 5436465225) (lf 5436465225)) (node (lf 66528440393833) (lf 107759387836452) (lf 66528440393833) (lf 66528440393833)) (lf 3506559))) (node (node (node (lf 95118293049477) (lf 1134999476013858856) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711622839) (lf 9371873833230728282170) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 7305550241306580729868) (lf 16711884953) (lf 16711884953)) (node (lf 3285391) (lf 1108019656671526962) (lf 3285391) (lf 3285391))) (node (node (lf 84628054252200188107194376) (lf 1117002669690388552) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564861) (lf 141296639705100) (lf 1564861) (lf 1564861)) (node (lf 2105565) (lf 1044913185855143950) (lf 2105565) (lf 2105565)) (lf 3309867)) (node (node (lf 89464347826477860678582280) (lf 9371657641756916432920) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107668906181) (lf 108856349081633) (lf 128107668906181) (lf 128107668906181)) (node (lf 1974385) (lf 135247849472020) (lf 1974385) (lf 1974385)) (lf 3309923)) (node (node (lf 11879702697) (lf 7896107278036934131756) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 7231763262812585050120) (lf 16174948553) (lf 16174948553)) (node (lf 9445854497302812360888) (lf 7382859812) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1080953530431176720))) (node (node (node (lf 43433863667727) (lf 819750800632234030) (lf 43433863667727) (lf 43433863667727)) (node (lf 137451705696443) (lf 9150548944137946316878) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241820749) (lf 76973196214284) (lf 6241820749) (lf 6241820749)) (node (lf 3375377) (lf 1044943972583931974) (lf 3375377) (lf 3375377))) (node (node (lf 119857371906194) (lf 1135023665269669972) (lf 119857371906194) (lf 119857371906194)) (node (lf 1613893) (lf 1157532865903755278) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 891790796242960398) (lf 16443580645) (lf 16443580645)) (lf 3473729)) (node (node (lf 3959808011) (lf 8043744270026546003992) (lf 3959808011) (lf 3959808011)) (node (lf 14631420108) (lf 17247879218) (lf 14631420108) (lf 14631420108)) (node (lf 68727329169461) (lf 127550731649044) (lf 68727329169461) (lf 68727329169461)) (lf 3482023)) (node (node (lf 31339638579237) (lf 9298122878036193493036) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045589) (lf 74769341120520) (lf 64327672045589) (lf 64327672045589)) (node (lf 9372081034555501134042) (lf 891820483057057830) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 981874339165716504))))) (node (node (node (node (node (lf 1204357) (lf 756694358065217564) (lf 1204357) (lf 1204357)) (node (lf 64324987412517) (lf 9372026947921477763116) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269854716100) (lf 74774038741000) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9372076526007534436538) (lf 1107993268392067110) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 113811198828687) (lf 954858789453594670) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107771) (lf 9372081009808703979598) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 882782497342275596) (lf 8389369885) (lf 8389369885)) (node (lf 3522833) (lf 1107994367904038982) (lf 3522833) (lf 3522833))) (node (node (lf 10478020867438799912972) (lf 1135024764781297750) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 178126521466949) (lf 88520216395790) (lf 178126521466949) (lf 178126521466949)) (node (lf 66528037642313) (lf 7305793436785970806798) (lf 66528037642313) (lf 66528037642313)) (lf 3195205)) (node (node (lf 1342130966965370924) (lf 7379409283991684235292) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 59928551661581) (lf 1157552660737228868) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028021) (lf 134148204101652) (lf 139104933028021) (lf 139104933028021)) (lf 3309941))) (node (node (node (lf 92919001391241) (lf 783715955963707422) (lf 92919001391241) (lf 92919001391241)) (node (lf 34638307680295) (lf 9298239972726016966702) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804653068487) (lf 1044909887320375304) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243729007) (lf 137447141638182) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 97316510998665) (lf 1116991674574110772) (lf 97316510998665) (lf 97316510998665)) (node (lf 16980091037) (lf 10805583892) (lf 16980091037) (lf 16980091037)) (node (lf 6376087583) (lf 882782500026875916) (lf 6376087583) (lf 6376087583)) (lf 3440925)) (node (node (lf 270361) (lf 9371630615761105649680) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 141302814277652) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 1107963581578461198) (lf 1925227) (lf 1925227)) (lf 3539273)) (node (node (lf 1433647) (lf 7379454321087469649950) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929432590) (lf 141302814326888) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140204444672215) (lf 137447141064740) (lf 140204444672215) (lf 140204444672215)) (lf 3342715))) (node (node (node (lf 42334217674763) (lf 810740302842593320) (lf 42334217674763) (lf 42334217674763)) (node (lf 3825655833) (lf 9371846809433940754486) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 9224416946743304585224) (lf 5973286937) (lf 5973286937)) (node (lf 2105599) (lf 1098987168514752562) (lf 2105599) (lf 2105599))) (node (node (lf 5838725145) (lf 927843788759089210) (lf 5838725145) (lf 5838725145)) (node (lf 12819292319) (lf 1044923633363648520) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 78068681179150) (lf 778333) (lf 778333)) (lf 3227943)) (node (node (lf 161631833538599) (lf 7379400274593406222360) (lf 161631833538599) (lf 161631833538599)) (node (lf 99135754527527676485877768) (lf 141302814277668) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13429788193594314407980) (lf 7248068628) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375457)) (node (node (lf 3288719405) (lf 8855220876281263800364) (lf 3288719405) (lf 3288719405)) (node (lf 5436448785) (lf 630578715964833800) (lf 5436448785) (lf 5436448785)) (node (lf 136905775554793) (lf 1044943972181000228) (lf 136905775554793) (lf 136905775554793)) (lf 756694357259911184))) (node (node (node (lf 918828891648401540) (lf 837764099630121004) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16711622825) (lf 9298276008120105762874) (lf 16711622825) (lf 16711622825)) (node (lf 1558312547588472923) (lf 76969169551372) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 3416479) (lf 891820485741428804) (lf 3416479) (lf 3416479))) (node (node (lf 972878685320454280) (lf 1080976071694614604) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548473) (lf 891801246301208588) (lf 1548473) (lf 1548473)) (node (lf 2105553) (lf 1125977980355772430) (lf 2105553) (lf 2105553)) (lf 3277107)) (node (node (lf 127555698294953) (lf 6420241640352802766872) (lf 127555698294953) (lf 127555698294953)) (node (lf 8560262142083443769540) (lf 7248068641) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 111225898279994892218925104) (lf 107759522054164) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3342697)) (node (node (lf 16174686381) (lf 8855355984270085161004) (lf 16174686381) (lf 16174686381)) (node (lf 22683500628) (lf 9076437670186895654920) (lf 22683500628) (lf 22683500628)) (node (lf 69827377979483) (lf 135247849963556) (lf 69827377979483) (lf 69827377979483)) (lf 756694357796782104)))) (node (node (node (node (lf 9463472261) (lf 819744752848519196) (lf 9463472261) (lf 9463472261)) (node (lf 93091568025198314593337364) (lf 7896026214343152943150) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134155184283844) (lf 1125974681820889096) (lf 134155184283844) (lf 134155184283844)) (node (lf 68727732019261) (lf 108859033698342) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 113261375897743) (lf 1116988376039227438) (lf 113261375897743) (lf 113261375897743)) (node (lf 4094009373) (lf 9372026969911710318676) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 1098955282677284876) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 1108013059601711208) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736230924) (lf 1135039058432458864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111478853765) (lf 1125988427059118094) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621361844068098120) (lf 9002893891570336563214) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3342661)) (node (node (lf 1417261) (lf 7379508363183486566428) (lf 1417261) (lf 1417261)) (node (lf 14027432133) (lf 141300398407748) (lf 14027432133) (lf 14027432133)) (node (lf 9298276040563618382004) (lf 137447141654548) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3277175))) (node (node (node (lf 756688309946753156) (lf 900809546275553310) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 7986405427) (lf 9371765743541136310324) (lf 7986405427) (lf 7986405427)) (node (lf 135254427492550) (lf 1107960283043086344) (lf 135254427492550) (lf 135254427492550)) (node (lf 115457138711701987074490430) (lf 1108019656671526950) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 7674566190327676371080) (lf 900819991971561526) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8523341883) (lf 725157614459142152) (lf 8523341883) (lf 8523341883)) (node (lf 8523604047) (lf 8560181039900245147660) (lf 8523604047) (lf 8523604047)) (lf 3359007)) (node (node (lf 1319065) (lf 7379409277394614468624) (lf 1319065) (lf 1319065)) (node (lf 14362935495) (lf 134151224066068) (lf 14362935495) (lf 14362935495)) (node (lf 8255299691) (lf 107756703219732) (lf 8255299691) (lf 8255299691)) (lf 3359055)) (node (node (lf 3154436111) (lf 8043600158137004769310) (lf 3154436111) (lf 3154436111)) (node (lf 14966972615) (lf 10805428332) (lf 14966972615) (lf 14966972615)) (node (lf 140204310192311) (lf 7248166948) (lf 140204310192311) (lf 140204310192311)) (lf 3473789))) (node (node (node (lf 42334217805837) (lf 918826693899681832) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639541) (lf 9371873831031705026614) (lf 8120639541) (lf 8120639541)) (node (lf 16711885015) (lf 1125974681821495304) (lf 16711885015) (lf 16711885015)) (node (lf 3162371) (lf 127550731649074) (lf 3162371) (lf 3162371))) (node (node (lf 152837887868952) (lf 1116994973108994106) (lf 152837887868952) (lf 152837887868952)) (node (lf 17114325151) (lf 1157559253780561928) (lf 17114325151) (lf 17114325151)) (node (lf 1827037) (lf 78072573493262) (lf 1827037) (lf 1827037)) (lf 3424553)) (node (node (lf 22542605918217) (lf 6198817661073102192664) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 141303753916452) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826572574799) (lf 137447141064724) (lf 69826572574799) (lf 69826572574799)) (lf 3490145)) (node (node (lf 3288703017) (lf 9150395803058917769260) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 7231754255613330292744) (lf 14027448525) (lf 14027448525)) (node (lf 136905775456441) (lf 1107994367903711268) (lf 136905775456441) (lf 136905775456441)) (lf 819744752043212816))) (node (node (node (lf 17043571204107) (lf 954857689941966892) (lf 17043571204107) (lf 17043571204107)) (node (lf 4094124083) (lf 9372026963314640552008) (lf 4094124083) (lf 4094124083)) (node (lf 1827035) (lf 1098955282677137420) (lf 1827035) (lf 1827035)) (node (lf 3547567) (lf 107759522381892) (lf 3547567) (lf 3547567))) (node (node (lf 14698143901) (lf 1080977171206242382) (lf 14698143901) (lf 14698143901)) (node (lf 1515697) (lf 88520082178060) (lf 1515697) (lf 1515697)) (node (lf 1925349) (lf 1044913185855160334) (lf 1925349) (lf 1925349)) (lf 3424565)) (node (node (lf 1044936280432255112) (lf 8043564126041450856472) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 8560262142083443769480) (lf 141303753916454) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577896691) (lf 1044943972181000212) (lf 16577896691) (lf 16577896691)) (lf 3244399)) (node (node (lf 8855234388183685070992) (lf 9371873825534146887724) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5973385285) (lf 882780298318872584) (lf 5973385285) (lf 5973385285)) (node (lf 13946306041455445884986) (lf 107756703334438) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 819744752580083736)))) (node (node (node (node (lf 1122313) (lf 954852741669879836) (lf 1122313) (lf 1122313)) (node (lf 134153036562613) (lf 8855274920576303972398) (lf 134153036562613) (lf 134153036562613)) (node (lf 729175) (lf 1044909887320277000) (lf 729175) (lf 729175)) (node (lf 114852675792886373586534460) (lf 127550597431334) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 44531361882121) (lf 837768497676632116) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685107373) (lf 9372081014206750490710) (lf 12685107373) (lf 12685107373)) (node (lf 16980353229) (lf 891789696731332620) (lf 16980353229) (lf 16980353229)) (lf 3326231)) (node (node (lf 6375596047) (lf 1144052854756982908) (lf 6375596047) (lf 6375596047)) (node (lf 1026932878649892996) (lf 8657354772) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136905372803241) (lf 9076689875064563744782) (lf 136905372803241) (lf 136905372803241)) (lf 3260743)) (node (node (lf 7315234829) (lf 9371783744745506291740) (lf 7315234829) (lf 7315234829)) (node (lf 14832738445) (lf 1157560357318737988) (lf 14832738445) (lf 14832738445)) (node (lf 2023543) (lf 3355754532) (lf 2023543) (lf 2023543)) (lf 3424633))) (node (node (node (lf 900812294652559497) (lf 963859941058854942) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12752191671) (lf 8043735278220454035508) (lf 12752191671) (lf 12752191671)) (node (lf 5973401685) (lf 882780301137838088) (lf 5973401685) (lf 5973401685)) (node (lf 9445881521099733975230) (lf 1044942872669356082) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 29139004497941) (lf 963870386754863158) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243487) (lf 74769341095944) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 1044912086612508684) (lf 17114587355) (lf 17114587355)) (lf 3178789)) (node (node (lf 1315079681447624741) (lf 9371783738148436525072) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259987013) (lf 141304022384660) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478797) (lf 7382269972) (lf 68726792478797) (lf 68726792478797)) (lf 3293523)) (node (node (lf 61026049777679) (lf 9372080983420424912926) (lf 61026049777679) (lf 61026049777679)) (node (lf 999913480378695822) (lf 141304022384748) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1144050661371592886) (lf 137447141163044) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 3383707))) (node (node (node (lf 95118293082253) (lf 981877088682983464) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639157) (lf 9372062982216054931510) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 639588115316588556) (lf 14564368537) (lf 14564368537)) (node (lf 3227907) (lf 134148204101682) (lf 3227907) (lf 3227907))) (node (node (lf 1677893641) (lf 963880282359513160) (lf 1677893641) (lf 1677893641)) (node (lf 1056831) (lf 76974471151628) (lf 1056831) (lf 1056831)) (node (lf 1826977) (lf 78068681310222) (lf 1826977) (lf 1826977)) (lf 3195179)) (node (node (lf 57727112224777) (lf 7379409281792660979736) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125705) (lf 107756703236129) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503584177088541573198) (lf 7248166932) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3195235)) (node (node (lf 7583703081) (lf 8855274919476792344620) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 639585916293333000) (lf 14027432137) (lf 14027432137)) (node (lf 136905641107641) (lf 1099005860212703268) (lf 136905641107641) (lf 136905641107641)) (lf 927831143100301328))) (node (node (node (lf 25840603750411) (lf 1135001675037114412) (lf 25840603750411) (lf 25840603750411)) (node (lf 11585104751533025091634) (lf 9372026965513663807564) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6241869901) (lf 891789696731217932) (lf 6241869901) (lf 6241869901)) (node (lf 3244301) (lf 1107993268392411204) (lf 3244301) (lf 3244301))) (node (node (lf 14698143891) (lf 963886879429279828) (lf 14698143891) (lf 14698143891)) (node (lf 2105521) (lf 88520215789582) (lf 2105521) (lf 2105521)) (node (lf 1925283) (lf 1107963581577871374) (lf 1925283) (lf 1925283)) (lf 3375425)) (node (node (lf 3959791627) (lf 9371765728147973521432) (lf 3959791627) (lf 3959791627)) (node (lf 15772377293) (lf 108862456250418) (lf 15772377293) (lf 15772377293)) (node (lf 68727597867093) (lf 1107994367903711252) (lf 68727597867093) (lf 68727597867093)) (lf 3408241)) (node (node (lf 168229171789875) (lf 9371900847131911159852) (lf 168229171789875) (lf 168229171789875)) (node (lf 7852433477) (lf 1098953083653881864) (lf 7852433477) (lf 7852433477)) (node (lf 140204713140411) (lf 7382384678) (lf 140204713140411) (lf 140204713140411)) (lf 927831143637172248)))) (node (node (node (node (lf 40134926082057) (lf 1134996726765027356) (lf 40134926082057) (lf 40134926082057)) (node (lf 1499191) (lf 9298086850338686091310) (lf 1499191) (lf 1499191)) (node (lf 712775) (lf 1107960283042988040) (lf 712775) (lf 712775)) (node (lf 9445872513900345000124) (lf 1126027458379579430) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 79724190736521) (lf 954862087988478004) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058205) (lf 9298276037806919712880) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 1098955282677383180) (lf 1826911) (lf 1826911)) (lf 3490073)) (node (node (lf 999903581619609742) (lf 7379382255796850196496) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 47834058006599) (lf 107762944606228) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621449384) (lf 9076842997451894620174) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3408201)) (node (node (lf 11812577420) (lf 9371909845535072895004) (lf 11812577420) (lf 11812577420)) (node (lf 1695823) (lf 108862456561734) (lf 1695823) (lf 1695823)) (node (lf 69826975031351) (lf 7248068644) (lf 69826975031351) (lf 69826975031351)) (lf 3539321))) (node (node (node (lf 1155085) (lf 1134996726899245086) (lf 1155085) (lf 1155085)) (node (lf 16510337207) (lf 9150666023434607001652) (lf 16510337207) (lf 16510337207)) (node (lf 5973385289) (lf 1044909887589253128) (lf 5973385289) (lf 5973385289)) (node (lf 1056895) (lf 1107993268392067122) (lf 1056895) (lf 1056895))) (node (node (lf 1243039678521868309) (lf 1135007172595253302) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12819325103) (lf 882794046778015752) (lf 12819325103) (lf 12819325103)) (node (lf 14967038111) (lf 1107962482066817036) (lf 14967038111) (lf 14967038111)) (lf 3309861)) (node (node (lf 30239724216359) (lf 9372026932528314974224) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166948361) (lf 17247387684) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930605) (lf 3355754516) (lf 68727060930605) (lf 68727060930605)) (lf 3359067)) (node (node (lf 104465417232526) (lf 7822320299542938452008) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965263) (lf 1157560360539963508) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955258445950943288) (lf 107759522054180) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 3539327))) (node (node (node (lf 112710479093893) (lf 1144006675268616232) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416622761) (lf 9371900854828492554298) (lf 12416622761) (lf 12416622761)) (node (lf 9150562459341049888920) (lf 639588120148426764) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3293443) (lf 1126034055449444402) (lf 3293443) (lf 3293443))) (node (node (lf 119309428007049) (lf 1135017068199903304) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564857) (lf 88520081588236) (lf 1564857) (lf 1564857)) (node (lf 1810593) (lf 78072573624334) (lf 1810593) (lf 1810593)) (lf 3326251)) (node (node (lf 89464347826477860678565896) (lf 6715371531134182948888) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502109321) (lf 108860308766758) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856946281) (lf 137447141163028) (lf 62129856946281) (lf 62129856946281)) (lf 3342691)) (node (node (lf 11879702673) (lf 8855337969871575646252) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 7305550239107557474312) (lf 14027399313) (lf 14027399313)) (node (lf 9445854497302812229816) (lf 134148204101668) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1116982327450206224))) (node (node (node (lf 9961593105864873598986) (lf 837765199141748782) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1548349) (lf 9371909873022863589454) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 1098955282677268492) (lf 8389369941) (lf 8389369941)) (node (lf 3408145) (lf 9003056051943247773766) (lf 3408145) (lf 3408145))) (node (node (lf 119859250970780) (lf 1144030864524427348) (lf 119859250970780) (lf 119859250970780)) (node (lf 46734412161093) (lf 1044923633766301710) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 1044913185855258638) (lf 15638241477) (lf 15638241477)) (lf 3506497)) (node (node (lf 7181131823) (lf 9371909843336049639448) (lf 7181131823) (lf 7181131823)) (node (lf 15705161932) (lf 141303619682354) (lf 15705161932) (lf 15705161932)) (node (lf 1675407239156768852) (lf 1099005860212703252) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3506545)) (node (node (lf 31339638579221) (lf 9371909854331165917228) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 74770146426888) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372081034555501134010) (lf 1044942872669356070) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 1080953530968047640))))) (node (node (node (node (node (lf 1335429) (lf 774708756574732316) (lf 1335429) (lf 1335429)) (node (lf 64324987412501) (lf 9298276000423524368428) (lf 64324987412501) (lf 64324987412501)) (node (lf 120960776315076) (lf 74774172958728) (lf 120960776315076) (lf 120960776315076)) (node (lf 2072701) (lf 1126007667169984550) (lf 2072701) (lf 2072701))) (node (node (lf 95668115996815) (lf 963865988708352046) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094074925) (lf 9371909876321398472788) (lf 4094074925) (lf 4094074925)) (node (lf 14832853205) (lf 891789696731234316) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 1126008766681956422) (lf 3178773) (lf 3178773))) (node (node (lf 10478164982626875768844) (lf 1144031964036055126) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 117111747322053) (lf 141296774529038) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642281) (lf 8560172033800502018062) (lf 66528037642281) (lf 66528037642281)) (lf 3227973)) (node (node (lf 1342130966160048138) (lf 7895918118056491204636) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 12249052440094493409292) (lf 107762944933956) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 139104664330421) (lf 135247849947156) (lf 139104664330421) (lf 139104664330421)) (lf 3342709))) (node (node (node (lf 110511187435657) (lf 810737553727979550) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228309043) (lf 9372062977818008420398) (lf 4228309043) (lf 4228309043)) (node (lf 1108007568621101254) (lf 74774038855688) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69827243728991) (lf 134148204118054) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 114908697043081) (lf 1135006073083625524) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228341815) (lf 725156514947497992) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 882782500161093644) (lf 6376054863) (lf 6376054863)) (lf 3473693)) (node (node (lf 270353) (lf 7379400270195359711248) (lf 270353) (lf 270353)) (node (lf 117661570236615) (lf 17247862804) (lf 117661570236615) (lf 117661570236615)) (node (lf 7449976939) (lf 1125977980356378638) (lf 7449976939) (lf 7449976939)) (lf 3391821)) (node (node (lf 3288719399) (lf 7895963155152276619294) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 1157559260223012968) (lf 14027448519) (lf 14027448519)) (node (lf 140204444672183) (lf 107756703334436) (lf 140204444672183) (lf 140204444672183)) (lf 3375485))) (node (node (node (lf 24740957921293) (lf 819747502097350696) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639543) (lf 9371864823832450269238) (lf 8120639543) (lf 8120639543)) (node (lf 8120901657) (lf 74774173548552) (lf 8120901657) (lf 8120901657)) (node (lf 2105597) (lf 1107994367903711282) (lf 2105597) (lf 2105597))) (node (node (lf 5838921753) (lf 954865386523361338) (lf 5838921753) (lf 5838921753)) (node (lf 17114325175) (lf 1157552656710696968) (lf 17114325175) (lf 17114325175)) (node (lf 1056863) (lf 882783596853755918) (lf 1056863) (lf 1056863)) (lf 3260711)) (node (node (lf 1384489) (lf 7895909108658213191704) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 17247862820) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13429734148749316948012) (lf 7382286356) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3408225)) (node (node (lf 3288719401) (lf 9150368781461153497132) (lf 3288719401) (lf 3288719401)) (node (lf 7583965257) (lf 630578717038575624) (lf 7583965257) (lf 7583965257)) (node (lf 136905775554777) (lf 108858899480612) (lf 136905775554777) (lf 136905775554777)) (lf 774708755769425936))) (node (node (node (lf 918828892453732493) (lf 900814494413422636) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622809) (lf 9372062984415078187066) (lf 16711622809) (lf 16711622809)) (node (lf 16846135515) (lf 891789696731086860) (lf 16846135515) (lf 16846135515)) (node (lf 3449251) (lf 9002902928456405270596) (lf 3449251) (lf 3449251))) (node (node (lf 972878685320454280) (lf 1117004868713644108) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548465) (lf 1044923633632083980) (lf 1548465) (lf 1548465)) (node (lf 1712289) (lf 78068681326606) (lf 1712289) (lf 1712289)) (lf 3309875)) (node (node (lf 127555161366664) (lf 8043555118842196099096) (lf 127555161366664) (lf 127555161366664)) (node (lf 7969930299079227113608) (lf 8657928230) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140753663492304) (lf 1098986069003108372) (lf 140753663492304) (lf 140753663492304)) (lf 3178861)) (node (node (lf 11879653521) (lf 9150503889449974857772) (lf 11879653521) (lf 11879653521)) (node (lf 22683533396) (lf 74769206771720) (lf 22683533396) (lf 22683533396)) (node (lf 69827377979451) (lf 137447141654564) (lf 69827377979451) (lf 69827377979451)) (lf 774708756306296856)))) (node (node (node (node (lf 13221568645) (lf 900809546141335580) (lf 13221568645) (lf 13221568645)) (node (lf 93091568025198314593222676) (lf 9150404811357684154414) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269854716100) (lf 74770146443272) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 114852675792889672658419772) (lf 1098987168514752550) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1187857) (lf 1135002774548742190) (lf 1187857) (lf 1187857)) (node (lf 8389107757) (lf 9372081013107238862932) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 1107962482066243596) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 134148204118124) (lf 3211543) (lf 3211543))) (node (node (lf 12684861581) (lf 1144046257687216240) (lf 12684861581) (lf 12684861581)) (node (lf 125908377247941) (lf 10804822036) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621357445551554600) (lf 891790798793261070) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3162439)) (node (node (lf 7315267629) (lf 7379517370382741323804) (lf 7315267629) (lf 7315267629)) (node (lf 14027432077) (lf 1098986069003108385) (lf 14027432077) (lf 14027432077)) (node (lf 9150688575524852891828) (lf 1108019656671526932) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3309943))) (node (node (node (lf 900803498022609028) (lf 918823944785068062) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 4228309031) (lf 9150422829054728552500) (lf 4228309031) (lf 4228309031)) (node (lf 1108007568621101254) (lf 1125974681821003784) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204578889951) (lf 1126034055449444390) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 7674638256168252850316) (lf 918834390481076278) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228309039) (lf 88519813005320) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 891789699281633292) (lf 8523603999) (lf 8523603999)) (lf 3408159)) (node (node (lf 1319057) (lf 8043492064049366286352) (lf 1319057) (lf 1319057)) (node (lf 14362984647) (lf 141303619682324) (lf 14362984647) (lf 14362984647)) (node (lf 909419) (lf 108856349065236) (lf 909419) (lf 909419)) (lf 3162451)) (node (node (lf 7449468967) (lf 8043735266125826129950) (lf 7449468967) (lf 7449468967)) (node (lf 13893165199) (lf 17247879276) (lf 13893165199) (lf 13893165199)) (node (lf 1144050661371822294) (lf 7382384676) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 3506557))) (node (node (node (lf 9887797121270329483274) (lf 927833893154439208) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3825541145) (lf 9371900852629469298742) (lf 3825541145) (lf 3825541145)) (node (lf 14564384921) (lf 9224470989938833129480) (lf 14564384921) (lf 14564384921)) (node (lf 3187075) (lf 1099005860212703282) (lf 3187075) (lf 3187075))) (node (node (lf 152837888065560) (lf 1135009371618508858) (lf 152837888065560) (lf 152837888065560)) (node (lf 9371806279240076607646) (lf 1125988426656464904) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1827033) (lf 78072707710990) (lf 1827033) (lf 1827033)) (lf 3506473)) (node (node (lf 57727112241189) (lf 6346391613663047041048) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 137449758998564) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574767) (lf 107756703334420) (lf 69826572574767) (lf 69826572574767)) (lf 3514795)) (node (node (lf 3288702993) (lf 9297969755648862617644) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 8559919828922833928200) (lf 14027448521) (lf 14027448521)) (node (lf 136905775325369) (lf 1126008766681628708) (lf 136905775325369) (lf 136905775325369)) (lf 837759150552727568))) (node (node (node (lf 25840603766799) (lf 963864889196724268) (lf 25840603766799) (lf 25840603766799)) (node (lf 8254890043) (lf 9372081006510169096264) (lf 8254890043) (lf 8254890043)) (node (lf 2056411) (lf 1107962482066096140) (lf 2056411) (lf 2056411)) (node (lf 3383707) (lf 1098986069003436100) (lf 3383707) (lf 3383707))) (node (node (lf 12550643859) (lf 1117005968225271886) (lf 12550643859) (lf 12550643859)) (node (lf 1515681) (lf 1157559254048997388) (lf 1515681) (lf 1515681)) (node (lf 1990885) (lf 78072573640718) (lf 1990885) (lf 1990885)) (lf 3506485)) (node (node (lf 3959808045) (lf 6715425574329711493144) (lf 3959808045) (lf 3959808045)) (node (lf 8560262142083443753096) (lf 141304022384678) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846332147) (lf 108858899480596) (lf 16846332147) (lf 16846332147)) (lf 3285391)) (node (node (lf 32439284441139) (lf 8855392013067104190508) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973385237) (lf 891787497707831304) (lf 5973385237) (lf 5973385237)) (node (lf 13946297033705294348346) (lf 108856349179942) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 837759151089598488)))) (node (node (node (node (lf 22541666230281) (lf 963859940924637212) (lf 22541666230281) (lf 22541666230281)) (node (lf 16376070325) (lf 9297996778346138517550) (lf 16376070325) (lf 16376070325)) (node (lf 6376054855) (lf 74774038757384) (lf 6376054855) (lf 6376054855)) (node (lf 139105067245789) (lf 127550731649062) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 82209907429036952849072140) (lf 900818892459933748) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107357) (lf 9298239996915272777818) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 1044912086343630860) (lf 14832738461) (lf 14832738461)) (lf 3408153)) (node (node (lf 10551960982613844549646) (lf 5756068777307456864272) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1026937276696404100) (lf 17247289364) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 132506789159081) (lf 1044913186124136462) (lf 132506789159081) (lf 132506789159081)) (lf 3293511)) (node (node (lf 59926403915789) (lf 7822338307344378200092) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 1126007669787672644) (lf 114912724033677) (lf 114912724033677)) (node (lf 69827109511255) (lf 107756703236132) (lf 69827109511255) (lf 69827109511255)) (lf 3449251))) (node (node (node (lf 1006739467) (lf 981874339568369694) (lf 1006739467) (lf 1006739467)) (node (lf 135252682408119) (lf 8855392017465150701620) (lf 135252682408119) (lf 135252682408119)) (node (lf 5973401673) (lf 8560181037701221892104) (lf 5973401673) (lf 5973401673)) (node (lf 1153061709118423230) (lf 107759387836466) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 46731190542357) (lf 981884785264377910) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341871) (lf 88519813152776) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 9076842996352382992396) (lf 14967070879) (lf 14967070879)) (lf 3195173)) (node (node (lf 160531650773029) (lf 7822320286348798918672) (lf 160531650773029) (lf 160531650773029)) (node (lf 40136939708425) (lf 10804838436) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478765) (lf 134148203511828) (lf 68726792478765) (lf 68726792478765)) (lf 3342675)) (node (node (lf 104465417232526) (lf 7379508369780556333096) (lf 104465417232526) (lf 104465417232526)) (node (lf 1712209) (lf 141303619682414) (lf 1712209) (lf 1712209)) (node (lf 1144050111280234678) (lf 891820483057057828) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 3408255))) (node (node (node (lf 112710479126669) (lf 1080956280485314600) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639145) (lf 9372080996614564446262) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 639588116256112652) (lf 16711885001) (lf 16711885001)) (node (lf 3252619) (lf 134148204118066) (lf 3252619) (lf 3252619))) (node (node (lf 3825410069) (lf 981894680869027912) (lf 3825410069) (lf 3825410069)) (node (lf 499761) (lf 141296639574028) (lf 499761) (lf 499761)) (node (lf 1810649) (lf 882783596853886990) (lf 1810649) (lf 1810649)) (lf 3244331)) (node (node (lf 57727649128457) (lf 8043492068447412797464) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147913) (lf 107762944606246) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503521126143666798638) (lf 7382384660) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3228003)) (node (node (lf 7583703057) (lf 9297996777246626889772) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 639585916427550728) (lf 16174948557) (lf 16174948557)) (node (lf 136904835801273) (lf 1108013059601661988) (lf 136904835801273) (lf 136904835801273)) (lf 963859940119330832))) (node (node (node (lf 43432789794827) (lf 1144008874291871788) (lf 43432789794827) (lf 43432789794827)) (node (lf 16845873339) (lf 9298276018015710412876) (lf 16845873339) (lf 16845873339)) (node (lf 8389369947) (lf 1044912086343516172) (lf 8389369947) (lf 8389369947)) (node (lf 3293453) (lf 9224480030123436720196) (lf 3293453) (lf 3293453))) (node (node (lf 14698373279) (lf 1080980469741125716) (lf 14698373279) (lf 14698373279)) (node (lf 2105505) (lf 141296773922830) (lf 2105505) (lf 2105505)) (node (lf 1990819) (lf 1125977980355788814) (lf 1990819) (lf 1990819)) (lf 3408193)) (node (node (lf 7181131821) (lf 7822320290746845429784) (lf 7181131821) (lf 7181131821)) (node (lf 15772377295) (lf 141302814277682) (lf 15772377295) (lf 15772377295)) (node (lf 68727597867061) (lf 1126008766681628692) (lf 68727597867061) (lf 68727597867061)) (lf 3441009)) (node (node (lf 168229171806259) (lf 8855401020266358947884) (lf 168229171806259) (lf 168229171806259)) (node (lf 5704818709) (lf 1107960283042840584) (lf 5704818709) (lf 5704818709)) (node (lf 139105067032763) (lf 134148203626534) (lf 139105067032763) (lf 139105067032763)) (lf 954852741401444376)))) (node (node (node (node (lf 1188989886728962057) (lf 1144003926019784732) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3825655847) (lf 9150548926545760272430) (lf 3825655847) (lf 3825655847)) (node (lf 974935) (lf 1125974681820905480) (lf 974935) (lf 974935)) (node (lf 1153060609606779068) (lf 7382859814) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 97316511015053) (lf 963869287243235380) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091061) (lf 9372063014101892137072) (lf 16980091061) (lf 16980091061)) (node (lf 6376087639) (lf 1107962482066341900) (lf 6376087639) (lf 6376087639)) (lf 3522841)) (node (node (lf 1318945) (lf 8043465042451602014224) (lf 1318945) (lf 1318945)) (node (lf 179225630408775) (lf 108862456250388) (lf 179225630408775) (lf 179225630408775)) (node (lf 1080992018976014504) (lf 78072708431886) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3424585)) (node (node (lf 103365905588364) (lf 9372026939125384740892) (lf 103365905588364) (lf 103365905588364)) (node (lf 61028331806791) (lf 141300532609094) (lf 61028331806791) (lf 61028331806791)) (node (lf 1684415537923154006) (lf 7382286372) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3187075))) (node (node (node (lf 15944059559947) (lf 1144003926154002462) (lf 15944059559947) (lf 15944059559947)) (node (lf 1515577) (lf 9372026952319524274228) (lf 1515577) (lf 1515577)) (node (lf 8120901717) (lf 1044909887723470856) (lf 8120901717) (lf 8120901717)) (node (lf 1056893) (lf 1044943972181000242) (lf 1056893) (lf 1056893))) (node (node (lf 1243039680132481045) (lf 1144014371850010678) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819325087) (lf 1157532865501102088) (lf 12819325087) (lf 12819325087)) (node (lf 17114587343) (lf 1107962482066833420) (lf 17114587343) (lf 17114587343)) (lf 3326245)) (node (node (lf 1324087980348211239) (lf 9372080975723843518480) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259970569) (lf 107762944606244) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722466349) (lf 107756703236116) (lf 62129722466349) (lf 62129722466349)) (lf 3391835)) (node (node (lf 104465417232526) (lf 9371909852132142661672) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436465169) (lf 1157562559563251828) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955258445950812216) (lf 1098986069003108388) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 734170311808974864))) (node (node (node (lf 112711552966797) (lf 783720904101576748) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622745) (lf 8855419042361449857082) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 639588120282644492) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 1126035154961088562) (lf 3318163) (lf 3318163))) (node (node (lf 101165808427144) (lf 1144024267454660680) (lf 101165808427144) (lf 101165808427144)) (node (lf 1564849) (lf 88520081686540) (lf 1564849) (lf 1564849)) (node (lf 1777873) (lf 78072707842062) (lf 1777873) (lf 1777873)) (lf 3162419)) (node (node (lf 128104984289417) (lf 7379454317788934766616) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595131529) (lf 127550328455201) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722695729) (lf 891820483057057812) (lf 62129722695729) (lf 62129722695729)) (lf 3178857)) (node (node (lf 16174686383) (lf 9150485875051465343020) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 8559928836122088685576) (lf 16174948497) (lf 16174948497)) (node (lf 9445854497302006923448) (lf 135247849947172) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 1144003925214478352))) (node (node (node (lf 96217938927759) (lf 900815593925050414) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124085) (lf 9298239990318203011150) (lf 4094124085) (lf 4094124085)) (node (lf 6241820701) (lf 1107962482066227212) (lf 6241820701) (lf 6241820701)) (node (lf 3440913) (lf 108859034009670) (lf 3440913) (lf 3440913))) (node (node (lf 119859250954386) (lf 981902377450422358) (lf 119859250954386) (lf 119859250954386)) (node (lf 1459212463857270853) (lf 1157552657113350158) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16443547845) (lf 78072573739022) (lf 16443547845) (lf 16443547845)) (lf 3522881)) (node (node (lf 7181033483) (lf 9372026936926361485336) (lf 7181033483) (lf 7181033483)) (node (lf 15705260236) (lf 141303753916466) (lf 15705260236) (lf 15705260236)) (node (lf 1675405039931916340) (lf 1108013059601661972) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3539313)) (node (node (lf 33538661834789) (lf 9371927868729675431980) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726248130400518164) (lf 882780298319003656) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9372081034555501002938) (lf 107759387836454) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 1116982327987077144))))) (node (node (node (node (node (lf 1335443) (lf 783715955829489692) (lf 1335443) (lf 1335443)) (node (lf 64325255864341) (lf 9372080991117006307372) (lf 64325255864341) (lf 64325255864341)) (node (lf 134155184308437) (lf 1098953083654012936) (lf 134155184308437) (lf 134155184308437)) (node (lf 68727732084845) (lf 1044943972181000230) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 113260302041231) (lf 981880387217866798) (lf 113260302041231) (lf 113260302041231)) (node (lf 4094074909) (lf 9150666041026793046100) (lf 4094074909) (lf 4094074909)) (node (lf 14832853197) (lf 1044912086343532556) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 1099005860212736104) (lf 3277077) (lf 3277077))) (node (node (lf 10478164998020239958036) (lf 1144034163059310682) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 125907840344261) (lf 1098966829294845966) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129453998121) (lf 882783599538503694) (lf 62129453998121) (lf 62129453998121)) (lf 3260741)) (node (node (lf 1342130966965354506) (lf 8043492070646436053020) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 12249124504285802504204) (lf 141300398391364) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 9298276040563618513108) (lf 134148204118036) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3211639))) (node (node (node (lf 110512261177481) (lf 819744752982736926) (lf 110512261177481) (lf 110512261177481)) (node (lf 3691405351) (lf 9372080992216517935150) (lf 3691405351) (lf 3691405351)) (node (lf 122060287959238) (lf 74774173073416) (lf 122060287959238) (lf 122060287959238)) (node (lf 115457138711704186634616894) (lf 135247849963558) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 114910844559497) (lf 1144013272338382900) (lf 114910844559497) (lf 114910844559497)) (node (lf 4228341807) (lf 630578723279699976) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 9076680866765797359628) (lf 8523604055) (lf 8523604055)) (lf 3490077)) (node (node (lf 1319071) (lf 8043483056850111528976) (lf 1319071) (lf 1319071)) (node (lf 117661570236615) (lf 17247879188) (lf 117661570236615) (lf 117661570236615)) (node (lf 8255283307) (lf 2550431764) (lf 8255283307) (lf 8255283307)) (lf 3457357)) (node (node (lf 3288719375) (lf 6715425577628246376478) (lf 3288719375) (lf 3288719375)) (node (lf 14027448463) (lf 1157560359734657128) (lf 14027448463) (lf 14027448463)) (node (lf 136905775308983) (lf 108856349179940) (lf 136905775308983) (lf 136905775308983)) (lf 3391869))) (node (node (node (lf 42333143965709) (lf 837761900606865448) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639465) (lf 7896134305132256542774) (lf 3825639465) (lf 3825639465)) (node (lf 14564384981) (lf 1098953083654602760) (lf 14564384981) (lf 14564384981)) (node (lf 2105593) (lf 1126008766681628722) (lf 2105593) (lf 2105593))) (node (node (lf 5838921759) (lf 963872585778118714) (lf 5838921759) (lf 5838921759)) (node (lf 12819226783) (lf 141296371859464) (lf 12819226783) (lf 12819226783)) (node (lf 778273) (lf 891790796242714638) (lf 778273) (lf 778273)) (lf 3309863)) (node (node (lf 26940786663461) (lf 8043483061248158040088) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614661) (lf 17247879204) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429788191944845393964) (lf 134148203528212) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3440993)) (node (node (lf 3288719377) (lf 9297942734051098345516) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 630578717172793352) (lf 5436416017) (lf 5436416017)) (node (lf 136905775554745) (lf 108859033698340) (lf 136905775554745) (lf 136905775554745)) (lf 783715955024183312))) (node (node (node (lf 918828892453707908) (lf 918828892922937388) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9150418326558640242840) (lf 9372080998813587701818) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1810651) (lf 1044912086343385100) (lf 1810651) (lf 1810651)) (node (lf 3482023) (lf 1044942872938086468) (lf 3482023) (lf 3482023))) (node (node (lf 10671595667) (lf 1144026466477916236) (lf 10671595667) (lf 10671595667)) (node (lf 1548449) (lf 88520082161676) (lf 1548449) (lf 1548449)) (node (lf 9445732885817342951584) (lf 882783596853903374) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3326259)) (node (node (lf 127555698237576) (lf 8855211858086892765208) (lf 127555698237576) (lf 127555698237576)) (node (lf 8560226109437932765320) (lf 17247862822) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140753663295664) (lf 1107993268392067092) (lf 140753663295664) (lf 140753663295664)) (lf 3244397)) (node (node (lf 16174686377) (lf 9371864818334892130348) (lf 16174686377) (lf 16174686377)) (node (lf 22683533398) (lf 74769340989448) (lf 22683533398) (lf 22683533398)) (node (lf 68727731871803) (lf 1126034055449444388) (lf 68727731871803) (lf 68727731871803)) (lf 783715955561054232)))) (node (node (node (node (lf 13221601413) (lf 918823944650850332) (lf 13221601413) (lf 13221601413)) (node (lf 12617973941) (lf 7600896323561772761134) (lf 12617973941) (lf 12617973941)) (node (lf 1761367) (lf 882780298319020040) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 1107994367903711270) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9346855575561) (lf 1144009973803499566) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107741) (lf 9372026971011221946454) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 1125976880844161036) (lf 16980353237) (lf 16980353237)) (node (lf 3277079) (lf 137447141654636) (lf 3277079) (lf 3277079))) (node (node (lf 990895282853224588) (lf 1135043456478969976) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 117111747289221) (lf 17247272980) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474212521) (lf 891790798927478798) (lf 128108474212521) (lf 128108474212521)) (lf 3211591)) (node (node (lf 3020201997) (lf 7896026204447548293148) (lf 3020201997) (lf 3020201997)) (node (lf 14832738501) (lf 1157559257807093828) (lf 14832738501) (lf 14832738501)) (node (lf 9298262528114529304756) (lf 1126034055449444372) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3375481))) (node (node (node (lf 900812294115631236) (lf 927831144039825438) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 65425170161703) (lf 9371864822732938641460) (lf 65425170161703) (lf 65425170161703)) (node (lf 135254830145734) (lf 8560172030501967134728) (lf 135254830145734) (lf 135254830145734)) (node (lf 140204578889919) (lf 1126035154961088550) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 7674638256168252850312) (lf 927841589735833654) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228309023) (lf 141296371138568) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 891789699415851020) (lf 14967070935) (lf 14967070935)) (lf 3490079)) (node (node (lf 29140078370853) (lf 7379454313390888255504) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 135248588226580) (lf 1646665) (lf 1646665)) (node (lf 1007723) (lf 127550328438804) (lf 1007723) (lf 1007723)) (lf 3195219)) (node (node (lf 7449600047) (lf 8043744273325080887326) (lf 7449600047) (lf 7449600047)) (node (lf 14966972559) (lf 141303619682412) (lf 14966972559) (lf 14966972559)) (node (lf 1144050661371822262) (lf 134148203626532) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 3539325))) (node (node (node (lf 9887797121271134789642) (lf 954855490918711336) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 8120639529) (lf 9371909859828724056118) (lf 8120639529) (lf 8120639529)) (node (lf 14564368585) (lf 9224479997138087886856) (lf 14564368585) (lf 14564368585)) (node (lf 3195139) (lf 1108013059601662002) (lf 3195139) (lf 3195139))) (node (node (lf 152837888065566) (lf 927851485340483656) (lf 152837888065566) (lf 152837888065566)) (node (lf 516157) (lf 725157614727577612) (lf 516157) (lf 516157)) (node (lf 1827025) (lf 1098956382188765198) (lf 1827025) (lf 1827025)) (lf 3522857)) (node (node (lf 57727112241161) (lf 6420178589958019465240) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 141304022384676) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129856700463) (lf 108856349179924) (lf 62129856700463) (lf 62129856700463)) (lf 3539297)) (node (node (lf 7583703085) (lf 8855256905078282829868) (lf 7583703085) (lf 7583703085)) (node (lf 16174948559) (lf 630578721870413832) (lf 16174948559) (lf 16174948559)) (node (lf 136905641238745) (lf 127550597431332) (lf 136905641238745) (lf 136905641238745)) (lf 900809545336029200))) (node (node (node (lf 43432789811215) (lf 1080958479508570156) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228341811) (lf 9298113888429124780108) (lf 4228341811) (lf 4228341811)) (node (lf 1810525) (lf 76968364376076) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 1107993268392394820) (lf 3293449) (lf 3293449))) (node (node (lf 14698127507) (lf 1135020366734786638) (lf 14698127507) (lf 14698127507)) (node (lf 2105529) (lf 88520215658510) (lf 2105529) (lf 2105529)) (node (lf 1876131) (lf 78072707858446) (lf 1876131) (lf 1876131)) (lf 3391803)) (node (node (lf 3154485259) (lf 7379508360984463310872) (lf 3154485259) (lf 3154485259)) (node (lf 14698537165) (lf 107762944606258) (lf 14698537165) (lf 14698537165)) (node (lf 16846348531) (lf 108859033698324) (lf 16846348531) (lf 16846348531)) (lf 3342703)) (node (node (lf 1378133375436881971) (lf 9150539918246993887276) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 6241820741) (lf 1044909887320129544) (lf 6241820741) (lf 6241820741)) (node (lf 13946306040904549089338) (lf 127550328553510) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 900809545872900120)))) (node (node (node (node (lf 40133852274697) (lf 1080953531236483100) (lf 40133852274697) (lf 40133852274697)) (node (lf 16376103093) (lf 9371783754641110941742) (lf 16376103093) (lf 16376103093)) (node (lf 778327) (lf 74774172975112) (lf 778327) (lf 778327)) (node (lf 139105067245757) (lf 1099005860212703270) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 82209907429036952849072136) (lf 918833290969448500) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091067) (lf 9372026973210245202010) (lf 16980091067) (lf 16980091067)) (node (lf 16980353181) (lf 76973062111244) (lf 16980353181) (lf 16980353181)) (lf 3424537)) (node (node (lf 12819095695) (lf 6346364587667236257808) (lf 12819095695) (lf 12819095695)) (node (lf 1026937276964839556) (lf 17247387668) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136904835670185) (lf 1044913186258354190) (lf 136904835670185) (lf 136904835670185)) (lf 3342663)) (node (node (lf 103365905588364) (lf 9298077833243826683932) (lf 103365905588364) (lf 103365905588364)) (node (lf 121509793800333) (lf 1157562556342026308) (lf 121509793800333) (lf 121509793800333)) (node (lf 69827109511223) (lf 108856349081636) (lf 69827109511223) (lf 69827109511223)) (lf 3473785))) (node (node (node (lf 106507) (lf 1080953531370700830) (lf 106507) (lf 106507)) (node (lf 135252682408119) (lf 9298113875234985246772) (lf 135252682408119) (lf 135252682408119)) (node (lf 8120901719) (lf 9002902895471056437256) (lf 8120901719) (lf 8120901719)) (node (lf 1153061708849987774) (lf 107759522054194) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 46732801155093) (lf 1080963977066709046) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341855) (lf 88519813251080) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 76973196804108) (lf 14967038159) (lf 14967038159)) (lf 3227941)) (node (node (lf 160532187643941) (lf 9371864802941729341456) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259986953) (lf 8657354788) (lf 57729259986953) (lf 57729259986953)) (node (lf 59930564993069) (lf 135247849357332) (lf 59930564993069) (lf 59930564993069)) (lf 3391829)) (node (node (lf 12752126127) (lf 7896026211044618059816) (lf 12752126127) (lf 12752126127)) (node (lf 5436465229) (lf 141303753916526) (lf 5436465229) (lf 5436465229)) (node (lf 2039929) (lf 1044942872669356068) (lf 2039929) (lf 2039929)) (lf 3441023))) (node (node (node (lf 112711552868493) (lf 1116985077504344104) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639129) (lf 8855364999165921312826) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 7231763265011608305676) (lf 14564270233) (lf 14564270233)) (node (lf 3260675) (lf 135247849963570) (lf 3260675) (lf 3260675))) (node (node (lf 5972893717) (lf 1080973872671359048) (lf 5972893717) (lf 5972893717)) (node (lf 96718788214909369626001440) (lf 88520081571852) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810641) (lf 891790796242845710) (lf 1810641) (lf 1810641)) (lf 3260715)) (node (node (lf 89462576903014139050622984) (lf 8855148807692109463576) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128107132035269) (lf 107760797122598) (lf 128107132035269) (lf 128107132035269)) (node (lf 13503584176538449985582) (lf 134148203626516) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3260771)) (node (node (lf 11879702701) (lf 9371783753541599313964) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 639585917232857096) (lf 14027432081) (lf 14027432081)) (node (lf 9445854497302812360920) (lf 1126027458379579428) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 981874338628845584))) (node (node (node (lf 43433863536651) (lf 810743601377476654) (lf 43433863536651) (lf 43433863536651)) (node (lf 16845889723) (lf 9372081008709192351820) (lf 16845889723) (lf 16845889723)) (node (lf 6241869853) (lf 76973061996556) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 1044943972449714246) (lf 3244303) (lf 3244303))) (node (node (lf 102265185861778) (lf 1117009266760155220) (lf 102265185861778) (lf 102265185861778)) (node (lf 9445588753034933305504) (lf 882794047180668942) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 133056612303010) (lf 882783596854001678) (lf 133056612303010) (lf 133056612303010)) (lf 3440961)) (node (node (lf 7181017099) (lf 9371846792941266337816) (lf 7181017099) (lf 7181017099)) (node (lf 128657491869900) (lf 17247862834) (lf 128657491869900) (lf 128657491869900)) (node (lf 66528305913909) (lf 127550597431316) (lf 66528305913909) (lf 66528305913909)) (lf 3457393)) (node (node (lf 1482805) (lf 9150548925446248644652) (lf 1482805) (lf 1482805)) (node (lf 7852433429) (lf 1125974681820758024) (lf 7852433429) (lf 7852433429)) (node (lf 140204578660539) (lf 135247849472038) (lf 140204578660539) (lf 140204578660539)) (lf 963859940656201752)))) (node (node (node (node (lf 92918464454789) (lf 756694358199435294) (lf 92918464454789) (lf 92918464454789)) (node (lf 65424767508519) (lf 9371909855430677545006) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986733143) (lf 882780298319118344) (lf 7986733143) (lf 7986733143)) (node (lf 1153060609204125884) (lf 134148204101670) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 97316511015049) (lf 981883685752750132) (lf 97316511015049) (lf 97316511015049)) (node (lf 12684992669) (lf 9372081028500401651824) (lf 12684992669) (lf 12684992669)) (node (lf 6376087631) (lf 1125976880844259340) (lf 6376087631) (lf 6376087631)) (lf 3375389)) (node (node (lf 270367) (lf 8855121781696298680336) (lf 270367) (lf 270367)) (node (lf 179226167279687) (lf 141300532297748) (lf 179226167279687) (lf 179226167279687)) (node (lf 1117020815994978472) (lf 1098956382189486094) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3457353)) (node (node (lf 12617883788) (lf 9372080982320913285148) (lf 12617883788) (lf 12617883788)) (node (lf 61029271330887) (lf 141300532625478) (lf 61029271330887) (lf 61029271330887)) (node (lf 1684412239320891446) (lf 134148203528228) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3219847))) (node (node (node (lf 42332338626571) (lf 774711505823563816) (lf 42332338626571) (lf 42332338626571)) (node (lf 3825655861) (lf 9372080995515052818484) (lf 3825655861) (lf 3825655861)) (node (lf 5973385241) (lf 9003056017858387312648) (lf 5973385241) (lf 5973385241)) (node (lf 1056889) (lf 108858899480626) (lf 1056889) (lf 1056889))) (node (node (lf 1243039680132513813) (lf 900822190994817082) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 17114325179) (lf 891801246032773128) (lf 17114325179) (lf 17114325179)) (node (lf 14966972575) (lf 78067741655054) (lf 14966972575) (lf 14966972575)) (lf 3162407)) (node (node (lf 161631296618535) (lf 5829873772398985314328) (lf 161631296618535) (lf 161631296618535)) (node (lf 99135164195684672269221896) (lf 108862456250404) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68726792233005) (lf 108856349081620) (lf 68726792233005) (lf 68726792233005)) (lf 3539291)) (node (node (lf 12752117902) (lf 9372080988917983051816) (lf 12752117902) (lf 12752117902)) (node (lf 5436448841) (lf 1157562559697469558) (lf 5436448841) (lf 5436448841)) (node (lf 113643749955258445145505848) (lf 1107993268392067108) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 734172510832263184))) (node (node (node (lf 774704907479523460) (lf 810742501865848876) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16711622837) (lf 9298239979323086733370) (lf 16711622837) (lf 16711622837)) (node (lf 8255152219) (lf 76968230027276) (lf 8255152219) (lf 8255152219)) (node (lf 3326211) (lf 8560181070686570725444) (lf 3326211) (lf 3326211))) (node (node (lf 118757994471560) (lf 954875282128011340) (lf 118757994471560) (lf 118757994471560)) (node (lf 1564833) (lf 141296639819788) (lf 1564833) (lf 1564833)) (node (lf 2105561) (lf 1098956382188896270) (lf 2105561) (lf 2105561)) (lf 3195187)) (node (node (lf 128105521160329) (lf 7822176175558769311768) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035209) (lf 127554154201126) (lf 128107132035209) (lf 128107132035209)) (node (lf 111225898279995991998988336) (lf 1044942872669356052) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3211625)) (node (node (lf 11879686313) (lf 9298059827641410191404) (lf 11879686313) (lf 11879686313)) (node (lf 6107619413) (lf 639585921259388936) (lf 6107619413) (lf 6107619413)) (node (lf 9445854496202495295672) (lf 137447141638180) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 734172511369134104))) (node (node (node (lf 113810124972175) (lf 918829992434565166) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094124077) (lf 9372026966613175435342) (lf 4094124077) (lf 4094124077)) (node (lf 8389369933) (lf 1125976880844144652) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 1098987168515063878) (lf 3457297) (lf 3457297))) (node (node (lf 119859250970770) (lf 1080981569252753494) (lf 119859250970770) (lf 119859250970770)) (node (lf 178125984563269) (lf 88520216379406) (lf 178125984563269) (lf 178125984563269)) (node (lf 134155989721284) (lf 78072707956750) (lf 134155989721284) (lf 134155989721284)) (lf 3547567)) (node (node (lf 7181131787) (lf 9372062965723380514840) (lf 7181131787) (lf 7181131787)) (node (lf 15705260238) (lf 141304022384690) (lf 15705260238) (lf 15705260238)) (node (lf 1675407238955171892) (lf 1126027458379579412) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3178869)) (node (node (lf 33538661834773) (lf 9150666019036560490540) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704738771141) (lf 891787497707962376) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372081034554964132026) (lf 107759522054182) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 1134996726496591896))))))
set_option maxRecDepth 524288 in
private def p30647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191452a8fab0052009c4b9893102460f240108a4508fe14e4076803b013219ec306c6630e4a0e1a076c6430c9229443228a550a722ba40238a408043190c3248a510c8e294c52585051372009c498802912e600847d580ed0c1a1b544e8804514833dfc4c846d585e60ba40d0460d8c8a190c52a864914a20bcc1748ae90a76065c4e840ed8c86192452883c90246191452a88bd0c7200ec04c867b0cc61a843d38ac7132201744e8800901da14ec14686d516ee2904138860c958f19143218f8f14a9292e321864914a2191452a84e309b2292c29d853913a229147d78fa51f520e6401d805700ba24c44c8812503aa120c1478ac70cf63ec633186a102113ebe321864714a6137c17a82ef04a23ec47cb4fa58c86191c5298a4d087a191452a85730c9229445258539148a14ec4e8863905e60ba42e087930cca19f47d78f95126207547d24faf8c86191c5298a4d087a191452a85730c7217043c986650cfa19245288a4b0a72291429d89d105e60ba47d58fa583422b1e01d8057126204947d24a4b8c86191c529864914a2191452a8639158e2e841aa835d1f56292c3ba86650f263ec47d78a4d0ae610f42e04faf8c86191c5298ac71f622e841aa835d170e2e7419783e91f5e10dc18f83011f673adc3864fb1849e09444dc802912e53ebe5638ba106aa0d74321864914a23eac52587750cca1e4c3238a530c72137c26c85c11f5b15c42064a4b8c861924528863909c61364268856307820eec1e48a45149624c41cc809b07653eae0e981d51372009c4984fa98c861924528864514aa0c145228539158e0d745d04fa783aa3e961e480989f470a243094fa19322017408746d58c86191c529864514aa137c26c85710ae61b527cfc28f090617043098f9d8f223e6e3d487a69f333e5449880151f2f03944b94f9589c60bd4179805701611af63858efb027104c65a18b830d7a04c27c9c6bb0e131d043844f17843228aa35ec6bd1e2e0c0a7c8c66b0d393e3e241828f02113e365ba827117513e2e5de827116f53e2679787909f0f0bfc7c2c4e90e023e0e3ce87509f032ba40c78b449eff136417a82e9021d3df6576864305e60ba45a48197031e27427bdcbad035a2d9a7bcc2711db93dde13c80fe8e630f9c32bc0010e621db432b4f7589c6137c007800b06d93c3e36081428d931b24787831e9ee7082409c4f718c8612f42734f6f8a26177a7b6c4370c7e091415685991ed70b5c2df8f699e921bda7b3cf4702153d9607680089e8b13247a283fc9ec718ec23885e909923d8c313462b899218ac7b1c7b10e853d8617582db03693d7e22784069ebb0f342588f5909ce0dbc22783168ad319241ec85689eb719242b44f59890a121c18b4f57961e2c3417b46f58dea0b5a74cc4e91d3206127aac55b0aa93d4e2b585ae9ea3089c6a44f4f8ade16b27a6c63b0c7e25fa7a5c66b0e9d3d2633287929e8f132435087a90e892c5658a81029e8b1d147a1c7a90e6d1d2e334874b09913d0620d8dca8e531d343944f3f847e166c79ec2d70c561bcc3d8c7b30f611a363cf868c8dd31ea43744f3b88aa177279cc4fb06292d3e28b85de95af2b6456b82f6969b2d345a782f69e6f04ac79884df05ed1bae085820d0d461e543754f358ade13da06ec12b01b93cce1e9830506d92c5635382d70cd21bea588cb11162a0bda4a5c1270256252a36bc76d0dad038e095845701c53cc609580e28cef1e2433b4417882e104c264462b8c7618aa797c7a90d413cb632085611e570b5c3bb87790df13ca631e86410a853c9e3c487a09e4b1dc4395c7b30e553c8e36887658f3a1d92790c6c1027d3c7e3a984e88193032453ec6c50d1f1db43474a198c9219143218a830a9a29f24e1c6451386286278ec2f305d2003c0d047158e821c5278dc0390356062278ccec70d7d198633086da9e2f19843854f158cb61b62789c6610d913c4636483211e1f198438b4f0d8ca2050a32cc6e30cb23c2e32b80009e1300340044f0786423c161f3870f8e1e1e7c3974f0386063c06380864d0c97192c0004eff8a4a13a236ac4071499195636a81350caa1ada77ec3f31dc53bee33086bc9df314b47514ef79d36060a77ac00f07220c5a779c2f305d2003c1c88ef18332019a777ceb70e593abe0008eaf02711a163ce86849ddb15d42b98eeb83e63b6c1f24ee98e821cca773c75709d13b962bc8ee389d20f943abc7571dc31db43984edf880e0c52360c4e90d821e7c3a94edd87ce07d476dc7330e821b9276cc1b302853b5e0a681409dab08a475dc4e91d7607d2769c00f0011194636086510dbe07d2768c0b7165907be0f781431d9f3a5c36f4ecd8ca21b040a04ecb8eae13a2764c6dd1d8f1e743594ec59d823b0e75d84e89d83080c0f94ebf840a3af627481f31d771d5c75cc76d0dc53ace74d8186944b166c5124a818b322a024e1c6490c8a3acc4e146538ca6000275bc79d0e013ad604d80889d671924322853d0a7e288a4e3c1430c9f193c36049c3938e14e44e1465d89d21d6432dc65d0cb60002758c0011d5f1acc3ce864a9d5b06445a34eab86423aa6387864f8ca2193c0004ea78ea63a963cf870e9d4713a474c81889d431e2436a4e9f8caa3a763aa84e89d3713a474cc6d50f121d52369c6d31d2f1e7c3604e95878a074c28385609d27138c26f832306c5) (ReplayFast.packedGroup 6 0x192417982e105d20bbc79b897d09c60bd47bf80b1127619b451e8a6b002e2aa402383e51d4e1cb4187864d157a1c041814a3d89be136418584048cdb190c32484df09a20bd4170866d093e128c24e8a7f13622a3c08d83ad084d19b632286430c922a7c51e8a610bce19b251ecfb905d20b8413c466d8c8a190c3248a9f051e120c3238a9d0c720bbc17484630e7619b43d2860f0ae215d41098a3c9f73117432286430c92137c26882f505de0b8429885f90ade08dc2148021151e03147d5c0e112f93e2614784830c1e1cde7ce85bc861f1924321800d06120c3c5358a8b1f72190c32484e305e60bd47bf80b11276137c17780e5155e005c4be46a18c86192427182f305ea3dfc058893b0e6e1a843228a9f090604843238a9d09b215cc21e8fb91f560ff402382f91f113ee6324864309be0bd417780b501ca25f27c4c3991d4d3dfe32286430c92191c7bf8f8913623ec44be82ef05c2030c0608a8f004208dc2d48a2f1f7a13f42c44fa182463e827a9c6470c863d4a34bc7950d2d3e2617782e11f7208dc32186491f6225f448682ef05d23e24769820f1f7b191c32284df09b22d9c5174f898c8619242c98647153a3ec44be8251088a048c01d8645153e18e4073899d145e120c147857102123e242de4fb98c8619247d8897d0c8e3ee42d7856b145f19143218649153e191c54e84df09b20bbc1748213080e28ba7dccfb900413eee56580d316593ee632186491f6225f426f84d1085203145474a2f951628bc51e4fb789f614627b4cf6905ad3ed609180d901321a5c3ca867c96d306c45b44fb185ea0bbc26f80e09e8f3d1c0844faf84a216f406c87991f5b1d3434d4fab851e042a7d1c5751f453ea612585c08ccf199c33f47718ee23e963d986aa9f430364526810a9f33168436f87878f3e1e1a7cbc6470c8a190c2b585ad0b5e1624207821b03ee3e561f18edb03e13e3e5158a029da30bbc170823294e714640b14a038c9219143218a0314e62a7a563cb7717620bbc1708ac6968b25fc2cc897a94e714f45034a038c92190c29c853f140528be2ba8ed093cf190c3248a730c8a29dc517853b13cd28be5bb8b450c863dfc517820116493dfe17782e9041d3df61ae83129e3b0c0c78bcf93026d279e51589e69d4f0bcc321864514ee192453982e90342279c29d8f8097433a9c2744b9d88da17e25b3c4050b151bae09086ea95d3138c17a82f3004e02c2563cb67046a08a40104a539f0a0c0a528c75109d1293e1fa8b82949b1a843d486949497199c3bb4a45888a3e7a521c2ef05d20862515c2f305d206624e8c6490c8e146c0148518937317041a289918f2e16463bc871e8b171644276858a92e7002c00449318e3a1e543ba47738cd61b3a010c0210ee604c626f84d9080d008609884f90c8e19240108518826315c43b983e90c861924528864714a6008452185030882191452a84e309b22e8429d853913a229144b983990076015c02e893113222b1c127824b026125ce321864914a2191452a864714a600845218503174214e452283910c861924528864714a6008452185030c8a29545d0853b0daa27423b9c6430c9229443238a530042290c281864514aa29342b987731372003c78e8f7d13a225cc29d8ba093730c5479c84fd17491dce322864314aa191c5298a4d0ae6192452880211486140c27184d905de0ba43b98a45073200ec4dc8973175e14ec4e8805700ba24c44c88ae904963c5a4dcc4d909c6190c3228a550c9229440108a430ee629141cc803b0c8e294c28182ef05d22e8429d89d100ae0174498899115d2092c1078a2a92e7192432384f90a311dce29c82fb170d0086321864714a61924528864514aa25cc5228539004229342b98baf01da2e1c1fa8b2481db191c32282ef05d213f410785908043138c010801309be26e41b5850114960be4321864914a225cc52283c10c8a295429c847f0c8e294c31c82ef05d203b401d83890e4a1c9c33186670ee61eac2b182d50c2615c42ba8f169373292c321864914a2191452a8973148a14e401080130c8e294c17982ef06962e842828169137103b63218973148a008400984e305ea0bcc05880ed1261292e26f84d9080925ce01080130c92191c27184df09b225cc525830506da146c27c840c9497190c3248a5112e626e401080130c8a295426f82f505de292c29d8f9913a1292e322864314aa191c5298a4d0ae619245288973137214141c08ba1175e13e452749738042004c32184df05ea0bbc5258b2501ca034c4b94a4f865e190c323864509be13442c8858703ee15ac5d88b7703e21b74326870105fe2e1c1a58b9d084a10645274a4b8042004c321864914a2191452a84e309be136429d8faf13a23e544988a4b07320db401d805d0a0226445748a4d1efe3eb45634f7f8042004c321864714a6137c17a82ef088a3e5a563c6450c8629541478483024a191c5298639158d2ba6322864314aa0a3c24181250c8e294c31c8573087a2b1e2e08fb10f21292e321864914a2191452a853b13a23ebc01080130c8e294c31c84df09b20bd417782e905f20c145268573087a11ec52585010b821e44331873707fa03944b980b51f41292e010801314830bcc177816a8043190c3238a530c92294417982ef1496140428289b902d6190c3248a510c8e294c52585051372)) (q (ReplayFast.packedGroup 6 0x15dc54643f987662a0a089c6430c8a3ec44c08a6d0026044c32286430c8e2a841288237061e18e426f84d905de0ba410c8a3f07f219a459682f9016e1a02089c6430c8a3ec44c084d105c20bd408d89b314da004c11b8b4902262bd21fcc6450c86134417082f5023626cc1048af10227044c08f86450c86191c5508441061e140c1e282370c72137c26c84d104a2030c549842d0b2616fc3c987970f321e543bc874d0e8e1c7c34d84c9068a03641fc82f90d03103454641bd876606f4322864315060c3c513854f0c8a190c5418a2700e22c12331c77b0b771d34340441783aa0f2404a4237882e14044b485710c8a190c3238aa10c9218e417a84d905d208dc2dd86b1021e267c36a898104a211142e087930f2a19f43318ae90a35198e0908013061e191432182f305d224f40ea83c90cc51b5620b823712d22742358c417046e25a432286430d6227444c046b1807608dc00984170a0215c432286430c8e2a8418786390246094422285c10f261e5433e86b11f4e24f2358c647046e105c2dd89690c92009c28d4663813201140d08a06846f16ec20b823706961ac211bc6450c860bd417784df01ca260426f84d1084e191c32182370ad616b211bc6450c860bbc17082368b77191c20b89690c92146220bc6450c86191c550830f05ea137c17785bb01ca260420b8a6d0a062c8c0698ac4882f1914321864715420bd417784df0b7603944c0844504a20ba426c8417021e00ec4b4857112260c3c31c84e306da3dd417c800901ce03bc4d98a990daa164c2b585bd0b0e1e4418287a914ee1c941e08473070916ee17484d905ea105c08789690ae2191432186471542244c187863909be134417780130016002407389b301c21b544c0856b04a2161c20282f90cd229b4061834d1335105e32186450c8e2a8418784e309be105c2dd836d126d16ee20b86430c8a267c3238aa1061e137c26c801312fe094422285bb0a06141453689bf004e198c49e803b03aa0f247da80b5080a2a322ddc4170b7525fe20b86450c86191c550830f130225fc01489bf0a0a16ea4bfc6430c8a105c3238aa1061e24de53685030b77191432184df09b2101449b8a8c882f190c32285710c8e2a84187863905ea137c17782f9082e29b42dd80130cd2094407089808b770c3c32286430c8e2a8428182f509be0bcc17780e5158a260400d816b137d105e17c86430c8a267c2b8864715420c3c31c82f509be0bbc20b80e51302198c128844500760e4453b83c1090229044df85050b821e4420fc7a90e4a0e1220bc6450c86191c5508417049e09444df80291301105e1a680130ae21914321864715420c3c31c84df09a216ec4c08445082e14144df8027127a07541e4899d0b7a164c2128a93083e29dc1828a8d016a25fc58f441f8242120402380990d061bfc3a7841f0991267618783c903aa191432186471542111409087930f321e543a6867d0d36026406c8047016a29dc1828a8c882f19143218647154216ec4c08445069a04842b8830f0c72137c2688b230b8202d43c98a8d0f2a0c143a38a770782120420b899b884e2a4a2ddc34d002604844b485710c8a190c3238aa1061e18e40128029127a26fc0ea83c90a0a2e644bf8ba70b7615ac3c985870f2a0c1433e8a77008e02624bfc6450c86137c268897b8b2610642128a928cd30f142818441137108de11b866892d313f4358c6450c8e137c26c82ef05d210143584937949e2c8a334c66914a91e9e2b5873989f213da39bc19116851b56322864309be134417782e1085208dc54980c700411ac6107858a8cc7198c76880208d4f00341a683128cc7086c7a982f505de137c07082e909b2043c36a8571061e190c26884290d6219a4353853b0cc603144cd46a78c8603144fd466384363d4c26f84d1085215c436a82e909b20bd408782ef01c21ac433486470c86198c0628a908cd3191432180c51525198e222824302460c3c321863909be13644ce8483051e1ce405a86130a0a140c3d387ad0cc619a43c886a70b7a04242cc89fb150a26f45348045009610145748305126d1ac618786470c8a190c31c8969129225fc4c0897b0d620a3424182450a7610dc39b8612933b120c1478613020e25f63d6893b8e9a1a9a39cc25114891c061a680308d63191c3218b448d4313f427b466b8cd61ac2336cf2b0ac519965b08ba704522dd2187c6490c86136417a82e91efe0c3c087899c8c9b0d3401645a982421932187c6450c86192454f828f0906191c54e84df05ea0bbc18780130b522a2c7d5843d0242094405a864d81b2293408345a9861e1924321866d152e137c26c85a9080a1924321890d1e1116a63248643121a137c26c84d105ea0bbc170800301e603842028407136225f427e80c1018600845478237084e16a427b834d06e60c4a187c6490c8619b454b8f7f121a138c26f84d905ea0bcc17782e905c202c479b893b12fa1934545830f01e628bc20289b109fa03040618021151e08dc2d484f706ea0dcc0ce8a7f010e279c501806f16010c3e32486430c9a0c3c545464d8c86191c3248a9d05e60b8417482ef1e6e25f4128844509c60bd47bf80b11276191454f828f0906048431c84df0ae602d435081070cc61a8c34a87910cca03642e08739002e14041fe8a6b05f20db2187c6430c92243400483e90c86) (ReplayFast.packedGroup 6 0x190c2d7821b0eed008601086470c8625ea3bbc4e90eb23aec3a086cf0eed17be29586230bdd28be3038ba4944f188c1874a258a4e14ac5d64a1f8c8a190c236856f0bf128761028b32941b3aa418e4a0b840604ca503c21b081e1c8a271c4e309be0c1c1b1497f92fe2db2010c6470c86281c5408020940f16542cd8a48940716e42cf478b8eda1e2a4fdc52d1e4125ee4bd8a7a937b26f45db49d19d363c6a4dfc1ab16d126f620c8b9e937304e4359c4e91f061aca4d9c6490c8a0c3c54a85e514b926c62928eca933f1dac388499d8a56181c77f85ed1e4e1d523b5c7890ed5266e3ce86b302691d4e3a98efe8a430cbc0a285208bdf17bc74f87a08eaf0f9c3ab8efe9303149438f497f844e2dfa2abc7890ed6155a4bdca470b2e29e24b4c41b1d5524f636486490c86295c2a68a58926f086c75d46db8db617bc37887a292273b9c1f347938e821dde39983e68d831b040a0476984e21d6e1138eba8d03191c32186810eb6165c2ca8a0a8eb7190c32386810042166450f47258f3e1da2391cf1102851c7e3ad84e88dab166c2f746cf8bd2179c02c46c98aa2153c18746b1824202d412680d88d3b03641a186cf0d391aae00b81cd008a3ed2087c4e109aa0a6c087469983c202b2341c4b908491a065068a2514390da61ee81e9015d0d9e1b384dd06d119fe151861c85ab045435587b30cf21a7c04a82d5021119a61e9848709cd15863208560881b0f6c05643f98392157a19fc585091e186a185c129021d0bd61478610846f003427d8f7c8433112425b83cd09cd05ae21d82fb067d04c617384db05ea17d430e411382420a2c022810a81cb080c1048d4e811f113407040598432044c02c80690c8a190c489830f011e004c04d8009127a05ac09281d50792025c4cf86791eca039c07787b314ce26cc54c86ab0552128c08a408f846e0bbc17486430c8a137c04784d9081a2a343238aa10262190c32282f505de137c0728981046e3eea089c08f0016044a10cc08f046e191432182f305d2065c3348a071692063c576416b811e08dc322864309be136417782e9081a2a341fc80b902d5023e04782370c8a190c3238aa105ea138c26f84d905e60bbc174800d001e043c058821901ca267c49e8a3f130202cc5968aaf0aee005c546830b14d918e63648140811f023c1fc41318aee05aa047c08f02620d743404131811e13ec11b84df09b23b7a047c05900d208dc32286430c8e2a8418784e309be0bbc174808f02622a3421e86390a06141453689bf06d6009c01480130d6224f44c081250792025c128867f0ef21a6406c80b702d7084c51f4131846e04c2047c30f0c8a190c3238aa1011e29b42818638811f0d3432286430c8e2a8418782f305de05ac4df85050c71016632286430c8e2a8418782f305de016404786830d362bf4281850514da26fc1a6816a8d371924323834b1f6d1a0e11b808f0cd22c22047c059011e1a0c1aa834b022708dc322864305ea137c26c82ef05d208640728669081a28fc4c0811316591a0e0478059046e1914321864715420c3c26f84d905e60bbc17482190c7228fc28289bf02d60d3401483f9081a2604089c0b71519023e32286430c8e2a841878a6d0a06023c0898639846e2e945a186450c860bbc174871e82270c3c322864314da0f143238aa10882016418c850306861c843a68799046e192431c82ef05d2146427d82190cd23ea451f408f8c8a190c53682f509c60bcc00980af127a023c08941bd849e056a089c6430c8a0bd417784df01ca260411b864715420c3c00b868315961a6c55740598c8a190c17a84e309be0bcc1778113015e24f402c80e5130206f456a8aaf011e2bc21b2c39100c10166322864300b2267c27182f305ea044c057893d1de60d92341c445079207540928503002e02641a286830d9f1bfc39143658c86191417a82ef09be03944c0823709c613641b2840d14da2a3400b80b5155d0166322864312261b3c004800f00b601643928a068d9f08dc322864309be136426880ef080e109c54c8a8d07be2a4a340c2370c8a190c17a84df09b20bbc17480e513023d7c1098a8d016e28fa089c6450c86191c550830f05ea137c26882e10226140c2828a6d137e00a44c0811b1366030c4cd43f9846e191432182ef05d22cb410c8b0f147e080c58b41bd846e191432182f509b20bbc174810f0432267c0598a3e8227190c32281bd02260fe41ae8013046e1914321864715420bd427182f3015a009c012803b137e260412784450d021b545468725140e014c4cf86cf050e290c51f47258c86191453b8237061e14f45d78b870d362c9236ac23709be136420646818c8a190c3238aa1088a00ec11b84df09b2015c02a8a07133e0a2c34086cf816a11f47d043f982261ac418786450c8618e417a84e309be0bcc57e836317320fe4367856107920f0449e8a77072202b2367c113046e2e9435880130c8a190c3238aa105de0ba43bb877d0ef21bfc36786d5130200a44df824f02b61c7e5918219041228fa36ac797173219143218647154218e426f84d104a211144bd85be8d630c3c322864303a607544df802712790fe6322864309c613441d083f88d3708dc322864309be136417c83fb0d0106f649e84e309a20bcc17081bc8cd308dc32286430c8e2a8426f84d905de0ba410c840d147e))) (q (q (ReplayFast.packedGroup 6 0x188c78f871f1d9601643c386e71dc216741f383e30ae61b3c1f48baf162e07ca563c4ed0c8e190c20785ad1762188c5634fe589da13ac7f1c6450c862e727f0c41d12253f7e76381389fbb06640324a0f9d6e0c0a49ec93d141d3f6e1c8837a9fb3005c7da450f8056143c0164fd78332017a7eac2711d753f4e5bf8ecb1dc21c7c37381f103ee191c3228fd3177a162c2c483e90ad60f8c20e8bbe9fa728745bf4f81832227fa2aec22b0ab92d3617982ef05d20b845d9819116992b667c0819103262b623c7c78f0f62189a7e8c30b01ed3d1e090828b00963d1a7e7c40f07cd3f36311859c9f972d3c2a34fc984521c8a7e3c14d027d3f16070802c9f873c547bf4fc1841204da7dfc2ff1d6e1b427dec14d026a3c6409f4763827e3c4c3b14fbb95020c827dcc7090a913ede2968f7e9f6313a43848a7a9f5f1c5418e46db8db606227d5c57913713ea61f987a89f4f06cc09f4ea99d520c027d1c3f307c13e167c283009f43215442d854d10812886447854b111128460d6813e936719144d9854d142215345104f9f8b722ed27cbc58707d23e5a7cac1ad1e1d3e4e0d681429447152c5114b6d8f163b2a510c5e51441284e5b68bbf04522dfa507ca0f0c92190c50b854b142515262a484e88dab09c401b86d49f130fd45934f83826a3b3676686b49d3306b474c49e98d92192432189e90a9a27aa7bfc03703093df620d8a3e9eeb0ccc5994f6f9f660c72599c31d16661c327b3c55b1ecb2d3c2a24af995ee2be42734f6384ae08d27afc41d07c53d4e11581f49e4b0e8c79285609e970fcc2bf4f3f845207c279dc3d51eb53cde1c086a69e570fcc6a34f1b88a60382780c1e30acd3bfe3c586c4960310745804ef388320c7a76fc45d07c93b260c9804c9d570f8c754c32f1d4f103c195476f8cc21dba55ec35d15793a7e75881349d37180c2fc82970c3d3a5600580308bb709642ed4b6996d201825cfc2ff17333e4c09a423b9d42061a11cc23b05b608e25c3c33305fd2da614f819896c3053c0a04b4f8eca29425a2cec715d12cce75b82fe96473c0417f4b1f879e159a58bc1f70b152c562ad850c961f075c0cc4b0987ee0f8a39cc56d0e712c0611880ce95fb0cbc17e4af583b606da578c347065117fe1a583288bfb17fc27885fc95d3052c09a4acb83620612562c1b11d312af60068f38955f08c40a14aa98d5e0b5a550c68f019908be7a487b6843f08bc10f86fc953f0d2c1954a9d97420c7a54cc45d07cd2a5e27d84f6952b0b8c0cc4a93865e0fa418a4a9182963c822cfc59f0a120502547c1ab03092a360c881389517026c0174a858b7215f23d4c7a909d12a0e1898317065e0fa418f8a818e1e0f8a53fc65b0dca07c253dc3f3060529ae13a8a6a94f307c405b83e294ef08140f84a6d87ae02ba535c27705ed1e463c88f9b0c1d29a63a486dc94cf0e5c18b4a618322295252ec1f70b1929661f983f71a55295e6de83f51a6929560a98134949f051409a4a4d9dd21aea524c6750db1291e150861e948b080450f4a4387ee08147ca46558caa061230ac56d0c2a1802520c3e307020fa41884a3f87ea1e7a51ec203143f07c43d9cec902711a862b686a08abb3c7c3c3859e831b15740c685448f3b09a43ce47a99dd20f8a3cfc3e31dde0c0a3cec5a107ce188422e86028f2b07b409c42d582420b523c4c2b11e7d1a76221869c8f0304847b3477f82422c523bcc2ab1ec51aae1e386aa8edb18f47c446eb850e1baa3b3c63d1f3d1d7e31f8fae8d6310fc35843f98c820fe20b5c3bf02d51c06006870085eb18f417a474d8c7e3e8a3a0c6471edd1c8612a82328dff191c5a745c18c7e17022dfc63f0b7d04260908108820f048408341038242040a082c1210209042e090810a8c4f18ec31346298c7618a22dec63f0b7902660928098812b049404a45638c82158a06cc12301b1183e31e860e8c2718f430946118c7a18422afc6410abd1aa637f86a88de31d3439046af8e9a1aba000c6f100011b9e37886e68d271bc4349468b8de21a2a338c6f10ce11a463a086908d131d0434446758e8219d2337c7410cdd1c9e3bc87268e3b1e5438e473d8f521cf2377c7a90ddd1cee3d9873a8ebb1db43c046878eda1a1a3acc7890ecd19ce3c486728e9f1e7c3af47498f3a1dfa3a3c79d0eb913a63ac84e889931d3c26447458e9213223a1c74709911bee3a284c88df31d0c26442d78df60b5a32fc6f905ad000632f8000822b047c08a4097824a025a50cc531143d0cfe322833e8f43191c79d467f8c8a19fa34cc12d0d311036096840c86cb003c1b2408f8256023a20bc125082d1d563648a18816304b405840ab825a02aa054c12d015102be09680ae815b04b4056411b824e046a2b3c6490acd159632485648ea3190474a40df8256037a070c12b01c1187e322861e8bbf191c2ef46378c8618da2eec6470bb9176e32385da8bb3191c2ec45d78c8e175a31ac6430c6918ce32186328c63190c318461d8c8a187230dc6450c351866322861886d304b41b4473382b21bde16b86f70d971e5436546d583ea1b540c346fd85ae13247a586fc8de713a44cd87508dc71bcc16b46d785ae1bfc37e46d58dae1b8a340c09b00c506fe2748ebb0eb21d543a087890e661e8436a83e6837306e416e81be80430084364868092f73a9435a47778c8e) (ReplayFast.packedGroup 6 0x1cda010c97f0042181c02c86230a4e191c321899d04e22df42d685af081e03b42ad854d16ea0c1c32486470a3605144bf827104361c7c789813d16a103b64bf86070a4e0c1c74e84e90eb23ba47d1854307c22dc40c983e91dea03b2010c97f0a4e0c1c32386450c8613442d689f70b1207dc0108b7d0bdf09c475e40218c86191c2d6830705e60bbc170862313ba08d40db802106e20dbc48384f689a30c1c323864513e627dc2c3858907d207dc4bf852713f2134413885ee89a3137c2688b7d16e2273434d8b7493f325fc29383070c92191c2f784e904e21c245be89cd0c462dd47c78afd0a311a6e34d84248bdf25fc2f7871f16fa1b9c0f949f792fe2eec7c585ee93e7103c4bf86470c8616bc10d89f31ef22dea4f9c647060e19142c383e9081e25fc29387a893e33c5c18049c5872208da4bfcbb30a522dfc4f889c50e3e2ef43738a1d16fe25fc0f849f1976614a41838a131fa527be22e8fce8de7192432386f293db216442a853b107d18a615b862893cf0fcc3cf46fd895a0adc37e49e5840a138a4c2cf1f0e9e2c524a2c985018225124f1c40f1485278627984f50bf203d42fd49df813600b220bc109082e1a9633386a493bb3e3c4f349db84a211142df89d98ac2292c3cb49cd8ab6289a4e2c3070c8e19142b58f9681db0fa40768aed07ee2b524dfcf271d42061c29f85ec936f07242a683c90ac2198c04b49a1832204d24adc9a1136e030c4ad49bd844e07c23c9ceb115d11dde01c8ea28de71bcc538468180161a02379c6470c8a29d429d89e48a933d243a1452196da3f32271cecb061b3ae40f84307945614841868bb7060e138c27d84fd1f3e2e8a271c4eb09c614842a48793175a14a43248b8b0de61ddc4f189f51d963b841bd837d064611744ed82fb07c11dde322852109d6138c5d685490f261bcc4de8b8b0a520dec1be845d06461ddc322853913be3b2c17d8ee107c126f64fc853913c11bce2908b8b0a920e043bb43078a4215243c98bad0c92191c3228a0513fe14e44de8521175a14a43798a511d8e1e4c323864913fe1914502853913ca2e8c1838b4713ba0dde2838134861b1e4c2908bad0a521924323864506ee28144ff853913ca26fc27e830d168e2ed47d589ee937f14845d683770a921e4c323864913fe19145028539137b2e2c3bbca3f164d1bce3c985210c8e137c26c84fb09f22e2c2018bb507e627ba1bbc5210a921e4c32284df09b20ddc5d184fb09f22e2c2018bb5168e0fcc1f189f10e5a15d47ef43778a4215243c98bad0a520ddc27e8bb50f52191417782e90ae615dc10889cc86ef14845c58f890a422e2c5d685290f262d1c280877706ee1424379437789d614845c584ed0c86191c2d685490f262eb4294864913b60c0474987050e0e1d64770854507c20e0422e83768eef140c2828b99060115262908bad1d5a13ac2718521081e13b432186470b5a2edc19683ad160a00e45d685290c8a15242ca8f8f13ce3a741b78ea10bf227f40c386cf1771152627182f305c2103c2908647065a0eb40dd8b05137e2712271c52109da191c3218bad0a52138c2d68a19081e2de43bb8bb889c714843248bad0a5227b426f84d1084a26f45288eb70a9227d429c89e109c613ec27c8b8b14f62ed2271c64713ee19244fa8ba309c6140c4ec49ed8a421e4c32282e905c227b450c8b7904f22ee413889d493db191426f84d1084a26f44fc47938a4215267568bac8a8327cc5d845218a4227b4563852509d615242ad87931d3a1d643b58f270a820e041be837b073611742aa816d0bd91e4e4f68ac70a92156c18786230a421e4c4f9c19116951e4e2ad830f0bc62c5a2a4c9ed0a422b1c27686470c86152427d84f913e614ec303853f061e2e3c3118bbb0b5a103c3c949f393da016431184d90a9213e426f84fb0806148456385250c9219144f98bbb17260fcc5448a510a7a283a4f9c9ed0a422b1c29284ed0c8e190c2d6840f0eee064459d473780b219243228a23143515262908737158d14864f68ac70a923e3c5a189ed158e152402c86071f1e13b432186470a4216b420784fb09f22e3c3c9ca3f1659152629089ed158e14943c985490bc63f2a2a4c6470c8613b42d6840f0a4a15247b249d38eb215123c9c2f305d206644f685e1158e192417482e10f2614e42f2827913a51e4e275838106fa117427686430c8e14842d6840f0c92191450085498f261522290c9ed158e14847c786230a4a191426f84d905e60ba44f98bbb0c0e2d3427d8b9308060fcc0cc89f0969b14945d3855b169e150a4f9c6470c8a137c26c84fd169626e40fb8b668a431494324864713e6188c02c8607168613ec27c8b8f169229447638eb7026a148417f4b43861e156c29286470c8a28bc27e8b83168629447638eb702720c0c0fb83e90b1528be18780590ab628ba4f9c52514a23d9c3b28ba70a8e13e43038bba93db13b4321864509d62efc2fc8ac705e60ba41be8381169a27cc0cc89ec93e7149427d89f293db190c32284ed09d62efc2fc8ac706fa0e045a6852513da13e44f9cf67175127b65cb86490c86137c26c8bbd08060fcc4f989ed1f720c0a5dfcfe708ba2b1c2928fe51fc22efa7f3c45d158e2c5e29284ed0c8e190c2d6840f12252b1e5638fe517652b1e51284ed16ee2b1c2ce87771761167651286470c8a)) (q (ReplayFast.packedGroup 6 0x25ba4aecad105da0b9c095895c942f0bb409482e705e20b7c0958a17001e2b5c0b08ad1154a2b6c0a5898912bb2574059820f1369285e27082ed0252136c178812b16aa2aec59e81611636052c4c4895d016a26ee20289ba942b0cf41998abe942703dc505c48b0615067e1aa83288337066c172819e940b00c4015844907b60852217c1d507921582215c42f099a10aa500c3c308f21d0a4ffc2510b7927f6260811a93f3113c223832a93ef0f8c4f9ceef060127ae16284b90b5618da19fc29d067d27a61d6837a93bb15a47ad83dd005d275e20d83e293ab0f3c2b249cd866a2cca4e5c3f30e6d272625985f70c650b8625782e09387156c2a249b3892a0c2a4cec4910615264e71e83351c6525fe2468214927b12f431a46718ce21c2a49bc33505fd1bde069801c82af1bdc0ab493386f60ca4170c44905c1244e1fa8d28920f0e3c1a4821490c70b0c25d811a8ec3077c14982128e6f1cdc18147558072000239bceef07c91bfe20d8f068de709e407b46c9829604fc5a286be8cd30e040304665879e07747ad46498666143418e87150ec1191e1ec85648c8b033c19086930e2d190e25b82148c1714bc7ea45db8b4e176a304c447085117f613186fe8b670a9411f86f48b3b120c025853f021225f4308454189720b142d5863289cf14a47bf44df88b2099479844d988b20382183c1931d9229247bf42f788b2177a179c3590a3d0bbe277851a85d3019c03081e1015d00860108a6a85c3008433442198042086210bc0211eb9085601084e68427008417b4059842e0b8c10a40218c8e1924183802100b215b4170852904262d240c88a5105d23b1c2ce8ba485d3008402c856d04262ed417085290a623d9c1c0837d08da0082109c2e1004201642b686490c8e191426f84d905e60bbc17481990422150410985b90b662d1c2ad89ff14762a6c56c853f0af21bcc5438391080516ce2d98541042616e4177802100b215b4174821105e6066417086470322080c4e545b38a82084c2dc82e905e6066417086490c8e2de459d855b1f01084e170852914a23b1c18386490c8e084c59d8b7503221676527851a8427008417085290c8a190c2ce821305c214a45288ec70c8e1924183851b028a06fc2a08229167116760108a190cca16722a0c2ef004201642b682e904220bcc0cc8a1905c214a45288ec7060e19243238bb716fa15045a58a0b040605144e4851b0ab62e9a2cec2e10a520084322864316ea084e1098eba861f11b41bf42e185c22ddc5d6852d004201642b68baf1d963ae43aa81f285c300843228643042709a423685fc837f06445054059804214c47f1402192fe190c17982e905c206fc187805904f200845d68b790a7609c42d94021837e0164187897f0c860bcc17486c90042277429d8213033227ac1b78736842725fc0df8059061e008443186090c1614ec4ee82e905c209e432182f313ae067402b805d036200ec49984171325008601082130ad625fc5128bb10e3e1b9c2ce46c98d92218e01082130ad625fc5128e9d0e3e294475086e71d6e218c2ce8bb090c706fc02c830f12fe289418386490c8e3e3c4ee855b0a76060c7bf82711f1a2b7c28c8391065e0bfc5b8459d85d20b8413c81bf12fe191c3218b7704e216740fa859914c9084e17482e104f2084a367c45d07360dfa109c97f037e0164367830f144a0c1c324864704262ebc29d8a2f0a36051438f8efb026a2d22109c97f037e0164109860704e22dda3c1c30506f51b3e4318bac842706fc02c830f0c860bcc1748213175e14ec2d9c19913ad084e3238643037e299402c84df09b215cc2038a5a837f25fc51280210c8e191417482e1037e15ac13c85b316ee2ebc13887830b6625fc01081bf16ee09c42b58baf05d20b8413c8a250c8e0bbc2f18eed1dca084c51645b392fe28947738021037e15ac4bf86cf0c0e2dec2f185e5144a191c32183e7081e24dc2d948c987020e6c1bd46cf920e103c464897f0d9e28944894907837e190c3238ed10b65232646482e905c209e4324864505e6297c2a681b71429232617482e1004206fc13c856b12fe28943238645175a2ed45bc860704e21e0e53186470c863aec38f821b0dce16cc0f9840f0aee1ea20dfc8c9176e06fc2cb890712fe289475d8782837f241c323864505d20b8413c81bf14c5241e4bf88c904e22de20dfc8c912fe178c0df48c992fe188c46481ad16d523264bf86230a8225fc512878304e23bda3c1c78316f1218e3038bb48f07188c5be41bf944a2edc0df8b78806b00d432d4755840a2c92010c75500422eb44bf82f305d20b845bb827904e206dc49e4755804225fc17482e116ee09e41388bad060e191432182f305c206dc7bd8a1710f628542f184f706ea26ca39bc6430d9e17944fe469b8afe0f94774878286e329341f24021804225fc1b88607176a2de432383070c8a16240fb897f04e2149c75e4371804225fc5bc827105d20b8413c8ead0c8a0bcc0cc89d481db0e047e5402192fe0c1c324864505e60ba417080210d9e03b427b819904f2218c464853b119903b64bf80210d9e03b42f1830f0a7627741b8897f0a4e0bcc174819913d23bda268c661030503b64bf80210d9e149c17982e109a206dc07683711386062c77b44d192fe016401086cf0c92191417482e10a9a09e452f40ed8eaa) (ReplayFast.packedGroup 6 0x3b22355c4430d551d7e091875e8b3b0f2c55f456183aa29ea0e4c1c90ac10a36146859c85e713ec17949df8016277a0c6c52903191a7e2228a8882cf120c34f416582ce0bac0b249ff888a27fa576c25701c11826257860889cf064c27342f589060bd23a0c2630e812b961608720951f0afc5474401853e100250ac2cb142927f616589fc8bfb11542fe42f784ca0bda2edc44b0bb5136613284d893930afc4e4467f892e19fa56fc38106f52a06779841915012b6e19e830095b309840704ad787a202b256ac40509ba0e62563c30315830e041be4abf89ae13741e68313062213f420346f187220d94077837c8d9b1bc43664abb85ba0bac1194a7b879202543318a7a95670fdc7714aad8882140c2df4aa583ae06d237ac12304921bd22b0c54f0ac12a8e16081b495370bac172820e951f17dc2598634951309442df43fd816a03641fe8f430d2919b60ea83c90cd9183630686fa950f14b474c4a3b9d3a3a8451d4a7b83aa157a53ac6230b4129c6093812901f51a96352809894d713e42e185188a3713e42e1851a94cf10647e44a6584a211147b54629895a18a23c8c7910b81068601d81a094c7168c31b465f8cce197a52fc391001e3f6c1be82170625296e20c8b0894b327e410a4615890e185252bc329065a0cbc20789f6949f296452b4a49831e04d251dc039151d28be091811f0836032a516c3331539289e5138ac1029a2aca513c14b02a62d722aac1b10a5a1552512c0ad1d2a02ba200c05d13650ffe1ff84010429288e0c88090943b0cac1e6832c8a6b14d42bf4a1b8532083a3a7c37d07960dfa35ac33d02a62954286874f0d6928661a6832a942f0fd418087071dc2263250ac4c10c6527c629684e89397003c53349bb87220de24dac5311d35268e1a48314931b0fd41f2498b8a4a29424c1c6870d712576258837c92873a74497c76b1ea9246e0db80848dff117437f403388ba00cc48d839b0dfd0f86190870f07c1246e48d89530f660dca48dc03306de04b409482e705e23f721b9c03715c500ce0968127010e254c094812d0066017c0c5837306f60e04497803915f62c0c57f83278a4a3d9a019c45d06e604b4094895306ca24d401d892f09c21394005836d0066246c193840f07ce1cb4763803915f62aac57f8a6115e5246e50a803915f50dce096812905ce0bc41b9891b1fba254a497c92f12ba0014096812905ce0bc47eb492f9286257439c892e92eb149c274496f880a163a4a1c94312bb04b4093808712a700dc01c8ace92870dec1c0812d024e04a422e8365010e24d44e58039160d24d627084d309ca136c01c8af8925f04b4094812705ce0bc416f827901ee000c7eb492b8836089c52149258836089c76e491b825a049c04347b3825a049c36dc3ad010d04f678c813481231ecc0f94033825a04a4095895d0122249448d8033016a286c49a403385da00cc17382df05e23d5c0058aad012204f40a58b108c9712b415b8114827b04b417682f102c224ba048c003024e04a407c8033001604f45568091002a0bb4178895d024e192c0b089a28c972c6c17382ed05e20b7c7ab812d024e04a4325806b15de021c36d8b9f03160dbc03246db825a04a417382f107023f72325c12d0252192c5918ec7070225bc09a469f851e183a048c13d025604a44a1895d0066138426d840512ea11f40828f2f16360fac001812701ee09a407c845d12a62a8c0058aad023a11b4598852f0d3e01b403580910db612b437d469f824e04a4001813d01f211b407b812b12a6134c09682df15de021c34f8635144504f64ae813d125525de08486a501291a7e095812712a60b7c34f8fa5022a12b44bb85f7127925be0c58064925704ac094894305da0b9c50d89750172083c4b7413d827a00cc0058a16827b00cc09681290006002c09e892b016602d4180870b1df604e40c5806513060054096812702521d54555808706de03e24c4c4f90b86147a495c0330016260c00a813d05da04a4173892b156d260e09e82ed02520bc44f889889257083c100898a827b0bb409482f1156200544c48ab1002a0bb417880b3136a0bb4173820e80672574176812d024e04a417382f105be2b84512813d1256260c0198a1915a104f60968129027a26ec492413d95a228944ae8ae105da0b9c17882df143a00cc56d89bb131a086c09e8a270d7d28ae32c81f4944f2b5c75b8ec7060202dc09b4033825a04ac0a2801500662a92512c12b025226ec4a14a23856e25da4f8c0b5016627c24ddc9bb15a128760968127144526ee4dd812b12ba2b8450d83f512e9286e27084db080926ee50d812d025600cc552895d09c2136c05a8a1d002a26ea50ec4e1025a136c202893494372b6c5688a1b044e2b7250dc145025a049c0958a1b1236254c50e8a23834601b40428ace943b257457082ed05ce0bc416f8ad7027a1b1c35f87091d8e0c0405c8136943705144ae8ae105da0b9c17882df143302d405989f115ad263609581291286049c4c180c113192576176812d02520bc4095800d001e2a944ae8925128600544c4c16113112576006800f154a28640a2895c943300340078ad105da0b9c1788a190166083c4dac161136928660078a1892bb003c16f82f105da0b9c56b84e512ba054c57284fb0ace147250ccad105be0bc417682e715ae04ac1078add0402)))) (q (q (q (ReplayFast.packedGroup 6 0x342e1998c008e0713ac04d870306220dfa5a7c2ff1d923adc699898b1a611c0e27c870307360e0459947538ea634ca381c39b0666373c6e885251dfd143e37f838101462d3c19a82ff0e063a9418e850f07363ab25a7cc07180630141f98525169e2f92667c3f31d5925ee4bd8134998f36a40a78d92977f14945d64ba9975214942958dde975337642938de48ea71d4c6984b87829a2f9a577cc3d0a4a2be41fa8bee942f2e1c5778a171a612e1e5c38335142e0c747528f1f0a4a34ca5c3cc050a4a3b8c1fa8be496fb14a478f46ff89d60dec1cd86ff06f92dd61fa8b7187e6355a59dcc271caa0cd41f98b4495df0cd4601450f85f2293a1b8c37119f2335c28784fd1a0634345508cc686ef13a474e8a510e121d64763837705fd2a86275820107ea2a844c6845d06fa0e045ba4aa184022ea4396450f86e213ac0518b511a060e44099437186e2143a378c22b1f31143e27580a302660e44685413380060df41bd813307a203bc174437186e20e0428784eb06fe0e6c27e86f119aa33dc6628d07130714a4383c20117591bc627c86f10e1213a47ba84f9177d1bc65c38ccf0605143e1c0836f09fa13e428786f11a0a341c7778d088de313e47648cc919962e1c75b898b1999143e65f8ec919a90dc6275837b06fa12c45be81328147000c27580a301361bc409983811dce143c068812b06220dfc1cd83af15fa0d84226802f028a0dc438389831cca35c47218a3187ea080478e498381ca260c6ae8edb1e391c1e6d38dc91a5a37146e387071b2d0dc620483708e0f0814577437180b21c1c1b843e187ea0f82383c7071462360c6c38d471aae106c4d88227154128c651883f51ce238047368e390a4a2dc2518cf7d1c72106c1008a308e0f260c38383f31ac235346b18d3d04062bbe29285368e0f1c1c6a6841b040628c2383c3030e0e3b844eb498384120fdc4c14371949e1c32188c36f01e6021a099c00306fa03bc03040a389d62cec0518d11198e2bbc5a883911a05028e59d86b9000613ac6858fdb0de20e442ce812d01460df422e84b101de119c10a806706b6062c18883e908a628940a283710265342e5a88cf71a16331420d8a43044e339a78bc1911489143e001850e9d37034c10483f702a6260e05e89831f81295652a8e9b05fd3aa619a83f51d513bfe5d08ef695b32b640174adb81ba00aa4e9c52d0cb91c164e987048ce314a432e401d87ea054c069833d15b619c400e437786ee151277bc41b06410f8620d83e09ddf06441934eed89d6106c1908e951d4a1d4c6bb4ee7872213fa577c3f706fa11741f2872d0d0a3b1c001820915dd3b6e1f983f51ae11c3620d8fba87c30c841f0870d158f117475b8ac69da313ac6e3852515e53b261fa8eac9d633ba44f84ead89d61cda5a4c41b1fb60e441cd8b4906f9195e32b89d69d570fdc3d44ea986023ecc74c4e9b8a7a143274cc41b063d3a56783832108ba1c341be8eb707022e1a59dcb5109d6337c66a8cd7197e0e4420d83f716753a4e0f08198999f0fd46644bbf8a52345206ec0dd01c2115c0174bbd888e10125ddc4cb09aa109a5dcceab06012ede57e8215074a0dea5dac1e303d2018a5d9c3ab15f929b602f8a6d00cd0a6614c819897630a4410849f393ae0cd44f946fd823e1bf22a3c1390a8e1d6435b4baf8a5e29425d6ca5117533b1c546497b92f60c725d3cedb07c51af635e8302974b14a457c4ba3814a018a5cfc52d0e3d2e6615c821295fb0e3457e4b9785b6046a514c70913e1190e1bf874f0c8526a60f889a7818a02f24b6ca29134e030c4b646598cb207ca4b8c951135203044b84951818e03144a84b93858e046a5c7c52509d12e2e67f82031a412dee0ed80ae8d732dec66782011a0108ee11d8704861b0c3435c4b83859218d25bfc66b0f352df61e883b296f7080c1048cc296f31c247748ac186062b041f24a6994d215fa5bbceb715b52dd6181870b1df62a3258aceb7162a0c0a5a7c4e90e1213ac5a78ab296a32b545a84b71840214da5b6c5bf0af52dae19a830096cf2c8c1954b5d89d21ea43848ea896ab10643d44b5195f214b457c85291a392d3e22e8ac6969b1214246837c9407053411881411dfe280a5a5c45d06f92d2622e8f06968f1c547748a9986420e6c54c837e968b3dbc1804b438a5213a259ec4ef12e52cee1be837b08ba0e6c1f04b27964e3c8259cc17102692cb60a68b25164e05c40be8e9e964f1c7c32e8efb02de04d2592c14d1f8e3c8436386bf0cb63b1c0bb81349647103c3d449bd86aa0caa205c2031379102620584d508112c561048ec70e923dcc29f8f4a8a6f089c2714535964614dc181870b0e0e3bec3ae8535027114de29b853302722c542bf4b239d961c7c529875d1df615fc29f8138962f106c5164b158eba1ae2511c27114452c46138852f1d892c1e2be840f043616dc2d84b058b9216b257ec39304292bee170837e95f313ac579473786f60dfc1c0845d0e6d2bce7718a53158311745604aef817e3dcc080818b00cd2b561f983f5199d1bf631d86fc928714944a1493392660cb2290c52b0a4126fe29489be8f1318ec3c443fd887e0ff2336c1250cd929960918a64860f00dc18349858a4a261255fc4811e8d1a76091869c8ef312843bc4a89891a2b52500c125140116ce13e85b2920f0d1c4834a7b806e) (ReplayFast.packedGroup 6 0x149449786c29f2f08c46ac4f8980be0e62515c227145526462df899106853c8e79185449db714947aa4ed1832206125d2c52917493b2606980bc947b064451e4eb785c60382756cb1305ad373e3278fa687630ec41d482149a3b108c1d8832c97730b740cc4af988da0df2077caf9177203ba563cac713e103be5d980ef1a3a14b407786b51766332a5dccaf9177203bc1fa8ccf9a1a3602633c46d0c052be657c80ef014613ac5bc89f11cf92be607780a307ea35b2077c52915f203ba382c70506052be61fa8af897731d545864bb389d626125d2c19115891a6e04d806081df1a6c0778ba488d32cac2348465176d2e966948d55032234ec09ec14d035a04f25b3c6350b5d2d2e4fe80fa8d3703bc34d8f89199e0fcc1d68b0d0eaa330a34dc0a30d3635c41f98ba48d37028c34d4b3184e207d24dfc0c703e91a6e27c8d6a81df13ac07783f3137e08144d4838116960fcc10289a9131a1a6c77085331d9526a651f83030e161a2c37389a896570dfc5d9837c964310841a9832a937f14a459080ef07e63ab41d680ef07e6319c4df8ccc8b7316e420e855c964314a407783f3164126fe27589be9643028c27589bf1add26163d98afa81df26140774b0d8e6a1c2c5dc4ac787ea2a863848ee91771296605e80c507c526167648aa114b20eb4499898519b9296655083f501463b424dfc98b158e3b8a4c2c3f518cd24ce29286b587ea1ad47be47538a52089c7ca8d328e4b10743d446b5865e2d9a2aac2271db1149e0d58f0c89ff06b478640ef96420be428084ff01de028c6968b0d1a6614942ad875309d21c94774852708ba119c23583e7081e10741968a1d1a6e0e6c10a85530c423b6a293c55b09d60dfc1cd83ad0aaa32fa099c4eb14b103be17c850109fe03bc595846d08ce11ac09980331b9e2cc2099c45d09da13ac29385250ab6262c4d88e9d1d6e3b843b583e7081e1074195832d143a0cbc1cd83ad06de085417f89850aa60d4c22a838302a6188409985ad17a1149e22e8d8b0a4e13a477483e7083a13b42758d8912660e9410a84210b8a3b6c1b8c5b1058a24f2077c0a300062cac22e846d01de35d41bb8381070631940338061031626fc1b8809b1ade2fb42ad86b4937f00e413889bf0ca52cae275837d07020dde294819106ed2c8659084f9014613ac6b88b2b126e2be47cb8afb15a93e5e27c89370ced3e3e1158a749f1b0d44664c42106552c8659085251af129665a68a589643028c2758d6b164219dc6648afb93d20eb41948afb06593e2e1fb83e49d3f053474f49e78836279a7c4cd5109f2355a776ceed0e3d2d265a484fd09f63a1a7c0c2710a5e3af27bfc61f0bf53df61fa8f849ef70fd43d4469f9e921a7a7b7c7151d313dae0c981869ecf36e427e8dda9ecb064c78e4f5d87f63c0a7abc037031e3aba5a1ca17029a1afe35f8ec71dcd013e339804e8ea308245d646b38d663dca399c1c50e65028e20d84eb014600dc28746cd8d9a0562051c751014613ac5a18c96827b04f47e34f4b8412394a76fc0370cb91c3e74c870f13ad2c9634286dc8ea31d4459280a309d62d0c63b4c678072319a56bc1e515ad3b3e1fa83f31b053b060f18f5a9d2b0fd41f98c6a98cf13ac781800107021cd476f837c964b13ac5a780a30d761b942748b2509f214a4633818f0272080c1008d8298cf14a46348cb91d8205d47b94b2598ce1d4435d84e9164a3a5259cc20118d52c96592814d16713a56274852901463222633c6bb0146319c3a8c4eb006e1d42633cc67151a32ca3a8c41b0a1d1b3e3a881590ee61df2188c41b06663a5436783108817102c7678a1681db0df430280ec9e8f1b940f94f43807219c20b9c17300013c7629481869e0b11b43004ecd8072196a3b1c14b1d9a3b9a286c55b029e1d8c2864eef8a4a1972776cefb1dcf080409b4edb89da17142d64e8f844e052c76681369ceb094c1074e7184022efa733c1911d5d19de01c865c80f719dc03d4e658c0216c473a4dcf8a4e19725d6c52917592d2673684f91ccd028e2758b49014634442758b4f09d13446294852d1cd5343601c89d2988f08045114c4589f236f2546c2011519300e1458108968f2d1c3634a17829a285a5a1cb43169f106c5a34b3b9676359427d8d7a967713e427e8d5e9667026c0154aef8136017a518c39b1ded1bfe3038f4a81470c6437f80a2942f089c0a0470381a2033237fc41b09d600e428740cb8196033c12180d88a1f00041f0c7170e6a2a62188c41b1e0a3a6217ec0d10179028e37f837109d60bf405184f907c20dfc764850f06221c0a287c4f907020bfc38484e90a5235dc596850e8eaf14b42978e8e8623026c18843e189f20e041cd83e116661c0e19a833315de30ea1f0c4f907360e041f08b328a1f14a42968e1c87c3026c1cd8381000613ac1978333005e05141f08a311dda35e21f0c33307c23542051c2fd0dfe0e0427580a30e060dfc667845d0a1e1d5c17f87091d9213a449bcd870a4a360a3abc3350636311c3ab8c488e070e041cd850f939a143c3818c45188e0fcc2968af88e0714d4624852514a60fd45f9453587e6080c29a450f967630a461285251f610bf637f838106e2143c27c87031a1a0bf41cd8b4e85fb343450b82fd1a22300a17ecd0d1ede24dc17e8c01180a0f7c2928a2c9a233dbc49b4d0d866a)) (q (ReplayFast.packedGroup 6 0x1074115879d1ea50c060038f34855327c472042219d02149474140d78552148c06b82211ab60fd4076875b1c8d0aa606b82211ab60fd4076879f1c8d0886110841b05520fd4180822105520dde1fa879e8553035c69c80d71a960aa406b82210836089c1988d7f01de148c27887a90b16138c1f483f3161a3642198c333029a18e2154c0d7000e03bc27b82a907e6363c2b58d911552162a154c79f044303b406b8dcd01da035c6ba83f504020aa452887a909c61a144d340bb8242048c05d40d784420fd406b841b06020cc206bc0d7066208840768da70a460fd40768e3f0322390439284611c7a0ddc4c5855b07021d9474e8ee30a861dac22e83790bc60e6c2a9446181da391471f819109e2148c52880ed1c7e0fd407782f91d8e2c5409c8e4303ee1a4a06bc3310442118406b4521888e16c2230c3f508360c0629187a881af03b406b8d970662148c3b440d78662148c11083f5040226a413881f31dd61b9436e86e108c21a243848ec71e4e02f405f83010272148406b475b88361ea23a9c52f0f510cc6110852f1265035e06b83bf157d0886297875b01de106c51683311aa235544f882210f521c547748d5907e63bdc74c83e71aae0e6c197845d0b860de4535851f0bd70f546c543318eb6106c29782710c1613a474e871f0f52089438a86911dd23c9c3aa83ef07d63a6451783e7066a0cc4230852109923e4433581150195148631d863d0bd5088620d852b0ea61c9429084e9145a3f8411083f307de0fac31f85c10e2a1a442308799063e28bc198874a9d0b0cbc74c46938b863f74349844f09ba29ac728c51f1b17079c2b3475b81da353c138852f1a7e1d6c6a74d819f7635ca580c41907c51e7e20d879f11921c32557c70b0e6a2b02554c52d1b151686297865c855314bc2968e8481db03540768d5301da2b1c72840f382fe05f478640d59b020fd47d580f3044e03547948fd481ab089c20e83e30e5e1cd43468e970f0e1b9c0008b01019a2abc0a085a11e7e3d4c08f82a901aa01cc0e2863b0c9607fc5544fd581da37726c2c2cb0c6d36060768fab1b0a3e4c6c04d8581e636127c9c52d1f253f3e018802d03ca058a7d5cfcf01da3eac6cd4fcf81da350a3a9c52b0ea51dde0d887769b0b03b46c24fa3806e3c0a76cc64f1db11ad606980cc81e703cc00380ef1fbe1ad42918985125e14bc29687551a493ca610081f10dce24ba76acb2501791ad635a80f2999f09847984ccb88ce0df2596c22709fd03ce0768d8113e2333c38480f3199513fe13884fe82e73bec373813902e607ca4e8c52f04e2274252ec1e10531295e7b485bc943f0fd439246ed897218d2079c7b3075a3474194832d065e112417f838106f2119c079821507b61b6a349c5c31fba16242478404861b0c3477340ed9fae03b211dcefb151903b60768d3b0d2603b411d8529032228ec50f46938476148c0768d550e3e3c4c77d869314ba0fac1f98e9d0eb23a847778191035a00e45748f29027204d40a18183198605240a3827d075a082c19686ed0dd2103c7d68fcf0b65287e4c28cc293df27bc1bc47958406138a285c3ad065903b628580ed0a52162e76a871f0cba3c4c0bc8aae81db1e5429480ed0e3e2bcc3aa898515a903b611d81910a521e54285822b083a287c0fb872509d215741f48ee90b6e0f9c2c5845d01d91e56298850b1f76352a285c50b0f2a295c1138fd51b11295e2858d490f2b08ec0c8852914ae1e5451d89851999295e11d8191000e03bc27b856b14ae2de435d81390406351a52bc00701de13dc2b58f2a9447080c511450b8a16295c291823b03221e546c44a579a92142e52b850a94bb148c5ae4a578a4608ec0c88795165a295c51d8a5c965b08ec29181910f2a03bc1f483f31f462cb23cac1ad1d3a3c7c5288ea11d2e3b1c0c1879502853e8e2788227143e07dc7ee8d86965b14c411d81910a463e8c0d68e9d1d422cb40c182711afd3e8e11d8b2d1af12c360fb8fdd1b1d142e2858a57075a3fac586437186e216b252ec3ad1999142e278823b01de0fa41f98d470a6235142858d410b8616340fb8a231a95142e1f4819109e2148c2ad898b06ee26e43a382fb03ee29742854eb18b8629ac28f81e7163d2bee2c3829d041d29762db858c92670fd4579478b8b6e29723a9cecb0f1629d211dc23b0ea624bc4998afa981709c46054afb8eaa33723a9c3ad1fc508ee07782f9000e34a4294823b04e234e42988fdf09ee34dc2b68a4f0e4908ee699823b197e00e43a98fa30e3d08ee69483ad0f662bec194832d0a620cbc20784491a7209c47dd8d371a3a3ac422e837907022bf462f8193006e08ec17f4eb19d620f9a174c49105d13fb6298837e9fd71d546604ba7883a2e9c7a94b7796ee262a7f4c56b1fb93f9e28b87a09fcb1d544974fe387ea295a7efc5311e693f762e1858c9faf14a435a4fcf823e032a3a9cfcf0ea634a27eac5251f293f4e2e185ac9f9f24cc7e78ba90d693f3e6d683f501de001c298846d09ee0df42b683811bc208144d44fcd95fa08547e5c46706f13e4e78f82311d2e3e4a7e4c3ad033d11a629884689f7708ac3054fb9844e271a7d9c2051b913ec60a68dce9f57080449786e703e63bec09c81750d693e9e164893c9f4719840c481b119a13e7e13481f49f3318d42da492f87ea2c32361c5550366) (ReplayFast.packedGroup 6 0x4b41b28953024e04b417882df123500ce39880930066049c0948a7104d20f84096812b023a193403580c3130e24b401e84db06ca2b42035c033024e04a4096812b123a25544a3806b007a04c61f0812d02520d943d98ace823b04a404983e1025a0d941b940938e62024c5b9873101260bb409382e702562c7408e8a7f041e254208ec7310126080459f409381260f8409680c5018604ac326840f153e0bb4096812705e20b7c0b48233125226ac387846d002a2b2455b8acd09fe2ad2049c7b3024e04a417882df0376024c49c80f700060f842078325025604b432682ed05be08cc49a409384d20f84094812d06ca1ecc095864d024e047417882df037624e42368a8f0262252449f8915128218ec253806d00022aac5858bb7159e1cd43d18093082614bc2f68fa507ca11ec37c4131951e11b417882df037609a41f08129025a0d9409382e709ca04ac098819d0ace245c4ad8957129a253c4ac80450a9a2baa48bc4e505e2159c096812b123e245c49189191242153429d8baa92b70b9c1f08129025a0d94178819d05be06ec095895b008a258c329806d1d422c0a4adc3e1025204b41b28acf00da1b84751493987c204a40968365024e0b9c178812b123a25544a3896b033a01b449c8964929717943b6432589f60d2c192836f062524d617682f102d224d4387473192960f84094812d06ca0dcc398494b87c204a409683650f66254c3984939808a2b3a26dc0d3016602d426d49279eca2e6a387c70f124d24d659a8ac31562053455a4927824e04ac4ad470f8e1e031c062894a8e1f049c095896101822692379c7cb02761f1a26dceeb156d13461f4870e87c31bcc065892709b611745388269025a049c09482e705be03e4001893504f200dc3d980850a622b845c081a31712017c20d852d031613441f049278cb62e145c78b8889b725d44938129024e261c095895509c2136c58d8405016a26b2493c12b025a25d4270812909b62c6c2028b6f12f2247449380b5127125e64bc8af712ea29c4134806b1e163ae44df497992ea29c413484e109a6049c09587b31702109c20d8979135e030476e8b6e92eb2e14019865b08da25d45ca41898cb61b6479f81889ef7196c36c84e68de7049c09486f301f10c3e292830e93ef0fd44fb4b5f829604da5a0c64f027d2cd65a08b3516bd3d5631b89b49683052c0a78b409e7f06c45754aff83262bfa379c46d0de53ace0c78eb2861b08041864f3d8e62196c22e86e51f3e29c2379c12702520b9c16f86f28d4314c435040bd803602f2795c45d0e612b2e2968aca9e53058428e4f2783da050a59ac153029e2cd2581cb030a5a061a047c261011d3c8e24684069e1f13ec28f448f888e123c10a4f0d85b63bce16c820e9dc70a7430d4ed5895618ec0ea854b1e793aee2f98a149d0311cc73ac6fb0e7a118a723c31b06850e8e18d83a2968b2ca45a280089b2305646bfc7730f352e3612b8232968b1f940b687e696531fb400448299052002234cc0530d312c667ce85c092e3125c18547298e522c641fb8b8c8e530fcc1fa8b288c930a6c10743f984ae25c2021c14d06663dd43248d7f063a2d1438b84791e2604fc506804307820e1c394877b035a0fe26bfcf750a7a19225dbc2b302292e661298b98937f26fc3984b7987ee081476a8a768b3f1e1c74b8ea5083208a42cf8ef2969f3c8c0c24b1587063e8a4b8c44d1e6125b64b8896c961b1214259821495532d345544af995f238041fb8d3c95f30fd47954ac5885610a422483288ecf15d43b346e384fa091c3714ac188aa175a554c4470c852a2e2428447095e0852517c3f510d528b615e82789353147c28c81e702c1269e1618234933f1d3c7b8837e92ff16242d8829b1ce924ce13c82bd01f11e7e148820e8f3b09540b0478989de096c12f851e8ed7225444c831b11391d6e18a8313088e25fa3abc39106251cfe444885d0a76223239dc3f51a651c9601c8fb0844306b467f417b875a0aa2079c22702f603cc110470b894e1e221fec47d07f919b6320866c860f14a418346d58a5e1b52370c5290ead07261dd81c88c9b0034326469380162a2a335c1ab19b918e60d6852d1e1d162e13480fe8a1f143c2358b2a8adb0974108455384d2044407f4543835600e47dc45238a5a2b12287cb2b08ce2eda27bc46b06fd05ee32e8a2b02f63ee2230c2711c210fbe0a68f8287d714c439c4377875a0ca2187cf55133e0c72180c52d031e26e2076c7350e160fcc56040d787ea1d6a065c0ed01960fd406b85310f3d032e0658523060203b406b80070f3e0c441f98d510e72355a180c0ed0602148c1bb830f0602148c076841b01ae1e7c188850f07d60fcc37283ef02fe3d4a1f7c0071afa1ce46c643eb8a462d3a187c00701de035c18085231e690c06076841b1ef6032a169c53115f10aa6298830e819703b420d80d70bc21ea476584e90cba0fbc1f5868f1dc21c5451783e71dee3a6424f83b9066a118c39f873b1f2219ac37c80cb05a601d408a4221844e3c7c32e8ebb1d2e05e40a140ed81ae03b429882211a9e0fd45bc82a88443035c29880ed08c213dc236837d070228fc20e82210a620c0227bc0ed09ed118606b853112661182180c0ef060113de2968d6e88c3035c29880ed01de1c7c2748f1f15e61b9c774878707e635c42b683011ae6))) (q (q (ReplayFast.packedGroup 6 0x163c013892302cf3d645274121890a12444918615114a18542488809091a225c01380050292217c033853f009631da013c4f3169a009c13786150322217c0cd81210726225a090c4ef004e09bc30a89070322217c0cd889b09ea163c01d88a50242135c26a846f070214e445081e31eb60664280827b053e0a4c404889304e20424351893b0e3a1eb40b3857311461d042888843112a0bec21d83bf068a052c48e426f8242080410180270c2a135426584f509de06441378493091a24642c7821318d600dc5438d86824313cc24384890241121e0138615090e064442f83930335121e01386150a66121c0cd819110bd14ce30a8897004e13d400284ef114a14e429f85331142217c0f1819b03320b8c14f82931012018449184851eb2163c44d875b124f2dc46a6475b8c2a217c0cd84d5016a1fa4798809b004a225417d8deb147633da24bc20918c5121e002849700ce01841508e9288cb21ac05c88048243048410480270c2a135426584f509de09bc246858f03220e3c1098e39033628ba137c4f31995048630a84f509de1d6c2c780271aae064409086070af206a4435819b09aa132c279821308ca0df2090c61509ea13bc2c78d5711f221cc0cd89cb07e63532013c02709ea12442778615092e163c0f78027092a13d424884ef000a0c5c30a84970b1e226c7678e6d07ee3582013c615000a13bc0908927126a1d6c44d826f03be066c0cc89cb05c60a4c0b08923090e225c030893f004e1fa444a80b505f63582137c615126a1d6c44d84f509de241c2c788a50242217c0c7826f1972360c1fa89cb1cd909be44d800509de15cc45185fd062a0fdc137494583be25061498196927f0984002806700c2077c49cc02302c124d60f789070c2a13d427784f3169a163a499c9330402082472649339af6080c6a8474d8882092c3a685751631249e30a8809120e13cc5a684f509de163c0f7412189e60484244c48909260df217bc2a105eb078c0cc426f9d9e35820f7c1ef04023d2a0f7cd530406360a0d4cd5b0406363a090c4f3169a04820a4c0050526066c7498060828f001c49941218c2a06a40f781211136080c6a9412183de354c0f781a90c2a13d4277858f05ea11bc10188a51012210c14785730292052c45181211122176c44e84330c2a135423785a915da1fa2090c149028e0484147863d044623320f7c1a90c2a08241fb889a83530bd430a82f70352210c40180b9109d06a630a81470292249c0d488a5017223e20d4c1210c2a11bc31e828f0c261ebc36b81a9126a0804111826f03dd24d627a84ef0b1e394a496c1d7036d249e30a84f509de163c40482011ca50bde30a84f509de163c6c142f58c2a350c4938209114a202417a85710c2a226c2b980b511461fa426f82f7157a2be217ac615000e1234242892d01fa121424686151012001c14980f905ea28b2496c00500ce217c494c18f19110bd630a8897114a0a3c23785e1051a0bd442f87ad033624ec01d8108924f350c49382011be1249e30a846f114a202414786130f5a24ec084803b031e066c42f491d8c2a13d4277858f000a0c5c57c491989ea13bc2c78d468c2b13d427784f30eb6241c02c858704be247430a89189247001c07e4919800e246448e8487123e03f2490c97d02cd247e003891e8c2b1e7c30a491f852224ca0f4c1e90acd24763ad89071232119c24c491989ea241c3ad84ef00b2161c12f8648919b0b5c49d81069183233429f88c0922f23344658573118924562658634920f122424987b2904300a40b047b389e60df2023c045008e219a3d1c49f076e3a023b0c00500c22974033475b89e62d32387cd47044e355a326c00509aa1334387844b08921134210887110ca1f9411c86f910c219340b4802d03ca058c16d811b01822082387c9f9065611541a984570e621c3c195845504a613d411c8233058a16b2398c165107e1f94438886b09ea13bc42f858d0aee02dc2478d3502a635ea387c4570fca21b406288608df313cc4c2464d82ca20fc284801b0c87304c6208229184517b612785050b7d143e0ea809689ff0cb450e84b101f513960c7813889c303e414a827889b7050c53e80ce89a71b7c3978a78891f123c5fd8c07040a2f92247c48f185208245f4448f840608045f94469987e30041018c2287ff0f2c1ab831287c312dc18983cb006504fe788813e806700cc3ad43b18066123a1b9c03315510d96019899e864b00cc32142f180662c32176c03315150b9e0198b9885c300cc28742df80663f3210cc033076104ce0198132842f00cc234421580662caa109c03315f906ee01983fe831300cc52f416980662812098c03305c104b60198760825700cc483402180660082094c0330431049e0198216823b00cc7b840fb80660852035c033042500f61c5837a80670f84094812d06ca00cc01e80010e2e106c035809394620aa2019c03d0cb61b6409381290066117407d82690126249c049812d024e1b6c01e865b0db204ac0c3811d15fd04ae29685291755047601e865b0db23a8c0c381b103262eaa049c03d024e04a45738529012600cc571845d026203ec1348188812700f427084d3024e04a409583190836109c32d86e5012611b407d8add04d2195c79e81f315a202e44a24093883601ae01e8f2b024e04a417382df04f203ea01ec12907c2) (ReplayFast.packedGroup 6 0x5c4ab864312c208044ae8be692c3307c1998c2092bb08041148bf4928f22444218951129a255c4ad89471825256e0a68c0f066630424acc951129a255c1008b8717dd255e5ff8d0b17f9255648a8bfa890b097c44a82631092055c2e885d305c60bac4aa858111a206642424955804e13d4277896e92a72134424831b10a1254600a801b0f9d253e25c85f8929b2474491891482070a1c0814949887e110c46849478452310249ac2711839248e4c98337067a38c248ecbfb1b4e0cdc6d44919981208a45fc4915981a0534611490798162fea474c841025e21723d6c5d3004e13cc1c483d701f61eb446fc4b506fd206e422801b11551eb60ab838907ae0b6c175820b015d0d9625983648eb712bc1bf46fb908a031442846e990d20c6c4364613915615a606288d2890b219405b812f0909103620688b3018220ca206c0c3018a209a1fec80d102a0c6c40843b7816e02cc409438989e60dea1b1c4bb041706dc04541578b8e17442e98571004e0014131825f04b2099417182eb005600c41ed80fb0936055c2c0820b07fa0d8c17c8305085610343748389120603143ff4389800a00c417182eb05121bec06287f10fe611fc1db87410ad2184c1c487270f5515a629c853f0ad206644b34741804e00ec0cb830b0fca012c3ef46fb804e0b8c17588e911c211fc1db86fb0c261eac39383890076065c185886d0096205237dc2e305d614e429f8569033227d2374c7eb115a22ec45988af024611fc1db863d051210e437d8f9b0c2614e429f85690332273a206c4f312b90ff601387010809082e0138005006200ac1ed80fb11221fa4421821510ee04ec1058877114a13d427984b7095e12e444c85f9113e229c2a885e31c510856175820d85b606da105c0c51139055e2e98265000a098c01585c70ba215c4277825f04b208f417182eb042a0c5c1fe809b1ec2055c206820b041a224443b8843101204ec0298deb10be05c40b68ebc841b001401580130dd21fac10688448dd31ba437a80b71ace08a46a646f58fc604ec3f346e99b2a34f41008dea881b00140808ef08417001401585710416224443b87e91012014c42f816d112603a40608824841700140158013081a21143f188411006048c21f80b7055a014c06c883f0d2a3eb414281c30dd20b5c1058b1304522cba206c20d0fd61f7c3f3813b00a61f9409783f51a4d0836091843f016e036434a8fad0dd2083414286690dd604ec69d81fd1a4d0836106812f0cd2071420686eb90c2014c405466990ba014c403440d82760ab475641578076001401580131162226c42787f511be220c09181c502760ab4206881300a621ac0978285166e055a206c287016612040858b131e5e1bd21fec5d104ca0014131803100560f6c2e984ef04b2097c2e38215062e0d8c27982eb13d2103210ac005006200ac1ed80130ae208f417182eb042a10340cb89b30dd60be41a6866908561d043ad83fd1016031440a475b8fd21f943fb8493025e107469b46eb89e626141b14215800a00c40158571047a00ec02b8055042a0014018801305f20d34334842b0dd61d0645887058fea031447946eb8dd6202c40a80c50fbd1bae23e83fd0fd21f94249812f0dd519a642787e307fa200a30ac4a9095a24122dec577049616f2270c007057613822acca9b1e1a06da299c8b3063622aa28bc1d9036914560a58b4089af063c7e144d58026005c00a88951086145c0b244cb8a2a059224cc3c308fe02543088f9b0cf5124e05c80b70fbd124600284f3071a0dec1e88060891b243c47c85771149122e27a84ef00b2097457d421587a608541b1448989de0f4c1ea8518890b349c6958be51a5e0cf40a7884886cf0d9c232848517fa2ffc199846e890b11940a78d95067a11be46c850511ad119642a88570a0621221cbc005005a1ff43f787e30a12300400c87bc8727077c0b04215804e0f4c07d84f307560854098832c84df23b418d88d882cf0a5c13c402789e62d3401341219b56376c1028d30804f241c09080270c2a13d4277858f02ce09bc69a8393072e119452789cb03350e5e137861509ea13bc2c780271bb6185427a84ef0b1e009c1378393032631ec4e58a4e8727009c27a861509de163c13788f9072e376c0c9853f072631ea1cbc61509ea13bc2c7802704de376c43583970ab2048430a800502ce13d4277858f004e09bc69a881301661fd46cf84d50a52066c17a8a3b13960b8c66f8dbd1e621c1404d8668872f185427a84ef0b1e009c13788f911ea0e5c435846f0a72066c1c9c39311bd11be01384f50c2a13bc2c7826f1bb50e5e29d8dda84df059c137846707261262137c167072e09bc0908027033621ac2438193040a36aa1cbc121004e15e440d80b90336121c439426f8242009c62f820518e1059e279848b092a0df2090c907004e185427a800509de04842c7889b02ce125418b8a4e82cf1854090889b09ea13bc2c78027000a059c090826f08de178430a8809113613d4277858f114a009c24c8a4f072e066c42f8487016a1fa4013861509aa2bb42428891047a09944518573087a1db46cf82291b5d121e698819318bd121626a80e088df185444d84f509de163c452802708de227c0a382d9090a34e41fb8de6890b18542f18915114d11be013800509de059a137c615000a048444d84f509de)) (q (ReplayFast.packedGroup 6 0x13bc279851d098f0f541bd44c38fd6206c00a83db0f9510fe37a813b0036005443e83db0f8d0db66068c1904062fe20abc151004e0014131825f04b2099417582db10860db42618157109a10fc267849b02d206dc31b884110b61544602859f184d0686018848e82af0684261826302a213bc12c826502ae13741e683cf0a3a175a261c36d04be098c421826502a2001412c85cd098e055c1e884c2898f17341318027000e001413282e305b6131c2e8803107b603ec2e9862d096613047bb45d38b9a009c2638265000a098c2e8803107b603ec12c84f509e61d6c2da45d186da097c13188430b8f0544247459f84063122263c26306da097c4218151000a0994261c02b091d0db613182650fc6097c421825902a20b8c17582db034210fc1b684c30b96131c1ed83d90b3e168c37d459f90aa1f0c426885b0a9606dc420808900e22e2c66e44c78fc60db442684cf0246211427a800509de0ca44248443002e1f0c1ee83d710aa212c1898641124607b442382790bc21e8c42985f7084e16d2261c26304ca1f8c21f836d0342054427785d70986147442483dd1229130e279894689371bec3f1443f84c609943f182590df60684131826504b2009c07d87e312c62112212c4b306fd068613182650fc6096422586fa82af126c3f14151804e098c12c82650ba605440d087e302ae10fc1b6c3d1079a1f0c182c0171091055e1318265034205442e9802704b20c1407d83d102ad0c1621287e282af0684131815102ae0b8c17583cf0796066442588550f860014031883f009214f45e741a182a2055c2e385d10ba6097c12c8265047a0b8c175836d09860ed41e883cd079e0c144a886fd12a225543e588ab116e07442218507180204bc100886103423ed2262c22b044e306a261c02701f612fc25b849b0fd612ae3f080c70fed126e013843f81f6109625b84bf081910160a5843e86db009c44887e906da03ec25f84b712d90db61e883cd079e254444a88a10a0e190a182c15107960f44132836d0fe105462e385d3004e13d4277826304be0b6c182849b01f6054442684ab094a127c42d885110a618cc2f8858f084a2bc420241518ba6009c182849b01f6131c26284c30b8e15c412f8259047a0b6c0a88891113212ac252849f114e227444f8633139217c42f08893114a0a94141860f084a1ebc19486d707b607443e4415185b608f4132825904be098c2b885d10b8e055c18281510ba6009c24d80fb0f02167c37e88ae8b3f17440ab825904c6171c18285d3004e126c07d82db047a099412f857102a21e042cf8305094a096413185d10b8e174c013849b01f60b6c11e826504be15c40ab81510f020ca437e842511651e0600d8015077a1e04255849f0f060f6c40d88dd11aa07b44e488be8f071f2c3ee87d703da27243e64781919e0f6c3e9443f829e08a46ea43bd998e052c0a98dee82a3131c26284c30936001c00287eb0fd21f8c3f984ab093e20043fc8633139217c42f08b290ffe07b4152827d12aa183c66387af02a21b5a182c26505c60bac18283bd087d121600c87ee877b099418287ad0f7a0db43f882630fc6097c3f482590fd6055c2e385d10ba613d4277812f077a163c79983290fde006448c891c877b098c13283050fc6097c3f4812f03161eb43de82590fd6055c2e385d1000a08f417182db0b021fd4242805f0f020ef437ec68312a90ef63fa8285025e07443f983bd0fd6001c0028cc703da2ca413c80f10be603a43fc88010fc211c41f686fc8f032f943a0cd27029e34ba242c02706161f7c249804518bd0db613282630fc6097c3f48027000a0b8c175838106da16043fa874103321f94031812f0616124c62f436d8f7a0b8c17587ff06da10fe0cc87e486db0e04002818b025e012429f806318ed0c163d681570b8e17442e9826304be096411e82e305d612143c18845108621343e183bd12b2065c41f8285039a0c14425804906da160442c853f1912325c1148cba86db210c013884f061610fc05b847910062b4c3c04305804e0f4c07d836d06d60c14196884f026212ec25c843f10a6207c42d84710df9256613187830f5a0964422848502ae17442e9802712b2212c1e980fb06d60cb44b1c4bb12c3030440f4959800a0b8c175838112c51e0e3c184850f5a055c2e885d3000a097c12c82e305d60b6c00a87cb12b225844b1c19900c525863e5802707a603ec1b5832d12bb12ec06087c092b31f240cb87c5025e331c0f687cd055209e23c1c4850b3f055c2e385d10ba6098c12f82590f0616042cf88451086213c34180b717d1167e4aa89590d06167c45880b717de05345f2495992aa22444ac822b18351e0e27a84ef0f06163a4a3c3d306f51e0e01384f30f061012341c59f04522574604459f97f208045f344858f5a055c2e385d10ba60014277826304be09641948485062a0fa42c08683115621244a889470c86167c0a68bfa8d071a0c00d8915802e1f0a341c32909ea13cc4a3859f123a30ac610891508322d54428852f0d06109425785f91859167e4ac859f12ba0804422814d17dd167e5f28bff1812300411484190b3e134a4acc8911086190c114814d1811251e19484f509e6303460d8c1117f22f9c1008b550ed614bc3418425095e17e460e448586521eb40ab85c70ba2098c12f8259090a251c4ac88450f86) (ReplayFast.packedGroup 6 0x116413285dc92d733540a58bd88ba3259c2e88c1692cf052c0a68c3c92cb3a241fb8d7892c730cc5f883fb189125765278933029a2be22c1cc7b1672326a12fc25f0b060842490c2b70c4d0426490810892b3133c26e842687170e2c07d493b8366250a01ec3a500791bb62d885af057e1bb2089c1cd022524761c7838b075604ac66480fa92330f441bd491589d613c42c648f1879a0f6c04348e9862a29ac1ea81ba8eef0e9c1bd43ff89f60cac19483ff09f62352377c39109d60dea125c3d10eed06f62848441049635fc0de4215865a2bc410a452b8a5613a22d9c20107ea38e2139c27d03da16cc377827285cf2be40a58a4e85230a4417348d5896e00ca464c5c309f215ac1b883231d6114862288520914f07c45928ec88f430b6417281b48efb03fc07c829513651dee00484ef13f20c523bbc08116f51dd60d68fb68ee7094c11a82d904211dc61148b608de30d7c01646eb81f20b4407e46cb85ca0bac10846a58e2a1c2418e88c905fd12162538484884b129c212411382260114352443f878e10fa354c02501c50e8e1dc83a28cd715dc125466380fe27f2309c5051b2217b2147c3bb1e4908be25082b10b2e189c11785be8213120c14781088bab0cac1d945cd859218ca217c64b0ee210ba2e5c44901f5171e1e38443002e09240598fb4880b10bc33184048b7b10ec17d8f448a2314443d0459f86b23ce2125c24b0b81157e2c085de8a1f132435481068957172407d44a58b9e03ea242c5950c4d10fe03681c7012d10f621e85bc82d7280438e816a85a30af408d42cf85a20b3c4bb44258b36189a1e0c3c10abd0e8e25283a2880b0f24287436d86da37140c98c7286db06440c78cac86d7113407d4263816e09661e382491fb1085677a82ed137505463788f52802b0964132801502a2068625f84b702af055c20684aa82af10343f54151802a009c131825904ca055c3f58197103605420cbc455079a03ea0a8c25f04b2055c448826502a2001413181a082af00540ab8151004e13bc131825f04ca065c07d83d1079a0f3c261851d06c6123c45082150a0e225210acc13042a04ec43b436392a212143de419782ae054400284ef04c6096413285cd08aa11442ea8031062a042c1de840501a605661158f50821713144aa401582ae009c21f801502b2042c0cb895506c603ec2e684c486c700540ac8157032e2554085843f02a2097c13284cd06d60ca4113836d18221fa43b580c1097620920cbc10b02b210fc0ab8151004e0014131825f04b20994175803108aa2b0407d8f5b05c60bac16d8363032e1fa406080c5104a12ec44e4197836e167c2128197027606c4672820319e110962128d9319a214b40f68776884b13cc09d86131112152c212888e8b3f056c6ce82271b59056e0ad814d1d12080c725415b82b63892085c159087e054412f825905d60b6c44888af0216158c45b81b710f2153c7128d9d02b7080c6f9410b84ca09643f588af04be056400a843f02ae0544013800504c608f417182eb05b6056c015803108aa2b0407d8563116e06dc43c810b029a0d8c2a7866a86c70bac16d81b709ea0d8c04584c10b69158e1758f5a82b7096412f8891002a171a0acc01502a20014131825f04b209942e5815902b6144401886f30807123c448415b8b3e099412c825f04c605440ab801502b2140411e82e305d60b6c0ad435583a6072c437415b804e06dc1058613021604ec44481d307760d540ad86cb0eea158c30f81990e7d0d5609d8877032f0664474410b912222dc43c81d303921dec3be893b0ee6056c0978861032e015c01d86eb115a0a1c059848102150566280801502ae0544002826304be0964132823d05d60b6c1aa8891115e0db40188511116e074c0ac86cb0eea07240db887886ab17542e5801502a2001413182650dfa00c41ae83550856100a44fc88111d6153447847ad800e00145a24403804e100a382c4f306fd100e2018af90e091bf62628c0c8b3f172c00a8151000a098c12f825904ca00ac2cf8c0d06da1bd626288908b3f10fc01385d501f613cc2cf88df010d1bce26282311855167e0ab82591ec21bcc12c81571ec2184c1328263000a00ac00a815104be167c448887900e22f845e9820317ad167e247859e8c2722bc09d888084171bd43f54015887e055c0a8802704c6096413280130c2603ec10580150fd61fcc3de80190fde0dac28887fb0f5a3d8437a86fc8f5b0bac16d87a3836e022237ecf610dfa153c0388cee802b10fc013861301f6082c0ab8259002a1f2c4ae80150f96175e06287d486d7175c1b5878388460cb2309c15702a20014277825904ca1734225845508a2175418a84050ba7006c3094405877a1fac3fa840515f1082e175843f002602bc16d820b09e6237a1b1c2eb05b60d8a21fc15704be09942e9843f0fd2135400d87c907b622522e9c4f30ba61e061eb837a8ba7099412f82630986171c12c889102ae0bac16d81b70b3f1f2444c8877011204ec0388bd48987001401583db006110fe132825904c6055c261815105d60b6c0db843f0b3e0ef40f685d10ba61d6c3c087e70fde153c00c87fb07ba1ef23c0c01b12a221f41ee854f11ad1d6e3f9801b119d174e2e8852d077a0f6c04485d30dfb1f9c00a87c68ba706c46688ec519e1174670a81531b39167e13184f3128e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2be40d6896302961e7a1adc43109ea00142778f5b0f3e06bc018835b089e16343d785ed15f206b44b2814d149d17b641880c30fe906be3d285d1144e27d43d781c5035a06bc2f680c31072209441b85051bde07f453245ed93ea1fa43fe87fb0a0a17b46f7879b03fa1b5a3d7c82301861f9a3d2c7af018620e441187a5106d1ebe3fe87fb0fce1e962828dd1035a36623cfc81f01861f8a39ec1f90dc70b1411946af89de13d42c68005062a1abc527897511a11abe3a084ef09ea163400283150d5e22544c9848e8d5f25344e5820107ea226a307c4ef0a3e0f6417745278a4e053c0a98cd08beb06ac0d88e148a4f33640a58cea890b12141108ce4890b06ac0d88df2814f029c0db447583722212206c0a10109029e053800503720764478802e839713cc7824115822a11b40e5421d8be203fa0e5c00701fd04560fc85f312060454293840d0fee072c00a825d0909072e0fc85f312060454293840d0fee15c45d8889d0af2069e78d88f2822b20cc0fc82bf0bee23f425185f3120611d42f081a71202005411988b3055e1e7c44e8289047e04520d3c83303f20afc2fb88fd094617cc48184750bc217d4459840d055e09143fb81cb022a09ec144820f1139045631e811f0c1e1e943d78fa50dae04540e08069034e08720e5c63d023e0974130889d10a20a2430787a50f5e3e9436b8115038a072c0348885154a21b22fac5f3120618f415f811f04722aec11982550b260a440db823d04ae214444e88850fee0a2415981c51ed227fa293c239157616941488485920215d444e421d80d61e8444241f994be07e410e8485047208ac459448583f2297c11c84ff08c6121426c823913850ade15b8201040635c215bcfb31a5908760fc821d083208740fc848514be009c11c82b706560cb427f84630756065a27fc5950b3222f2231c9110b3622e215bc239056e270c45e859509b222e215bc2311bd90876242890503f2297c15b8905047222cc2cb8901002a030410e42b7847222cc2cb890108b203043fb42778462339210ec0e10fed07e653c81f914be10342428277018e1fdc30a85e1120a24843dc86af0c9601a46fb81ab110a3d8410e87b71e92038400284ef0862114c22b845906560c5446989011c8a38ec19985be84ef07e452f8a79090a22cc4e1841b1c8a0cac22b85f483f3121452f81f9140a0adc13486150bc208e445e88b11166270c49087b90d5e192c20d83df116a09dc2938e0e856f121430a85e103f2031c48289210f6a1cf447985e108da23f4238846284ef0cac22b84fe83f3121430a84f509e6178453e81f90bf629e445e88b312421ee43dd87b10d5e22a44e1899f112209f415b863b023e192c0348f1b047a09847b086d7034e1b8a0fcc26914fa121430a811f14be178411c88bd116618ec15b89210f721eec35789c3133e2244325852700d236840fc81fd04ee1b5c0e081a7036a21e253ec48514be030406382270fee36844cf8a7d113925be16d820e890b297c11c8485107b10343f0448594be20f4242883112de267c41288330472209c2cd82271b4229f6100815892df20cc11c88270b3610343f084530bea20d620d8e448beb009c50e832d075603ea27fc02709fd121641985f5090a20d22fac83d1066297c27a84f30bf620ec53e801512de209c2cd85f50ae215e45d888248beb0fa427a84ef0bea1e7c2c74a7d90760fa441984f509de161c41c85730b2a17d672c8e2b0472089c4134485800e20cc41e8a5f000a17842fa8829055629f441c8595090a1edc7a4843d104a2a2c3f0823908192a2e1f4848a94fb20f44198a5f14fa166c11c882694fb097c4128007000a17d4414883314be29e441381ed081a106c3f08e4504ca26f426f4a7994be08e241ac3df106929c6228840694df0e9c0dc4a6985b208ca52fcf4f002a13d42da8a21140b13d42798c66886710cc50288d294bb11f423c880e9463052c67746e390ee210437181d30396222417b885c945f08cc2da46e390f61b8c4204a2d804e187a510c2b9046514fe29e853f121504860f781208deb215446b886f0dea228244fc3d1005d154644f8a210aa2153c4864a05887610d447949f58c8218fc48449e9891616324e5c9751396054c0a58dfa939730bc4cac95b12ad25be15c82348e8325bc4ca8740939301b468b49c38222103c20680c70fd516f625685bc894b12947ad49bf883a08c445949bb94d207ca4d9c525138526be629819319b526b62c182050406317a4d5c00311aa0caa4d2c00306fa13ac18b499f84ba3c6a367c5070d9d26660dd8316932f11ac4dd46d394221b4c3ba43ff80723b421a5c34b07fd1dbe0d88acb0ede3b6a4cac14b02a635024c9c153126525f603f811a92bb0c6c0378d128c57129c315448392ba120c23d847d132d120e4ae8995090629ba4aec47908fe12044cc462b8c7618aa12fc29d04bd0d961b280fa8deb04bc4ba45d381a2001422a80310896257411c85d3047225bc4aa80b70de92576068800508aa00c42778451062a16942e2895d12fa2be44488987844e25524bec00509de0c5400d82e711a125464a8896e92f302cc05a889a92ef079c0b14569847222ac2b487ee92eb25d44ab833d066a370a4bacbfd1b6e053c6ca496f97de2e1c5f2496d978a2f340a68bc68b7b0efc23c85bc92bf10ec221895e84cb) (ReplayFast.packedGroup 6 0x121c407443f83360014277851d005e10fc63a8bcd0296321a243cc79032232da023c487008e219a141c4f509e603ac07486028087072c053859509e61784021894705051b4e6ee8e211976053436944ff91da14144754283814e072c27a85ad0b2a13fc231853f05061784021855106b60b1c0db82eb09ba00140178f308f1f38646ea8c41196a052c369c18f0da5010e27a85ad09fe118c29f8283143a0e6c1e583cd0086020c0dc404389de1464002831308c613d42d680431c32380c707833311ba235c122c54d10f9010e00284ef0626118c27a85ad048a010c6df8dcb066606b443e424589de146423184f50b5a393c0d6888f110a222c444887910fa129c12282230f1e2ab2021c4ef0a320014189814d08ca09840b181df00c617d41b680431cde064c65345f590ea21bc2a6885c8507287400284ef1bc63a0c71385f505060e6c1e583cd062614647398e8b0666010c0a6897a8beb389c6f182c7037224b41ad806905de3a2c0a687c310aa119441f83d30a7a212a141c089050513fe1618f62850728742798d231d06389c0d5888511020c6c141446389fe118c48045a59cae378c7418d8904021daa2cac4f5039616b450e80a7000a13bc2d283db07ae0f4428c83130bea130c48c85510c86216c42b885108ca16547454919858e2bd2321c5d106ce37422fac4cf03ca05940b180a1172d169626780a7000a17d4321802d06be0d6c2d2811b05b60b740b14643899e0d6c2d2811b05b60b740b044ff89fe24142cb88b286b70b1c1ad45f589e617d426181cb105a190c41dc83b1212141c46c483b8a0a142446b46438396130c416836305de13d40e585ad1882190c41d8239116520ee50e8419186920b617784f50b5a216c42b87c310a21f8c23288490b2a005c6204827980a259c60b45a5800a13bc04483cd0a3216923e8c0070fa1203e37488648fa317c42f980fc8f8b201442f80b30fc9011e2438047100914fe27983d71231121e24380450a7d121e3df8049101d10e6243818f032231a20e5c4f30872072a3e0c7cb03da1f323d5c0270b02187a300c4f509e603ac30047a59cee0cd461d453f808e1f42289c53f0a25012e6448c7702962f3a023c04700961f120e5c4f3124213d40e54417808e105a3cfc16d0e9f1f1400b87e48e57079449c43fd900a0ff41b64667832230ea21fc851107e213421f884883bb07740db4611811227f22b0c3d5071114f6024853d0ac117de00285f68c0303a430045f784c2169601681648a2721bc29c887289531f543e287d30f9e10fe18d836c887317c43a7440d93b21702202c7d50f9603143de42a5800e3aec2f880fc851b229444b885f051a2022139c2a504e50f062848e188747088c32f41af8296101208ac2271b62053472740a7822a06bc0538239072f13642f6435b83b206da037c06f104601c43e04283928e21f2037c07900de1f1a0fcc4f3079e131a063c0150505029e0fc81af0b4a18bc00a835b143a04542f684df0026029c20683970052008c06382838a2625da063c0c7104620ac3e08837050620bc2a7831b00e2343a141c1c7076a001c00284f30bc20f2c416874f0be217dc41d882908fe14e414186110f56199c525809703620f02063c3b509e6047c25480c710f222dc45587cb0c8210d4036843f0cf2199c3958745074622bc1e588ad0e9e11fc2f888ba8747153c1d14397881a004c1da800512ca0e5c21c80c710f222dc309802f11560f4421a8507115e391c49881c88c2713cc2fa443989e6209c411813b087217d61e68946887320dc277882b0a3a141c2fa8cea872f00141ee83d9005d06be3cf835b143a04540fc84f512c6184c31785b1037208cc12a823d04a6095c30787af09860e5c0618439103e06bc1e783dd07b220bc1b187c110560c6c0388bda872f130c307800509de1f8c3fe8437035e0f3c1ea83dd07b21fcc1898363072e1fbc18d895b1869184e4b1879f06b6287426e811503f208e42f6861304c23cc4009802900461e9406388ab0f96270c1e7895d115d270e45588b909de146445b81630a06076470c88399a3606ac43c47a58f4a13bc4138839105609144e18519106e140c4ff8e1893870ed41e78977105e140418d89908c2708e430789651386004c4ee88271072091421b81b9104604ec0e286131c3220dc28483d9105527fe1138e4e93bb183c06388b9086e27740dc887893bb093c00984cf000a071431b82dd13ba22dc28286130356346a4e1c23912ca183c26e8f3105d60b8c12e8f611386031c43c8891033221840978da1035633824e1c8271046042c09d89bf9b42054c70c496386b6133c4b181f892cb2114063881e92c7253416484f50c6e06dc55d85b0929b02141e8808a924317dc3a7491188ee11cc40747a5886e10d446c479f8b2608e41ad8a1d022a26fc3da4365833621821adc11509ea0d6c3cf87a506560d9422c85b1107b1ed44df87b789ea11642d8832b0f6e1ed23ddc33510911ede20d80f31c891ed620e841b1c1d0d960fc802709e60d923d2c79f03f2009c279845706c918b62b9879083b706dc0dc81db010d12ae01384f50c5a12ac2d8479f822a0d6c2f6473d800a3f3a2f6c9c310790d6e08a81f9004e0b1439e82eb047a005412a825304ae08e42c9862d01f606dc27a84ef06b60bcc28f844f06c216343d785ed149e)) (q (ReplayFast.packedGroup 6 0x269c32b8451062a11b407e8275041e044c1cc804682270014016805f0b4a1bd40898487061e056463141139016218445588b10f960f1c05a847d002e044a374c0db000e11b43754657814e1ba402589a708c61b4c021802701b603ec22d83e903d60aa41cd800500be00b437a80370ece195c3ad47678fbe1f9402287bc8eb71c3461c465781a6195c6b946f58b4a2f440698c6c8dd3036c6c280a68da707ac021802701b603ec2c8c4590b2218be02584f51e9e18bc11985b08b23010c01380db01f6114c22c848b0096029c4d3883d09de13d42c6890111662054479889d017215dc38741eb8086009c06d80fb0096029c27a84ef0c0216440f5845908a6083c316c58d0c3d07ae021802701b603ec0f58455014e0a0c165804b09ea08cc2d886368b4b1fdc3f585838b061ed22cac1250b4907ae05382830596012c2c886010552010c01380db01f60cac2ca823303d60b2c27a85210c6d07ae05382cb009608cc021802701b603ec22d830b13be07ac2b284ab0c6d07ae05382cb009601ac021802701b603ec0f581650b9e187a2d2c1230f79165606d8043076507ae03f808303d516461518600804313d427982f703c600842fd4583846212a61138c9c8927089c41a446f95363d6a234c84313da04821ddc30f12f21fa2147c58d0379036e05384f3097e237a025c043014e009c02580db08ae11a206dc04b04c2097412b801505d60b6c02180a7004e13bc28f83bb08de036c07d84bf098204640da8f5b051d11be00a84ef04c2147c195825d04ae0bac16d802708de03ec22986ae88df13d42d884bf0982046423181b51eb615442e88de28777012c02180a7004e0eec234c0fb097e0aa21ddc26110a2095c422801510ae16643db430586c61f0c18287e2876f006c4ba89930fd10d9e49183bd10910a96449885f02da21da137caf9118a21ac0b6888284b30c3c3a08857109e1f0c4018577008a31aa0e7c2011bc10726277851f000a00c43f18843109211943e1801708d106f627a85b1037a07243fe87e90fea1fac2bb830f0e1d072606288b9112222c42bb80b71b1906f648088b311e622742bb84930e1d012e02182eb0ace012c17180a7004e06f430f8600837b012c05381bd050613bc27a801504b616341718043014e009c26089fd01f6113c185851913be05920dec04b002a0b6c05384f5037a094c2d88283098218da0dec01505de15c402582e305d6066427a800509de163412c83670062073c41d8355002a08f40e4826f037a170447f88d711d61fec3cb801b07721644723426f886e110446941c9865a240446c87fd04de006c61a41bd8392233c44c88690eb604bc0de41c9847a17043cb8a4b0b220bac16d83bb039206dc43e88850fce006c72341cf802a08f43f1884d107e215c42a84650776073c22282a508190d9e02180a7004e113c07d84c105050a9617582db0a9e06dc420425989de13d400a858d07d20bbc02582e305d6066402180a7004e001425f80fb037610c44fc844f061600c42c1803b00c61bd41c0828d0fc620fc421846510921f0c0e7801704b2255c1008c22851b001401882ef06c60a346178c3b0a52294a146c2ef06ce256c237404b85c60bac0cc80150086029c01384f5000a13bc14682a504a60aa425f80fb0096278430f858d0376113c018851f0b063d6c02f882d06c60e64023896c80970aa41528253051a0bac02180a70bc212a458f8027097e03ec025844f05c6187c21882eb0332005411e859510be228c4048843114a226c450828b0a0a0eda2cac01505de0b8c013861f05d60664002812113da0c3c3a08663005514ee3fd87e50a761ffa025c2e3004e187c25f80fb086200141758199002a13bc018851f1eb614fc2c1804b06c6123a2c1c07f144914fe00a823d10ae210c401885908ca27b43b344a9854a094c00a84f509de1f442c444978be20dfa1dbc47d0c590c3e24983b70fe9012e002805f10be202442188a1114a1f24022853b00950bce24780d30e810a96146801505d60b6c02180a709ea16c415284bf0982118c08c81b50ace0bbc2a88e8b1cae389c6f18b431b110a9615482db014e005427a85b1054a18dc4f042a5851a00541338059000a0b6c053811b00fe00ac17182eb0332017c041839b0086009c07d84f50b620a942c2846308b60cbc1798399008e32346368bd101a6082a179c2e305d6066400a800509de0bcc4d18f5b092e12a46d08dcb1bc637740d6830e895312a42fa81910da512a665e8e83006e283224bc78f1d150a3616d80a7051a0aa425f897c890f227444882310f690a3e19584f50b62118c2a885a4851b001412d825509ea00542d8814505c60bac0cc8043014e017c15484bf051e011c1468463193a31f46468c6d044e0c32147c01505b6009c27a84ef06de0e6431b89b503761632146c4f509de1784152828d0b1207e64d68583092e31c2021c1f90a7e010a0e5c5d1104e36740a78dd08087029c0e584dd00860054147850109ea17742da82c304650a3e169838d051d10fe27a84f3025a077c2fd82a100d50ff616c8bb8851f0b4c1e980a70396010c00a84dd09ea13bc14782c706b6147451785dc851f029c50e81cb05a60f2c1e9843f033612a4147804505060ff2147c55110ea21b4437886910ca217425381d50dd201c4147443f833610fc1ad8551195e) (ReplayFast.packedGroup 6 0x109c010410f800a13bc1b38315005a02641118165060a07dc27a81e30b0e18140878c25183e25545fd81911092213c29482fb0a8d088e27787891351043e022809905360d9c146820f000a00b40b284dd0042103c17582991eb6043c03183810446211423282271825088e3a0883b147e30ba0f1c05901330114010802709ea13bc04c82a30506078c111862c847f14642fb41e3804213cc02280eb06e50266300804586ce0014016828d004212ec01384f509de011401d806100be08fc13982870b1e02640f183d503323cec07d82e308960e4c28f4099861e02640e081df04b10a1e0108027088e03ec1ca8bbc84e708fc002804500be018401d8367051a008425d82f7054206640e081df04b2111c109425989de1474002802d061e1d043f1884510aa21243e1895f04860f147ec423f800a011402f8a9b053108be27a84ef0b0e016204cc005005a13bc117851901320594133422f89de00542258f290bbd072612c8842833b0c3c21c4099800a00b427780db0a3e1d040e4404586ce0014016828d033a005405980990fd61ef43ef87e9047e0a1c117818b039a011414583630fc6031c0b0816503b21fec17285010fce1904156877f0cda0c3c3d5853a845f02640cd87e4813300141b3819d01660084225802d051a026411789e104e60b9c2c0830f05950b9e00a8005005a13bc2ef82e705ee0e4c28e42e7800a00b4432885f0e9e123a165c5c3033605944a8883e84e7008422584bb085108be010822389760b2c53140b38042005425d825f041e278416c8a62813312ec013844b01f60ed400a8005005a16540598895112220243e480a704860114553809881670054002802d045e02cc40680450f9d02ce25d8027089603ec0c5804707960f541428249076a16542b484430166005c022849b09561a0c4088817044608a42d18ed5103902ce14287bf0fb21f4c05986410b221f0407a87d708ee127c287422f850a0924002802d04e615a4145801b002e1f0c3df816101660704117428b89362f141008bc284e70a1412488ab101a1f3c05981cd045f2b4c2c88c6104461dfa0cec367000a00b4146835506ca0a2c06d81e705c6096c0ce83a3045e1fbc455880d0f9e225402280b30b22089c630422f851a0d9c1aa83650516001401680db04b6079c171819d074608bc3fe87db10320eec45181cd0b8d08be1468367000a00b42f0835506ca0a2c06d823d04b6059428081e705c606741d185690b2a18fc22084d50b4a1ef43b387e9039a09cc3f680f50ff208bc40087d105ce15d43ff45a5802e1efc3e480b30b22089c630818f1a4d1646631818f1a5115a63f587cb1016224405986aa89ab12ac113849a89572fe40c78bc689372fec0c78bc887470014016886110ca1f143a78be7044e2fa2145c005005a165442b884510921f8c3e188030c7e094400b83c70132066c41f4099851607340228099178e0e8c5e4436586ce001401684ef028a0d8c28f896d06ca0eec284880d0f9e01140cd886487771f6c40c8045033621c21dbc8b90a1222aa1b2c367000a00b427781450a3e0d8c4b6828d1802063c1b28367000a00b427781450a3e0d8c4c38c1286ab0d9c1468005005a13bc28c816503360d5442487e3107e1f0c2328803002e01145e64355833613bc28c8005005a0d8c1aa895512da1d9c41d8c131876064c438886510de21841e2822913b6064c01b8a86861f0c3c1dd880886cf00842798027025212ec224894701f50b9e3ff81090fbd0ade16381b6851b008425d802710c60b0c55d828d0252112407d83db0f450a360108239058608cc12b800504a612ec12a802702d2169c43181eb01f6109c13ac3a9065107ae277851f09ea111c210858d02271abc021884281cb0adc72180e51b4d040e02c87f70ffa1fa43f787ff0fe615d418d82b71c85036e277816102ca079c28c40a78026006c00b88430f9207940b0404b8ace1462021c16500b200142778315091e0d9c15b804311a20edc4274043949e0b9c499833710910086089802108020b4a010c043004e036c07d8021089e1154025811303d6286c13a402183d6044c1548043004e036c07d804b014e0014195810307d2114431786e9134e045c03f802d072618dc4f0802105a6126c1c08a4703760a32081c04b022600140f58a1b0086009c06d80fb08b60aa405384f50dd2045c03f8233005a0e4c08185b5095613543f4889b0ba6210a26ac30f0e82126a081c113009607ac00282a9014e1ba403f802d0726045c021802701b603ec22d84ef0206176428e86370041040e089804b03d6001415480a70dd201fc0168393022e08cc0348a1b0086009c06d80fb08b613d427785cf0b1e10140cd82a1007615a403583c70382025433d867d1e5e1a5c26a830f0e82040c40144d58fd2226c404884309aa1ac20f5c043004e036c07d845706561642089c1eb0086009c06d80fb009613d42778113065627e422b84550b4911f627a84ef08f9044e0f58043004e036c07d804b09ea13bc089845708aa113c2d2c27508fb016410786170b0d09d6317804b014e1ba408b823301b613d4277858d037a18dc23141138096029c0f586e9022e08cc00282a900fe017c021802701b603ec27a84ef0226148418a839905a5044e369800503d60aa405386e900fe017c021802701b603ec025800709de))) (q (q (ReplayFast.packedGroup 6 0x342204ac48504060252052c10919b9025604a8d2080c3112c02bc5af1589014e010802709ea13cc0cd806100ae014c052844907b60522052c06103c2062c0f180a5152a1cf210ec1591ab235446948a031a7502960cd806100ae062c0528021004e13cc22680fb096e0dea0f1c19b00c2062c052805709de014c010802709ea13cc0f185190896052607d84af0972052430141e3833601840c580a503c2159a0c5c1e30336018410e819b00c2014c02b80450042009c277894d011612dc07d8447089611340c581130a3e08d43a08761061d08d600284ef0626200c42787e31092212c05a82fb1a7a06b46b1418b800a015c2778313031619a443f887d11061f9c17d80b51a7a2fac6a6801b10820e4c113825510f1087602981e1092202ba0ebc4ef02ca0e4c00a8518835f06b46744061808a06bc0d18085004201842248005089a00b427784dd0896044c28f830503ae087476081d4843b06ac5ee41d7804201842268449000a00b4089830509de112c28f8c1303aa0084030844909de112c002844d005a044c28f84dd1d8106be010806108920014226802d09de137422584470862066c01d8045035e077c025c04b02c906be0c581d7035e078e1fe892c83af13bc28f816b03ae3d6c0eac83b08c906be277851f060a00140168c01010a1f1c43e88830fce21045ee81d10072098c757416b90fa222c28488408227112422584ef02ca0e4c28c82e305e904260d68cd0812b06b467840618042018417b84ef012a009c08981290542042428e4113812a140403082a105ee01140138087037207a4089855119ba33bc67f83fd0332291c17581df0a3608d469182290f9622dc0d788448227025403082f7004213bc25c811302d61462089c0270042018425c80fb012a0a8417b835f0226008425c839305de05ae1fe8a6282270bac0cc409580c20a8404a810983be066204ac3fd012a018417b819b031601140108007000a24b4084806f005e044c02e813101f1044e496806105ee062c04a8389021301140428021004e001409484b7005e03ec0e583cb0212044c29381b10f8e006443e4113800a13bc1898085022620ec00a855f03aa20dc3ec88e311ae243447a84ad132a18ec21d831902d50756283824511b9044e0898c130a5a28ea084c027004213cc2f88324812b018415082f7033600ec3e18b0f10aa0f240ea8045103e1784420806d012a19e43d88fa5021217c4429815b89462eda084cfa10c52216a030c19b004e001412c80fb00c20f545da8b6880df021c0dc81cb03c6149c0898bd3029a2f52030c02704b203ec0cd803b008a008400284ef0bc20ff4030805d043a0f2c0438aa500de0054531843f0aa200bc28e81cb0bbe21644018571021101be1e5848904ce077c2fb816280c3066c12c83fd004e03ec1da803b008a008400285e100c20a7c0cc81c105d6077c0eb810f14c61924037410f89ea13cc2fc80f10bf501be143808509ea13bc177858900de043c144828311ca225c282815a851327d441b89090fb22284485811f0566093c04a82890cbd0a0e27a84ef0b120a0c45288a30a72141468a428382b614143ed8283121d056e67d8cd904063462087c877111222343e3828310fd01be27a84ef0b12009c037810f03c606c409488771112223443f888b10fa20ec23f85390e99043e1778027021e04a40ad4287903e1f0c420885910962154421806d05070a2429c8498843b0084224821c84cf099c087427587960ecc139c42101f5099e002802f05de02140f18267108221542a7884c84cf20ec0894259804213d427984af129d0876010802709ea13cc1e98131129e03ea0f4c06f105e1f4c036888083c701bc0d8888082b7226427f815b1ba106765188bde8227149c5ee410f89de1474002802f021e20ec2e88dd0821f13bc28e8085103e1f0c42084651391041602280070be6087204ec6951f5a3cbc3cc8105101220643358812808b11b404e80210976001c3758005004e008425d8045013a1c141e8809f09e602ae02a837c813f03ec22680ad015607940b4409d808a13cc03f809f092e0084087844709ea112c2778587089a11240ce89df008a01fc1948059013a036c28f8112813b0084087844909de112c226819d13be111c27a858700b20a3413381650a32011404e8258833b066c010810f088e13d422584ef03d2161c25d8449000a1374019844d08620a342f08601045e078c0ce87e510c221cc4358871100a217c121857515f208a43b6419d8042043c223844b03d21134300822f0339078e27a84ef0b0e08bc0f141e9813e011403f84f3092d078e18781e8813f011403f8021021e112419484bb000a13bc26e8033089a112c223807d051a103c01384f50b5e078c0b4809b013e14642a8873d05c6096c4f08971061e35e46c48d551a8a34cc6b78d6304520cc204fc04503c6027c087825989ba159a0f4c591124e21aa0f1c04500fe01f4010810f089212ec00284ef09ba00cc225828d03d213d42d7832909de14642a881650c86211442b846510b6165c745410f808a01fc01084bb004e13cc3c080fa816713bc28c883b0f4a272a022c02106ce01140478021089a001401780de8133168c2164045808a02640f180b3021d078e02c85850c01043e04c8045053625bc1b380210976043c0f184bb004e03ec13a811a83c7) (ReplayFast.packedGroup 6 0x24638f817f02ee02420dfc0ef09fa07bc6a3820309f635046a180a31a7e35144c58ec705aa2f9c1a683290736250c0d88301037e330463081450d2507be07784fd09f607bc0f98e1f1c3a384c1fb852d1dda1ea40a9840f143230520f9c0ef09fa07cc7388e2483e703bc27d81f31ce238520f9c1ef066208040f78bbf040203bc275803d075604cc1fb823b0e6a1e147c58a8508ba389c48e89a483df028c7058e091302028c11d8e0881df07bc1d1803903e603bc32d84e90a5239aa0f9c39506ce07bc1d180ef03e60ed4292829f0e0e365214fc52506ca07bc1d180ef03663a74750829f188a0d8c4a1839b06610a7e0f7829f07450ed65a48f671bfa06cc0a686bf1f8d07ce10281f30a5a138a0f9c0ef09da13ac296821b07ee0814559871f1d961ea422e86e70eba103c0f9857f0afa09a430285e70b6e16647324365872a03bc0518e611b6a0d944c543738c9e3f1a0f7cbb303de03bc0518db483df03bc051836706e607bc5a18df8874703bc0518d03074633521b2cec7151a0d921d1c0ef176634246738d070a4a0e5438f8efb03de05347738364872b0e54077837319ee38d40c88529147637aa1cac0ef1b490dce07780a3176638c21b3c0ef1a9a0d960778d6301de34f4170c2270c710836113820c83df03bc17081ef044e3652170c1ef0456089c1b184f901de380407780a31bf2080c07784eb1c063e347ab82e1190507be1b2836301de028c27c836703de28f478b8d6483df2d240f78c311ac20fdc453436786ce2d247308d6113c626f21b3c529032229143ca8b3a86cb0d8c27c80ef06ca2ff46de8d2b149e0814453436581de13e46de80a31b6a26f42078a431a550d8e0778e331abe0d8c1b28d0500720d9c1fb836b80721d547858a7f0e6a1a1c52c43679692399c6db436581de028c5d98e5e86c708046db433186620ca21aac0391df10cc6275832d06fe04c41bd43258a3e17ac28c42f79ca214620a4c2f70292339a17bc1ab036237fa178c44f05e10bbe0068a19069a0b9c46a832885cf167457842d582a604da167c03709ad0b2e2948b4e8567049476a42af8072148a04ac095014904561188114855b00e43b742a186921dea054c3e901510a7e29483fe85370fa421942998ad63f4a148c03915950a3615884248517003c3ab428989f23fa2143c2cf05a90a160cd81df16d10a0e001834a848b0c4c4748a6b0b86133c6c58f0e841b08ac70141c38b6a16bc5dd8959097605a622580fa823f080466e404b8196358a022c19515d1008627784f50042012c1228447089616342ac8044821f0014029c20d0059011602584f50042091422584ef088e161c30b858d00a61334224844d008a2174107887d0fce009c002825b0f1205a4420816b0036043a022c04b09ea0084122844b09de111c2c386170b1a011412d820e8217047c3f087ef0fea3d3440085bd0fe1041602a83988167090c12888b8808b01140108245089a112422584cd00a6009c00284ef0a3e05a405984210c9a08e408281d50216207c3f180c11089042e122810f03860084224844d089601140e5810b00360a0a087c6671801042e11c87e102161faa082c2450042112c27784490a3e13d402584470b1a137423740b38042091422584ef0892147c022844d023e012c27a84470b0e014c21884dd0ae215944fa81d50166207c41f884910ae1f8c42a82b3038609442e083c50f36103436b8fa104fe043a059c24509ba1334010844b089213bc28f804b00a61594002844d004e05a427a84470b0e00cc32180b3020a17d2059c1c500420914225844903aa001422684cd004e05a4277851f09ba00cc14180b3032225d2141c021048a112c4fa8045089a047c02584f509de111c2c38449086215c441588d711b21fbc159854d04a2170446e879b0be61b5c13f88be84eb3d84107426381160aec0ed4259935e063c0c88c5a848b008401384f308da0c92108c85f0fca02dc435411f823e048c3f040a9815212342b988a283930aec28b410f8be6211a085c10b01820ef43fe87ef0456089c1e040a98af21232025c0530042009c27a800509de13cc02585db042227ac12282eb04aa095c05481c904b2043c2fc816901f60bb42188449061e147c3a08f5b0a7d072612282e3145902a612282e3004e187c022824505d60b6c0db894d0042012c2ed82550c1e095c26184dd13d608440298027000a043c53680a9080e0c3c398874103910916010804b13d6009c27a84f3048a0b9430f8b9c848b091401384f309ea012c03582b91efd073e10281ce848b29a40254211804213d427986cb04a61dcc14882110b560a742fd4235841216ca10ec86b110620c445887f511ee23ec14281c3055e165c31f8a64841b02040dc41e383b208340b0404b80960b4a02fc02f02d20f441b5404b85520114003804b06de1df2025c04b008a008415484b7004e0f2c07d844d0896111c094800500aa00b402f847d01b60c14247818b904a224406087e880bf011416d82eb12360872025c021004e0aa409484b7079603ec0c5800509de23541cc8021096e009c1e580fb089604a4029800509de017c0f281e305b6087404d804a843b008425b802709ea09d41b78f5483c707942778163163e14620c5c447089a001402c830f0896103c01384ef02d2147c0f58741108a08743874149835a)) (q (ReplayFast.packedGroup 6 0x88e27989850445124616d82e304f10ef6010808309c1088e01384b701f6111c226844b083e11f4111887b115202042484223804e12dc07d844709561134225841f044605941de80810576126a1dec7e710f208c41de422389ea13bc11144ab804e12dc07d844b083e11f401084f50b5e3e9c376887a883f00840138239074e09cc20f82b904f21266171823288fb09a437c8499074e107e2518abb0472169c05080210a8212dc01380fb0862111c20f84ab08fa0b04029849b860a077424d44ab8472164c43e888b0fce02143e38251022e0f1c00b8233132209540b5441f80d2001c040807f016221f44478823110603dc01d80550c9621fc1fe86ad077e11e420f44a3957608e42d380a10b2600842a08069000e00141e08031005a03fc572825502c60f44176888b0fce223c4118501129209443258b7f0b7d028625b8027000a13bc22683f904ae03ec05083cf14e600ba24cc0270932113411d4499804e126411d449f800a00b4277887911561fac3e581e3002e211428e89951869126637c80050896111c24c887911561fac0408053005a1f2c3328165002e126e0ea8c3489331244040807f0fce125e0608822892313d400284ef005a122418281650447088c02988770b1a0392244c227184111fe130882088fb13d457285ae88df215442d854b10990a7614e822e87d70f3c1f54467897a18c20fec63f040607f452b4465804e022c4a684b701f511162798777074e0f5c04440c3800e00140618b28878b0f1428189da8887009c27a85210b6200540cb85c90b8a1cf402c80430315110678881408187231c0618828887f2ca445f80170f9909d63d0827488731ebc442443395762a8a214c0211a1e349467782711249084629988ae82db08440d1816d0f5a109646280b7112510362778519000a00b40b281d5060a308a205c4f30eee1212203c191031e325a1ffc5971bed014e00284ef0a3e014c0f143fd90fe220c17d887c868f0d1c1d2832887df0afc31a423b874e08ea1f5c3dd01110f0603f802c877b30e40698d728777089c45342a1801a0a821dac1891da50e8e3c686910d6909ce211827282630c5c0988314872b000c01e83148717008439c4375871e0e2a1b5cb8f07423eba1a4ca1d06920caa1b3cf2114a205bc4cd436587063efc273436399ee06ac6f5435197ae06ac606434986a203ea198c6f701a60cbc75380cc85ff1b6436886750e123b1c02682ff003204d20aac3151e460c4a083c445020e16a435181550d3d0c3674c8a9313ad0ba656f8a5285ab0fbc76b8e971e3e1b1c0bb865a819f106c06742cb8c7a18fc2bd42ad9df624ba141c03d167901de0c7879280472104004401f803e008c3f4800880eb00e40d58b4080e701cc26d80cf0c8a1a3c03b8f0a80e701cc38b832100f201d44e340739e2600040398142842b064c1654189807a000c1c88ef5051606241bc86a713f20d1c1d683ab05d203ea0c4c03d03120dd410a423b875e03ea077c0ef050634bc6d482ad083a08ac5218dd31ba2001c350823b1bad0ab607782831b5234bc01e80031baa0b9c0f983ad0756247466c831707d206ec1b582051ba507ce0f9803d00060ca43c1812b01f63d641bc40ef819636dc6dd8da501de0aa414fcdc1165a3652077c0cb1b4a34ac6dd803d000e0eb41d283ab053e36fc7ef8f8d01de370407d8dbd149e01642048db908ce08143038a33137628dc2f482690cfe2d2c51c429f819610741158a431b7a028c6e0823b9f1e1e343c381ef8d2206fe26980cc81df2324051c00707d500f6051803d047606fc07784fb1b522ecc1988dad19a60e6c49d8d928147028c0df8da7007b028c01e80ef037e13f46e484fb1b8608ec6e38525136216e4770875d1b9634b4276820507ee27945838b088267119c07d403d81de13ec0f781bf09fa00f46ce8d331bc237441138a770dbe3a5c5218b61081e2864602403d847606fc07784fd09f613ac2928bb3007a0cc41d5829f073604cc1568555044e1b0c3628d2f1ba63ae453b42ad847606fc07784fd09f6367c6cc855b00b2349c10283f714690a7e0df80ef09fa337c668822713ca32fa11dc1bf0146371411d8bb319b508ee0df8755173e37620dfc23b037e028c6a7823b01de028c0df8e3f0a52064427e86b31c8508ee0df80ef09fa13ec14f8e491ca6354c11d8e9b18490a7e0df80ef09fa13ec14f82ad1aa23934611823b84762862156c29f032206fc07782d517d20d34194839b176635541568cc285ab0a7c0c881bf01de13f43a88c29069a286418681350d760b5435b430d81de06fc27e814d1be90b56774840f01de13f40018759148226cc72a423b881e08ea14fc1bf01de13ec16a829f1aa10b560c881bf01de13f427d82d51c9a24cc7b983f705fb1aec3448ec885ab06fc14fca610d763b1c5d98ecd131633fa11dc3f704122c2411d872d028a1a1417e870084773f045268b0883e70d2466441bf837e080c5d681f2837f03bc27e84fb014606fc70b8e7b1af624cc11381f10dbe0c343468145029630fc50c8701081e1c0a0dfc1bf168603bc27e8a171d2e24dc78f41f381de13f40f98e1f01de13f40518e7f09f63a1c5d98e8d0e4a347a0f9c1f3081606fa0f9c0ef09f6384c07784fb014639dc1138d7714862de420780d3143230ea0f7c64713aa0ca20bfc39105a5) (ReplayFast.packedGroup 6 0x112c28f8305013a1994047816b0143008404f8bd5183a00e42d0409f81e60d42047c02117ba304c0478c22813b0c14002803109de147c010840d03aa2f74609808f93a2310a033c4dd00cd007e047801e80cf009c25b80fb074a109a00fc05f09de001425b8021004e001c00f80fb079e0f2c1e8802d02ca075c28c8063002a058416e82e5023609e41e2401f8142111c22584dd003e017c277800507c212dc01380070226036c009873d005a043c2808519013e0274168811b05b2083c06c86eb06de0bd403340d989de13d42c6869900aa10ac137831901b202de0b687ad110602dc43b40d985721eb445588ad01660efc34e409d804212dc05084ef0896044c06d873d0c62009c002805f09ba00b404f803b02ba14040878013088e007c1f084f5043209a409682d9041e163430d809d0d32062c10e8a4f15f208d435c80391456249a04ec447089610c400380f9061e0dbc241810b013a02cc06c412d800e0014035812d052a03e41b780668433001c07b82cd0751044e26e801f00be001425b800705b60bac1718465023603fc07b8a0b043202bc089836f00c509b643e87e7002e1f1a10cc02705c6008422384ef089613d412d858d0c36001c23280f701fe282c7b082eb09ba001425b802d02be1a6402a8f5b076619340c581210e7e144c460848503da22b2050c4dd00be12dc21083b2803f051402f84ef000a0f8425b840f0736008401384f5000e086c219886304722aec2d3822d04aa03fc07b859302c2058c00985010a320f3c07d827305da10c4226836f005a1a6433f85870c9209bc22080e5112a007c4518897077e09444c8405f800e001402f82391576169c11680a1043209540b082330782277c216421980be08e42d38abb014212dc013813f01f606941298ef304650696002803103d504fe277851f000a00c41e783d103aa0c14111405f896e009c00281a500be0694136813f034612dc010802709ea001c002821907d6031c07d85af089a24f41e089df0dda10b616c83c5942603fa10cc1a5043212dc01384ef078a03ec225844d0a321cf21e2c1a50432001426e83d11f89069601381a5089608ea111c0211826308c621820b965a30f20d2c22304da164c10c813f0346008427a84ef0b5e036c28f842d08c207546098c23188606941058227165a22ac45c83c5116d118601083eb1eb60b7449e442d89de086406d822304da04fc0d1800507c2009c182841f07a201fc139842d12c2030600d80c1105510b6277851f0fde1ff410587e30a1237ec19a8e06883f206c3f543ff8de61bf21d4c10d00d5042e3fa80a9021509b627989850855086625b8027000e001416d82e3002a119410c826d075203ec226823d8782277c7e8421987fe005411182190ffa1fac23287ed05b604fc0d184b70042009c27a84ef0c660ea440080fb0b2e111c3fa823d04b61fa42c681ed0aee396211ec4ef0a3e082c3f189bf18350866232801509de08f428f83ff0432105e3a08847108a0ae412043a9896e13741d4842c843308f410c83ff802a0b6c136c02109ea24f42d742198432119406984c5115203cc1204219802a13bc28f84f504320ffc2d7841704da206a20bc6f312aa21121ffc2db004224f2136c21901a61bca11ec22308ca005416d813f034612dc010802709ea13bc0b2825b0a0214641f5893d01f616bc218844704da08f415c811302d90ae61138f96847b009c171802109de005427a858d0c36119411e88b91152224445e88b1117609f42bb85e508f61e42136c219048222a444988c5016e0562120c219004224d413880d31a95086660680d31a7504fe01084f5082e21f409f821904461f9c136887904820ae416d801504b61194445887710f624f40f6888f0b5e0ffa120c87d096e009c003800509de008c120801b089603ec1e788890a3a141c60942b98042058416e82e503ca09e43e3887b002e24d4606426d84722aec2d3879d048321f4003800509de008c28f816b0036304a116c4651441086620b800504320f0401887e71046030443c84a305721c8210cc4b7004e001422680fb07a2122209fc219096e103c1cd8027000a04fc0a2805f081e0e6c10c813f0e46105c43e82230fce08b403f8496845b006c091824100d2008404287c7022e0f1c0e880970b76089c1168c2d15720b5c13d826d04f221ea20bc3bd08ba0864207839b1e0d014e0b281d900a60fe600a816084470fe423042198432126c111821909e62614040841f08c230440f18304877b020c00383bd01fd08661118021004e21f420b841f10f211843f3847d04320ea4139844b08ce222c44785971a92034c60d447d9822030400b882300fe1f1a230c4b70042009c27a844d09be3cc410c842d05b62d9a20bc2230042009c23e844d082e086443d84611bd911f61118021000a0f044ef87e710461be46f68e111b2e3214060818f0da9088e2798985044611f4002849b10f6105c018802d13be07944a0836d10b911960108490882f01a425b8021004e001422680fb08ca0f3c1e583d1022e03d40748889005e1f1c13c8887100e2444130812d04f6105a24dc005010200b4244c08f005d088e23e84b7004213d400284ef083e088c26e83cf07960ea41e8842d0626126c7d381e30b5e137c24f83050911126e01084f510f621f443c87c70dda122426f80170fcd)))) (q (q (q (ReplayFast.packedGroup 6 0x1b423a4047928a13d42da82610e560cac02388bd11ce1f7443a80490b05011e4a284f50b6a098439580630b361ecc078804709523232031c4a70c7613cc45588ad10c210d41df8abf00c6202a053c02f002e0984053409d802e00bc130809d014f038404b8017005e09843958043003e10c422c845308c60dbc24587b711a61f54482890111e6227447e83c7024a18ec21e84710942152204ec03f002e00bc279893f00c703c41be403f802e00bc130872b000a027401f828500c5027602f8097002e00bc130872b0086007c01384f5000a13bc1e580fb08621164229846306de0c5424587b711fa163446987d5120a231c4798729078e1de201fc04309ea007c04b85b5002e00bc130872b065600142778313013a029c14d87b5015e11e4060803f0f9e1f2c1df82fb0b360ac45c880b081831ed445e88dd04620bec1138e3a807f13d42da832b0f6a0a6c01f88a9117e0ac4060403f824a0a6c1e184790c76129c3a587b909ea16d419587b505560304455828d04e200fa060c4a70c76280438e83c3024a11e427a85b505f6030423180b1816238ea060c4df04ca004c2808344816318ec253874b0f7218ac5968626815f010c27a801f012e16d419587b500be005c01388ad11ce166c3db80fb14de21fc113840a814f005c01782610086029c78d88fa814f025c00b802f04c2029c055cf1b1161029e04e801f012e005c01782610b361edc070403f8b36008464e8e5d007e168204ec04309ea007c04b85b5002e00bc130872b1166241446381a70faa234c1e388e109de0014189829b08f20bec04e828510d9027631d8125004201240e6827f194e320c6548625043d025e00b8043003e13d4047c23909b216b2017c043003e005c03380df003e005c0218067004e001401783d1010303ec02f846501c1019e27a800509de1164229851f0b5a0c5411c84630f6e214448088d311e6122c284858d113a375411a8d7c8087005c00f84bd00ce0b140218459097a008427a80528087005c25e804300ce0b6c013800501f6227c7984043897a005c00f8021004e010c08e84590c6a12f401084f5058a014e2d886308087005c13084dd01c1005e0408043002e014c0f28161004e001c04784b1097e03e414a809713be0c2a04bc08f097e12c400380f900a6010c27980ab15ad023e040822d003e023c1688156811f0204116801f002e010c02981e502c200141e081568103005c021805303ca058c0b083d1003e009c002805f01f6023c04b8239010202741e0809f812e08e40ab409d80be079408d8ad7036a086204bc4f51609020611c808f00a60f4402f801f0656025c0408b9302ad025e02f82cd022e0eca047c02700a60f4402f80fb003e0cac010866300ce0b14221863080cf008431a4053802e010c00f802109ea0014016816105ba0b9455d827900be3e6400b8043000a00b40b082dd00420b9413c805f1576079c0e081650a020e4c029801f0c66019c54d809680cf0014016800700ce0ffc136843f000a00b41ff859504fa1e7c46e88d311ae153438540678b2a21e445587eb115222f43e588b7078e0924153827d0a9a3cb200bc043003e008427a800505b6005412a846504b616c402f863308c6019c0ee808f005a17dc2808097002e0ffc6158c4f04e222a200bc26d013a22ac3f580170f9502762ca809f0fee1ef43fe87ed038e027204fc5d7002e071c46988d9117e027613e8f6c812f00140168891112a1fa43e4801707fd023e021808f003e0954175809d02be025c057409d80ce010c047856280cf007c00a846500be010c047832b09de14640b280670765023e00a84ef079e0f4411f406788ca0b8c0138007000a08f2021c08f045a017c55d823900ce0014018801f06560e6c01384f5000e13bc021809d01fe0ef408b8233002a147c09f85ad01f6118422d81d507d21c3461a409d803e019c0478239157608b4021800500620cac010802709ea13bc1b7823b06260dc42e485c5044601642478843132a2252021c05f000a00c41958021004e13d4003830507a201fc05880fb01ee04341b880150b9211442e2820f0086225405387e8811f019c00f808f012f01fc0ab408f80ce0014018801f09de0c14047851f0a3a055c1e78021004e13d408b8119127a027a047c06700d2007c01084f5080a023c0428117012e24f42da4097860a1654002803100420ffc50a884510f222ac45e87eb12aa071412683c70c760ad404b85bb05ae09ec13c826b1151023e033801f0106055a033c1b9000a00c40608305003e13bc04e83cf00ce023c28f8157004e13d425f89fd013f03ec2da85cf07fe0164201408f80ce02741e7800500620304182801f0656009c277808f021e055c1ff84bf108a0edc45580fb08a20c544ca4067813a0f3c00f832b045a019a04ec00500620304182801f004213bc28e809d002a042c06c84dd0bba043c1168233058610e40618351013e24d2087c4f50b6a27f40ab410b802a13d426684bd00be177411685b481b3007c2ea40c1803e0cac01083d1015e0b74172827900cf0ecc02fc007096212fc07f401f8042009c27a800509de12dc02f801f00ce03ec225844d088e147c01880d9049602bc1b482dd05ca078455d8a9b03aa046c13c87ad0b1a023c30d841f018211a206cc05f003e001401384b700ce03ec226803109de) (ReplayFast.packedGroup 6 0x10c407580f500ae008427a8059045e15c417689f90a422854231806101d200840238227118e240c48285e51cb901863f588b9117622f4454880b0166252a021c0170e0900a600b84f306fe13bc27a805700520bb42c3805908ba001401380ab095e03ec0248061016e0c3c00b84f304722aec0d28ae50086022c01680ad86f6015405640b78436103c0108d8f014f3de46ab406180520bb402b84ef09ea161c02c804900c2351c0798d5680c3015c01482ed004e02ac25780fb00c213bc27a8587000a04c402c8049002e0ca420784f3061e03c405780a7034a0dec20080b703b20b240da8105010d029e02c80170042173400f808b014e02d41388e431a0208c4039406189ea12bc00b8060816b09c46fa40af884a1fb2053c0211cb6029c6f3406b89ea16bc277858700b2008403582b9117222ec45488bd112215d42f28d8e80d713bc27a85870042351c69d8d4b04e2245a014c057005201ac05781568163080432c40af89ea001c116823901ee16b4057899c80d7015c0148017065a008427a8007000a13bc0ab822d04722aec07b85ad12fe043416282f100b2040c03582550a3e00c402e874101860bcc0698241120e1dac61a8b4312a9017602c8017065a210c4a980e4805302c40ab84ef09ea161c02c8007002e13cc1168239157603dc2d6810d058a01ac1bd805d00aa021c7b081e9054a00a435c8cde816313d40038157045a08e407b85ad141602be1628498815712bc2e5409d89ea11345c685b080c7213c42482fb1095015e010809d00ae18d426084b30155015e03180b1016a02bc00b84bb09ea015a057c07f016a018c23180af09ea009c27780fb0182038c2c6802700420a7430e40e38042009c30d8ee3054606f2060c021004e025c30c40af816a018c05880c108c6008419f84f50b5e0274057807f01c503a600b832d00421ed46fb8e2f04e2231a071c017065a0fa4010802701f6113c06c80db0ed6038c72e88350ea5038e00b832d02b207b41008f41118d036e70782271c89036600b832d112208446b98e450402372a05ac0b1013a018c27a8233016a03042d68238818312ec1d840b58042009c27a84ef05c6094c2c6861a81630084003809d015e19fc07b40af8042059a055c021000e03e407f82a304f102a600384b3057e03fa053c22b0402224204ec02700420b6430e409789ea13bc22989e880c7009c01080630c39020608f8ccc80ff005c27984f680db005c08c808680c7018c2c0825f002a009c00382a3052e03dc07e84b501f6115422c85c50b9e0c3c4d3873d02ca1d0420b87e280c70084013861880bf080429781730e3d00fe0a481cb007e2f7c19e884880a700142778315000e21f401183fd1395012605480291135010e12a80da807f072c61e8e690f7639e2017c2dd05ca09e2014c0a9091a15d447b401f804239641388e90802f008401384f5002e04a400f8239045a017c0cb8370803f009c00b812909ea007c2da85b1097a065a00fc029083a007a014c01f002e009c0948029032e12fc1cb40298052007c0138017025200bc01f84cd008e0d241a98115137e0ffa01fc017079a009c09480fb097e055c0138017079a0202017c01f002e0f34013802f007e03ec258805f034222d423283df015500fe0148145002e0014266845706c20d4c015801f0f6a00a40138017025217b47a0807f029a2e4c41c402f805222e4127863f003e005c1e680270252008401787eb0246068407d844f116217b450a88bd007e22a415583df116a0dbc0758a5d101602d41408107119900fe01084f509de03d4074891f051d00be00b83cd004e115c07180fb08ca017a014c017079a009c094803f108a00bc07d84bf00be055c232802901c500be0138017025200fc42280430092118c45e801f117210dc2668457005e1fac2f681230166046c034807f01061f2c43c81c7056a014c009836106a61ed47a0883503fa22440f8825b0dbe25dc74b88b71dae26da029c1c702ca132c28088b70a9a0f244ed4049879a008401384bd023a00bc319403f803e005c1e680270252008401f84bf142a03ec0248457004e03143f1804706920d4c0b2404789261ed201fc01f004e005c0948021000e00fc258805f01f20a5413c82dd008d0126231859b0086216a023c15708fe259201fc01f002e0f34013812901f6115c2f6402f85b60b74017401f802e009c094802109ea007c48284bd032e014a017c16106c2058a00fc027002e04a4459802109ea18842da801f005e214401f8463002a065c28884bf00be23fc2708885027615341158df2807f009c00b8129005e214400f84f50c4216d445983cd0042011c01f845701f6017c25f846509c220cc35488850faa021409d806d19e5011e47e8021000e03f448f8147113a0a4c14b886d120604bc2f18de8805f007c27a8027002e04a431085b5005e010c231803f08ae00a46674043802a3f9a01fc8fd09ea18842da88b3004200fc46385e91cba089c717403f81d2055a017c3cd0042009c00380fd028e03e423282e5097e05840b1836101f5007e27a8027002e04a431085b511660f34258819701f6118c22b844f0fee23cc00f8815016a3d446ac401f81d6055a00bc01f002e010c01782610e56025c01f809d128a029c02387d511c221b41e180490f6603d40788833102a1854240828700d2)) (q (ReplayFast.packedGroup 6 0x59400a84dd099e005c01084f500de00b415b8b8305d62aec798802507a60ca4182822303aa070c2ee402d802e18442a8401f802a068c22281a3003e12140168057008e012401f8053002a133c00b805d00c207a4014811a80c3005427783dd03ca0fe428c405d802a13bc28e83dd0609012602b802d014a06740244057803e00b4029801703460054267802100aa15444fe86310c6a0b6c16e82c502c2055c2d1860e80ab005c2b0801480a7005426e8f3109be0984307402d802e005427984c70086007c277801506be14740a28519002e067c0d184dd099e0084002802d01a2014c2a881b1035e18c431a80990b860b642b680950ed5014e00b81a3002a12142678021009207a408882d100aa014c1388e2880ab005c46180710f99014e242822701920502024c485004233bc692822704e219440a0401f803e009e00a84dd000a00941e983d715b200b200fc015002e13cc4a381a30142007c0b2801509ba133c00b802507ae0c1479884df05b6046c133401f82ca005426e84cf004213d4003800509de0f641ee83d5060a0c4c79884df05b6119412b811b0c6a03fc2d7801f0c12009a023c02117be305c4e88c4a8087005c2798781002900fe30980148053005400282db05ba05843788162804f005c04384ef000a0c4c194806f00a6018c0a44025802e0e2200fc01703d2021c1968007000a01bc0118953035e00fa00ac029002e0094196801f002a008401384f5000e001427784f309b216c402e804913fa010c07d863308a6115c04b804705b20afc2458315090e03dc1bd80e50616100402a821104de07a411482768087133475b804280930094014801509b2009c23180a7008f009427a8029002a13642d8805708a6115c04b848b009203640238e2a80bb009427a8029002a13642d8801f00ae00842778f6104ea038478d8589099a115c02485cd00ce118c0e480e901b2011e1138e588087008400380a909663dda014c025002a13d40478029002900960138015089a029a00fc015002e00840138007003e113407d84bb095e022c27080fe803f0054013801f08ae03ec036802501bd007e00a84d9002a13d400f85b10b5a00a612b86e2803f005c014801f022e022a00fc02905820b2400f40298052010c11c801f88c6007a021c021000e285431984b301fd007e02b80430052005427a84ef008e231c480805d133e161c4798573003d017648084f509de16240304047802a009c3db80a68087005c19688ef1206236c45d8043121d00a6017802880870c6c2cc80da805300a42328015002e0084013808b01120af408c872b01f6019c04e8a14805f00bc00b82bb056e076a014c015004e116402180fa802b00a400b802709e60054035837e802b005400b84f3008e03d41bf4047845a055a017c021005d010e00b811904c5005600b84f306fe011c07580050052009c25a80fb08a211540218057002a2e4c03e855906b600b4182807e802b00a40218027008e03ac25a80fb000a114422a8015002e008402e873d0062173c2e480c700b2285418785511b0d017602b80290086009c035804701d612d407d801709e611441bd800508aa13bc18a801500ba05841c981e51f1101762288455002e0054010805d00b22a6c50d85c50b9e3cec50a82390aa21eb40e586fa80bb13d4277858f061e01fc02e8d47029634d203fc4f509de163c1878bf2808f009c014806b002a011c1198156808f001c07b804700fe005c04380270052001427784f301f611542288315020a0dea023c027005201ac02382c502ad011e013802900d6005c19681b9008d01ae2578168808f0b7400380f7002e13cc02380ad03d1011e00b82dd008600a401380471a0233fc23584a50aa1011e00b84f305ba1174014802706f611ac07d844b013e10a479d8550808700a42b8804700d600a4021857100b2015c45280ab11360fcc05986071aa615c402c80ab11360fcc05780b380b20054010800509de35a46a5831508aa17f42ef8843157a052c5fb40af962202ae0108d391f0234a2021c029000a01ac02b802709de010c05780ab1a5502be013800509de080c6a680ab862a1154053c07f01f5010e2b88021002e13cc1f988f9008606a429782e88087008469c852f00861174772406b8ae200a402b802100b2011c1fb88f9113608141048db30c0e0482023c02714e100a602b8017004e13d400284ef0052011c10d82c3045a08e4119859305c6095412985890156046407d8431014e0124223844f13f2147c018805d02061d0406982f311462254284806a814f10c427784f50b12164c00b8005015e029c223844f13f2147c018805d0206034c179876b186d02be0108d571a8e363c69a827111961fb4423814b0ebd029e013830f015e0c2c05980a7089207aa059c0051665029e05980a7004202d43b18271189902d600b832d1c8630a420d80d30fed02ce0108daf04e2379a055c23909ea218c4fe85ac814f008405a8e2c80d7005c3b588991146225412883b91321011e01480570042009c27a84ef0086117407584b501f6011c2c4806b0b6214842078049061e363c38780a680d7011c0138029008612d407d80eb01ea015c0108a1501560bb4187806a815713bc27a8589002e0cb423181bd089e040c06c80c5118e24044818061913a15d400f4047804e00a402184b501f6) (ReplayFast.packedGroup 6 0x36b40d6803f162e369201fc03f066e14346d5403f97f6012401f8daa81a71a9427440c98cee33da063c67718a903160c781868187156c10a40c187ea352a05bc22b09c61e2c2ae406581d6019205ac62302a102ce113860a815f08046a2401784e2005a056cdd7165a3742055c1d30d9d029e27c8244814b00e45d240998402352a04ac201198102463898ea50d1e06fa041cc91003e307a040cc93003e308201fc41b004e00fc3d4407f829a0d9c0bb817d1f7901be01b806e80f7002c04d8ada807f0cbc01f406380f6018a03bc03700ed01ee0a5836702fa05dc36440758ce238d2038c06b0cba196c75781751e8d01ae0b9809080c719743c981710a29016627c835d001a091201fc3e9072900d62e18299140e16ba019c64f0ee1008627d8359051500762968ede800300d415482d307360e041c8801d000200846d280831b750086065801f01e627345fd4001803a0aa402c801d006a0b4c1c8800119aa369401c82271db236ea000c0f3003a00d40658cd31b5606ac01c801f000236b45fd80211b51007601a82d307220aa41cd801d0066344477f403385a60e04154839b0a62032c4e68f75003e03cc6138c231f26279c019401d806a0b4c1c882a9003a0eb401f8e631cc238c429282271f2900fe15483ad0196007c011c0f31c7e30847208191007d007601a82d30722007403582170292344401180630a8633144b58eec80c733dc60f80631c6d008e141802300e23c7c74b8227028501c667b80711c6501ae7308e310322089c5228d5c803b0b4c1c085310196007c035838b00f603cc0a580751986007467d407b81e62f5c6118725184d01ae03d814b00ea01aa03dc0f317ae30a45f480391eb901c601c8372807f052c5748f19142100d601f803505520e6c0388081010631e2038c07f18e100d601a803f055201661d6804f81e6369a01ac03f00b20aa4236839b006a314c6398c790072013a01ac037007e00d404a8cdc806b00fc02c81ab006e0aa41cd846d006a1b642738dd91b8a013e054804e80b300fc02c8c530a8631c202cc03f055211b41698059006e0e040388cd519ba32fc1fa80a480e306ac7dc4059806e0e6c6698da5019636b4027c1ab1df2154c03d403f80b20aa4027839b0a620204038856f007e029c05580991965029e2038c95027a3262038c071014e02ae2948efe814f32ec65b81ad14cd01c664c8f931939013e027817b06da01c46578c93195a14b438f8efb151a3192038c17b006e01c202cc0ab05520e6c02c807f194a3244041c1ad014d016605582d307020aa41cd846d009e032c7ba877d010601fc05680611d2a07e402c86bc815b03cc64a40599d2a07e402c84091e0605bc50440ab809e0aa41d680ab01e6324a055c04f05520eb405580971cc502ae1698381009e0aa41d6818f006e3c0c32983f51d421dd46b740618a620e2a027c04f01e631542038061192d029e113841b0e45013e02782a901030e6c03fc03712d1013e040807f05a60aa402780a7075602a41ba82a10a86316c5e082270a5200b2053ccad06da018462c404f85a60e04154846d014e0eac05486eb0202063c01b804f0ca5029e1b68037014e2a1c68740a7806e063c01a81ab0d8e1b640a1818103da3aba03fc081055211b41cd807f0152029c62a8c99080e0aba054c2d305520eac09583cb007a26aa03fc36d00fd029e01b818f014e2a1c67f40a7806e00d40d5807b0db204442c581808143063c15740818102028462b803913a63292050c037031e02845438d088143063c6888a3a8103028415482d308da0e6c1c080cb0efa044403d808118a20fd462e80a594520c0a040c07b031e00dc5438ccd01020fd435e407b807206ac03d865280c700e403140a1814232441b182cf0a5a38da050c5310196066c15482d308da2a241e58399080e125407e8269037202841fa8aaf13821d5411040a19986005c6aa405d8326017204fc5291bb1023e2748ee90e2a106454c40018a62023c1c58da5000236ba04ec39b1dfd00ce61580331851025e0d680968133106c5a38a1680470d4c26e8023137901ae35c8ad500d604da04bc52d059d025612c8a8680e32a1c038408f801e0e447ed837d09f6049c1894001800203b203fce3f00c233e203ec1ad13f501c63388e7c80df063c74f406d948a2fb2035cefb155d014e294805280d3032c00f40678a5a06b454840638296373a030c5291475017638f86611e39015e10081f080ab0534790405394a23b1c4d04005800a0ed2024c0051e11011e0028f34808700147ef403f800a2a5a019c0050f4d00be0028ed280130014004402d82961b02014c3a314e9009e7b78b8e804b00341a6832b05ce108c019402388960bda010c33d0a19007e0028972802f06c41aa401582821b1c33786910661001e2e483610a3100160138015002e13bc279800500aa001c4a3851c800f015400280530a0200540f1800707b60182003c01f111200542678017004200a43e38089023618d441181e90aa210bc4474005802a005c27984c702ca007c00a84dd099e005c0108007000a010c01281cb00461f0c4268855037200bc5c18069010e045c423885b056e24b415582eb157620fc79888450a7a09fc3f1884b04860f4c15983050456309a012c165003e005426780170042001c002802500462e0c23740258086))) (q (q (ReplayFast.packedGroup 6 0xb6c033c16300f5015617581d900f5014660a8d430e3e1a2c10083f51dda02f47c2402b80d21c7c77d802b00a2019c5af809d19fd014676f802b00aa032c028801f0cee2f5a028c0c7005700ac02a80cb00d2014476f80830189015603b80c900aa00ac03e800b021101f603b8069013e307a03bc02b000a00ac01f810d00d10156034802b00aa01dc01f807d031e025c51d8d0880fb01dc01f867718ad015601580691dbe01dc01f8ca5035a3f2402a8ca080ef01f4040807700fa02040a580531945020676f8bca80fb01f4040808382962c9a040cedf010219dc5e04081979a01d61d685fe80d300ac03480eb00a203a2034c069000a038a034c01101e900ae03a804f0e3e3bec065802b1dbe38fc0c88ae90101018e0c78654805701d40108069005603e417c867700c61974076807f0106330a015c65d06ce051405d84e901ae002c04d869300560cbc26c80dd1f0a1a9412e83e91229035e03180d717d102ee76f865d00fe0d9c64a814518c60fd47c28b55065e262464e406980ea042c01d84e90e1200045ba8b6b00d22dd45f48c2d017630a207cc67701f1042e0008edf16ea327c64d80bb18c5020e2748ee90cba0fd41b38f851602051419780831312007c5f14083803e2f7203ac075019219dc041409d835628ec0978f20810701d467e80eb00a63b7c031814d18aa2f5c4e28cfa80fb01fc32e40758106013c03e8e3100ea00dc64880630216307a03ec0e100fa308404e803700fe324c4e28e3c813b38fc0c88a871c81020e04e810f00c63b7c041407d829601f2087c049005e043676f80631791027604e8da682170d9c78f81451d4a3a14349409f8296027a084c01f075a026c043810501ce2bba03ec07d1c81040e1978328817714bc0818baf1f523bf45aa8f850d0a1d2420a841108be0efc19980bb05961d0c3a28f490e4e0e1c37f8607040e2db2083c3ad01f60022082c3ad0db60224163892c82072ebc1fd8a0e82030e345d140ff803e30d202cc27100b103f678f8ecb1dc23a9418640fb868e07ca02cc52900b103ae07580fb0022367207dc001175219da07ccedf18a9036e29780da81ef00e41d08968809b06541c1804c81e7054c19e84e90e3e29443848efb0e8e2952061c383007206c406140f18072063c17f829081db032c67b40eb80223372074c0111a6501b60368c2081c3106c27487a90e2a0382071c0111b7503861f48e850729036e13880ac816b107405a40d5806e3aca062cc63003e2fa2015c09b001600aa056c0370189027e0298e3480a30fd4028405b868e0c247e5827280a32c8c285401180a200440008cd100723bbc6cd405180a205ec0084051804200440008d96807f0bbc01e8048802300445d480eb007e008402d8ba901d60144138800501d2027a028c00500a1016e6d38dcd1b2e274466b403f804200fc05680e1002e016c65f40ad99c637047f28d3880a3338c63f81b101b6377a01fcda71b9a005c66b4011807e2ea4027801101c60144065865d003e00dc63840519752014438f866101aa09c407980f100b2366a028cdc1158e34e2008c04f075a0044194850b065e103c07b4011809e004406a80e28023013c07c80090022038c13883ad01e6349c5fc8d9b07ea2ddc5d380ad01da0ca40288d1d1f1a0d3c09940f99b6603cc6d1404f8042013c6cb40f79a5227dc6d2405b87ea2a84295405181960fd439b837909e20e041c6805100b628fc04380fd081e04641f785ad0b920b7a01fc02101ee00fc6d38b2d1b2d00fe002803f04e22cb463780351b3503de6e6800518fe00dc7778dde8043008404e80f7019600046ca40f7813a008407b80cb1b7503de04e80cb0042038a076cb2d1b4102b60568d9881a70cd4069409f8a5a005c0848ea2813b0274076809f0cba00dc00f8c7881eb3b7c63c40ed813a0084076852d01ea106c48987a881eb274c01b80f181e6007c63740ed9b4a365459680011b8103ae32e803919a503a601c803718a50276010809d1b76301439d89f2813b008404e852d01d2035c5f240e9866a2e8474c40b584e202d204ec52d01c6027415440e3853e3692070cda51b82005c66a40358a5200d202ec23b1fd9016601b8f6a807f36ac01f8c70804300846ce8dad00022ea400087691bc900d601b805c804300d40108d9b09fa00fc637828b065e009a01fc0371ddd00d60108001007e00d46ef81ad000213f406d8c7f0722003c1458ef5065e0d5c1f481bb15022a0c6f4840f0ad6170c1b88996806b008401f8b2d1b5606b429684fd01b631c41458ef5065e0d5c1f48a81037636c402c803519a5036e01b8f7a807f0c64170803e804300846ce80e91b59008607180211b26367c6938d9b0a5a13ec75f89b104e23b846d18531008e296c6d0402181c60084000852d01b62cb469c82050a6d036e00080e0804336ac0d6852d09f62df4752871f0cc2139c638802105160cbc1ab836b063a334c1cd80da81c70c6401f80e31b3a03a669981cf00022ea42f78de481c714b40718d271b3e106c75540e3863200fc00080e1165a24ac69c40e1965a379a06fc2271d32106c04840358ad60e840d9831d006a1c44310855681b7016416f40d985163bd419784d080b30ebc4cb400d89f600341ae823700b20c942e48154807f00fc06c85291b35036601f8001175100fe6c98da71b52) (ReplayFast.packedGroup 6 0x62470a80770142321a013c00f002a003406580271bf602a470d4027802a003405e822b083a35040658dfb001e00fc70a80291825006e20e80bd007a03d41f480b6801f005400780270179005601680bd00362d0c0078015000202cc6e6401b817a00b4007800d002a045c6e14015805a003400d8015008a00040208c43017a00b40228041002a006c006820a808b03bc00ac01b005a02f45a18011002a053c6024015805a02f45a180110036089c00a8c04805b00b405e8227010d006e01f801a805b006c007800d0e8203a40a6803f1ad5006e00d80bd044e0034065802d05aa357a016c01b019634aa00dc0bd005a080400d402d81ee02f200dc0cb01c5003e00780e10035003e070841b001a02f40658b5316ae37ec69e800f021601ec080809d00fa0fb41f88ee9073a0e7c33087650e8a13241f38e751bfa1c9c7c0860b00b20e140ff81fb044a063436b400d800600b41a5800d017a0114013c0271a7d0116016805713ae0fa41ca832f1d321c5c0168003008a015c4eb83e90b3e00f418b841b07ce1174006838f00ba02ea02bc0450e5e3a940494045808a000c016834b001a025a022c003005a0d2c00680bd008a3844025ce09188e34fa022c00d0096015c64780370089015e006804b017a09c406a8c89188e3182025c0d90059011600680bd013200347338e22806334f44c18dfc805b0034065802d017a00c47018d95000e036c6414031801a032c0168e05001e02d405e402d801a032c05e803d0086028c106801d015e3652006c045001a00b405e8227028606b4025401b817a089c0228143028201ec0a281a3083602f411380cb00061c54348831f1dee033c066832f0736044403c80d10036022c0188bd8808b3a5c040402d817a089c016841b008a1b1c74b81ee808b00b42808045017a24ac065800d1b7a03ac113841b01220c841cd80df065e042c18c81430282068c0a2808b1312039c11c842b01ee02e44c74045817a037c113841b01220c841dc810b087601cc065805700821b7c37283450d1a3a5c7748719019e050c1f38fa502b500b600680bd044e140408a802c808302f41008e8e805b032c0778db4801b00b405e8117001900b6001834b009d00360068003069601040168d2c8083106c04a402d80820fa455e8003069602f4113802d17d90106001834b013e042c08780bd044e2cc2006c003069602f4113832f072a0fa4085800d03e2039402780a700ae3604087400d865e0e541f4810b00060d2c01e828b017a089c37286dd1dd23b1c7af804f008235b46328d73032a0114006806c8083000c1a5832f017a0e541f486e51dd20f9402783e30826042c32d8689044e14040658201077602fc1a084770e363cbc52280411805043e0008d74817b00ac0898def021e000c1a580bd00c5043e015810e817b00f405e41138196044c6d280e1005637b40c4807f1901044e01581191bda00ac0878501007a01f476381891be2101c6f983271e6e044a08cc02b01c2043a08bc20101ef089c07b4115840203da06cc03d01b1036e01b8e051e2a036a089cc0d14c237ba087c0cb1bd504361fa80848217106c07a40a58ce603b2031c02b1bd9005e01b8016804f38244c18d96803b38940318e01003a38ac0858d46803b018c70080cb1b3e007470f80a500ee019400f8e0d004e3062031cdf5003a367c0bf8e2d000e02d4715401d803a322a00bc01700c5023e00b808e81ab005c06a40d3802e034a085c017143d038600b80e0815b005c05640b7802e02da016c0170059042600b8366820b005c58b4101802e3bfa07ec0170b7103e600b8a5281ef005c27140f5802e1ea2079c0171d9503b600b8e9c81bb005c2a240d7802e0612064c0170305031e0c88928818b005c7be40bd802e03f205dc75500ed02be00b8794813f005c761409d802e1c7a04dc0770072015204bc0211b2d025600b8a9c810f005c3604085802e2d72041c0171f0d020600b8f1e80ff00dc02a407d802e294203dc01709d101de03b80ea80d30fd40344077802e1974672809500d501a600b8af28057005c0154067802e26e202ac65d002f14a429686e100023872007c0cb1bfd002e03f85a0800f002c0038e1d1a1a019467640078016001c0078055002e00e40838cee80ab002c003800f020e0152003c00b000e005c01c806519dd005e0c88066800f002c003801700cb347428583ad08420ca416f821307b623c41bc810500c9005e00b81910a520abc673806900ee33c45a88a23008633d203bc06119ea311c660406981e633aa00bcc0f17ce0ab454640079642007c0038005042e032c6738dff002e3812033c0af1d5d01560c882af00a9002e00580671c1234fc623817f1c21019e005805180a238746a28c4702fe38a2028c52d13e21c54774800f1dfe0c341cd86ee8017002c0288e091bf234fc6088201151a0fd417e405180a237fc60b8ea91a890146296806700a237f2033c9831a7a2f9c013c335004d002e003800b00ab33044c18cec8017002c70580a51c11002e07b8f431c39001e0058009007a026c03380551d6a02141d783a701ce2bbc34d8f01000d0156033800b001200f404d8055036e0b6416d8117033201ec04386810202362c1d78007800e084a033c00b0012026c034808501ce2bbc03382eb03be01ea033c19905c6019a034c055036e)) (q (ReplayFast.packedGroup 5 0xf2002c07f0006322403f80031a86000c00a8c1516ca2d8c0798ee1000a37f41fa80c5131a03e407a8339067611cc24e860c8007001c00180230051001e0768ea1032200340098983000e01dc1488d44800f001c000817b18c2016400d40078632002a001c017000614d44c18053013a00743738c61002a1d0403080070036056459840038006043469d40178326005c1c1807b01da027403380830cea1d6477d80dd026a091c055801914f5005e01d8003018e0c6401b801700ee0eb400f81a301120234052804c803f040c1b24017870606c414880c301e2005c18383650db21b440e883c70e123b1c18181390876091c366834280070004005801f00620274001817304060074012801b0a620c44069808f1a82009c27c8046804b007c0058031013a05cc101801d03ee000c03d8ee90e2a1b9c1388001020a3a644eb8f531a820cd41f48289004d008e4c18d3c803f002c014807b0e1201fc0008c811a7600541fa8b6b1819002e005801380fe0034640400b800201440058c61006e19c46a1400b80a208040224003840201c2000c00100fe000a000c0010016006c009817f1bf1004e000800b003634fc298806880170004031804b1b2d000e64280018002008c0274001803e009400080130056002c6e180030091002e000802d0016013a016cdcd00de005401c4025808600946fc401f804a004c00a8057005614045ac8b5b190a37e46cb8d3f006e0fd40168709003e0c0a02bc02500ae010c6fc4057802a009400080491b6a34b463983f5162a3712024c07f1962017c6324045818e019a021c0151a7e0fd400f80f8805b1b6435d8a4909ca02b4016824704fa0a9c39940418276032201ec07f1911009e03f8027183500e66428cb1001632aa01ac09d00aa3c4c0b981791e4d00be0848054805b063c06b4029805637aa013c0151919000e00180fe804b000c024401f990a0e0c704401b803601fc647401b801a381400d8e110006007c60e8ea91a95006e0608084802b000c00f400f8646016a006c003005d00260048003801a000c00a80cb0036380c0078039006e01dc0328c82801b005400180cb0036380c01e80431c0a02f41388d3d01623652001c01b004e003c00a800d017a000c11c8da103120d1c71385651c4232340cd80c70ab60c0401a81ed139d000e00a8029003a00f40078025000600b405e8203002a01047ab8bc6808302f41018027002a3a6c7ab8c60805b06240074003801e000c08380ea8053003c00182e7001e00f400180fb123a0eac4cc401b802a003c01380bd01fa007400d84f1130a026a013c027001e005400680cb000637ec6cc8e19020e) (q (ReplayFast.packedGroup 2 0xac001c0030003013c002800901d600041bb800f0a1500060028021000203ac03a80210002001400680111b3a31e46f18dd1006e001c01f8c04800f00cc015400581c6013c07580f31dc20eb41bb832f01060e044f7850a8007001c0018005001a37f2002c003000e00140008015182a3aa46a140078006) (ReplayFast.packedGroup 0 0x4001802f000a0004001809d0cc21b9c02a803500d607d40978040800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30647 : (runProg 6 (evenMask 217) (s30647,get4 s30647 0) p30647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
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
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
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
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h11 h21 h41 h50 h51 h57 h67 h74 h77 h82 h83 h85 h89 h101 h115 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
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
  have u75 := (R u11 Z512 11)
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
  have good : Claims4 f s30647 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z4118,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1315,Z5504,Z1315,Z1315⟩,⟨Z2179,(R Z6800 u82 82),Z2179,Z2179⟩,⟨Z3156,(R Z7594 u83 83),Z3156,Z3156⟩⟩,⟨⟨Z336,Z4390,Z336,Z336⟩,⟨(R u32 Z1522 32),Z5836,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2363 48),(R (R Z6960 u83 83) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3397,(R Z7789 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z671,Z4682,Z671,Z671⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6152 u118 118),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2628,(R Z7125 u89 89),Z2628,Z2628⟩,Z3632⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5056,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1924,Z6534,Z1924,Z1924⟩,⟨Z2984,(R (R (R Z7283 u74 74) u118 118) u119 119),Z2984,Z2984⟩,Z3847⟩⟩,⟨⟨⟨Z183,Z4194,Z183,Z183⟩,⟨(R u11 Z1370 11),Z5579,(R u11 Z1370 11),(R u11 Z1370 11)⟩,⟨Z2223,(R Z6830 u89 89),Z2223,Z2223⟩,⟨Z3211,(R (R Z7625 u83 83) u118 118),Z3211,Z3211⟩⟩,⟨⟨Z386,Z4454,Z386,Z386⟩,⟨(R u96 Z1560 96),Z5872,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2404 48),Z6995,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3452⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4749,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6210 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z2679 u115 115),(R Z7167 u119 119),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3658⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5196,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1996,(R Z6656 u118 118),Z1996,Z1996⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7499 u82 82) u83 83),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3869⟩⟩,⟨⟨⟨Z255,Z4258,Z255,Z255⟩,⟨(R u32 Z1418 32),Z5662,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2259 48),Z6872,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7701 u89 89) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u11 Z518 11),Z4518,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u96 Z1603 96),Z6005,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2437 112),(R (R Z7040 u74 74) u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3500⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4907,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1842,(R Z6378 u82 82),Z1842,Z1842⟩,⟨(R Z2755 u50 50),(R (R Z7221 u74 74) u83 83),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3756⟩,⟨⟨Z1201,Z5424,Z1201,Z1201⟩,⟨(R u48 Z2044 48),Z6713,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3078,(R Z7530 u82 82),Z3078,Z3078⟩,Z3982⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4322,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1456 96),Z5749,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u41 Z2307 41),(R (R Z6904 u74 74) u83 83),(R u41 Z2307 41),(R u41 Z2307 41)⟩,⟨Z3328,(R Z7736 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4598,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1647 96),Z6062,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2483 112),(R Z7093 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3557⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4946,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1864,(R Z6428 u83 83),Z1864,Z1864⟩,⟨Z2865,(R (R Z7252 u74 74) u118 118),Z2865,Z2865⟩,Z3799⟩,⟨⟨(R u96 Z1241 96),Z5475,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),Z6745,(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,⟨Z3105,(R (R Z7561 u82 82) u119 119),Z3105,Z3105⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4138,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z1327,Z5514,Z1327,Z1327⟩,⟨(R (R Z2186 u74 74) u105 105),(R Z6804 u82 82),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3166,(R (R Z7600 u83 83) u118 118),Z3166,Z3166⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4406,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1532 32),Z5848,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2377 112),(R (R Z6966 u83 83) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3418,(R Z7837 u119 119),Z3418,Z3418⟩⟩,⟨⟨(R Z695 u13 13),Z4710,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1751,Z6160,Z1751,Z1751⟩,⟨Z2648,(R Z7133 u119 119),Z2648,Z2648⟩,Z3639⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z5078,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z1950,(R Z6554 u119 119),Z1950,Z1950⟩,⟨Z2994,(R (R Z7288 u74 74) u119 119),Z2994,Z2994⟩,Z3854⟩⟩,⟨⟨⟨Z187,Z4210,Z187,Z187⟩,⟨Z1375,Z5592,Z1375,Z1375⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z6836 u89 89),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3235,(R (R Z7629 u83 83) u119 119),Z3235,Z3235⟩⟩,⟨⟨Z400,Z4470,Z400,Z400⟩,⟨(R u32 Z1575 32),Z5956,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2408 48),Z7000,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3458⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4772,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6221 u74 74),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u49 (R u21 Z2688 21) 49),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,Z3677⟩,⟨⟨(R u21 Z1159 21),Z5241,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2010,Z6672,Z2010,Z2010⟩,⟨Z3041,(R (R Z7516 u82 82) u89 89),Z3041,Z3041⟩,Z3875⟩⟩,⟨⟨⟨Z263,Z4274,Z263,Z263⟩,⟨(R u32 Z1425 32),Z5684,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2273 112),(R Z6878 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7718 u89 89) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z4538,(R u11 (R (R Z533 u3 3) u9 9) 11),(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R u96 Z1607 96),(R Z6014 u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2471 48),(R Z7047 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3506⟩,⟨⟨Z991,Z4920,Z991,Z991⟩,⟨Z1846,(R Z6392 u82 82),Z1846,Z1846⟩,⟨Z2789,(R (R Z7225 u74 74) u83 83),Z2789,Z2789⟩,Z3761⟩,⟨⟨(R u32 Z1210 32),Z5439,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),(R Z6720 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3086,(R Z7536 u82 82),Z3086,Z3086⟩,Z3998⟩⟩,⟨⟨⟨Z300,Z4338,Z300,Z300⟩,⟨Z1466,Z5778,Z1466,Z1466⟩,⟨(R u101 Z2335 101),(R (R Z6912 u74 74) u118 118),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3337,(R Z7755 u119 119),Z3337,Z3337⟩⟩,⟨⟨(R u77 Z647 77),Z4626,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1651 96),(R Z6084 u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7098 u83 83),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3564⟩,⟨⟨(R Z1040 u83 83),Z4965,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1868,(R (R Z6436 u83 83) u119 119),Z1868,Z1868⟩,⟨(R Z2892 u118 118),(R Z7256 u74 74),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3820⟩,⟨⟨(R u96 Z1247 96),Z5484,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,(R (R Z6753 u74 74) u89 89),Z2136,Z2136⟩,⟨Z3121,(R Z7566 u82 82),Z3121,Z3121⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4158,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5537,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u41 Z2191 41),(R Z6809 u83 83),(R u41 Z2191 41),(R u41 Z2191 41)⟩,⟨Z3182,(R Z7604 u83 83),Z3182,Z3182⟩⟩,⟨⟨Z360,Z4422,Z360,Z360⟩,⟨(R u96 Z1546 96),Z5861,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2387 112),(R Z6982 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3428,Z7852,Z3428,Z3428⟩⟩,⟨⟨Z724,Z4726,Z724,Z724⟩,⟨(R Z1760 u97 97),(R (R Z6182 u74 74) u83 83),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2671,Z7142,Z2671,Z2671⟩,Z3645⟩,⟨⟨(R u21 Z1102 21),Z5137,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1957 101),Z6561,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2998,(R Z7292 u74 74),Z2998,Z2998⟩,Z3859⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4226,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u11 Z1380 11),Z5632,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨Z2242,(R Z6843 u118 118),Z2242,Z2242⟩,⟨(R Z3258 u119 119),(R Z7688 u89 89),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z405,Z4486,Z405,Z405⟩,⟨(R u32 Z1579 32),(R Z5974 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2429 112),Z7008,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3467⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4848,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1819,(R Z6230 u74 74),Z1819,Z1819⟩,⟨(R u113 (R u101 Z2724 101) 113),(R (R (R Z7210 u74 74) u82 82) u118 118),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,Z3703⟩,⟨⟨(R u21 Z1164 21),Z5309,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2021,(R Z6684 u118 118),Z2021,Z2021⟩,⟨(R Z3049 u115 115),(R (R Z7520 u82 82) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z3880⟩⟩,⟨⟨⟨Z286,Z4290,Z286,Z286⟩,⟨(R u32 Z1432 32),Z5704,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2280 112),(R Z6884 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3320,(R (R (R Z7723 u89 89) u118 118) u119 119),Z3320,Z3320⟩⟩,⟨⟨Z565,Z4562,Z565,Z565⟩,⟨(R u32 Z1629 32),(R Z6034 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2475 112),(R (R Z7082 u82 82) u83 83),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3517⟩,⟨⟨Z1001,Z4924,Z1001,Z1001⟩,⟨Z1852,(R (R Z6408 u83 83) u89 89),Z1852,Z1852⟩,⟨Z2807,(R (R Z7242 u74 74) u89 89),Z2807,Z2807⟩,Z3765⟩,⟨⟨(R u32 Z1218 32),Z5453,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),Z6729,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3093,(R (R Z7553 u82 82) u119 119),Z3093,Z3093⟩,Z4014⟩⟩,⟨⟨⟨Z310,Z4358,Z310,Z310⟩,⟨(R u21 Z1484 21),Z5811,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2349 48),(R (R Z6948 u82 82) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3359,(R Z7763 u119 119),Z3359,Z3359⟩⟩,⟨⟨(R u77 Z654 77),Z4646,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1655 96),(R Z6104 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2515 113),(R Z7104 u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩,⟨⟨(R u21 Z1046 21),Z4985,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1900 101),(R Z6496 u89 89),(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨Z2946,(R Z7262 u74 74),Z2946,Z2946⟩,Z3826⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5492,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u41 Z2143 41),(R (R Z6760 u74 74) u119 119),(R u41 Z2143 41),(R u41 Z2143 41)⟩,⟨Z3134,(R (R (R Z7583 u83 83) u89 89) u118 118),Z3134,Z3134⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨Z160,Z4178,Z160,Z160⟩,⟨(R (R Z1359 u74 74) u82 82),Z5557,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u41 Z2203 41),(R Z6815 u83 83),(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨(R Z3205 u118 118),(R Z7621 u83 83),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z379,Z4438,Z379,Z379⟩,⟨(R u96 Z1556 96),Z5868,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2399,(R (R Z6988 u89 89) u119 119),Z2399,Z2399⟩,Z3436⟩,⟨⟨(R u77 Z765 77),Z4737,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1765,(R Z6193 u74 74),Z1765,Z1765⟩,⟨(R Z2675 u115 115),Z7160,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3652⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5176,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R Z1976 u118 118),Z6580,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3009,(R (R Z7495 u82 82) u83 83),Z3009,Z3009⟩,Z3863⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4242,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5637,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R u48 Z2249 48),Z6854,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3264,(R Z7694 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z478,Z4502,Z478,Z478⟩,⟨(R u96 Z1599 96),(R Z5987 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2433 112),(R Z7028 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3493⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4884,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1831,(R (R Z6352 u82 82) u83 83),Z1831,Z1831⟩,⟨Z2748,(R (R Z7214 u74 74) u82 82),Z2748,Z2748⟩,Z3710⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5362,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2035 48),(R Z6700 u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3054,(R (R Z7526 u82 82) u118 118),Z3054,Z3054⟩,Z3885⟩⟩,⟨⟨⟨Z290,Z4306,Z290,Z290⟩,⟨(R u96 Z1446 96),Z5731,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2287 112),Z6892,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3324,(R Z7730 u89 89),Z3324,Z3324⟩⟩,⟨⟨Z591,Z4578,Z591,Z591⟩,⟨(R u96 Z1643 96),(R Z6048 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2479 112),(R Z7089 u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3524⟩,⟨⟨Z1014,Z4936,Z1014,Z1014⟩,⟨Z1858,(R Z6413 u83 83),Z1858,Z1858⟩,⟨Z2840,(R (R Z7246 u74 74) u89 89),Z2840,Z2840⟩,Z3773⟩,⟨⟨(R u96 Z1232 96),Z5467,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),Z6738,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3100,(R (R (R Z7557 u82 82) u118 118) u119 119),Z3100,Z3100⟩,Z4034⟩⟩,⟨⟨⟨Z320,Z4374,Z320,Z320⟩,⟨(R (R Z1514 u85 85) u89 89),Z5825,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2359 48),(R (R Z6955 u82 82) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3392,(R Z7783 u119 119),Z3392,Z3392⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4666,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1712,Z6132,Z1712,Z1712⟩,⟨(R u113 Z2550 113),(R Z7119 u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3617⟩,⟨⟨(R u21 Z1056 21),Z5042,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R (R Z6520 u89 89) u119 119),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2965,(R (R Z7279 u74 74) u119 119),Z2965,Z2965⟩,Z3830⟩,⟨⟨Z1309,Z5497,Z1309,Z1309⟩,⟨Z2155,(R (R Z6793 u82 82) u83 83),Z2155,Z2155⟩,⟨Z3152,(R Z7588 u83 83),Z3152,Z3152⟩,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4126,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1316,Z5505,Z1316,Z1316⟩,⟨(R Z2183 u105 105),(R (R Z6801 u82 82) u118 118),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3157,(R Z7595 u83 83),Z3157,Z3157⟩⟩,⟨⟨Z346,Z4394,Z346,Z346⟩,⟨(R u32 Z1523 32),Z5837,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),(R Z6961 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3399,(R Z7792 u119 119),Z3399,Z3399⟩⟩,⟨⟨(R Z692 u13 13),Z4686,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6154 u119 119),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2645,Z7128,Z2645,Z2645⟩,Z3633⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5063,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1943,Z6548,Z1943,Z1943⟩,⟨Z2985,(R (R Z7284 u74 74) u118 118),Z2985,Z2985⟩,Z3848⟩⟩,⟨⟨⟨Z184,Z4198,Z184,Z184⟩,⟨Z1371,Z5582,Z1371,Z1371⟩,⟨Z2232,(R Z6833 u89 89),Z2232,Z2232⟩,⟨Z3222,(R (R Z7626 u83 83) u118 118),Z3222,Z3222⟩⟩,⟨⟨Z391,Z4458,Z391,Z391⟩,⟨(R u96 Z1561 96),(R Z5887 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2405 48),(R Z6996 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3454⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4750,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,(R Z6212 u74 74),Z1796,Z1796⟩,⟨Z2681,(R Z7168 u119 119),Z2681,Z2681⟩,Z3660⟩,⟨⟨Z1148,Z5198,Z1148,Z1148⟩,⟨Z2002,(R Z6660 u119 119),Z2002,Z2002⟩,⟨Z3031,(R (R Z7500 u82 82) u83 83),Z3031,Z3031⟩,Z3872⟩⟩,⟨⟨⟨Z257,Z4262,Z257,Z257⟩,⟨(R u32 Z1419 32),Z5671,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2260 48),Z6873,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7702 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u11 Z519 11),Z4522,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u96 Z1604 96),Z6006,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2456 48),(R (R Z7042 u74 74) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3501⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4911,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1843,(R Z6380 u82 82),Z1843,Z1843⟩,⟨(R Z2756 u50 50),(R (R (R Z7222 u74 74) u83 83) u118 118),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3758⟩,⟨⟨(R u32 Z1203 32),Z5427,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2045 48),(R Z6714 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3080,(R Z7533 u82 82),Z3080,Z3080⟩,Z3986⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4326,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1457 96),Z5750,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2319 u13 13) u37 37),(R (R Z6906 u74 74) u89 89),(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,⟨Z3331,(R Z7737 u119 119),Z3331,Z3331⟩⟩,⟨⟨(R Z616 u75 75),Z4606,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1648 96),Z6066,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2484 112),(R Z7094 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3559⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4952,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1865,(R (R Z6429 u83 83) u118 118),Z1865,Z1865⟩,⟨Z2866,(R (R Z7253 u74 74) u119 119),Z2866,Z2866⟩,Z3800⟩,⟨⟨(R u96 Z1242 96),Z5477,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z6746,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,⟨Z3108,(R (R Z7562 u82 82) u119 119),Z3108,Z3108⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4142,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1330,Z5526,Z1330,Z1330⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z6805 u82 82),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3167,(R (R Z7601 u83 83) u119 119),Z3167,Z3167⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4410,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1533 32),Z5849,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2378 112),(R Z6968 u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3420,(R Z7838 u119 119),Z3420,Z3420⟩⟩,⟨⟨Z697,Z4714,Z697,Z697⟩,⟨Z1753,Z6166,Z1753,Z1753⟩,⟨(R (R Z2649 u50 50) u51 51),Z7134,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3641⟩,⟨⟨Z1095,Z5117,Z1095,Z1095⟩,⟨(R u101 Z1951 101),(R Z6556 u119 119),(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2995,(R (R Z7289 u74 74) u119 119),Z2995,Z2995⟩,Z3855⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4214,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u11 Z1376 11),Z5597,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z6837 u89 89),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3236,(R Z7630 u83 83),Z3236,Z3236⟩⟩,⟨⟨Z401,Z4474,Z401,Z401⟩,⟨(R u32 Z1576 32),Z5958,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2409 48),Z7003,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3460⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4774,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6222 u74 74),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u49 Z2692 49),(R (R Z7205 u74 74) u82 82),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3680⟩,⟨⟨(R u21 Z1160 21),Z5253,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z2014 101),(R (R Z6674 u118 118) u119 119),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z3044,(R (R (R Z7517 u82 82) u89 89) u118 118),Z3044,Z3044⟩,Z3877⟩⟩,⟨⟨⟨Z267,Z4278,Z267,Z267⟩,⟨(R u32 Z1426 32),Z5686,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2274 112),(R Z6880 u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3317,(R (R Z7719 u89 89) u119 119),Z3317,Z3317⟩⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z4542,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u96 Z1608 96),Z6020,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2472 112),(R (R Z7048 u74 74) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3510⟩,⟨⟨Z992,Z4921,Z992,Z992⟩,⟨Z1847,(R Z6396 u82 82),Z1847,Z1847⟩,⟨Z2795,(R (R Z7226 u74 74) u83 83),Z2795,Z2795⟩,Z3762⟩,⟨⟨(R u32 Z1212 32),Z5440,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2058 112),Z6721,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3087,(R Z7537 u82 82),Z3087,Z3087⟩,Z4002⟩⟩,⟨⟨⟨Z302,Z4342,Z302,Z302⟩,⟨(R u21 Z1471 21),Z5785,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u101 (R u77 Z2336 77) 101),(R Z6914 u74 74),(R u101 (R u77 Z2336 77) 101),(R u101 (R u77 Z2336 77) 101)⟩,⟨Z3339,(R (R Z7759 u118 118) u119 119),Z3339,Z3339⟩⟩,⟨⟨(R u77 Z648 77),Z4634,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1652 96),(R Z6086 u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2507 113),(R Z7101 u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3566⟩,⟨⟨(R Z1041 u82 82),Z4974,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1869,(R Z6444 u83 83),Z1869,Z1869⟩,⟨(R u113 Z2921 113),(R Z7259 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3821⟩,⟨⟨Z1250,Z5487,Z1250,Z1250⟩,⟨(R u41 Z2138 41),(R Z6754 u74 74),(R u41 Z2138 41),(R u41 Z2138 41)⟩,⟨(R Z3127 u57 57),(R (R Z7578 u83 83) u89 89),(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨Z141,Z4162,Z141,Z141⟩,⟨(R (R Z1356 u74 74) u89 89),Z5538,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u41 (R u11 Z2193 11) 41),(R Z6812 u83 83),(R u41 (R u11 Z2193 11) 41),(R u41 (R u11 Z2193 11) 41)⟩,⟨Z3184,(R (R Z7618 u83 83) u118 118),Z3184,Z3184⟩⟩,⟨⟨Z366,Z4426,Z366,Z366⟩,⟨(R u96 Z1547 96),Z5862,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2388 112),(R Z6983 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3430⟩,⟨⟨(R u11 Z742 11),Z4730,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R Z1761 u97 97),(R (R Z6183 u74 74) u83 83),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2672,Z7143,Z2672,Z2672⟩,Z3647⟩,⟨⟨(R u21 Z1105 21),Z5147,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1959 101),Z6564,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2999,(R (R (R Z7490 u82 82) u83 83) u89 89),Z2999,Z2999⟩,Z3860⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4230,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5633,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R u48 Z2243 48),(R Z6844 u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3260,(R Z7691 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z471,Z4490,Z471,Z471⟩,⟨(R u32 Z1580 32),(R Z5977 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),(R Z7022 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3488⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4858,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1821,(R Z6232 u74 74),Z1821,Z1821⟩,⟨Z2742,(R (R (R Z7211 u74 74) u82 82) u119 119),Z2742,Z2742⟩,Z3704⟩,⟨⟨Z1167,Z5312,Z1167,Z1167⟩,⟨(R Z2028 u119 119),(R Z6688 u118 118),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z3050 u115 115),(R (R Z7521 u82 82) u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z3881⟩⟩,⟨⟨⟨Z287,Z4294,Z287,Z287⟩,⟨(R u96 Z1440 96),Z5706,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2281 112),(R Z6887 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3321,(R (R Z7724 u89 89) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u11 Z567 11),Z4566,(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R u32 Z1631 32),(R Z6035 u74 74),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2476 112),(R (R Z7084 u82 82) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3519⟩,⟨⟨Z1005,Z4927,Z1005,Z1005⟩,⟨Z1853,(R Z6409 u83 83),Z1853,Z1853⟩,⟨(R Z2808 u51 51),(R (R (R Z7243 u74 74) u89 89) u118 118),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3767⟩,⟨⟨(R u32 Z1219 32),Z5460,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),(R Z6734 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3094,(R Z7554 u82 82),Z3094,Z3094⟩,Z4018⟩⟩,⟨⟨⟨Z314,Z4362,Z314,Z314⟩,⟨(R Z1489 u13 13),Z5813,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2350 48),(R Z6950 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3375,(R Z7764 u119 119),Z3375,Z3375⟩⟩,⟨⟨(R u77 Z657 77),Z4650,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u96 Z1656 96),(R Z6114 u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2517 113),(R Z7105 u83 83),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3614⟩,⟨⟨(R u21 Z1050 21),Z5001,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u101 Z1905 101),(R Z6498 u89 89),(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨Z2958,(R Z7263 u74 74),Z2958,Z2958⟩,Z3827⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5493,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u41 Z2144 41),(R Z6761 u74 74),(R u41 Z2144 41),(R u41 Z2144 41)⟩,⟨Z3135,(R (R (R Z7584 u83 83) u89 89) u119 119),Z3135,Z3135⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨Z161,Z4182,Z161,Z161⟩,⟨Z1360,Z5564,Z1360,Z1360⟩,⟨(R u41 (R u11 Z2204 11) 41),(R Z6816 u83 83),(R u41 (R u11 Z2204 11) 41),(R u41 (R u11 Z2204 11) 41)⟩,⟨Z3207,(R Z7622 u83 83),Z3207,Z3207⟩⟩,⟨⟨Z380,Z4442,Z380,Z380⟩,⟨(R u96 Z1557 96),Z5869,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2401,(R Z6989 u89 89),Z2401,Z2401⟩,Z3437⟩,⟨⟨(R Z775 u75 75),Z4741,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1770,(R Z6194 u74 74),Z1770,Z1770⟩,⟨(R Z2676 u115 115),Z7161,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3653⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5182,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1977,(R Z6582 u118 118),Z1977,Z1977⟩,⟨Z3018,(R (R (R Z7496 u82 82) u83 83) u118 118),Z3018,Z3018⟩,Z3864⟩⟩,⟨⟨⟨Z247,Z4246,Z247,Z247⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z5647,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R u48 Z2253 48),(R Z6869 u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7695 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4506,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1600 96),Z5990,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2434 112),(R Z7029 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3495⟩,⟨⟨Z941,Z4900,Z941,Z941⟩,⟨Z1833,(R (R Z6360 u82 82) u89 89),Z1833,Z1833⟩,⟨Z2749,(R (R (R Z7216 u74 74) u83 83) u89 89),Z2749,Z2749⟩,Z3733⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5375,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2038 48),Z6704,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3074,(R (R Z7527 u82 82) u119 119),Z3074,Z3074⟩,Z3886⟩⟩,⟨⟨⟨Z291,Z4310,Z291,Z291⟩,⟨(R u96 Z1450 96),Z5737,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2292,(R Z6896 u118 118),Z2292,Z2292⟩,⟨Z3325,(R Z7731 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z611,Z4582,Z611,Z611⟩,⟨(R u96 Z1644 96),(R Z6050 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2480 112),(R (R Z7090 u82 82) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3525⟩,⟨⟨Z1015,Z4940,Z1015,Z1015⟩,⟨Z1859,(R Z6415 u83 83),Z1859,Z1859⟩,⟨Z2841,(R (R Z7247 u74 74) u89 89),Z2841,Z2841⟩,Z3774⟩,⟨⟨(R u96 Z1235 96),Z5469,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),Z6739,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3101,(R (R Z7558 u82 82) u118 118),Z3101,Z3101⟩,Z4038⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4378,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1519,Z5827,Z1519,Z1519⟩,⟨(R u48 Z2360 48),(R Z6956 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3393,Z7784,Z3393,Z3393⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4670,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1723,Z6146,Z1723,Z1723⟩,⟨(R u113 Z2551 113),(R Z7122 u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3618⟩,⟨⟨(R u21 Z1057 21),Z5046,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 (R (R Z1920 u69 69) u97 97) 101),(R Z6524 u89 89),(R u101 (R (R Z1920 u69 69) u97 97) 101),(R u101 (R (R Z1920 u69 69) u97 97) 101)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7280 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3831⟩,⟨⟨Z1310,Z5498,Z1310,Z1310⟩,⟨Z2156,(R (R Z6795 u82 82) u89 89),Z2156,Z2156⟩,⟨Z3153,(R Z7591 u83 83),Z3153,Z3153⟩,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4130,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1317,Z5506,Z1317,Z1317⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R Z6802 u82 82) u119 119),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3158,(R Z7596 u83 83),Z3158,Z3158⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4398,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1530 32),Z5842,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2375 112),(R Z6962 u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3412,(R Z7793 u119 119),Z3412,Z3412⟩⟩,⟨⟨(R Z693 u13 13),Z4690,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨Z1749,(R Z6156 u119 119),Z1749,Z1749⟩,⟨Z2646,Z7131,Z2646,Z2646⟩,Z3635⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z5067,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R Z1946 u37 37),(R Z6550 u118 118),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2991,(R (R Z7285 u74 74) u118 118),Z2991,Z2991⟩,Z3849⟩⟩,⟨⟨⟨Z185,Z4202,Z185,Z185⟩,⟨(R u11 Z1372 11),Z5585,(R u11 Z1372 11),(R u11 Z1372 11)⟩,⟨(R Z2236 u105 105),(R (R Z6834 u89 89) u118 118),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3223,(R (R Z7627 u83 83) u119 119),Z3223,Z3223⟩⟩,⟨⟨Z392,Z4462,Z392,Z392⟩,⟨(R u32 Z1573 32),Z5954,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2406 48),(R Z6997 u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3455⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4758,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6216 u74 74) u118 118),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u49 Z2682 49),(R Z7169 u119 119),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3672⟩,⟨⟨(R u21 Z1149 21),Z5202,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z2004 101),Z6664,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z3032,(R (R Z7512 u82 82) u89 89),Z3032,Z3032⟩,Z3873⟩⟩,⟨⟨⟨Z261,Z4266,Z261,Z261⟩,⟨(R u32 Z1420 32),Z5679,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2261 48),(R (R Z6874 u118 118) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7703 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u11 Z522 11),Z4526,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u96 Z1605 96),Z6008,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2459 48),(R Z7043 u74 74),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3503⟩,⟨⟨Z989,Z4915,Z989,Z989⟩,⟨Z1844,(R (R Z6384 u82 82) u118 118),Z1844,Z1844⟩,⟨(R Z2757 u50 50),(R (R (R Z7223 u74 74) u83 83) u119 119),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3759⟩,⟨⟨(R u32 Z1206 32),Z5428,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2047 48),(R Z6717 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3081,(R (R Z7534 u82 82) u118 118),Z3081,Z3081⟩,Z3990⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4330,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1458 96),Z5751,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u101 Z2329 101),(R Z6908 u74 74),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3333,Z7738,Z3333,Z3333⟩⟩,⟨⟨(R Z617 u74 74),Z4610,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1649 96),Z6078,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2485 112),(R (R Z7096 u83 83) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3560⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4961,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1866,(R (R Z6431 u83 83) u118 118),Z1866,Z1866⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z7254 u74 74),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z3810⟩,⟨⟨(R u96 Z1244 96),Z5478,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R Z6750 u74 74) u82 82),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,⟨Z3109,(R (R Z7563 u82 82) u119 119),Z3109,Z3109⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4150,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1333,Z5529,Z1333,Z1333⟩,⟨(R Z2188 u74 74),(R (R Z6807 u83 83) u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3180,(R Z7602 u83 83),Z3180,Z3180⟩⟩,⟨⟨Z353,Z4414,Z353,Z353⟩,⟨(R u32 Z1534 32),Z5852,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2385 112),(R Z6969 u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3424,(R (R Z7843 u118 118) u119 119),Z3424,Z3424⟩⟩,⟨⟨(R u77 Z705 77),Z4718,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1755,(R (R Z6178 u74 74) u82 82),Z1755,Z1755⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7140 u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3642⟩,⟨⟨(R u21 Z1099 21),Z5128,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1954 101),Z6557,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2996,(R Z7290 u74 74),Z2996,Z2996⟩,Z3856⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4218,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u11 Z1377 11),Z5605,(R u11 Z1377 11),(R u11 Z1377 11)⟩,⟨(R Z2240 u75 75),(R Z6838 u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3249,(R Z7631 u83 83),Z3249,Z3249⟩⟩,⟨⟨Z403,Z4478,Z403,Z403⟩,⟨(R u32 Z1577 32),(R Z5962 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2411 48),(R Z7004 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3462⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4779,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6224 u74 74),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R Z7206 u74 74) u82 82),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,Z3697⟩,⟨⟨(R u21 Z1161 21),Z5293,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z2016 101),(R (R Z6676 u118 118) u119 119),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R Z3046 u115 115),(R (R (R Z7518 u82 82) u89 89) u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3878⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4282,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1430 32),Z5692,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2275 112),Z6882,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3318,(R Z7720 u89 89),Z3318,Z3318⟩⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z4546,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨Z1624,Z6026,Z1624,Z1624⟩,⟨(R u112 Z2473 112),(R (R Z7049 u74 74) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3514⟩,⟨⟨Z993,Z4922,Z993,Z993⟩,⟨Z1848,(R Z6398 u82 82),Z1848,Z1848⟩,⟨Z2796,(R (R Z7238 u74 74) u89 89),Z2796,Z2796⟩,Z3763⟩,⟨⟨(R u32 Z1215 32),Z5441,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),Z6725,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3088,(R Z7538 u82 82),Z3088,Z3088⟩,Z4006⟩⟩,⟨⟨⟨Z308,Z4346,Z308,Z308⟩,⟨(R u21 Z1475 21),Z5788,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u101 (R u77 Z2341 77) 101),(R Z6915 u74 74),(R u101 (R u77 Z2341 77) 101),(R u101 (R u77 Z2341 77) 101)⟩,⟨Z3341,(R Z7760 u118 118),Z3341,Z3341⟩⟩,⟨⟨(R u77 Z650 77),Z4638,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u96 Z1653 96),Z6092,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2508 113),(R (R Z7102 u83 83) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3569⟩,⟨⟨(R u21 Z1044 21),Z4979,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1870,(R Z6448 u83 83),Z1870,Z1870⟩,⟨(R u113 Z2924 113),(R (R Z7260 u74 74) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3823⟩,⟨⟨Z1255,Z5490,Z1255,Z1255⟩,⟨(R u41 Z2140 41),(R Z6755 u74 74),(R u41 Z2140 41),(R u41 Z2140 41)⟩,⟨(R Z3130 u57 57),(R (R Z7579 u83 83) u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨Z158,Z4166,Z158,Z158⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5540,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u41 Z2200 41),(R (R Z6813 u83 83) u118 118),(R u41 Z2200 41),(R u41 Z2200 41)⟩,⟨Z3190,(R (R Z7619 u83 83) u119 119),Z3190,Z3190⟩⟩,⟨⟨Z377,Z4430,Z377,Z377⟩,⟨(R u96 Z1548 96),Z5864,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2389 112),(R Z6986 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3433⟩,⟨⟨(R Z748 u13 13),Z4733,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R Z1762 u97 97),(R (R Z6184 u74 74) u83 83),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2673,(R Z7158 u118 118),Z2673,Z2673⟩,Z3649⟩,⟨⟨Z1114,Z5158,Z1114,Z1114⟩,⟨Z1963,Z6566,Z1963,Z1963⟩,⟨Z3005,(R (R Z7491 u82 82) u83 83),Z3005,Z3005⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4234,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5634,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2247 48),Z6850,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3261 u119 119),(R (R Z7692 u89 89) u118 118),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z472,Z4494,Z472,Z472⟩,⟨(R u32 Z1581 32),(R Z5978 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),Z7025,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3489⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4861,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1822,(R (R Z6350 u82 82) u83 83),Z1822,Z1822⟩,⟨Z2743,(R (R Z7212 u74 74) u82 82),Z2743,Z2743⟩,Z3706⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5342,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2030,(R Z6692 u119 119),Z2030,Z2030⟩,⟨(R Z3051 u115 115),(R Z7522 u82 82),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z3882⟩⟩,⟨⟨⟨Z288,Z4298,Z288,Z288⟩,⟨(R u96 Z1444 96),Z5707,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2285 112),(R Z6890 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3322,(R (R Z7727 u89 89) u119 119),Z3322,Z3322⟩⟩,⟨⟨(R u11 Z568 11),Z4570,(R u11 Z568 11),(R u11 Z568 11)⟩,⟨(R u32 Z1633 32),(R Z6036 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2477 112),(R Z7085 u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3521⟩,⟨⟨Z1008,Z4932,Z1008,Z1008⟩,⟨Z1854,(R Z6410 u83 83),Z1854,Z1854⟩,⟨(R Z2810 u51 51),(R (R (R Z7244 u74 74) u89 89) u119 119),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3769⟩,⟨⟨(R u32 Z1221 32),Z5462,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2070 112),(R Z6735 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3098,(R Z7555 u82 82),Z3098,Z3098⟩,Z4026⟩⟩,⟨⟨⟨Z315,Z4366,Z315,Z315⟩,⟨(R u77 Z1502 77),Z5814,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2351 48),(R Z6953 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3378,Z7768,Z3378,Z3378⟩⟩,⟨⟨(R u77 Z660 77),Z4658,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1657 96),(R Z6116 u82 82),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2519 113),(R Z7106 u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3615⟩,⟨⟨(R u21 Z1051 21),Z5014,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1911 101),(R Z6512 u89 89),(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨Z2959,(R Z7264 u74 74),Z2959,Z2959⟩,Z3828⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5495,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u41 Z2145 41),(R Z6762 u74 74),(R u41 Z2145 41),(R u41 Z2145 41)⟩,⟨Z3141,(R (R Z7585 u83 83) u89 89),Z3141,Z3141⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4186,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u11 Z1368 11),Z5574,(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨(R u41 (R u11 Z2205 11) 41),(R Z6817 u83 83),(R u41 (R u11 Z2205 11) 41),(R u41 (R u11 Z2205 11) 41)⟩,⟨(R Z3208 u118 118),(R (R (R Z7623 u83 83) u118 118) u119 119),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z382,Z4446,Z382,Z382⟩,⟨(R u96 Z1558 96),Z5870,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2402 48),(R Z6990 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3439⟩,⟨⟨Z777,Z4746,Z777,Z777⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6198 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z2677 u115 115),(R (R Z7163 u118 118) u119 119),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3654⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5189,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1983,(R Z6584 u118 118),Z1983,Z1983⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7497 u82 82) u83 83) u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3866⟩⟩,⟨⟨⟨Z249,Z4250,Z249,Z249⟩,⟨Z1413,Z5649,Z1413,Z1413⟩,⟨(R u48 Z2254 48),(R Z6870 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7699 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4510,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1601 96),Z5992,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2435 112),(R Z7032 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3496⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4903,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1834,(R Z6362 u82 82),Z1834,Z1834⟩,⟨Z2750,(R (R Z7217 u74 74) u83 83),Z2750,Z2750⟩,Z3735⟩,⟨⟨(R (R Z1199 u83 83) u119 119),Z5407,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R u48 Z2039 48),Z6708,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3075,(R Z7528 u82 82),Z3075,Z3075⟩,Z3974⟩⟩,⟨⟨⟨Z293,Z4314,Z293,Z293⟩,⟨(R u96 Z1451 96),Z5743,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2295,(R Z6897 u119 119),Z2295,Z2295⟩,⟨Z3326,(R Z7732 u89 89),Z3326,Z3326⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4586,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1645 96),(R Z6058 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2481 112),(R (R Z7091 u82 82) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3553⟩,⟨⟨Z1034,Z4942,Z1034,Z1034⟩,⟨Z1860,(R Z6425 u83 83),Z1860,Z1860⟩,⟨Z2853,(R Z7248 u74 74),Z2853,Z2853⟩,Z3793⟩,⟨⟨(R u96 Z1236 96),Z5470,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),Z6742,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3103,(R (R Z7559 u82 82) u118 118),Z3103,Z3103⟩,Z4046⟩⟩,⟨⟨⟨Z334,Z4382,Z334,Z334⟩,⟨(R u32 Z1520 32),Z5833,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2361 48),(R Z6957 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3394,(R (R Z7787 u118 118) u119 119),Z3394,Z3394⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4674,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6148,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2556 113),(R (R Z7123 u89 89) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3619⟩,⟨⟨(R u21 Z1058 21),Z5053,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u101 (R (R Z1922 u69 69) u97 97) 101),(R Z6528 u89 89),(R u101 (R (R Z1922 u69 69) u97 97) 101),(R u101 (R (R Z1922 u69 69) u97 97) 101)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7281 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3832⟩,⟨⟨Z1312,Z5502,Z1312,Z1312⟩,⟨Z2162,(R Z6796 u82 82),Z2162,Z2162⟩,⟨Z3154,(R (R Z7592 u83 83) u118 118),Z3154,Z3154⟩,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4134,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1323,Z5508,Z1323,Z1323⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z6803 u82 82),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3163,(R Z7599 u83 83),Z3163,Z3163⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4402,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1531 32),Z5847,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2376 112),(R Z6965 u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3417,(R Z7834 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R Z694 u13 13),Z4706,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1750,Z6158,Z1750,Z1750⟩,⟨Z2647,(R Z7132 u118 118),Z2647,Z2647⟩,Z3637⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z5068,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R Z1948 u37 37),(R Z6552 u118 118),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2993,(R (R Z7287 u74 74) u119 119),Z2993,Z2993⟩,Z3852⟩⟩,⟨⟨⟨Z186,Z4206,Z186,Z186⟩,⟨(R u11 Z1374 11),Z5586,(R u11 Z1374 11),(R u11 Z1374 11)⟩,⟨(R (R Z2237 u75 75) u105 105),(R (R Z6835 u89 89) u119 119),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3234,(R (R Z7628 u83 83) u119 119),Z3234,Z3234⟩⟩,⟨⟨Z398,Z4466,Z398,Z398⟩,⟨(R u32 Z1574 32),Z5955,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2407 48),Z6999,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3456⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4763,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z6220 u74 74) u119 119),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u49 Z2686 49),(R (R (R Z7202 u74 74) u82 82) u83 83),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3675⟩,⟨⟨(R u21 Z1151 21),Z5235,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z2007 101),Z6668,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z3035,(R (R Z7513 u82 82) u89 89),Z3035,Z3035⟩,Z3874⟩⟩,⟨⟨⟨Z262,Z4270,Z262,Z262⟩,⟨(R u32 Z1424 32),Z5681,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2269 112),(R Z6875 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7704 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u11 Z531 11),Z4530,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u96 Z1606 96),(R Z6012 u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2460 48),(R Z7044 u74 74),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3505⟩,⟨⟨Z990,Z4916,Z990,Z990⟩,⟨Z1845,(R (R Z6388 u82 82) u119 119),Z1845,Z1845⟩,⟨(R Z2759 u50 50),(R (R Z7224 u74 74) u83 83),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3760⟩,⟨⟨(R u32 Z1209 32),Z5429,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),(R Z6718 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3082,(R (R Z7535 u82 82) u119 119),Z3082,Z3082⟩,Z3994⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4334,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1463,Z5752,Z1463,Z1463⟩,⟨(R u101 (R u77 Z2330 77) 101),(R Z6911 u74 74),(R u101 (R u77 Z2330 77) 101),(R u101 (R u77 Z2330 77) 101)⟩,⟨Z3335,(R Z7754 u118 118),Z3335,Z3335⟩⟩,⟨⟨(R u77 Z645 77),Z4618,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u96 Z1650 96),(R Z6082 u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2487 112),(R Z7097 u83 83),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3561⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4962,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1867,(R (R Z6432 u83 83) u118 118),Z1867,Z1867⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7255 u74 74),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3813⟩,⟨⟨(R u96 Z1245 96),Z5480,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R Z6751 u74 74) u83 83),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨Z3115,(R Z7565 u82 82),Z3115,Z3115⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4154,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5534,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2189,(R Z6808 u83 83),Z2189,Z2189⟩,⟨Z3181,(R Z7603 u83 83),Z3181,Z3181⟩⟩,⟨⟨Z354,Z4418,Z354,Z354⟩,⟨(R u32 Z1535 32),Z5859,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2386 112),(R Z6970 u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3427,(R (R Z7845 u118 118) u119 119),Z3427,Z3427⟩⟩,⟨⟨(R Z723 u74 74),Z4722,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1756,(R (R Z6180 u74 74) u82 82),Z1756,Z1756⟩,⟨Z2670,(R Z7141 u119 119),Z2670,Z2670⟩,Z3644⟩,⟨⟨(R u21 Z1101 21),Z5132,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1955 101),Z6560,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2997,(R Z7291 u74 74),Z2997,Z2997⟩,Z3858⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4222,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1378,Z5624,Z1378,Z1378⟩,⟨(R (R Z2241 u75 75) u105 105),Z6842,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3250,(R Z7632 u83 83),Z3250,Z3250⟩⟩,⟨⟨Z404,Z4482,Z404,Z404⟩,⟨(R u32 Z1578 32),(R Z5964 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),(R Z7005 u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3465⟩,⟨⟨Z894,Z4789,Z894,Z894⟩,⟨Z1818,(R Z6227 u74 74),Z1818,Z1818⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R Z7209 u74 74) u82 82),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3699⟩,⟨⟨(R u21 Z1163 21),Z5298,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z2018 101),(R Z6680 u118 118),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R Z3047 u115 115),(R (R Z7519 u82 82) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z3879⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4286,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1431 32),Z5697,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2279 112),Z6883,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3319,(R Z7721 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z4558,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u32 Z1627 32),Z6030,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2474 112),(R Z7050 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3515⟩,⟨⟨Z999,Z4923,Z999,Z999⟩,⟨Z1850,(R Z6400 u82 82),Z1850,Z1850⟩,⟨Z2797,(R (R Z7239 u74 74) u89 89),Z2797,Z2797⟩,Z3764⟩,⟨⟨(R u32 Z1216 32),Z5450,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2064 112),(R Z6726 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3092,(R (R Z7552 u82 82) u118 118),Z3092,Z3092⟩,Z4010⟩⟩,⟨⟨⟨Z309,Z4354,Z309,Z309⟩,⟨(R u21 Z1477 21),Z5800,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2348,(R (R Z6946 u82 82) u83 83),Z2348,Z2348⟩,⟨Z3357,(R Z7761 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u77 Z651 77),Z4642,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u96 Z1654 96),(R Z6102 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2510 113),(R (R Z7103 u83 83) u119 119),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3591⟩,⟨⟨(R u21 Z1045 21),Z4981,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u101 Z1899 101),(R Z6494 u89 89),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u113 Z2930 113),(R (R Z7261 u74 74) u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3825⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5491,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u41 Z2141 41),(R Z6758 u74 74),(R u41 Z2141 41),(R u41 Z2141 41)⟩,⟨(R Z3131 u57 57),(R (R Z7582 u83 83) u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨Z159,Z4174,Z159,Z159⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5541,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u41 (R u11 Z2202 11) 41),(R (R Z6814 u83 83) u119 119),(R u41 (R u11 Z2202 11) 41),(R u41 (R u11 Z2202 11) 41)⟩,⟨Z3191,(R Z7620 u83 83),Z3191,Z3191⟩⟩,⟨⟨Z378,Z4434,Z378,Z378⟩,⟨(R u96 Z1549 96),Z5865,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2390 112),(R (R Z6987 u89 89) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3434⟩,⟨⟨(R u77 Z764 77),Z4736,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R Z1763 u97 97),(R (R Z6192 u74 74) u89 89),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2674,(R Z7159 u119 119),Z2674,Z2674⟩,Z3651⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5163,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1968,Z6568,Z1968,Z1968⟩,⟨Z3006,(R (R Z7492 u82 82) u83 83),Z3006,Z3006⟩,Z3862⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4238,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5636,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u48 Z2248 48),Z6853,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3262 u119 119),(R (R Z7693 u89 89) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z475,Z4498,Z475,Z475⟩,⟨(R u32 Z1582 32),(R Z5986 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),(R (R Z7027 u118 118) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3491⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4875,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1828,(R (R Z6351 u82 82) u83 83),Z1828,Z1828⟩,⟨Z2744,(R (R Z7213 u74 74) u82 82),Z2744,Z2744⟩,Z3708⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5357,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2032 48),(R Z6696 u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3052,(R Z7525 u82 82),Z3052,Z3052⟩,Z3883⟩⟩,⟨⟨⟨Z289,Z4302,Z289,Z289⟩,⟨(R u96 Z1445 96),Z5728,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2286 112),Z6891,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3323,(R (R Z7728 u89 89) u119 119),Z3323,Z3323⟩⟩,⟨⟨(R u11 Z569 11),Z4574,(R u11 Z569 11),(R u11 Z569 11)⟩,⟨(R u32 Z1642 32),(R Z6046 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2478 112),(R Z7086 u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3522⟩,⟨⟨Z1010,Z4933,Z1010,Z1010⟩,⟨Z1856,(R Z6411 u83 83),Z1856,Z1856⟩,⟨(R Z2813 u51 51),(R (R Z7245 u74 74) u89 89),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3771⟩,⟨⟨(R u96 Z1229 96),Z5463,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),(R Z6737 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3099,(R Z7556 u82 82),Z3099,Z3099⟩,Z4030⟩⟩,⟨⟨⟨Z316,Z4370,Z316,Z316⟩,⟨(R u77 Z1508 77),Z5816,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2352 48),(R (R Z6954 u82 82) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3385,(R Z7782 u118 118),Z3385,Z3385⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4662,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u96 Z1658 96),Z6130,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u115 115),(R Z7118 u89 89),(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩,Z3616⟩,⟨⟨(R u21 Z1052 21),Z5020,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R u101 (R Z1918 u97 97) 101),(R (R Z6516 u89 89) u118 118),(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨Z2962,(R (R Z7278 u74 74) u118 118),Z2962,Z2962⟩,Z3829⟩,⟨⟨Z1307,Z5496,Z1307,Z1307⟩,⟨(R u41 Z2146 41),(R Z6763 u74 74),(R u41 Z2146 41),(R u41 Z2146 41)⟩,⟨Z3147,(R (R Z7586 u83 83) u89 89),Z3147,Z3147⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨Z179,Z4190,Z179,Z179⟩,⟨Z1369,Z5576,Z1369,Z1369⟩,⟨(R u11 Z2208 11),(R Z6829 u89 89),(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨(R Z3210 u118 118),(R (R Z7624 u83 83) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z385,Z4450,Z385,Z385⟩,⟨(R u96 Z1559 96),Z5871,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2403 48),(R Z6991 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3451⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4747,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6200 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2678 u115 115),(R Z7164 u118 118),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3656⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5192,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1994,(R Z6588 u119 119),Z1994,Z1994⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7498 u82 82) u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3868⟩⟩,⟨⟨⟨Z251,Z4254,Z251,Z251⟩,⟨(R u32 Z1414 32),Z5652,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2255 48),Z6871,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7700 u89 89) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4514,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1602 96),Z5994,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2436 112),(R (R Z7039 u74 74) u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3498⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4904,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1840,(R Z6366 u82 82),Z1840,Z1840⟩,⟨Z2754,(R (R Z7218 u74 74) u83 83),Z2754,Z2754⟩,Z3741⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5417,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2041 48),Z6712,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3077,(R Z7529 u82 82),Z3077,Z3077⟩,Z3978⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4318,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1452 96),Z5748,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u41 Z2301 41),(R (R Z6903 u74 74) u82 82),(R u41 Z2301 41),(R u41 Z2301 41)⟩,⟨Z3327,Z7735,Z3327,Z3327⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4594,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1646 96),(R Z6060 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2482 112),(R Z7092 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3555⟩,⟨⟨Z1035,Z4945,Z1035,Z1035⟩,⟨Z1863,(R Z6426 u83 83),Z1863,Z1863⟩,⟨Z2864,(R Z7251 u74 74),Z2864,Z2864⟩,Z3794⟩,⟨⟨(R u96 Z1238 96),Z5471,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u41 Z2084 41),(R Z6744 u119 119),(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨Z3104,(R (R Z7560 u82 82) u118 118),Z3104,Z3104⟩,Z4050⟩⟩,⟨⟨⟨Z335,Z4386,Z335,Z335⟩,⟨(R u32 Z1521 32),Z5834,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2362 48),(R Z6958 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3395,(R Z7788 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4678,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6150 u118 118),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2574 u82 82) u118 118),(R (R Z7124 u89 89) u119 119),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,Z3620⟩,⟨⟨(R u21 Z1062 21),Z5055,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R u101 (R (R Z1923 u69 69) u97 97) 101),(R Z6532 u89 89),(R u101 (R (R Z1923 u69 69) u97 97) 101),(R u101 (R (R Z1923 u69 69) u97 97) 101)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7282 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3842⟩,⟨⟨Z1313,Z5503,Z1313,Z1313⟩,⟨Z2176,(R Z6797 u82 82),Z2176,Z2176⟩,⟨Z3155,(R (R Z7593 u83 83) u119 119),Z3155,Z3155⟩,Z4114⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30647 ok30647)
