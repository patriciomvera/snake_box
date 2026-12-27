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
private def s28352 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 837753097467224088) (lf 286731) (lf 286731)) (node (lf 89464347826477860678565896) (lf 8043492070646436053020) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1522266157846519874) (lf 725156514947497992) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1153058410315055288) (lf 945847186716147732) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1171471) (lf 783720897659125804) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925860) (lf 7600878300367170224158) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384969) (lf 141301337702420) (lf 14564384969) (lf 14564384969)) (node (lf 3178761) (lf 115459861659686) (lf 3178761) (lf 3178761))) (node (node (lf 118209782210711) (lf 954876376337989699) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 9371765739143089799212) (lf 12685058205) (lf 12685058205)) (node (lf 106390194915959185433296928) (lf 16375881844) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424567)) (node (node (lf 34636696838159) (lf 7896134284241535614992) (lf 34636696838159) (lf 34636696838159)) (node (lf 1468216364308684866) (lf 8855337977568157040698) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 2007157) (lf 7305649320498383061004) (lf 2007157) (lf 2007157)) (lf 3482023))) (node (node (node (lf 1188972293469110281) (lf 819740898585133084) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1523884) (lf 8043591149838238384156) (lf 1523884) (lf 1523884)) (node (lf 12544308438262711230484) (lf 88519813693448) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1144052860663316666) (lf 84672461881366) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 113261375897743) (lf 819750793317302307) (lf 113261375897743) (lf 113261375897743)) (node (lf 1107989974287311014) (lf 9371873817837565493278) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14832853147) (lf 1157560354231730198) (lf 14832853147) (lf 14832853147)) (node (lf 3457297) (lf 16375513192) (lf 3457297) (lf 3457297))) (node (node (lf 7969822190145161576584) (lf 1080981565829988387) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325111) (lf 7600959373956556062766) (lf 12819325111) (lf 12819325111)) (node (lf 23757078562) (lf 134151224066152) (lf 23757078562) (lf 23757078562)) (lf 3342663)) (node (node (lf 8191210140627843104918) (lf 7379409281792660979736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14027399367) (lf 9372080998813587701818) (lf 14027399367) (lf 14027399367)) (node (lf 139104664330421) (lf 9224263826554996965388) (lf 139104664330421) (lf 139104664330421)) (lf 3219847))) (node (node (node (lf 900812294652502148) (lf 783713201077731358) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879702695) (lf 8043735265026314502172) (lf 11879702695) (lf 11879702695)) (node (lf 65427317907479) (lf 891801246301208588) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204578889919) (lf 6125057707475405668378) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 7674638256168252850316) (lf 837768491234181172) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622745) (lf 8855220874082240544808) (lf 12416622745) (lf 12416622745)) (node (lf 14832853205) (lf 1157562553523453978) (lf 14832853205) (lf 14832853205)) (lf 3490073)) (node (node (lf 102814874558611) (lf 1135043453861691459) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564849) (lf 8043618184630142189620) (lf 1564849) (lf 1564849)) (node (lf 1621361844068098120) (lf 84671522357256) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3424599)) (node (node (lf 1315079681179164706) (lf 7896017195049270280216) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1810637) (lf 9372081008709192351820) (lf 1810637) (lf 1810637)) (node (lf 140204444672243) (lf 90169483231246) (lf 140204444672243) (lf 140204444672243)) (lf 702640711203520528))) (node (node (node (lf 9887797112474236461066) (lf 1134993975838007326) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 7583703057) (lf 8043555122140730982430) (lf 7583703057) (lf 7583703057)) (node (lf 135804116066455) (lf 945844441963970574) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 945840591123136538) (lf 3195139) (lf 3195139))) (node (node (lf 30238650343447) (lf 954865381221621818) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548349) (lf 9371846801737359360040) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 17248337958) (lf 6376054815) (lf 6376054815)) (lf 3309861)) (node (node (lf 51129237069837) (lf 6346391609265000529936) (lf 51129237069837) (lf 51129237069837)) (node (lf 14295867593) (lf 9150485880549023481910) (lf 14295867593) (lf 14295867593)) (node (lf 201219084517454) (lf 9224317867551502254088) (lf 201219084517454) (lf 201219084517454)) (lf 3342691)) (node (node (lf 127005338443943) (lf 9150566928849641881624) (lf 127005338443943) (lf 127005338443943)) (node (lf 7583965201) (lf 9372081013107238862932) (lf 7583965201) (lf 7583965201)) (node (lf 9150697582724241866934) (lf 9224263827654508593166) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 954842291477438480)))) (node (node (node (node (lf 1196164) (lf 1080947480969371672) (lf 1196164) (lf 1196164)) (node (lf 101716168335497) (lf 9371657643955939688476) (lf 101716168335497) (lf 101716168335497)) (node (lf 133604958691475) (lf 88519813005320) (lf 133604958691475) (lf 133604958691475)) (node (lf 69827377979451) (lf 851988) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 43433863667727) (lf 918828887084204067) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098981675520925860) (lf 9297978755151535980574) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16711885013) (lf 141303753916436) (lf 16711885013) (lf 16711885013)) (node (lf 3195149) (lf 137450094542886) (lf 3195149) (lf 3195149))) (node (node (lf 963870386419859607) (lf 1080977167783411747) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091037) (lf 9371909854331165917228) (lf 16980091037) (lf 16980091037)) (node (lf 2105567) (lf 17249026170) (lf 2105567) (lf 2105567)) (lf 3375425)) (node (node (lf 86441664234464075638292494) (lf 9372026932528314974224) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 127007486189767) (lf 9150512904345811009594) (lf 127007486189767) (lf 127007486189767)) (node (lf 68727329169461) (lf 91268860657676) (lf 68727329169461) (lf 68727329169461)) (lf 3228023))) (node (node (node (lf 84122371432581) (lf 963856087935901724) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068316686594672459788) (lf 8043600157037493141532) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16443416787) (lf 725157614727577612) (lf 16443416787) (lf 16443416787)) (node (lf 8389615733) (lf 747680008495218710) (lf 8389615733) (lf 8389615733))) (node (node (lf 44531361898509) (lf 963865983540641827) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825655833) (lf 9298122870339612098590) (lf 3825655833) (lf 3825655833)) (node (lf 16846119123) (lf 747686059164614682) (lf 16846119123) (lf 16846119123)) (node (lf 3277077) (lf 945864780378947654) (lf 3277077) (lf 3277077))) (node (node (lf 32437673631771) (lf 1144031961552699427) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292335) (lf 9150512897748741242926) (lf 12819292335) (lf 12819292335)) (node (lf 16242229476) (lf 141304022384744) (lf 16242229476) (lf 16242229476)) (lf 3490121)) (node (node (lf 270367) (lf 8043492068447412797464) (lf 270367) (lf 270367)) (node (lf 14027399305) (lf 9371873840927309676616) (lf 14027399305) (lf 14027399305)) (node (lf 9150688575524852891828) (lf 9224317869750525509644) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3391869))) (node (node (node (lf 1812062219) (lf 900806791724818462) (lf 1812062219) (lf 1812062219)) (node (lf 11745419407) (lf 9150566931048665137180) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038389123694614) (lf 141296640262156) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153061709118423230) (lf 91269800181786) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 14161207443) (lf 1116991671687872547) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 7896026211044618059816) (lf 16711622809) (lf 16711622809)) (node (lf 14832804045) (lf 11007172644) (lf 14832804045) (lf 14832804045)) (lf 3244315)) (node (node (lf 120409073901723) (lf 1144052852273938499) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548465) (lf 8855364995867386429492) (lf 1548465) (lf 1548465)) (node (lf 8389533773) (lf 7748380183268449107976) (lf 8389533773) (lf 8389533773)) (lf 3375457)) (node (node (lf 125905692598437) (lf 7896026202248525037592) (lf 125905692598437) (lf 125905692598437)) (node (lf 1695823) (lf 9150548944137946316878) (lf 1695823) (lf 1695823)) (node (lf 140204444672183) (lf 9224110705267177717774) (lf 140204444672183) (lf 140204444672183)) (lf 756683906732064784))) (node (node (node (lf 95117487743109) (lf 783718698635870248) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174686383) (lf 7600842271570151194654) (lf 16174686383) (lf 16174686383)) (node (lf 9076798002144061472918) (lf 1107974028549603342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260675) (lf 91270471270436) (lf 3260675) (lf 3260675))) (node (node (lf 1252047977422454807) (lf 1116994970222878778) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8389107771) (lf 9298086847040151207976) (lf 8389107771) (lf 8389107771)) (node (lf 17114587355) (lf 1157540564095877158) (lf 17114587355) (lf 17114587355)) (lf 3227943)) (node (node (lf 85837127663781805736230924) (lf 7895918111459421437968) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14295834757) (lf 9150512902146787754038) (lf 14295834757) (lf 14295834757)) (node (lf 1974385) (lf 78074720927756) (lf 1974385) (lf 1974385)) (lf 3342697)) (node (node (lf 1035927981531660455) (lf 9372062965723380514840) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14027448465) (lf 9372026971011221946454) (lf 14027448465) (lf 14027448465)) (node (lf 66528440393833) (lf 9224317870850037137422) (lf 66528440393833) (lf 66528440393833)) (lf 1080943082922860560)))) (node (node (node (node (lf 11074117765) (lf 1143997876692082712) (lf 11074117765) (lf 11074117765)) (node (lf 828759099802173604) (lf 8855193845887406506012) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1089990970954121427) (lf 725164211529007112) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1702429936701104186) (lf 945864778902454292) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 9961593105864873598986) (lf 963864884028997667) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11437512781245968597014) (lf 9150422816960100646942) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 16711884953) (lf 1157516373765963798) (lf 16711884953) (lf 16711884953)) (node (lf 3326221) (lf 13288407110) (lf 3326221) (lf 3326221))) (node (node (lf 31337759301641) (lf 1135020364117164099) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228341791) (lf 9372080991117006307372) (lf 4228341791) (lf 4228341791)) (node (lf 2105565) (lf 141300532576326) (lf 2105565) (lf 2105565)) (lf 3506497)) (node (node (lf 87421577519247) (lf 6198808653873847435288) (lf 87421577519247) (lf 87421577519247)) (node (lf 117661570236615) (lf 9371909862027747311674) (lf 117661570236615) (lf 117661570236615)) (node (lf 139104664576213) (lf 115458116829196) (lf 139104664576213) (lf 139104664576213)) (lf 3408249))) (node (node (node (lf 110512261111941) (lf 1080949679992365084) (lf 110512261111941) (lf 110512261111941)) (node (lf 11611185293) (lf 7896044218846057807900) (lf 11611185293) (lf 11611185293)) (node (lf 1761367) (lf 725162012774154252) (lf 1761367) (lf 1761367)) (node (lf 1153060609606975708) (lf 134150485868566) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 82208726765350394861289480) (lf 1080959575597277230) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825541145) (lf 9298140884738121613342) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 945844442769276954) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227927) (lf 1098987168515031110) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 1135026961187029027) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 9150548926545760272430) (lf 17114325167) (lf 17114325167)) (node (lf 16577781959) (lf 76974940848136) (lf 16577781959) (lf 16577781959)) (lf 3227987)) (node (node (lf 1319071) (lf 6715371531134182948888) (lf 1319071) (lf 1319071)) (node (lf 14631420108) (lf 9298239987019668127816) (lf 14631420108) (lf 14631420108)) (node (lf 69827109511255) (lf 9529622542) (lf 69827109511255) (lf 69827109511255)) (lf 3359103))) (node (node (node (lf 42332338626571) (lf 963857187447529502) (lf 42332338626571) (lf 42332338626571)) (node (lf 1450033) (lf 9372080982320913285148) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 141296773791758) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056893) (lf 10335617050) (lf 1056893) (lf 1056893))) (node (node (lf 46731190542357) (lf 927841584031383587) (lf 46731190542357) (lf 46731190542357)) (node (lf 1414197357364871227) (lf 7379535391378320605224) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14832738461) (lf 90170758856740) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 981886983952629915) (lf 7895891089861657165840) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515681) (lf 9298113875234985246772) (lf 1515681) (lf 1515681)) (node (lf 200119438671948) (lf 134149546344456) (lf 200119438671948) (lf 200119438671948)) (lf 3490145)) (node (node (lf 1026915284316102788) (lf 9297978751853001097240) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14966972615) (lf 9298239990318203011150) (lf 14966972615) (lf 14966972615)) (node (lf 135805995245751) (lf 115458251046926) (lf 135805995245751) (lf 135805995245751)) (lf 810727101253836816))) (node (node (node (lf 112710479093893) (lf 927833887449874467) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879653521) (lf 6715425577628246376478) (lf 11879653521) (lf 11879653521)) (node (lf 8120901719) (lf 90170758299668) (lf 8120901719) (lf 8120901719)) (node (lf 3326211) (lf 11006705700) (lf 3326211) (lf 3326211))) (node (node (lf 100615582834835) (lf 1117002666804314179) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094009373) (lf 9371909852132142661672) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 1157560355305472038) (lf 14967038111) (lf 14967038111)) (lf 3424553)) (node (node (lf 990895282853224588) (lf 6715398548333900709904) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 15369609349) (lf 9298122883533751631926) (lf 15369609349) (lf 15369609349)) (node (lf 140753663295664) (lf 9395404812) (lf 140753663295664) (lf 140753663295664)) (lf 3309933)) (node (node (lf 1384489) (lf 6420178592157042720796) (lf 1384489) (lf 1384489)) (node (lf 16174948553) (lf 9372026973210245202010) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955258445950812216) (lf 10334978068) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1134986279256612880)))) (node (node (node (node (lf 22541666230281) (lf 774704902311346204) (lf 22541666230281) (lf 22541666230281)) (node (lf 828759099802157192) (lf 7895981168451274506268) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1089990970954113170) (lf 17248092168) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 139105067032763) (lf 1126008766681628692) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 95668115996815) (lf 1135001672419213347) (lf 95668115996815) (lf 95668115996815)) (node (lf 105015642742935) (lf 8043681222930297585694) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287955625000986) (lf 1157540563022135318) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260687) (lf 14093713490) (lf 3260687) (lf 3260687))) (node (node (lf 84628054252200188107194376) (lf 1117009263874179139) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341879) (lf 9150404811357684154414) (lf 8523341879) (lf 8523341879)) (node (lf 1777825) (lf 115459526295634) (lf 1777825) (lf 1777825)) (lf 3211591)) (node (node (lf 122606218043535) (lf 8043483061248158040088) (lf 122606218043535) (lf 122606218043535)) (node (lf 1646665) (lf 9371927876426256826426) (lf 1646665) (lf 1646665)) (node (lf 139104933028021) (lf 137448349712396) (lf 139104933028021) (lf 139104933028021)) (lf 3506553))) (node (node (node (lf 110512261243017) (lf 1134992876326379548) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719399) (lf 9297996768450533867548) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470487) (lf 1157515273583230988) (lf 52232641470487) (lf 52232641470487)) (node (lf 2089087) (lf 9076689879462610255894) (lf 2089087) (lf 2089087))) (node (node (lf 79724190736521) (lf 1135002771931029550) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 9372026940224896368670) (lf 12416639145) (lf 12416639145)) (node (lf 8389369941) (lf 1157559254988521498) (lf 8389369941) (lf 8389369941)) (node (lf 3375385) (lf 1108000964973756498) (lf 3375385) (lf 3375385))) (node (node (lf 10404368998033204142090) (lf 1135039055815114787) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 466993) (lf 9372062977818008420398) (lf 466993) (lf 466993)) (node (lf 66528037642313) (lf 639585920856735752) (lf 66528037642313) (lf 66528037642313)) (lf 3391829)) (node (node (lf 303139) (lf 6641602569237720039448) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 9150539935839179931724) (lf 1679437) (lf 1679437)) (node (lf 1684415537923154006) (lf 6051225688587089690638) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3539327))) (node (node (node (lf 42333143965709) (lf 1080950779504255006) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288702993) (lf 8043537107742221467678) (lf 3288702993) (lf 3288702993)) (node (lf 118211661586583) (lf 747686058359308302) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105597) (lf 7748524308352129875994) (lf 2105597) (lf 2105597))) (node (node (lf 1243039678521868309) (lf 1116992771199516707) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12819325083) (lf 9150422822457658785832) (lf 12819325083) (lf 12819325083)) (node (lf 6376087631) (lf 1157560355171254308) (lf 6376087631) (lf 6376087631)) (lf 3178789)) (node (node (lf 15944730714125) (lf 6862891436130552741904) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105505) (lf 7896044233139708969014) (lf 2105505) (lf 2105505)) (node (lf 8523751503) (lf 9076689871766028861448) (lf 8523751503) (lf 8523751503)) (lf 3195235)) (node (node (lf 1324083581899038754) (lf 8043735262827291246616) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 5436465225) (lf 9372081009808703979598) (lf 5436465225) (lf 5436465225)) (node (lf 135805189939383) (lf 137448483930126) (lf 135805189939383) (lf 135805189939383)) (lf 900799095143686160))) (node (node (node (lf 918820095555379332) (lf 1080956277062393896) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 64324987297813) (lf 9297969747952281223198) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901705) (lf 2105364) (lf 8120901705) (lf 8120901705)) (node (lf 3482023) (lf 7748524313849688014884) (lf 3482023) (lf 3482023))) (node (node (lf 118209782161559) (lf 1117004865827602499) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107373) (lf 9372062974519473537064) (lf 12685107373) (lf 12685107373)) (node (lf 778329) (lf 14094180434) (lf 778329) (lf 778329)) (lf 3440943)) (node (node (lf 52228882915351) (lf 7896026197850478526480) (lf 52228882915351) (lf 52228882915351)) (node (lf 125358017413252) (lf 9150666024534118629430) (lf 125358017413252) (lf 125358017413252)) (node (lf 16846348531) (lf 6051225687487578062860) (lf 16846348531) (lf 16846348531)) (lf 3244399)) (node (node (lf 57727112224777) (lf 7379409283991684235292) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618231379) (lf 9372081028500401651824) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775554745) (lf 891802890870751252) (lf 136905775554745) (lf 136905775554745)) (lf 774702703288090648))))) (node (node (node (node (node (lf 548875) (lf 837753098071392280) (lf 548875) (lf 548875)) (node (lf 97318121824421) (lf 8855148809891132719132) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410953392339) (lf 1157502079175065608) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153058410180837560) (lf 91266444738580) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 25840603766799) (lf 810742495423397932) (lf 25840603766799) (lf 25840603766799)) (node (lf 134153036562613) (lf 8043600158137004769310) (lf 134153036562613) (lf 134153036562613)) (node (lf 16711885015) (lf 17247830036) (lf 16711885015) (lf 16711885015)) (node (lf 3211529) (lf 11140923430) (lf 3211529) (lf 3211529))) (node (node (lf 819742003801809042) (lf 963883575726948387) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091061) (lf 8043618180232095678508) (lf 16980091061) (lf 16980091061)) (node (lf 1827037) (lf 17248977012) (lf 1827037) (lf 1827037)) (lf 3359035)) (node (node (lf 52228882882575) (lf 8855364976076177129488) (lf 52228882882575) (lf 52228882882575)) (node (lf 1468220762355195970) (lf 9150485882748046737466) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 68727597867093) (lf 7748371178268217606156) (lf 68727597867093) (lf 68727597867093)) (lf 3277173))) (node (node (node (lf 1188989885655154697) (lf 837755297094647836) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1523886) (lf 8855247889082935050268) (lf 1523886) (lf 1523886)) (node (lf 14564368595) (lf 141296371826696) (lf 14564368595) (lf 14564368595)) (node (lf 1135045111048782010) (lf 9002704744784033169430) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1187857) (lf 900815587818102830) (lf 1187857) (lf 1187857)) (node (lf 1107989974287310998) (lf 8043735266125826129950) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14967070931) (lf 1125988427595989014) (lf 14967070931) (lf 14967070931)) (node (lf 3490065) (lf 16509747304) (lf 3490065) (lf 3490065))) (node (node (lf 972878685320454280) (lf 1080981565829988419) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325103) (lf 8855337970971087274030) (lf 12819325103) (lf 12819325103)) (node (lf 1892581) (lf 141303619682408) (lf 1892581) (lf 1892581)) (lf 3375433)) (node (node (lf 8191210140627843104910) (lf 7526983234382605828120) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14564270279) (lf 8855365006862502707272) (lf 14564270279) (lf 14564270279)) (node (lf 9298276040563618513108) (lf 945832894541742092) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3244411))) (node (node (node (lf 900812294652559497) (lf 810734797835231262) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879702671) (lf 8855401011470265925660) (lf 11879702671) (lf 11879702671)) (node (lf 65426780905495) (lf 945844441829752844) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153061709118619870) (lf 90170288537626) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 7674638256168252850312) (lf 918833285130903604) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622837) (lf 9371729708147047514152) (lf 16711622837) (lf 16711622837)) (node (lf 14832853197) (lf 747687708901818404) (lf 14832853197) (lf 14832853197)) (lf 3522841)) (node (node (lf 120407060603027) (lf 1144050653250650147) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564833) (lf 7822338320538517733428) (lf 1564833) (lf 1564833)) (node (lf 1621361844068098088) (lf 90169080578056) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3359067)) (node (node (lf 1315079681447600162) (lf 8855247886883911794712) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1679501) (lf 9150539936938691559502) (lf 1679501) (lf 1679501)) (node (lf 136905775538359) (lf 7305649321597894688782) (lf 136905775538359) (lf 136905775538359)) (lf 711647908310794256))) (node (node (node (lf 9887797121270329483274) (lf 1144001175226703902) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879702701) (lf 9371720695450234617886) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061571270) (lf 1157540562485264398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3219847) (lf 9002956948562189631514) (lf 3219847) (lf 3219847))) (node (node (lf 47830836387863) (lf 963872580610506787) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124085) (lf 7896134297435675148328) (lf 4094124085) (lf 4094124085)) (node (lf 8523603999) (lf 891803996489564198) (lf 8523603999) (lf 8523603999)) (lf 3326245)) (node (node (lf 51131384569877) (lf 6715326490739862650896) (lf 51131384569877) (lf 51131384569877)) (node (lf 15369609417) (lf 9371846809433940754486) (lf 15369609417) (lf 15369609417)) (node (lf 201219084517422) (lf 1098953083654569992) (lf 201219084517422) (lf 201219084517422)) (lf 3178857)) (node (node (lf 127005875314855) (lf 9298140881439586730008) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027448525) (lf 9298140915524447191126) (lf 14027448525) (lf 14027448525)) (node (lf 9372063017957162926262) (lf 945833994053369870) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 963849490866135056)))) (node (node (node (node (lf 9463472261) (lf 1116976278524944408) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 6862945485923151052828) (lf 97318121808009) (lf 97318121808009)) (node (lf 133605361377491) (lf 141296371138568) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727731871803) (lf 16375513108) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 9961448981879765196810) (lf 918828887084392492) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1499191) (lf 9371765731446508404766) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 725164212468531222) (lf 14564368537) (lf 14564368537)) (node (lf 3244301) (lf 7748524314949199642662) (lf 3244301) (lf 3244301))) (node (node (lf 963870386419851410) (lf 1080977167783411779) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564735) (lf 9372026947921477763116) (lf 1564735) (lf 1564735)) (node (lf 1826977) (lf 945864784204152902) (lf 1826977) (lf 1826977)) (lf 3408193)) (node (node (lf 86441664369572614550798358) (lf 9372062961325334003728) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 127008023060679) (lf 8043735281518988918842) (lf 127008023060679) (lf 127008023060679)) (node (lf 1675407239156768852) (lf 7305658327697637818380) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3252619))) (node (node (node (lf 92918464454789) (lf 963856087936163868) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879686309) (lf 9150404801462079504412) (lf 11879686309) (lf 11879686309)) (node (lf 16443449557) (lf 1157503178955145228) (lf 16443449557) (lf 16443449557)) (node (lf 8389566557) (lf 108861718052886) (lf 8389566557) (lf 8389566557))) (node (node (lf 26939175854089) (lf 963865983540813870) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639543) (lf 9371909846634584522782) (lf 8120639543) (lf 8120639543)) (node (lf 14698569883) (lf 10805788698) (lf 14698569883) (lf 14698569883)) (node (lf 3293461) (lf 9002956972751445442630) (lf 3293461) (lf 3293461))) (node (node (lf 50029859676187) (lf 1080983764853276707) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 9298086850338686091310) (lf 12819292319) (lf 12819292319)) (node (lf 2007269) (lf 1157560360539963508) (lf 2007269) (lf 2007269)) (lf 3539273)) (node (node (lf 270365) (lf 8855148807692109463576) (lf 270365) (lf 270365)) (node (lf 14564270217) (lf 8855401035659521736776) (lf 14564270217) (lf 14564270217)) (node (lf 9298262528114529304756) (lf 1107962482066784268) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3416479))) (node (node (node (lf 1155085) (lf 927828389891694622) (lf 1155085) (lf 1155085)) (node (lf 12819226767) (lf 9298140883638609985564) (lf 12819226767) (lf 12819226767)) (node (lf 119311441748167) (lf 1157559254048997388) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153061708849987774) (lf 7748380193164053757978) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14161240211) (lf 1116991671687995444) (lf 14161240211) (lf 14161240211)) (node (lf 9150418326558640242840) (lf 8855256902879259574312) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16980353237) (lf 11006910500) (lf 16980353237) (lf 16980353237)) (lf 3277083)) (node (node (lf 120409073868947) (lf 5756068777307456864272) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548449) (lf 9150512901047276126260) (lf 1548449) (lf 1548449)) (node (lf 8389533741) (lf 108860778528776) (lf 8389533741) (lf 8389533741)) (lf 3408225)) (node (node (lf 99517145063557) (lf 8043600154838469885976) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302181903) (lf 9298122896727891165262) (lf 5302181903) (lf 5302181903)) (node (lf 136905775440055) (lf 91268994875406) (lf 136905775440055) (lf 136905775440055)) (lf 774698305241579536))) (node (node (node (lf 112710479126669) (lf 810740296400142376) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686313) (lf 8043564129339985739806) (lf 11879686313) (lf 11879686313)) (node (lf 1777753) (lf 1157560353694859278) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 7748380198661611896868) (lf 3285391) (lf 3285391))) (node (node (lf 1252047979033067543) (lf 1135009369000796218) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094074925) (lf 9371873823335123632168) (lf 4094074925) (lf 4094074925)) (node (lf 14967070879) (lf 91270270484518) (lf 14967070879) (lf 14967070879)) (lf 3260711)) (node (node (lf 990879889489084556) (lf 8043492064049366286352) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15369576581) (lf 9371900852629469298742) (lf 15369576581) (lf 15369576581)) (node (lf 925801) (lf 7305550241306580729868) (lf 925801) (lf 925801)) (lf 3178861)) (node (node (lf 126455515512999) (lf 9372080980121890029592) (lf 126455515512999) (lf 126455515512999)) (node (lf 14027432137) (lf 9372062999808240975958) (lf 14027432137) (lf 14027432137)) (node (lf 66528306077753) (lf 747680004065902612) (lf 66528306077753) (lf 66528306077753)) (lf 1116971880478433296)))) (node (node (node (node (lf 1155205) (lf 711654505380560924) (lf 1155205) (lf 1155205)) (node (lf 792726454291169416) (lf 6641602571436743295004) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 981902380739747986) (lf 738678858701897736) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1702428837122097210) (lf 108858631045140) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 113810124972175) (lf 1080958476085461027) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104730989123407757334) (lf 9297996769550045495326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 10805755926) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 134153707094086) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346057) (lf 1144027563506122787) (lf 48929945346057) (lf 48929945346057)) (node (lf 8523341883) (lf 7600869301964008489006) (lf 8523341883) (lf 8523341883)) (node (lf 1810593) (lf 1107994370789785670) (lf 1810593) (lf 1810593)) (lf 3522881)) (node (node (lf 122606218076311) (lf 6346382606463792283672) (lf 122606218076311) (lf 122606218076311)) (node (lf 126457663258823) (lf 8855419042361449857082) (lf 126457663258823) (lf 126457663258823)) (node (lf 134706483601589) (lf 9396092940) (lf 134706483601589) (lf 134706483601589)) (lf 3424633))) (node (node (node (lf 92919001391241) (lf 1080949679992627228) (lf 92919001391241) (lf 92919001391241)) (node (lf 12684992653) (lf 8043618171436002656284) (lf 12684992653) (lf 12684992653)) (node (lf 48934106587159) (lf 1157507577001721868) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153060609606975676) (lf 135249997512726) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 82209907429036952849072140) (lf 1116988373152940067) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 9371927861033094037534) (lf 8120639529) (lf 8120639529)) (node (lf 6241869909) (lf 88521021653018) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 1126008766681907270) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 1144034160575987747) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325151) (lf 9371909855430677545006) (lf 17114325151) (lf 17114325151)) (node (lf 16577781927) (lf 630578721601978376) (lf 16577781927) (lf 16577781927)) (lf 3277139)) (node (node (lf 1319069) (lf 7379454317788934766616) (lf 1319069) (lf 1319069)) (node (lf 1687756) (lf 9372026963314640552008) (lf 1687756) (lf 1687756)) (node (lf 69827109511223) (lf 891790796242714638) (lf 69827109511223) (lf 69827109511223)) (lf 3383707))) (node (node (node (lf 24740957888523) (lf 963857187447791646) (lf 24740957888523) (lf 24740957888523)) (node (lf 3288719405) (lf 6715371534432717832222) (lf 3288719405) (lf 3288719405)) (node (lf 119311441649815) (lf 725162012908371982) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056889) (lf 134150754304026) (lf 1056889) (lf 1056889))) (node (node (lf 46732801155093) (lf 927841584031490102) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751533025091610) (lf 7600896320263237877800) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16980353181) (lf 141298250874916) (lf 16980353181) (lf 16980353181)) (lf 3359007)) (node (node (lf 981886983818403986) (lf 8043465042451602014224) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2105529) (lf 9298239976024551850036) (lf 2105529) (lf 2105529)) (node (lf 200119438671916) (lf 135249057988616) (lf 200119438671916) (lf 200119438671916)) (lf 3514795)) (node (node (lf 1026919682362613892) (lf 9371765728147973521432) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13893165199) (lf 9372026966613175435342) (lf 13893165199) (lf 13893165199)) (node (lf 140204310323415) (lf 9530310670) (lf 140204310323415) (lf 140204310323415)) (lf 810727102260609040))) (node (node (node (lf 112711552835717) (lf 954855485616971816) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686377) (lf 7896017198347805163550) (lf 16174686377) (lf 16174686377)) (node (lf 5973401625) (lf 91270269943828) (lf 5973401625) (lf 5973401625)) (node (lf 3350935) (lf 134151425392676) (lf 3350935) (lf 3350935))) (node (node (lf 118207768879251) (lf 1135017065582231619) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107757) (lf 9150666016837537234984) (lf 8389107757) (lf 8389107757)) (node (lf 17114587343) (lf 1157562554328760358) (lf 17114587343) (lf 17114587343)) (lf 3457321)) (node (node (lf 1302559) (lf 8855220860888101011472) (lf 1302559) (lf 1302559)) (node (lf 15369674885) (lf 9371909859828724056118) (lf 15369674885) (lf 15369674885)) (node (lf 16577896691) (lf 891789696731086860) (lf 16577896691) (lf 16577896691)) (lf 3342701)) (node (node (lf 22542605918217) (lf 6641539521041959993372) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399313) (lf 9372081016405773746266) (lf 14027399313) (lf 14027399313)) (node (lf 113643749955258445145505848) (lf 891797393312530452) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1143993478645309456)))) (node (node (node (node (lf 40133852274697) (lf 783712101566103580) (lf 40133852274697) (lf 40133852274697)) (node (lf 12550791341) (lf 8043555121041219354652) (lf 12550791341) (lf 12550791341)) (node (lf 1744981) (lf 1157533965012746248) (lf 1744981) (lf 1744981)) (node (lf 138005018534075) (lf 115455700910100) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 113260302041231) (lf 1135001672419401772) (lf 113260302041231) (lf 113260302041231)) (node (lf 135802505322663) (lf 8043699237328807100446) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853203) (lf 88520753217558) (lf 14832853203) (lf 14832853203)) (node (lf 3293455) (lf 134154512400466) (lf 3293455) (lf 3293455))) (node (node (lf 119309428007049) (lf 1135023662652096547) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228243487) (lf 8043618181331607306286) (lf 4228243487) (lf 4228243487)) (node (lf 2105553) (lf 141301337882706) (lf 2105553) (lf 2105553)) (lf 3227975)) (node (node (lf 122608365592719) (lf 6198817661073102192664) (lf 122608365592719) (lf 122608365592719)) (node (lf 57729259986953) (lf 9150666026733141884986) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905641074869) (lf 7748524300655548481548) (lf 136905641074869) (lf 136905641074869)) (lf 3539321))) (node (node (node (lf 756688309946753156) (lf 1144000075715076124) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 4228243495) (lf 9371783744745506291740) (lf 4228243495) (lf 4228243495)) (node (lf 65426781003847) (lf 747686058225090572) (lf 65426781003847) (lf 65426781003847)) (node (lf 8523833463) (lf 9224263832052555104278) (lf 8523833463) (lf 8523833463))) (node (node (lf 97316511015053) (lf 1144009971319816227) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639129) (lf 9372080983420424912926) (lf 12416639129) (lf 12416639129)) (node (lf 6241820701) (lf 1107974029354909722) (lf 6241820701) (lf 6241820701)) (node (lf 3408153) (lf 1126015363751673938) (lf 3408153) (lf 3408153))) (node (node (lf 10404369013426366930954) (lf 1135039055815114819) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 96718788214909369626001440) (lf 9372080992216517935150) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 66528037642281) (lf 9126969352) (lf 66528037642281) (lf 66528037642281)) (lf 3424597)) (node (node (lf 319523) (lf 7822194189957278826520) (lf 319523) (lf 319523)) (node (lf 1495245659191222284) (lf 9298113888429124780108) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1684415537923153974) (lf 84671925010446) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 684626310546522128))) (node (node (node (lf 42334217707533) (lf 1116979577059827742) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703085) (lf 8855193846986918133790) (lf 7583703085) (lf 7583703085)) (node (lf 135804116164759) (lf 10805690382) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105593) (lf 9002902905366661087258) (lf 2105593) (lf 2105593))) (node (node (lf 1243039680132481045) (lf 1135007169977434147) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16845889723) (lf 7600959370658021179432) (lf 16845889723) (lf 16845889723)) (node (lf 8523604059) (lf 11140382753) (lf 8523604059) (lf 8523604059)) (lf 3195173)) (node (node (lf 33537051025429) (lf 7379400270195359711248) (lf 33537051025429) (lf 33537051025429)) (node (lf 9445588753034933305504) (lf 8043618185729653817398) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523751471) (lf 945830695518486536) (lf 8523751471) (lf 8523751471)) (lf 3228003)) (node (node (lf 1324087979945549858) (lf 8855401009271242670104) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 7583965261) (lf 9150666041026793046100) (lf 7583965261) (lf 7583965261)) (node (lf 9372063017957968363734) (lf 7748524301755060109326) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 918813493921603600))) (node (node (node (lf 918828891648401540) (lf 1116985074618007587) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025198314593222676) (lf 6863008537417445982238) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973286937) (lf 108862456250388) (lf 5973286937) (lf 5973286937)) (node (lf 3514795) (lf 891802893152731172) (lf 3514795) (lf 3514795))) (node (node (lf 100615985488019) (lf 1135019264605519907) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107357) (lf 9372080988917983051816) (lf 12685107357) (lf 12685107357)) (node (lf 761945) (lf 17248698450) (lf 761945) (lf 761945)) (lf 3391797)) (node (node (lf 34636696870927) (lf 9371765723749927010320) (lf 34636696870927) (lf 34636696870927)) (node (lf 125358554284164) (lf 9372026953419035902006) (lf 125358554284164) (lf 125358554284164)) (node (lf 16577880275) (lf 84671790792716) (lf 16577880275) (lf 16577880275)) (lf 3260783)) (node (node (lf 57727649128457) (lf 7526983236581629083676) (lf 57727649128457) (lf 57727649128457)) (node (lf 12470404365078758056002) (lf 9372081032898448162936) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1153058410315284696) (lf 945846087204503572) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 783709901133471768))))) (node (node (node (node (node (lf 141841429446666) (lf 981868287690825752) (lf 141841429446666) (lf 141841429446666)) (node (lf 101716168335525) (lf 9150296715071022415900) (lf 101716168335525) (lf 101716168335525)) (node (lf 118211795902611) (lf 725157614459142152) (lf 118211795902611) (lf 118211795902611)) (node (lf 2056315) (lf 13288128532) (lf 2056315) (lf 2056315))) (node (node (lf 43432789811215) (lf 837764093187670060) (lf 43432789811215) (lf 43432789811215)) (node (lf 134152768102564) (lf 8855256897381701435422) (lf 134152768102564) (lf 134152768102564)) (node (lf 14564384921) (lf 141303619682324) (lf 14564384921) (lf 14564384921)) (node (lf 3293449) (lf 134151559610406) (lf 3293449) (lf 3293449))) (node (node (lf 963857191877664914) (lf 963883575726948419) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12684992669) (lf 7896134299634698403884) (lf 12684992669) (lf 12684992669)) (node (lf 1827033) (lf 16510099574) (lf 1827033) (lf 1827033)) (lf 3391803)) (node (node (lf 52231030431767) (lf 9371873810140984098832) (lf 52231030431767) (lf 52231030431767)) (node (lf 1468220762757849154) (lf 8043699252721969889338) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 68727597867061) (lf 9002749775282748817420) (lf 68727597867061) (lf 68727597867061)) (lf 3309941))) (node (node (node (lf 1188989886728896521) (lf 918820090991370268) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1417261) (lf 9371756723147742019612) (lf 1417261) (lf 1417261)) (node (lf 134704738771155) (lf 1098966828892192776) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144052310303523002) (lf 90170020102166) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 9346855575561) (lf 918829986596020270) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 8043744273325080887326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16846151899) (lf 1157562553255018518) (lf 16846151899) (lf 16846151899)) (node (lf 3522833) (lf 16778215528) (lf 3522833) (lf 3522833))) (node (node (lf 1269787) (lf 1117010363385823267) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 7896134300734210031662) (lf 12819325087) (lf 12819325087)) (node (lf 1990885) (lf 141303753916520) (lf 1990885) (lf 1990885)) (lf 3424585)) (node (node (lf 8191210140627843072142) (lf 7600770210677578252312) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13490512009) (lf 9150512912042392404040) (lf 13490512009) (lf 13490512009)) (node (lf 9298276040563618513076) (lf 9002956940865608237068) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3277179))) (node (node (node (lf 1006739467) (lf 819741997224189982) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 9150548916650155622428) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215151174) (lf 1157540562351046668) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153061709118619838) (lf 7305649328194964455450) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 7674638256168252833928) (lf 963869282075574307) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416524441) (lf 8855247895680004816936) (lf 12416524441) (lf 12416524441)) (node (lf 16980353243) (lf 1157516374705487908) (lf 16980353243) (lf 16980353243)) (lf 3162395)) (node (node (lf 102815008776339) (lf 1144050653250650179) (lf 102815008776339) (lf 102815008776339)) (node (lf 2105535) (lf 9298077846437966217268) (lf 2105535) (lf 2105535)) (node (lf 1621357445551554600) (lf 7748371176069194350600) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3490139)) (node (node (lf 99517413531813) (lf 6863008534118911098904) (lf 99517413531813) (lf 99517413531813)) (node (lf 14832738445) (lf 9298113889528636407886) (lf 14832738445) (lf 14832738445)) (node (lf 140204444672231) (lf 7748371179367729233934) (lf 140204444672231) (lf 140204444672231)) (lf 711647910458277904))) (node (node (node (lf 9887797121271134789642) (lf 1144001175226966046) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11879702697) (lf 6641611579735509680158) (lf 11879702697) (lf 11879702697)) (node (lf 8191327264458147414166) (lf 88520216346638) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227907) (lf 1098962979259219994) (lf 3227907) (lf 3227907))) (node (node (lf 47832447000599) (lf 981886979388497978) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124077) (lf 8855364989270316662824) (lf 4094124077) (lf 4094124077)) (node (lf 14967070935) (lf 1157533967026012198) (lf 14967070935) (lf 14967070935)) (lf 3162407)) (node (node (lf 85837127663781805736280084) (lf 7379409277394614468624) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13758963845) (lf 9371864823832450269238) (lf 13758963845) (lf 13758963845)) (node (lf 201218144714798) (lf 1125974681821446152) (lf 201218144714798) (lf 201218144714798)) (lf 3211625)) (node (node (lf 127005875364007) (lf 9371927857734559154200) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448521) (lf 9371927891819419615318) (lf 14027448521) (lf 14027448521)) (node (lf 9372058511608756486326) (lf 9002956941965119864846) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 963849490866397200)))) (node (node (node (node (lf 11074084997) (lf 1116976278525206552) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 7379454319987958022172) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410953375891) (lf 725162012505718792) (lf 120410953375891) (lf 120410953375891)) (node (lf 69827243499579) (lf 16509747220) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 9961593097067841052682) (lf 927836086473351212) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 65425170161687) (lf 7896044219945569435678) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711885001) (lf 1157515274254319638) (lf 16711885001) (lf 16711885001)) (node (lf 3260685) (lf 945847188192903206) (lf 3260685) (lf 3260685))) (node (node (lf 1253401) (lf 1117005965339246627) (lf 1253401) (lf 1253401)) (node (lf 4228341815) (lf 9298276000423524368428) (lf 4228341815) (lf 4228341815)) (node (lf 1810649) (lf 1157540566243360838) (lf 1810649) (lf 1810649)) (lf 3440961)) (node (node (lf 86441664369572614550798350) (lf 9372080975723843518480) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 127008023109831) (lf 8043744288718243676218) (lf 127008023109831) (lf 127008023109831)) (node (lf 1675407238955171892) (lf 7748380185467472363532) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3277175))) (node (node (node (lf 92919001325701) (lf 981870486713819164) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879686285) (lf 9371765730346996776988) (lf 11879686285) (lf 11879686285)) (node (lf 16443482325) (lf 88520081440780) (lf 16443482325) (lf 16443482325)) (node (lf 114852675792889672658288700) (lf 115458787917846) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 26939175837705) (lf 981880382318559267) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825639449) (lf 8855419026968287068190) (lf 3825639449) (lf 3825639449)) (node (lf 138003407855771) (lf 17248239642) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326229) (lf 9076743949046417866822) (lf 3326229) (lf 3326229))) (node (node (lf 32437539397643) (lf 1080983764853276739) (lf 32437539397643) (lf 32437539397643)) (node (lf 17114325175) (lf 9371873826633658515502) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 1126035157578367094) (lf 16443547813) (lf 16443547813)) (lf 3391821)) (node (node (lf 270361) (lf 9297870665461944008728) (lf 270361) (lf 270361)) (node (lf 972891882211819656) (lf 9150548940839411433544) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 9298276040562678857908) (lf 1125976880844701708) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3506557))) (node (node (node (lf 15944059559947) (lf 927828389891956766) (lf 15944059559947) (lf 15944059559947)) (node (lf 105015105872015) (lf 9371927859933582409756) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804250415315) (lf 1107974028415385612) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105473) (lf 108861986488346) (lf 2105473) (lf 2105473))) (node (node (lf 115459056910483) (lf 1135006070465912884) (lf 115459056910483) (lf 115459056910483)) (node (lf 1531963) (lf 9150404808059149271080) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 17248321572) (lf 14832803997) (lf 14832803997)) (lf 3391773)) (node (node (lf 837756402579759250) (lf 5829855753602429288464) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2105533) (lf 9298086853637220974644) (lf 2105533) (lf 2105533)) (node (lf 7583932461) (lf 115457848393736) (lf 7583932461) (lf 7583932461)) (lf 3440993)) (node (node (lf 810742502202318980) (lf 8855256894083166552088) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14027448519) (lf 9371909873022863589454) (lf 14027448519) (lf 14027448519)) (node (lf 136905775308983) (lf 7748380186566983991310) (lf 136905775308983) (lf 136905775308983)) (lf 783705503086960656))) (node (node (node (lf 112711552868493) (lf 837761893560287267) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 8855220868584682405918) (lf 11879686289) (lf 11879686289)) (node (lf 5973401685) (lf 1157562552718147598) (lf 5973401685) (lf 5973401685)) (node (lf 3293443) (lf 108862657576996) (lf 3293443) (lf 3293443))) (node (node (lf 1252047979033116695) (lf 1144016568389681187) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094074909) (lf 8855401018067335692328) (lf 4094074909) (lf 4094074909)) (node (lf 14967038159) (lf 141298385092646) (lf 14967038159) (lf 14967038159)) (lf 3309863)) (node (node (lf 990895282853224602) (lf 8855148803294062952464) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 15369674957) (lf 8855401025763917086774) (lf 15369674957) (lf 15369674957)) (node (lf 17181843664) (lf 639588119879991308) (lf 17181843664) (lf 17181843664)) (lf 3244397)) (node (node (lf 126456052383911) (lf 6198817663272125448220) (lf 126456052383911) (lf 126456052383911)) (node (lf 16174948557) (lf 9372081014206750490710) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445950943320) (lf 10066509844) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 1116971880478695440)))) (node (node (node (node (lf 1351813) (lf 711654507528044572) (lf 1351813) (lf 1351813)) (node (lf 828755251310133384) (lf 6715389547731715719196) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1089988771796639890) (lf 747686057956655112) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1702429936633724986) (lf 1098987168514752532) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 113811198713999) (lf 1080958476085649452) (lf 113811198713999) (lf 113811198713999)) (node (lf 101717107859607) (lf 9371783745845017919518) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626072694811) (lf 17248206870) (lf 67626072694811) (lf 67626072694811)) (node (lf 3211535) (lf 135253218738246) (lf 3211535) (lf 3211535))) (node (node (lf 84628054252200188107210772) (lf 1144027563506122819) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228309039) (lf 7600878309163263246382) (lf 4228309039) (lf 4228309039)) (node (lf 1777873) (lf 1157560357452955718) (lf 1777873) (lf 1777873)) (lf 3547567)) (node (node (lf 122608365592731) (lf 6715317487938654404632) (lf 122608365592731) (lf 122608365592731)) (node (lf 126458200129735) (lf 9150566947541339553850) (lf 126458200129735) (lf 126458200129735)) (node (lf 139104933028069) (lf 134149814779916) (lf 139104933028069) (lf 139104933028069)) (lf 3449251))) (node (node (node (lf 110511187435657) (lf 1116978477548199964) (lf 110511187435657) (lf 110511187435657)) (node (lf 846773498580074636) (lf 8855274910680699322396) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 65426915254343) (lf 725164211797442572) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153060609606779068) (lf 137449020801046) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 82209907429036952849072136) (lf 1116988373153112110) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 9150666011339979096094) (lf 8120639513) (lf 8120639513)) (node (lf 6241869901) (lf 141297579786266) (lf 6241869901) (lf 6241869901)) (node (lf 3293463) (lf 9224480031222948347974) (lf 3293463) (lf 3293463))) (node (node (lf 50031738707979) (lf 1117024657037197347) (lf 50031738707979) (lf 50031738707979)) (node (lf 516153) (lf 9150666020136072118318) (lf 516153) (lf 516153)) (node (lf 15503777959) (lf 78074452492296) (lf 15503777959) (lf 15503777959)) (lf 3293523)) (node (node (lf 1319065) (lf 7895963151853741735960) (lf 1319065) (lf 1319065)) (node (lf 1786060) (lf 9372062992111659581512) (lf 1786060) (lf 1786060)) (node (lf 66528440148023) (lf 6051207674188580175886) (lf 66528440148023) (lf 66528440148023)) (lf 3441023))) (node (node (node (lf 42333143932939) (lf 981871586225709086) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288719377) (lf 7379454321087469649950) (lf 3288719377) (lf 3288719377)) (node (lf 122609976631495) (lf 1157507577135939598) (lf 122609976631495) (lf 122609976631495)) (node (lf 1056881) (lf 135250265948186) (lf 1056881) (lf 1056881))) (node (node (lf 46732801187861) (lf 963870381587218467) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107355) (lf 8043618178033072422952) (lf 12685107355) (lf 12685107355)) (node (lf 1826911) (lf 1098968479837356068) (lf 1826911) (lf 1826911)) (lf 3408159)) (node (node (lf 981886983952621714) (lf 5829873768000938803216) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1450145) (lf 9372026952319524274228) (lf 1450145) (lf 1450145)) (node (lf 200118633070636) (lf 137448081276936) (lf 200118633070636) (lf 200118633070636)) (lf 3539297)) (node (node (lf 1026919682631049348) (lf 8043618169236979400728) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14966972559) (lf 9298276019115222040654) (lf 14966972559) (lf 14966972559)) (node (lf 140204310323383) (lf 134149948997646) (lf 140204310323383) (lf 140204310323383)) (lf 819734300642795536))) (node (node (node (lf 112711552966797) (lf 963862685005709347) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686353) (lf 8043591150937750011934) (lf 16174686353) (lf 16174686353)) (node (lf 8120901717) (lf 141298384551956) (lf 8120901717) (lf 8120901717)) (node (lf 3416479) (lf 135250937036836) (lf 3416479) (lf 3416479))) (node (node (lf 100615985504407) (lf 1080976068271767587) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107741) (lf 9298239969427482083368) (lf 8389107741) (lf 8389107741)) (node (lf 14966972575) (lf 13288874054) (lf 14966972575) (lf 14966972575)) (lf 3522857)) (node (node (lf 17044242358287) (lf 9371729694952907980816) (lf 17044242358287) (lf 17044242358287)) (node (lf 125358554317000) (lf 9150566945342316298294) (lf 125358554317000) (lf 125358554317000)) (node (lf 16846332147) (lf 82472767504396) (lf 16846332147) (lf 16846332147)) (lf 3162479)) (node (node (lf 57727112241189) (lf 6715326497336932417564) (lf 57727112241189) (lf 57727112241189)) (node (lf 16174948497) (lf 9298276037806919712880) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955257345633878072) (lf 1098962979258581012) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1143993478645571600)))) (node (node (node (node (lf 40134926016521) (lf 810733698323603484) (lf 40134926016521) (lf 40134926016521)) (node (lf 12483674284) (lf 6862972507520915324956) (lf 12483674284) (lf 12483674284)) (node (lf 64327135158293) (lf 945844441561317384) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144052860663513306) (lf 1098993765584617492) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 113261375783055) (lf 1144008871808360492) (lf 113261375783055) (lf 113261375783055)) (node (lf 135801968320663) (lf 7896134291938117009438) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003542139091) (lf 141297311350806) (lf 138003542139091) (lf 138003542139091)) (node (lf 3408145) (lf 135254024044626) (lf 3408145) (lf 3408145))) (node (node (lf 972865490711134344) (lf 1135023662652096579) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8523341871) (lf 9297996778346138517550) (lf 8523341871) (lf 8523341871)) (node (lf 1712289) (lf 1157560358258262098) (lf 1712289) (lf 1712289)) (lf 3260743)) (node (node (lf 7010483411371519295630) (lf 6641539518842936737816) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 99135754527527676485877768) (lf 9298239979323086733370) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104664461525) (lf 891789699013197836) (lf 139104664461525) (lf 139104664461525)) (lf 3187075))) (node (node (node (lf 900803498022609028) (lf 1144000075715338268) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3154436111) (lf 7527172387765978988572) (lf 3154436111) (lf 3154436111)) (node (lf 47834326425623) (lf 10805673996) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800671) (lf 945838392099880982) (lf 8523800671) (lf 8523800671))) (node (node (lf 6493974569610265067656) (lf 1144009971319988270) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16711622839) (lf 7600842277067709333544) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 1157560354500165658) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 9224471030620763357266) (lf 3424537) (lf 3424537))) (node (node (lf 10404369013426501148682) (lf 1144046255204073507) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564861) (lf 7896026217641687826484) (lf 1564861) (lf 1564861)) (node (lf 62129453998121) (lf 891787497707831304) (lf 62129453998121) (lf 62129453998121)) (lf 3539285)) (node (node (lf 1351717) (lf 9371720692151699734552) (lf 1351717) (lf 1351717)) (node (lf 1712333) (lf 9372026965513663807564) (lf 1712333) (lf 1712333)) (node (lf 1684412239320891446) (lf 7305604285601620901902) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 684626312694005776))) (node (node (node (lf 42334217805837) (lf 1116979577060089886) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670225) (lf 6862963501421172195358) (lf 3288670225) (lf 3288670225)) (node (lf 135804653068487) (lf 17248141326) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105585) (lf 9076689881661633511450) (lf 2105585) (lf 2105585))) (node (node (lf 1243039680132513813) (lf 1144014369366392867) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16845856923) (lf 7896107275837910876200) (lf 16845856923) (lf 16845856923)) (node (lf 6376087583) (lf 11141390374) (lf 6376087583) (lf 6376087583)) (lf 3227941)) (node (node (lf 51129237069845) (lf 8043483056850111528976) (lf 51129237069845) (lf 51129237069845)) (node (lf 581699) (lf 7896107283534492270646) (lf 581699) (lf 581699)) (node (lf 7583948847) (lf 9002956938666584981512) (lf 7583948847) (lf 7583948847)) (lf 3260771)) (node (node (lf 1324087980348203042) (lf 9371909843336049639448) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 7583965257) (lf 9298239993616737894484) (lf 7583965257) (lf 7583965257)) (node (lf 9372063017957968363702) (lf 9002902898769591320590) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 927820693310300176))) (node (node (node (lf 918828892453707908) (lf 1116985074618228776) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702591025317) (lf 7379517371482252951582) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901657) (lf 141300532297748) (lf 8120901657) (lf 8120901657)) (node (lf 3547567) (lf 945846088681275428) (lf 3547567) (lf 3547567))) (node (node (lf 118208171532435) (lf 1135019264605519939) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091067) (lf 7822230229749414133804) (lf 16980091067) (lf 16980091067)) (node (lf 1056857) (lf 1319016) (lf 1056857) (lf 1056857)) (lf 3424565)) (node (node (lf 52228882915343) (lf 8043618164838932889616) (lf 52228882915343) (lf 52228882915343)) (node (lf 125358554316932) (lf 9372062982216054931510) (lf 125358554316932) (lf 125358554316932)) (node (lf 16846315731) (lf 693631315408535564) (lf 16846315731) (lf 16846315731)) (lf 3285391)) (node (node (lf 89462576903014139050622984) (lf 7822131141761518780444) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1522263958689046594) (lf 10805583892) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1153058410315284664) (lf 11140382740) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 783709902542848024))))) (node (node (node (node (node (lf 1204357) (lf 1080947480969109528) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 9297870667660967264284) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410819158163) (lf 1157503178686709768) (lf 120410819158163) (lf 120410819158163)) (node (lf 69827377979483) (lf 14093533204) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 43433863553039) (lf 900814488306475052) (lf 43433863553039) (lf 43433863553039)) (node (lf 134153036538020) (lf 9150404802561591132190) (lf 134153036538020) (lf 134153036538020)) (node (lf 14564368585) (lf 135250735710228) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 135251071254566) (lf 3178765) (lf 3178765))) (node (node (lf 963870386017198226) (lf 981897974504865827) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980091053) (lf 9298113870836938735660) (lf 16980091053) (lf 16980091053)) (node (lf 1827025) (lf 17248993398) (lf 1827025) (lf 1827025)) (lf 3350935)) (node (node (lf 86440483642843358226989070) (lf 9371909838938003128336) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 118211393167559) (lf 7896134307331279798330) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528305913909) (lf 9076536751577721241612) (lf 66528305913909) (lf 66528305913909)) (lf 3162487))) (node (node (node (lf 1188989886728962057) (lf 927827290380328988) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3020201997) (lf 6863008536317934354460) (lf 3020201997) (lf 3020201997)) (node (lf 14832804051) (lf 1157559253780561928) (lf 14832804051) (lf 14832804051)) (node (lf 2072701) (lf 91269531746326) (lf 2072701) (lf 2072701))) (node (node (lf 26939175854093) (lf 927837185984806947) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655861) (lf 8855401012569777553438) (lf 3825655861) (lf 3825655861)) (node (lf 14967070875) (lf 738678859909857306) (lf 14967070875) (lf 14967070875)) (node (lf 3178773) (lf 137455329034356) (lf 3178773) (lf 3178773))) (node (node (lf 17044376608779) (lf 1135024762163740707) (lf 17044376608779) (lf 17044376608779)) (node (lf 17114325179) (lf 8855364992568851546158) (lf 17114325179) (lf 17114325179)) (node (lf 1990887) (lf 137449758998632) (lf 1990887) (lf 1990887)) (lf 3457353)) (node (node (lf 1318945) (lf 7895918115857467949080) (lf 1318945) (lf 1318945)) (node (lf 119310502125705) (lf 9298086864632337252424) (lf 119310502125705) (lf 119310502125705)) (node (lf 9298276040563618382004) (lf 9076743917160580661260) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3375485))) (node (node (node (lf 1812045835) (lf 837756396606275614) (lf 1812045835) (lf 1812045835)) (node (lf 12819226791) (lf 8855419025868775440412) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 88520082128908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445881521099733975230) (lf 7748371185964799000602) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10403111059) (lf 1080962874132160564) (lf 10403111059) (lf 10403111059)) (node (lf 16711622825) (lf 7379517376979811090472) (lf 16711622825) (lf 16711622825)) (node (lf 14832853149) (lf 11006148641) (lf 14832853149) (lf 14832853149)) (lf 3195163)) (node (node (lf 120407194820755) (lf 1144052852273938467) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548473) (lf 7822347327737772490804) (lf 1548473) (lf 1548473)) (node (lf 1621361843598065704) (lf 91268592222216) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3318163)) (node (node (lf 95119098552453) (lf 7379517368183718068248) (lf 95119098552453) (lf 95119098552453)) (node (lf 14027432077) (lf 8855401038958056620110) (lf 14027432077) (lf 14027432077)) (node (lf 140204444672215) (lf 9002749776382260445198) (lf 140204444672215) (lf 140204444672215)) (lf 756683904920084496))) (node (node (node (lf 86321394720901) (lf 774711499381112872) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702673) (lf 6715398556030482104350) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061571222) (lf 141296774479886) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3252619) (lf 1125984577426096154) (lf 3252619) (lf 3252619))) (node (node (lf 47832447049751) (lf 1080966172666970147) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124061) (lf 9150512894450206359592) (lf 4094124061) (lf 4094124061)) (node (lf 14967070927) (lf 945847192018108454) (lf 14967070927) (lf 14967070927)) (lf 3211559)) (node (node (lf 85837127663781805736280076) (lf 7526983229984559317008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15369674953) (lf 7896134305132256542774) (lf 15369674953) (lf 15369674953)) (node (lf 201219084238894) (lf 6051171644292049518604) (lf 201219084238894) (lf 201219084238894)) (lf 3309929)) (node (node (lf 100067236446375) (lf 9372026936926361485336) (lf 100067236446375) (lf 100067236446375)) (node (lf 16174948559) (lf 9150666042126304673878) (lf 16174948559) (lf 16174948559)) (node (lf 2039929) (lf 9076743918260092289038) (lf 2039929) (lf 2039929)) (lf 1080943082922598416)))) (node (node (node (node (lf 1122437) (lf 1134990677303123992) (lf 1122437) (lf 1122437)) (node (lf 6789194545579406164104) (lf 8043537106642709839900) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 133605361344659) (lf 1157507576733286408) (lf 133605361344659) (lf 133605361344659)) (node (lf 1702429936701104218) (lf 16778215444) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 9961593105863934074890) (lf 954857684640227372) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 65424633159703) (lf 8043618172535514284062) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564270233) (lf 747686058896179222) (lf 14564270233) (lf 14564270233)) (node (lf 3293453) (lf 115462009143366) (lf 3293453) (lf 3293453))) (node (node (lf 13745439023113) (lf 1117005965339246659) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341807) (lf 9372062976718496792620) (lf 4228341807) (lf 4228341807)) (node (lf 1810641) (lf 108862456528966) (lf 1810641) (lf 1810641)) (lf 3473729)) (node (node (lf 86441664369572614550765582) (lf 5829873772398985314328) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1035945575865450695) (lf 9298122885732774887482) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 136905641320661) (lf 108861046964236) (lf 136905641320661) (lf 136905641320661)) (lf 3375481))) (node (node (node (lf 110511187370117) (lf 981870486714081308) (lf 110511187370117) (lf 110511187370117)) (node (lf 12684992677) (lf 7822257242551085383708) (lf 12684992677) (lf 12684992677)) (node (lf 1098999269854716114) (lf 141296639574028) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139105067245789) (lf 10067181590) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 44531361882121) (lf 1080959575597105187) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639541) (lf 9150566932148176764958) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 891801247240732698) (lf 16846119067) (lf 16846119067)) (node (lf 3211543) (lf 9224317901636362715206) (lf 3211543) (lf 3211543))) (node (node (lf 50029725442059) (lf 1117012562409111619) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819226783) (lf 8855401021365870575662) (lf 12819226783) (lf 12819226783)) (node (lf 1876133) (lf 1157562559697469558) (lf 1876133) (lf 1876133)) (lf 3195219)) (node (node (lf 270353) (lf 9371657641756916432920) (lf 270353) (lf 270353)) (node (lf 14698537165) (lf 9371909869724328706120) (lf 14698537165) (lf 14698537165)) (node (lf 2023543) (lf 738668406630416398) (lf 2023543) (lf 2023543)) (lf 3539325))) (node (node (node (lf 24740152582155) (lf 954849988058832926) (lf 24740152582155) (lf 24740152582155)) (node (lf 855780697969049742) (lf 9372026939125384740892) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 119311441748119) (lf 88520215658510) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056895) (lf 115459056353306) (lf 1056895) (lf 1056895))) (node (node (lf 29139004497941) (lf 1144013269854871604) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414164371881811994) (lf 9371765736944066543656) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 16980353229) (lf 945846092506480676) (lf 16980353229) (lf 16980353229)) (lf 3440925)) (node (node (lf 981871590655615122) (lf 6715299469142098378768) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515697) (lf 8855392017465150701620) (lf 1515697) (lf 1515697)) (node (lf 8389238829) (lf 9127657480) (lf 8389238829) (lf 8389238829)) (lf 3473761)) (node (node (lf 1026919682631073957) (lf 9150404799263056248856) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14027448463) (lf 9150666037728258162766) (lf 14027448463) (lf 14027448463)) (node (lf 140204310421719) (lf 108861181181966) (lf 140204310421719) (lf 140204310421719)) (lf 783705504496336912))) (node (node (node (lf 95118293049477) (lf 900812289283219496) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686381) (lf 9371729702649489375262) (lf 16174686381) (lf 16174686381)) (node (lf 5973401673) (lf 141297579147284) (lf 5973401673) (lf 5973401673)) (node (lf 3318163) (lf 115459727441956) (lf 3318163) (lf 3318163))) (node (node (lf 87421443301523) (lf 1080973869248479299) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107765) (lf 9150548923247225389096) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 1157559255793827878) (lf 17114587351) (lf 17114587351)) (lf 3326247)) (node (node (lf 8117414157133615939724) (lf 6715371526736136437776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14295867525) (lf 9150548930943806783542) (lf 14295867525) (lf 14295867525)) (node (lf 17181843632) (lf 738667307118788620) (lf 17181843632) (lf 17181843632)) (lf 3260781)) (node (node (lf 126456052433063) (lf 6346391615862070296604) (lf 126456052433063) (lf 126456052433063)) (node (lf 14027432081) (lf 9298239996915272777818) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955258445950943288) (lf 891795194289242132) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1134986279256350736)))) (node (node (node (node (lf 1122313) (lf 756690503801831452) (lf 1122313) (lf 1122313)) (node (lf 828759099802173576) (lf 7822194192156302082076) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1089990970819895442) (lf 10805641224) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 139105067229371) (lf 1107994367903711252) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 113811198828687) (lf 1116987273641484332) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802102669479) (lf 7896107270340352737310) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696389844770185298) (lf 1157533965952270358) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3244303) (lf 137452242026566) (lf 3244303) (lf 3244303))) (node (node (lf 84628054252200188107210760) (lf 1080980466318344259) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228309023) (lf 7896026214343152943150) (lf 4228309023) (lf 4228309023)) (node (lf 2105561) (lf 1157562556476244038) (lf 2105561) (lf 2105561)) (lf 3162439)) (node (node (lf 105014031999119) (lf 6862891440528599253016) (lf 105014031999119) (lf 105014031999119)) (node (lf 126458200178887) (lf 9298140900131284402234) (lf 126458200178887) (lf 126458200178887)) (node (lf 139104933028053) (lf 135249326424076) (lf 139104933028053) (lf 139104933028053)) (lf 3473785))) (node (node (node (lf 110512261177481) (lf 1116978477548462108) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 9150422815860589019164) (lf 1433647) (lf 1433647)) (node (lf 65427317907539) (lf 738678858970333196) (lf 65427317907539) (lf 65427317907539)) (node (lf 1153060609204125884) (lf 9002902903167637831702) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 82209907429036952849055752) (lf 1135002771930857507) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 9298239963929923944478) (lf 12416639157) (lf 12416639157)) (node (lf 8389369947) (lf 1098966830100152346) (lf 8389369947) (lf 8389369947)) (node (lf 3326231) (lf 1098993765584797778) (lf 3326231) (lf 3326231))) (node (node (lf 10404224882845128286218) (lf 1117024657037197379) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 516145) (lf 9372026949020989390894) (lf 516145) (lf 516145)) (node (lf 135255433986214) (lf 7748272096877392019464) (lf 135255433986214) (lf 135255433986214)) (lf 3342675)) (node (node (lf 1319057) (lf 8855193843688383250456) (lf 1319057) (lf 1319057)) (node (lf 1786062) (lf 9372081006510169096264) (lf 1786062) (lf 1786062)) (node (lf 69826975031351) (lf 82472901722126) (lf 69826975031351) (lf 69826975031351)) (lf 3506559))) (node (node (node (lf 24740957921293) (lf 1080950779503992862) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703087) (lf 7895963155152276619294) (lf 7583703087) (lf 7583703087)) (node (lf 135804116164807) (lf 725164211931660302) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105599) (lf 137449289236506) (lf 2105599) (lf 2105599))) (node (node (lf 1243022086335823893) (lf 1080963973643681827) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16845873339) (lf 8855274917277769089064) (lf 16845873339) (lf 16845873339)) (node (lf 6376087639) (lf 1107975679092113444) (lf 6376087639) (lf 6376087639)) (lf 3490079)) (node (node (lf 1286173) (lf 6420169578360718196752) (lf 1286173) (lf 1286173)) (node (lf 2105521) (lf 9372080995515052818484) (lf 2105521) (lf 2105521)) (node (lf 200119438377004) (lf 7748524298456525225992) (lf 200119438377004) (lf 200119438377004)) (lf 3162467)) (node (node (lf 1368103) (lf 7896107267041817853976) (lf 1368103) (lf 1368103)) (node (lf 999913480378695822) (lf 9372062995410194464846) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140204310192311) (lf 135249460641806) (lf 140204310192311) (lf 140204310192311)) (lf 900799095143424016))) (node (node (node (lf 774704907479523460) (lf 1080956277062172707) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1482805) (lf 8855247890182446678046) (lf 1482805) (lf 1482805)) (node (lf 5973385241) (lf 1318932) (lf 5973385241) (lf 5973385241)) (node (lf 3449251) (lf 137449960325156) (lf 3449251) (lf 3449251))) (node (node (lf 118208171548823) (lf 1080976068271767619) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107381) (lf 9372026945722454507560) (lf 12685107381) (lf 12685107381)) (node (lf 17114587295) (lf 17248600134) (lf 17114587295) (lf 17114587295)) (lf 3391789)) (node (node (lf 34636696870935) (lf 7379517363785671557136) (lf 34636696870935) (lf 34636696870935)) (node (lf 116561924391044) (lf 9371927874227233570870) (lf 116561924391044) (lf 116561924391044)) (node (lf 16443662547) (lf 7305586270103599759372) (lf 16443662547) (lf 16443662547)) (lf 3211631)) (node (node (lf 57727112241161) (lf 6862900449926877265948) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 9372063014101892137072) (lf 1728595) (lf 1728595)) (node (lf 136905775554777) (lf 11006148628) (lf 136905775554777) (lf 136905775554777)) (lf 702645109250031640)))) (node (node (node (node (lf 40134926082057) (lf 819740897712562204) (lf 40134926082057) (lf 40134926082057)) (node (lf 1425580) (lf 7600842270470639566876) (lf 1425580) (lf 1425580)) (node (lf 12544200349672429731860) (lf 1157540562082611208) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1144052860663513274) (lf 137447141605396) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 927837191354318991) (lf 810743593928343587) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 855785096552431766) (lf 8855364983772758523934) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16846135515) (lf 1157559254720086038) (lf 16846135515) (lf 16846135515)) (node (lf 3440913) (lf 137453047332946) (lf 3440913) (lf 3440913))) (node (node (lf 972878685320454294) (lf 1144030862041055299) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8523341855) (lf 9371783754641110941742) (lf 8523341855) (lf 8523341855)) (node (lf 9445732885817342951584) (lf 1157562557281550418) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293511)) (node (node (lf 8191075032088930599054) (lf 6862900447727854010392) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12101532535098593320968) (lf 9372026955618059157562) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 139104664461493) (lf 9076689873965052117004) (lf 139104664461493) (lf 139104664461493)) (lf 3195259))) (node (node (node (lf 900812294115631236) (lf 783713199668355102) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11142112670088899641358) (lf 8043699236229295472668) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 65426781003799) (lf 17248124940) (lf 65426781003799) (lf 65426781003799)) (node (lf 115457138711704186634616894) (lf 9002956946363166375958) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7674566190327676371080) (lf 819754091852234787) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416622761) (lf 7895990182247599030312) (lf 12416622761) (lf 12416622761)) (node (lf 8389369885) (lf 1125988427864424474) (lf 8389369885) (lf 8389369885)) (node (lf 3473689) (lf 9224480037820018114642) (lf 3473689) (lf 3473689))) (node (node (lf 87421711769747) (lf 1144046255204073539) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564857) (lf 9371765743541136310324) (lf 1564857) (lf 1564857)) (node (lf 66527500509225) (lf 82472499068936) (lf 66527500509225) (lf 66527500509225)) (lf 3359063)) (node (node (lf 1315075283132653602) (lf 6715425574329711493144) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 14027432077) (lf 9298276018015710412876) (lf 14027432077) (lf 14027432077)) (node (lf 1684415537855774774) (lf 693632414920163342) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 702640709056036880))) (node (node (node (lf 9887652997286160605194) (lf 1134993975837745182) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583703081) (lf 7527046288075924013086) (lf 7583703081) (lf 7583703081)) (node (lf 122609976533143) (lf 891801246435426318) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162371) (lf 9224263834251578359834) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 927843783054671907) (lf 1237015) (lf 1237015)) (node (lf 1126004373065261210) (lf 8855337967672552390696) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8523604055) (lf 11141128230) (lf 8523604055) (lf 8523604055)) (lf 3260709)) (node (node (lf 33537051025421) (lf 6198817656675055681552) (lf 33537051025421) (lf 33537051025421)) (node (lf 680003) (lf 8855337975369133785142) (lf 680003) (lf 680003)) (node (lf 8523472943) (lf 9076743914961557405704) (lf 8523472943) (lf 8523472943)) (lf 3309923)) (node (node (lf 100617059377319) (lf 8855419023669752184856) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436416017) (lf 9372026969911710318676) (lf 5436416017) (lf 5436416017)) (node (lf 9372063017957968232630) (lf 9076689875064563744782) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 927820693310562320))) (node (node (node (lf 7527046286980976582788) (lf 1144006672785104936) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 103366442524836) (lf 7527091324072197799966) (lf 103366442524836) (lf 103366442524836)) (node (lf 14564384981) (lf 115459526115348) (lf 14564384981) (lf 14564384981)) (node (lf 3383707) (lf 108862791794726) (lf 3383707) (lf 3383707))) (node (node (lf 118209782145171) (lf 1144026463994478659) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 9297969755648862617644) (lf 12685058221) (lf 12685058221)) (node (lf 729121) (lf 2105448) (lf 729121) (lf 729121)) (lf 3359031)) (node (node (lf 52231030431771) (lf 7527172381168909221904) (lf 52231030431771) (lf 52231030431771)) (node (lf 1630279) (lf 9372080996614564446262) (lf 1630279) (lf 1630279)) (node (lf 1126035163149394130) (lf 90169349013516) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3309935)) (node (node (lf 89464347826477860678582280) (lf 7895918118056491204636) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1522266157712302146) (lf 141300532297761) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9445854497302812229816) (lf 891803990382395412) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 810731499300347928))))))
set_option maxRecDepth 524288 in
private def p28352 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16146134a8b8cae19745bd865916fe3e1c32b865d16f6196c5be8f7d0a762b3c01b897b0072274c7c68f8b15160d841b18c4b1eee2c0402b8f7114593dde32b865d16f6196c5be853b159e19641ab834d046a3ddc0e285ac9897196432b8b7f0cb62df45b585830cba2dec1ab834d1896152c2d68b01038a08d2545c6570cba2dec1f0865b16fa11f40d6865916fe012c05b869d0d3e1a8433a86770cf21b3435e870f0e9e045c0c28a2d00ea1b8a0c2c0df0cb2195c5bf864d0a120d641a284bf05ea14040b3833b030a04940d08a8a9efb3df47c48f8e9efb195c32d8b7d0a2e0d641a982b51f1a3df27c7cc230cae196c5be8b6b08ea19645bf85830c9a17d43cb86790de61e4c33b869f0cba2dec2a48b650a962c041ab834d1f163e1411a8363037a348c10085ad038a2b3a7c2c04b00da25ec0d78f849f1b0acc15a8acf0072274a7c5c25f04c22b3c01b897a9f13195c32e8b7b0cb22dfc1b08f878a922d927c2c3e1016d3e0e3c88f818f561ea27bfcf7b12f600647bec12313a53dee28d835906ae01b40624f798b0a340a7bbc6590cae2dfc32d8b7d16d6160c6814f7580ea3dc2644cc890bd2320a798cf310f213dce3ce87569ee314441ac834d02e13dbe1a6834502760b7a78dc57d1e353db60c8814e8d031e743404f6b9de607727b4c0070a220d641a6814f00ce05c278dc6590cae1874256813a8ddf1bbc78d83829ecf11641cb47b18196002239fc27903851c2632b84f30a3d111e23884e10ca616c418f833b0e1219fc369873f0f62062c22384950c7d3d96329847109ae140218ac4710ca60aac18a85b5067617cc7a0870c9ec714241eb4f61868a14240d14141828200227afc1b302d93d660d984c71eb13d763d887b30f4d3d6e0d982fb06420d6a7acc4e70a3d3d5e243842e9eab0f942738f4d0a3e0ebc7a9c48706f915c632e83f10ae13d462bc82a29e9f19742b84f4d8982130c1be4f4b8e160cea7a4c56b0ac93d1e0e282189e8b15cc2ee45df8bbe149c2f14f438cfa1d527a0c6770f253cfe19d82290e161eac37b47518366134403a816e8cf719ec3a885008d8f1b1c357c7a10d5d30e624686008d931e2c3644c3784d60bfc0e28c39186e0d6a79ec1b50242145c1ad46fd8f2a1bf279dc5790a513ce60e282ff05013cde2678636933706c40da899a9d931adc76485209e6b0d8c2944121836a04820cec1b1064a0672799c6e908731e2c34b4433887210cc28047038f661c0a798c7ab0d993cbe3988f2d8f161e8a795c23100ed3ca62968528888b140422287490f661cfa3b5c79d0ed53c9e77981d89e4b1bac359c77d0d653c8e288850906b20d140a384b101920682790c357069a005456cc01304692b5e28d835906ae01b40604ad18cba196c56c8ad10a722b5a22dc57b08b51c7e3a3871e9e3f19943644f058cba196c78246738ce61bba78ec6ef070a3c6e33987209e33198c1ae871907093c5e1af8a2a9e2b05d409e80910d8e1a563d086949e270d740dd8ed49e231c7c3a386ec8cd319a40024f09801e00225bcc65d0cb614f429f8b7896eb0d7c5ba4f058a7a14fc5f34b77819200225bac43b14570e1420087338e321e84397413b8cb2195c09d861d0aea15e42be87328cbf197c002473399f60d7c0dd8f050e66340c683835f03760edc1e485210eb2198c3bb8a2b0b6e10ec2b38cf7047a0f4c62e4a2b86be1d741fe473386be0d140eb83530542341c39983fd1a061d7620e8c788e670d340eb851106b20ed41db83c302de1d743998cac8ebb196c32b8b750b622dda399c65d0cb60d5c1a283f90e6616c45bc8a2b0ab604ac58c8a87012e093a399c6570a2e14442178b6a8dc7152c580466b8ce61b8a09dc4a91e1204ec67d835f0926075c0dd8357068a14a42bc861b1a0e088c12785210eba19ac3998401086210ec77a8cf69e1312a467d849303ae06ec32e865906ae0d4c1a6852f0a56084466682811a0633fc2b581f5158a3c2457a4edb80260f0c1be43ff86be0ffa09dc4a9092604ec0dd8cfb1a060d7c63c841d1e0d3b060238ed88d8b0d4c1a68282827712a4249813a8d4f001476d81c28277148c29386590cb6169413b85a30836195c30f834d195a33ec166835318f209fc7608237043e08c461f804702b204ec06e86c50f3a1a9a760c5230a4e196432d85a3083632b41af83ff002a1ccc33586690e5e198c373852303763b040ec8f0f83e20742786c04702b204ea778c1bb1de11cd63a387349e170a0c5ab4f059e0a1482784c35f0b123c1e29083ff1e0b1d74781c77d0e653c0638c8eff8cc63bf63ac85209df7093c1114ef98cba196c32b8b7d16f215645b44ef78ab22d9a77ac3d3072d3bce29086e70f421d62778c23d03b93bbe009800888b7196c32b8353068a176c2ee845b053d3bb60698c849dd7056406e4ee98eba1482773c79d0db13b9613f85a48d0f1e7434346658f161992771c5b716713b862da8bd69dbf19940024edd8cb6195c22b85da9da73b4c373466f8a421d7c336c66f0cda001276dc6d90f3a197a76cc15900c93b5e1c28ed58e323b4e33186618cc20012768c521070a3b3e3ac8ecd8f421c62333c66716571d6c2904b138cb619645898b290b0a2caa765c45908313b2633987609d8f1e2c3ad4ec58f421b9a761c1bb03b93b061188c3f008e00121fdc35f07f5) (q (ReplayFast.packedGroup 6 0x16040b38f310be108ee05886570cba3e844f3865b047614cc2ee85730af608e632c86570cba2fe432d8bf70a2e14441a9834d050610bc11c423b8476061237fca4f097e033c7bf8727022908ee11d8c788deb1c3419d423b8cba195c11d8009069a0d4c008827f16aa3e844f380cf149e01bc038829396d628b211dc6570cb619745fb85170a120d641a2823b0b6a2fa407e84670196068211dc6570cba3e844f385170a120a4c06380cb1942119c11d42938a120d641a28293034104fe2888359069a04fc0b6429381be02c40eb86570cb619745fb8fa113ce0ad423e865917f219342888359069a0d1437a816d0b02293c2f884bf05ea1e3c3c8867f0cea1bfc3d482930c5a0c3430281fb85be2e7a058c65d0cae196c5fb8013016200240fd8ab901f603f47d141fb8cb2195c32e8bf9069a02c40098009018e14441ac816d149e0bd47d089e70dea160406f865b17ee0ad423e81ad0c9a0d5c1a98345167e19d435d870b0f22045c2fa85f1002e16bc10b82a115ee06140fd8f94967f196432b865d17f20d3405880130012031c288835902da293c17a84bf1f42279c37a8581019206b4025864d0a121b343d481670c5a04ac30284b117e11bd632c86570cba2fe432d8bf70a2e14441ac8353069a03240638283085e05b45aa8bdf0dea161464240b18026195c32e8fa113ce0d4c1a680b1001232447d382830cba196c32c86570a2e14241a983450a5a2cfc14f85a3030a03945f4840508ca3e2c2334fa78cba196c32c865716aa3e9c2968b3f0b493e9e32c86570cba2fe432d8f7917ed324632b865d0cb22fe432d8bf716022d542c28d031f4202c432b865d13ce2c0432d8659167e315629585a4967f197432b85170a120d4c1a285730aee0a942338fa6847703945f4423997be2cfc5aa40b186ae0d1411c824f0cae196c32e8bf71f42279c15a847d035a012c1ab8353010208ec00b800b0172045c4c4803b0d7a19dc108869f046202c412c8b0a8477303c648865d0cae0d5c1a98c9d042e3ec211ccc910cae196c32e8bf71f42279c15a81ad009619645fc864d166e08f411d823918aa3ebc7d681bd04622c2c1798f3e9f6307dc57b4faf8102195c32d865d17ee3e844f382b508fa06b402580170172045c4c486bd04aa19dc34f80b09f5b303c648865d0cae0d5c1a9820f191a07cc57b4fab835a046405b8fa98d7a1e5434f4fa797d203940c24fa19f3a3e847d2c65d0cae196c5fb80f301e23e8e5f481850bbe16d46834fa180123e7e28b835906a6002c0914f9d86b20d4c28b811e9f370ad42f881190f323e663a986c09ddb14f47764f9781f204827cac31706753dfe17a816895c3197432b8ae10a723dfa570c65d0cae2b845d94f9386ae0d4c7a34acf8a762b3a7c8c7b30da53e3e32e86590cae2aec2a48ab89f1b06e46664f878cb6195c7c34b7b8a2e14242338b7b1a0d3e2e32d86570a6217727c4c65b0cae0d4c1a2829f054215cc2988f8788c2176a613c357069a01e411a4b7b8cba196c32b8c2696d7197432c865716d62dec5fc4f85818a26227bfc53f15ed3df629681d295c314ec5704eed803a308a4f4c9e90b6a2772613cb7d0a922fdc5dec5b517d12df632d86590cae2fec2da8bec96f715345884b6b8cba195c5b54b778cba196c32b8bf713ce2bdc5d9853f003e308a5b5c5490a9e2c2a5b2c5b519412d8e1a9834d068a0a8c0ef80c705be088a59fc5851dd92c061a9834d04fd2b3e00c8c22951714e467f4a2d8cae19745de8a258ad633fa4bdc51b06b20d5c01b80c48f2f196432b8ce10c52342430f875785ba04ea3a7c7570a411c9e36687ab0d751c3e00582348b5b17d41cf87970f021c9a2d3c5ad0a4a169a37ac0d301a22892371c015001e086234ec35706a6084410b867d801a00220c2c65d0cb2195c5bf8b7b030a1b8a33cc1bd0511061632b865d16f619645bf8f870cae196c5be8b0113a60ad40d68a8b16c611e432e8b7b07ba2dac33e804b00ea01b4516897b04c23e1434e869f0d4219d433b86790d9a1af4387874f030a045a33ecb6b0cae196c5be865916fe2d942c28b3f1602274c15a865d16f62a2c5b1853908f20f741ab834d046a06f40e2839f159e1cac12f82010cfa1bd25b2c6570cb62df458089d3056a19745bd8a8b16c614e423c83dd0cb22dfc32685f50a921e5c5b286790e4e0e7c5b5c6571602274c5458b63002e006c7bd897a96032c046138b6b0a2e14441ac8353085e047c7908b76984f195c32e8b7b0cb21b8c5bf4b018cae19745bd865916fe15245b285810786195c32e8b7b0cb62df45458b630a72320c32c8b7f0a962c0428b851106b20d5c1a9834d046a31240b88a2d02b232d461389d30246047c7bbc0c71e11309e0de86570cba2dec32d8b7d15162d8c29c84790c9a0ad406785f5167e1e5c0e28679159e1bcc12f801f04012dae32b865d16f6196c5be8a8b16c614e432c8b7f16d6160c6138f210dc5309e1bd852b1a452a2e32b865d16f619645bf8f870cae19745bd8c27159e2a2c00b865916fe145c1ac83530a963dfc5804c4b818e0022613c6590cae2dfc1b08b6b0cb62df42c183630cba2dec54580170a962c041ab8353043207142d6856b1a452a2e32b865b16fa19745bd865916fe0d5c1a98f7d0a762b3c54582190a9615242978b0116ca07141b08b3f0b5a) (ReplayFast.packedGroup 6 0x196c32e8bf706b20d4c01780df0a2e047c4f382b50a360d5c05880c5131219645fc82f50356193407780a70cea30bc605870b015a0cea0b3c65d0cae003c1b2836f17662f7c053816681571744294402f831200bc33a865d0cae09640c38f0901de02ac5ef83611765061e32c86570cba2fe401786750d9a02c4619818706a60d347d289e704fe2cfc5aa42598cae1974058834d06ae061c11a8b0b0a360d6402b82271312323406080c51e12087c11080c704923dbc6624189830e02c41ab834d145a08d45b541878312061c01786750e72196432b865d17f212fc32d8bf704b20d845ef858308ea108406889e70cfe3c2212cc6570cba24fc49e85210eb2198c3bb83b307921582114c52f06f506260c3800d0cae19740c4825904522d5406789e7001219fe1ac83530a2e3e9408f4259830e0034058865d0cae196c5fb8ae1193a31240ac8c4b196908a60c3800d037a00bc33a87a90dee196432b865d17f20bd425f864d0a2e0d641a9834d068a071458582290d8a160431686050012087c11082df018e052c08f83b7012a00f2114c6590cae19745fc82f50162146c1ac83570182262402b82590451062632b865d0cb22fe401786750cb62fdc17a86fb037a06245aa867f038a2b84641467f8cb2195c32e8bf905ea00bc33a84bf030e06ac3668165024a003429781d1040e31d47b7822083131614157827a830f197432b802f0cea03bc5ef851b06ae0d6405880c513121b3428b8353030e048c4f380cf16aa06241b08a2d00b22dac60181c500322bda0c4c6570cba0d641a985170246279c0678b550a360d5c05880c513122ecc5bb80ab038a015c58541878cae197428d835706b202c406289890cb22fe425f81ab1efe016451683611766059e32b865d0a360d5c1ac80b1018a262428b83530246302c00d89e681df195c32e87390cb22fe425f865b17ee160c23a8421014f197432b851706b20d4c06880a68157195c32e851b06ae0d6405880c51312145c1a98c030036029e09189e6805f196432b865d17f206ac058865b17ee146c1ac83570d76029c5aa802f13ce11f415a8117022a005c06880c517be262400c801b15ee2ecc05581c516160d842a78a2c81570d5c1a98218805f145c1ac8353023e1e4405886570cb619745fb864d0a360d641ab80ab17d211c40178989018a1bfc0198af70566312464185f302b20622017c6570cb619745fb80ab17d200bc15980ef15ed00be32b865d014e2d540558be90cae197432687910cb62fdc238851706b20d4c1a6812302ce003401782890b0217d20b3c3530cae196c32e8bf708e219341a680090cfe0a0c2c085f081df0d641a985170246195c32d865d17ee11c43a5865917f212fc0d5864d007200b45d983df0a02138455c80ef001102ae32b865d0e1619645fc82f50356196c5fb864d01ee03cc07c8ab9030a0aac18b833b0cae197436a81ab0162196c5fb851b0a2e0d641ab8353024602ac4c480c10dfe02046418c4902b2061a055c65d0cae097457b802d0011029e38586d50d76196432b865d17f20bd40d580b10cb62fdc326851b06b20d5c157816713ce1bcc27c847108f22fa45d98f9d01ee03e455c8185062e0cec0c7808101822624055865d0cae145c1a9833704ba029c57b818f00722ae407b81208157195c32e865b17ee1bcc23c8bb308e22fa427c86bb02ce279c157870b0daa19645fc82f5035602c43268c3301ee03e455c8185062e0cec0c7825d01562bdc01c8c028dff00cc01a8ae083131d2c36a86590cae19745fc84bf035602c432d8bf70c9a146c1ac83570b6a061407a8ab909c214040c48081015203044c4467f8cae196c32e867f17ed1bce32b865b0cba2fdc157865917f2161432687910be217d435d816713ce145c1ac83530246047c01780090cff03cc0788be90b6a0612017c02f005a2b820b3c2af035611f406781148163196432b865d17f2196c5fb804b1f42279c0d6847d056a02c45aa86f30dfe1bcc00986570cba059c55c8fa113ce06b42888359069a05b4092814116ca00245cf87a702860c4433f8bf10da613740c54b658cb2195c32e8bf90cb62fdc0588b550b0a0bbc009864d028200245cf814317e212dc305862c8de7196432b865d17f2196c5fb80b116aa1614009816715723e844f382b508fa012c3268353068a037c07180e117d2061415185af0ba217c43c886750d9a2cfc52786f30012032c62a8238967f06b425f80cf1efd1bce2888359069a05b2179cc891909094e3c086f2816302c40098353069a1b1413f852d04620742058c0130cae19740b38ab901623e844f3851b0a220d641ab8353069a09fc14181bd0a5a081c0e28b0b04a6061407082f303de2cdc5b28b3f0206031c0b680770492030a5b2c65b0cae3d1259fc6570cb619745fb85170a1232842338bbc966f196c32c84290aee168a179c6570cba059c55c8fa113ce061407080b10cb62fdc32c85170a12149c29a85330b4610a42318be902122d92129c6590cae19745fc82f302ce2ae4058865b17ee3e844f382b5035a012c32681df166e0c6c1298f3e8d7b0cec08b870d04771e5435e416786a60d1411d8167054603ec77741679dde195c32e83450a120d6411d80b1053a068409285af0cb62fdc7d089e7056a11f40d6804b0cb22fe4326813f0196293c11c84bf05ea))) (q (q (ReplayFast.packedGroup 6 0x2d5c52885810cb62fec017864d06b2146c28b8353006a048c1d689eb01560ad423e804b00260f0c5e0807d07b612f47c98afb0a7617d43c887ab0e5a0eea01ac6590cae196c5fd803505660ad457d803913d500d61d280170472160432c86570cb62fec017864d0a2e142401a89eb08fa10cc29d8afb006e263413083e10d8217c42d7846317da11045e0836117c20344640867f18f911060d584bd00b202dc35286a10e2a1e043aa86bf0a02110408b46c1805e0f8413086590cae196c5fd847d03561e4c3cc87950ea61a7c36080b7023201640688bc106c22f82219c6590cae196c5fd803513d611f41d28017047206ac2c0802f0c9a145c2848c831a3617d406887930f322f843ca875306c21d343608bc1022e0f6c25e80df086617be2328bec806b0e9400b8239035614ac2c086590cae196c5fd802f0c9a00d401c898d15f609841f0853b1a36344433f8d250bde15cc3c985a30f2a0d8434f8bc100b202da33fc6590cae145c28485af0876118c5f646758cb2195c52885810cb62fec017864d06b2145c1a98277055e19d44f58123002e16b433f8bb68b5b0f7429c84790b5919fe1ac83530a2e048c00786590cb6169c1b0803500723df461382928ceb033c63c40fd9dda2eda056c6590cae196c5fd85170a120d4c1a2846705462fb40c285b501ce3282055c0ab01fa02b40638675052519de22c81048ceb196c32c8353069a00241b7801504fe169a056c353068a02b40c282a3015e15862b9818884b3003c1d28378815b02b411cc52b166d02b614580ad06b20d4c28b811f015600bc2848467047215842a5865b0cae2c3c58485b504b1158632c865716fa09645f64239805e196432b89bd0a9627aa0fdc7530da102ae11c80fd0a2e14241ac8353015607ec7c48185015a005400480c70196158408f8d0708ce28b433a81c50cfe19dc35dc3a5008119de32b851b06b20d5c06286bb0cee261a35dc65b0cae16d40728af913160064607467f8cb6195c4f44677805e196c32b8beb159e2bc233ac65b0cb2169c2d283610a4e0e522b0c0c701962dea0fdc0fd015608e429a81fb145a005400480c7019615842b985288ac300bc32c86570a2e14241ac8353068a119c08f82a30a9206145be8bed13d609660728ca083f714d411c865b0cb2145c2848353068a3c8459b80090a52031c2b9846705460e540f68361038a169a07ec34d068a03f416f802f027615d40c485350ad633b20c4c52b0a5103f6288834d06b205bc32c865703f6062412c852704460ed407e80b1198215845288a4d0c1628ea058c0b1149a28ec0998a0881fb14241ac834503423d8404b8397072603f4331c365001115860fd8189005e195c1ac81671ec21364058c0b1152a04ac5cc44d98ad632d212cc1fb03120d5c1a28221044608e4294853502ce093a11cc357069a14b411a41fb8cb2195c2ba861e831314ac2888509166e12c20c3cc49196a0564641416787a60eda0b2c3a5007d02c60988129156502b62b98f8a81570d5c1a68234805f197432b851106b20d34058802f02e2293a053c0af03cd00be01780df0cb2195c32e8bf905ea12fc32d8bf70a2e0d641a980a7024a059c00b80ab17be062423a81ab056a034408c872702c902ae0b380a70cba195c0568bf1005e3c2425584af01be197432b85170a220d641a983451e46047c2178ab90156279a0b3c0a70cba195c0568bf1095612bc01780df06ae0d4c1a683451e7a279c0b38f2304722ae4055c52b01c2038c0c28be9054602bc05541678cba195c0538125030e059c5ef41878cae196c32e8bf706ae0d141a68353005e037c79e89e708fa19645fc82f5097e06ac2c180d102ca1b3c33b873b0841059e00486570cba0d5c1a2834d06a600bc06f8f3d13ce146c1ac80b1018a26241b48bb30036300c02c8167145902b632e8657015a135c5f4802f01be145c28484d917a60d141ac84dd157206941e98465014e124c0658186815b124c0564187876a059c00440ad814e04941db8187005e037c058865d0cae145c1ac8353023e30bc05689e6830f00bc06f865d0cae145c284835906a60d3408f89e7019e03445aa8bdf04fe0a0c29685930a5210a4057818501ca2fa41c68464815f0d4c1a2829f0a660a8a053c02f01be197432c86570a120d641a9834503422ae40538bf1025609644f380e1030a02bc6608f510c3902be32c86570cba2fe41a683450c0a182c0fd40ad8cae196c32e8bf7056a11f432c8bf905ea12fc0d580b10c9a146c1ac835702ca1b3433a86bb0e9604642808017015e3e12053c02f01be195c32e851706b20d4c0c486570cba029c0c38bdf01a231ba053c0ad014e002212cc02f01be3e720c4c11f13cd061e32b865d068a142401780df06b2068455c865917f2196c5fb864d0a2e144423e82b501c603845f481850806119c25885af0bb21744302852901de16145aa852f160103be17a84bf0c5a3e0c2f840ad8cae19741a28509005e037c1ac81a1157204a45cf834d05be12a406640a78cae19741a28509005e037c1ac81a1157205dc0d5865917f2196c5fb864d0a2e0d4c00a80ad17be160c23a811f014e279c00b80e101a23e6c0c285af054502b632b865d068a142406f835903422ae432d86590a2e14441a9834d023e279c0718be9080612c4233842f0af20dcc77240a78cae) (ReplayFast.packedGroup 6 0x214536455f8abe1574017466583763c9a326c65d0cae2a8454f855b14d117be1cc85ed8a423b3c1c045bb96422ea42ad8ba28b5b05d425ac091000a199434b4433835603441588118873b04641ce84330d8511e62c8859d0a5111d613680c0888313a4325443796323b8c59843dd8ac614ec2dd43db87ea09d406143bb87d6130c28f40f7836a03dc0d2439f87e6030219cc659058616642ff4171836605c2179c48109da0f9428f4293835e016425e8168840306ac178805702d1058e13c8e0481fb001478f813680cf121408f40338dde076a018c031010200cc32c86570cb62fec017851b0a2e0d4c1a6806702c62f8423a80fd0a7214ec5db8afb075a00dc01c8017077626344f581af07c202d415a86a10f021afc08c80d31e1503f632b865902c62f8432d8bfb006603f4691416399fe019c01880810066196432b865b17f600bc28d85170a2214e429d8bb715f60eb41b08369006e005c1dd8bc1001226341ed81af016a1a9438a8755085e10142038bed17e612d47b2406780ce00bc32c86570cb62fec5458bb6827f09241114067874a04fc00a80090066196432b83590a2e14441a9834d0402031c065811f02c60a0c217806713d5080601986590cae0d6428b851106a60d34091816302da0a0c21b89ea827f196432b865b17f600bc1ab835304322bec29d820080ff14c409f4031852601fc01886590cae196c5fd802f06ae0d4c100853b15f60e9410c429380fe196432b865b17f600bc5db8539040300cc6918cd30cb2195c1a9834d07b9072e159820080ff00c401986590cae0d6428d835706a60d3403f898d0186030400683a50a5e0de4036828303a901fe018807f074a196432b834d0a220d6403f800d039605c4528802f0146196c5fd851706a62edc01e8539023e312c0c341cb802e00bc1f08261035e00c41bf86590cae196c5fd804b016e1a9438a872b03962edc29c84790739072e1d2803081fb0d4c1a681ca80ff00c407e801100fe058a0e5c5871e15058e0198c850cb2195c32d8bfb0a2e14441a9834d05e614c41418b570b0e2f84217813f8af63b7203fc6590cae012c09f8bb706b20d4c28b812313d6028c32d8bfb005e058c03f81ca827f195c32c835906a6145c09189eb0cb62fec1cf802e81fb195c32c835906a6145c09189eb037a00bc288834d02e20ce452880d1019e2f845ab813f00ae01645888bc1038a0d8407e8afa827f196432b865b17f600bc1a9834518060e7c00c8bb715f60d8461b8292806300cc32c865706b2146c28b851106ae0d4c1a680310186263409f812302e227ac5288339019e3c2a19ccc2f181602946284183878601e209fc6590cae0ce4025851b06ae0d6401880c3131a196c5fd802f0a2e0d4c09189eb00260e7c5db813f00322bec03f8182827f00c4603813f18350e7e23e83e104c206bc29c801b016e0e7c35284338e2a1caa19cc6590cae0ce4004807100de10cc58843398cb2195c19c8bb70a360d5c1ac80310186263400380330cb2195c1ac85170a2214241a9834d024605b44f58c4b0196050c00d842f08ca2fcc60f8be107f22fb219cc0310026058c0c1cc51027e31f20b1c0330cb2195c1ac85170a220d4c1a6812302da27ac00480cb1eae0a0c033cbe101a62d5a018c6590cae196c5fd802f06b2145c2888509069a0d1400b83390a7214ec5db8afb077600e401b803113d626340d682b508fa0f8403380b71f561a8c35286a10ea61c543c087110eaa1afc08b80df034a2aec0718bed08ca058c03f87b102d901fe01986590cae0d4c1a68a5101a2033c5f08b5706c20a240e2807e82c7196432b8509068a0d6406f81a515761934288834d185605c40c0818314a20cec0b1850080cf195c32c802f0cb62fec19c853b15f6110410380668883012c01786570cb2196c5fd83390a722edc29d8afb007227ac63c80330cb2195c1ac851106a60d340b88289086f29440678b568867195c32c8bc10a9a00ba1eecc83051209e45ab43bb805e196432b825f04c22bec01b898c8673319c688813f8cb2195c28d8509079604fa033c51b0a120d5c1a28066827f0f5c5ec406787ae093c32c865717b2019c01740b38ea61a8a056c26107c202ca033c55d167500ce32c86570cb62fec01783590a2e14441a9834d006605b40b88339024627ac0568bb70a72320c611801b021e263464e8067189502b632c86570cb62fec1ac83530a2e0ce409189eb08fa0ad41a68511006605c4025816d0a561604017864d002608e4004813f0286031c55d8bf3015a16bc2b985f10b461e441b087ab17821cb41ed84b507750ce61a6851106b200cc0b8816d024a160432c86570cb62fec017864d0a2e14241a98017001600240a080cb027e050c0638ba115762fcc08f80ad062206a426e89eb0b5e0ad423e85f10f1e1ecc36985ad03162edc07183a50bdd072e5678afa806b002c00440338cae196433a8b5714a206ac2c0865b17f600bc32683590a2e0d4c11c8035176e0f7429c84791906346c0e580170b5a0e7c19a833905560acc15a87230e521c945bf8afb13d61ecc3a987950066047c36987990d3e263406f80f901ea17b405b8bed1576056421b818a839700bc32c86570cb62fec29c83590a36145c1ab83530246308c4f5801f00362bec4c682191f2603140e583c300f900d632b86590cea)) (q (ReplayFast.packedGroup 6 0xb7c06386a30d3a2b44569c76119fd2b4634e86a3015e08f4040834506ae093c284851b07ae197432d8ced0f0216ec37986f7159b156c36146f78cba196c37b46d9815e02041a28357049e14241a982a10a2e118c56686d9047a2b3e21b8d06959b02041a28357049e142428d83d70a2e118c67b83cb0d9d2b2e257861c95171e4c32d865915161824569853b17111b1668b86c51a5d1b6636c8cf09487197432c8bc71796152c58249eb9a22349421d8d1a8f030f2c672473b8cba195c5928727965e156459946d999ca10ec674467f8cb619fc36c46c58876347a33fc65b0f023c14362436986ae0d340c18234815f317432b85270cb202bc30e84a906d214cc68383690a6a092433f86a30a66145c28484630e76078c67b8cff19f610ec393473b8a1202bc32b85270cb2187c16e83690a6614d428b84630cfe0024124821f06b20d5c1a9834503ce071c10c802d0e76041c0d0467f815e195c29386590c3a12a41b48249043e195c2938659015e187c16e85330a6a145c2848353068a118c4f582a301f619fc1188d07148633fa55cc35d0701290e1a683590a2205b432e8cf7195a31e467d8c3f02b210ec2b58a428cff02bc32b85270cb218741b4824901420ebc10f85350a36145c1ab834d0e7608d41d6867e93d70da412481e70a6a195c2938659015e187410f8517000e148c1ac851b06ae27ac1038231075a031404e83af06f127ae1b485270cb2092410f85110a2e148c32d8353069a09fc2d2842f0a460d5c1a68edb04691cee1b48249043e0d5c1a686fb813202e411a40af86d214cc1a9834d068a27ac12480af0446002416f8ab90df60a8c0c8873b01311bee29985350a2e142437d84690e712ae61a6834506d227ac124822305be02bc00485330a6a145c284835308c62ae4151819115830414014809895730da44f58249043e02bc004834d06ae0d4c0f3870f838e1c3c10c49eb86d214cc4bd40af86d20d5c1a683450492087c11182df0296031c0a280af0132079c1da806d1ef6081c11a497b98da319c63587a78c7627aa36cc781175a14ec56e45d9838614847b986d886d3149c32c865715721764293897b18ba1a7400487a7158210541b483d3072129361a2835305422932560c531068a0d4c150838b08b229363858a4c8f4f1a7429885110a120f4c1db84b112e614c41a2835305421e9c0c2838b0e561c2a55fc56b18cd2aee31d81850de633b41478c9c92f717642988353068a0a8462e81671e460f4c04d897b0192103438581851df2341c2d88ef7130d25ee1d9853106a6001c1ac85170a221424258814b018e047c110846700da3dec1c8897b0d75176629386590cae176455cc61f153f0b7409d8ce095172ba429e8ba694db0d741c285650e8b263438d4497892e18fc3a287530f6d29a600a81d08eb718a429086131e5a1d6a527c069046927a61ae8f1d1d8516ee32e86570b751a9632c86570d4a1a845c88607171d26363c587788f4706142ac8b6c8d8714fc5e746a58cb2195c3618b8c8ccf185433387a28bb3317429b8cf70d4a1e5c32d865713d2031c0c880090bb2177c082828b0052263404c45d9818e00240c8835d0862176437d8103046e29440a784930052026c1e48a4f19da33a42b584010aca1b3439740299f3e0d6428d8357005129467cf8f7093d31a9432d86570a22142425889e90516177c2188ce11412293e0dd835d1da128261e483b693d30d341a282df0446263611b89e88f2f196c32b85170a122632352ccf71412032c351869d0a4e33fc2b586a50f2e08e611c8d028ec3197432d856b0ec1293637f8cfe9413196c32b834d068a0b7c11182371412177c14589e999c20d744f44a09868a0d3416f865d0cb2342467f8a3b0ad629345ce8a090c0e10345c94a4d8cba1964350860917de103434e86a30d4928ee4f58cfe9413196c34e86a315a21e4c29e853b170527ae2b5802e93d306ec7b549e78e3618ec3c587790acd25ce683863b1a111ea60a480a08f231e444b98d148f231ea43c849bd8ab62f3a367c65d0cae1b3c592498d815e11942ef498b8cb6195c0178beb0a722eba4c4cb670b662f224c3c65d0cb62f9c2d98b6c92e7343421f8c968e4f1bcc393855b0f011ea621d844319311e0632e87808e171c2c67047a78de633fa3c9c6f30cba196c352860915a22e6c29f8b808d4b197432d86590d491e4668e843d19411e065768f0517551bce32d8657005e2b84379853d17691dde30a8f2f08011c9e32e865b0e4d1d8659a8ac10a7e2c8a39dc4ab1ed11ce6293872d8956106237dc1910df60262395c0c70322042a394c65b0cae00bc5f5853b15e11c9e5988abf0a762cba392c35d1dad00a601480c48dff197432d86ff16f22d7c29d8b608e4733340068c188e17341c1478c948dff197432d8acb159a14e456346d18da21b4a37dc00906b2145c1a981030052048a368c6d10ab62b945e7853f17451bde5728ae70a722b6a379c65b0cae2b8457c46ef8c76159a21bc65b0cae10da369c65d0cb62ca4593853916411b4632d865715c22f5a367cbcd0ab62f1a21bc4370d9e16cc2d88b168d9f195c32d8437030a16d459946cd8f421dda362c53915dd1b0e5f1860917c91b063b085208d4b2fd457a853f17611a8e28d85171e120eb2350c60d0c1600c233fc52300260de233ac55912e6) (ReplayFast.packedGroup 6 0x88c37b80cb0e1e002237bc34d068a1d5c16f46a381961ce2326c02d015e020428d850906ae0d141eb824f044619343c089811edd19360578081068a0d5c1278223043e142428d83d7014e00b429385230cb619641ac835304221a8c11881c5038e03042d2864d0f623dba326c081068a0d5c127865d19da33bc326856b1626020c4c146a3814e02bc04086d10d391a5e5508083130916b602485ac8ceb196c32b86751dc2061233ac5b10b6e2da21b4c3590a360d5c061800b0181029e67f83690a6a142428d80af01020f5c299802d014e08dc3518d1506ba0f2c21b83990cea0e0406480cb0e36328465e878b02ea012434b80908d470da429a85090a3602bc04083d70d461bcc21b8757079618ec68b46a386d214d4284851b015e02041eb802d06b2145c1ab8353075a19d400780c9023e00ec060867f87860eca053c369005a19fc33a80c9014d19fe1ac80af010200b41b485350a12146c1eb843713023d841d9865d043e1d8456b8087011225b44b2853d12bd19d629a86a286d302bc0408357068a093c1b444378cba1bdc21b853f0a762e8a21bc65d0cb62f3c29e8ba486d300b405780810cba196c32b8359043e10dc3c6853119e2349411e8761071219fc1d9898115ae3d8433a83688f1b02bc040851b0a121e344c383d70f0219fc676497588620a2c2ef4437805a1e344ba8a43086e262c1c58f1b0ec233b2521c5af06a60d14150498b805a10dc1c584590ec22aec69449758f1a16bc05780810a3614241a98345130e0f5c3c082a112e9261e111802d015e020428d85091ede0f5c4c0c4ab076d25d658a865b0cae2cb42d98b288f1b1e3467047a58192042a3c6c23d015d1d5e01685270e77196432b872989521872393c4a905bd16f61ae83850b7a1c7437fc77d0f19070e0dc81c28db31df43d2467f8cba196c55e8b290a762c9a2ddc65b0cae2cb42d88b2886d300bc59c853b158500b62dd8431005a14d41ab835306d219fc10b83a5072119fe0578081005a14d41a28357049e088c54f802d0a620d1429a835305420da4057808106ae093c2dd8431159e196c32b855f047a33b46788cf30c7600bc5eb853b15d50da60578081005a14d41a28357049e088c10f83590a360d4c1c483690422085c11881c70012030401e867f0f2d0da60578081005a14d41a28357049e16ec218853106a61b6411e876106d2349236cc353068a33b467886f30b6e0a8437f46d186b214241a281a3018e06922ddc0af010200b429a834506ae093c29883590a36145c2848353043e088c2dd86d10422085c11881c70182002439386d907922b6a393c3590a120d140a281a28da316ec0578081005a14d41a28357049e1b441c5855f15a51b462dd80af010200b429a834506ae093c32e86570abe1c9a2ddc0af010200b429a834506ae093c10f853106b2146c28b850906a616ec1088217001a08c400480c10da21b3c36cc38b08ce03cc01e46d1815e02041ab83590a3614d41a2824f043e0d4c10882310182085c0068009044614c41c4838d007a0a8433f8f6f19e233b44c5856b130d19fe1ac851706a6031c08f45bb815e02040168535068a0d5c12782230a62195c33f86cf071616ec6768d25047a2cb431d87571a5116ee2dd865d0cb62604379467f815e020429a834506ae093c298835307120e3433f8ced1a4a08f41b4c2a1086d00b628b85090db214cc231851b015e02041eb85270a46196c32c865706b20d4c1a6802d0c3e0b747b0872913d61e441b481e503c2086c085800703a215ac13f85a50da20f2c67b46d186a60d3413f865d0cb619645e78bd11ef22d221b4c5090cae149c32c802d0c3e0b741ac80af01023d8428d83d70766197410f8ad706d2157c33a8975010a29ba1b4c5090a3602bc04086d907ae195c2938659005a187c16e83b3043e2b5c1a687510a66145c23183591ec21ca43c889eb06a61b440f1810b0212001c091820706d11b46284851b015e02041eb865d0cb6079c39d86d093031bdc56686d28e77146c28b83ad0d460d94078803a8e53142428d80af01020f5c1d985330e7607940f0821b14862b9c39483cb0ab2261c68a473b815e020410f873b15ae2b4454e8083130100b6284851b015e020436c83d70a6600b411181e115ba27ac362879115c2031c35187938f261bcc2ac8a8a95c3142428d80af01020f5c28884b1076d2b7636c802d0446078411085170a1214cc231851b015e02041eb851115ba12c45728ae1018e1a8c33f8ae787963442570c5090a3602bc04083d707662b84057808115ae0d6428d851706a60eb41b2811f00752b9632e865b0cb2195c5c38bc7179a2f245e58ae30a7618246944add8a12146c057808113130f5c1db46c393122f32016c5170a121b6429984630a3602bc04083d7069a0d1416f8add13d61e4406386a3005a07940858149076d00b6004865d0cb6087c01681e30de61d842af855b0b761b0c37b402d86ae0d4c0f38107038e00b410c4add869a0d1416f85170a121b6429984630a3602bc04083d715ba07841d983b7029600241b28ae18cfe33fa56ec34d068a0b7c28b85090db214cc231851b015e02041eb821f0d9e0ecc1db8ad702922b6e39d8ad1810e02244b446d9815e02041a28357049e088c54f86d88f2f3dbc67046d98db202bc040834506ae093c1118797069a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c34333c7950de1186e19d85011e861c4a2f1c33b0e2a1c4a2ddc0b900f5116e2908ec70ef110de1e1823486b33b3436d4069846a087a015c2cd044a0882014ccf7005200ac32b857b0cb21ca4034416d84920282034ccff0a12146c014802b0af600b422d816d07ae14a432d86570bba0d341a2898107660b7c1b1822303be1e4c034843682db00b4294835706a60d341a28249027e087c0f582df0392032c784821881e315ac49c4029805600a4016865b0cae145c28480f10af217742ed8465053a3382078c16d01e210c4284851b07ae0edc249835d19f6199c62e40f180561a6c32b865b0bbe0a74284851b02da0f5c1ae83b7092603c468f8ca518da10f433340f18056196c32b85df053a1a74078416d805600b428b8509069a0d1434d82490276088c14e82df08ca0b4c1e4816c85a71ea41db416d9a1203c61ae86590cae33ec64a843d14560e1438c87a10eb214844938607125100ae32c8657005603c42be872881e30b4c684402b82da0edc249802b01e2349468d8c6707962dd2078c02b0d3a05b401582d30d3619d4284851708c6341c1d983b7005a0d6428d851706ae0d4c1a285bb0d2e0a8c1d6836306ca0f0c29480090182186c078803b03be088a034c3cb18d900ae0b683b70a2e142423182d3005200b42f1869b00d200ac30d85288bc7178c679416d99fe145c28484630a360f5c34d85e30492088c352861b076a15d4016813b05ba087c1a98345054633ec683843b0d860024039816c8d8703ec04c806d02d91a9601685090a360f5c34d813b0492087c0f5835706a614a40e482191e120d4c1a282a306ae0d3407d86fa82db0d341ac851102da196c6818cad18f230fc2f481591489178e1248223069a0d142f182de8d3700a4670467598da0f2c33a46978b76197432d84370d36077c36786d30b6226f233ac5170a12118c32e865b1a5e34a436285bb17921b3c5e3853b03be2b8a015c02d06ae0d4c1a282490276028404e821f03d60a8c07d81c9001200ac10c45bb8cea196c32b86c285a7146c284834d068a18142dd82d30d2e0b7c111822104920f5c1db83b315ae1a9479080088d4b00b41ac851706ae0d4c1a280070192103c151811f0a5207b40e48363007a086234dc65b0cae00bc5eb8539175101a60168353068a092409d80a100d203ec1514697805a146c284835706a60d14065898107ae092409d85e3043e07ac00482a30202071c331c21900560262034c02d06b2146c1ab8249013a08740f5800900d200ac06245bb8c0a146c288850905a6198c3c889eb0b76088c12483d7076e0ecc25880c700120d94683863b08761bcc63181df079619d22ddc2d30cc61e444f585170a12118c302851b069a0d1416f85e3018e0f5c00483b707660da41b281490216341c32b863b08761bcc63181df07961a5c2dd466385a6145c284846306ba146c33186a50446124c12483d70d36195c0178bcd07962afa331c5170a12118c302835d0a360d341a282cd05be178c1eb83b70926198c34dc63b1a3a31ac333c3cb1455198e1ae8657179a0f2c3bb8c628bc700b41a98345049204ec0f582a316c60644560800885a700a4678818d8c7628ea09dc24903dd029e16e8222805333dc0148525005a196c32b813b031a3dbc05380cb09560b4a09dc5dd0bb610c4145835d0376178c09d83848bc70d740dd8f008abf18ec33342d3805214941da818586da105a09dc55f1ed5029e7b781850ead00a667b813b005a14a42bc81d708b6029c2f185110a120d5c1a282d30446093c33183b70962031c0c880288cc7088c11b81bb0792198a169c13b005a14a40eb845b014e178c7b780c705a60edc0a480290d361a761e58c5c8d3706ec29087590f421ce411e8c5c85a7075c09d802d08b6178c7b78529014e0f2434d40298012026c01482d28d37031c0dd851b0a120f5c0c8800905a600a404c82370cc73bfc39c42d38206174408241dd8c52348a09dc13b03ba032c0eb851b0a120d4c1a282a1130212ac1eb83b50d3a198c526819100121bdc0a741dd9ede33dc0c6c13b044608dc67f835d03ae06ec29086650eb207d40fb87a10dce3b0c38580c90e4600220c2c1d7068a0d4c15085170a12118c1ab8237049e1cac34d413b8a2e142423181d7037619641ab8353068a1d84150813b024a088c11b824f01021cac3858791030a07745ac8b710dda0c4c30482e90e8e0b4c35a87050f561b5434d8d1517fe325c31e818d01d91a6e0eb870b068a0d4c15085170a12118c3c8865d0d3504ee28b850908c604ec67b8d090a12144409d84b10d4a1c3c68347618a2e142423181d70cba0d5c1a9834505423dbc67b8757046e093c395870b0f221a6e3d1869a8eaf075c7b785170a12118c67b834506a60a843ab83b70292052c3b0855f159d1d860eb8cf70a2e14242318757068a0d4c15086cf02161e423abc1d7068a0d4c15085170a12118c32e851b07923d8c395870b0f221a6c0c2855b16d9178e016865b0cae145c2848353068a0a7c23285e28e73196c32b87190dce0e144ba8ec28e1f10ec67d469b8e161e444f443819daa0e02326c7470d3517660dc85d8815f110c1c240a786ba0d7c686402d805a19341a98535014e0d5c10b8211001a00240658345015e0204127879704451bde52881028c9b193405381e1005a0d5c1a9834d043e) (ReplayFast.packedGroup 6 0x10043988f030dee187c51285528c3f0d7c3148d030a5a3e3477440f1896a01fc30280f10a822b4c1af863b0a5634ac314865d0cb234942b5855312721e822a0c02f0a9200c2078c0f10c76077629581dc81e334741af80f11a5614b466c81b90a8103c61af86290cba196469280f10a81077601780310ad607722a0caa11a4912d632b86590a4a12d430e8d08896b12d4249807f0c3e00a42a0852f1f19187e1af8cfa8a831d3c29086f10e6a00b46838cfb19fe10042b58431005e0e542d88540896b342432d802d0cae14942ee85db0862124c03f86590a2e142430f84b5059a1b0c2328509068a06841458353053e32544bd8cad0d8e31724bdc3d302d91b1e0ba8049027a1b1c07646c38a4a1b0c01446a183763bcc77844b58a4a196432b8aca830b0d74337407f96162c2439d865d0cb614241a2802900fe0f4c0d2897b030a12d46528d2f198205d43508a6310ae216455a85b30b623b240764a638ad634a2350c73b005201fc58583d312f62c2425a8ca5030a33040ba8509068a069432b802f00623e3c2a58a2d14c60ebc34b8b0f016112d6585802907a6061439d807f12f62c242848345034a195c25a863b005e00c42a486290a5628b464f8cb9075e05d455986a1161e2a5225acb0b00520f4c0c2873b00fe25ec5848509068a06941e4865d0cb2328465e804902ea14ac69586290062217c55b88610ab612d2589c64d012106160c28a8c9623012478a4a8d89560ed20c2c52516160ebc065818494f72a3453d80e5133d2c3e1a6834505bd2c2e39d834d068a260416f8357069a14bc33f823504412c26584845900512c260648525082a0dcc0044b059e321b6a580c2310022074257dc02d0a510106006820700812bb60068aec95f315f42944af797de1a845ce4af18f42155a371c35706a61b8a577c1f503b12bb610381d095d709e40e04ae98e362ae20a0c0070a220d340a08f5e8e931d241c247578eae0eda2dcc5e90b711cee2be873a95cf1c7c55c4ae5844a06fa571c23d03b12b86024866c95bb03ec0d04adb806e030a369cf810da52a160dd8b2a939b27340718a848e8701143a14ad18ba22b4422c857e8e5301143944ad39a3a18ec68f4ad186a60d1415141db8db63b140ed4acf8ae610ba566c20703d52b0e15e8600958300541bc4abf84d23d3a55ec32f03452aee295842b0746004c1bd4aa18ad61e842aa4a9f8142026c545c267018929be64e8c9b06b529463168f811e95293614781da948b08947874a43858e1b3a51dc1a1014128ae17f826306b527ae6228c4306b50fb600a852f130e09cc1bc83ed1e9d27a6245811e937b09bc7a746eb8dfe1baa4c5c43b0705261e00a852f0ae209cc13781d0930b09f47be49838836124c1ff497588620e524b6c3b906f92596291839292bf0d0410c47b38c4a187417e86368f630c0c31b47ab857a17fa3a0c4170822001c21887408f5314ac214837c8f2b1e5420b47a38c4618dc19e864a8f431dac3a7479d8a560de23cbc429082a1e56003837c8f2715f420c47918e3e0e123c6c3e71e9d1e2e38f83828f0715ac2a24781883a0ff23bec00f007d1de600783a506f51dde1d083928edb07cc0df4765851e3b0a3b1cf0308011d8636b833a8ebf0ee43acc41b06f91d5e24984008eab1c147a547538732106c1bd475187360e0a3a6c20703991d2e38985208e931ccc1fe474784fa08147be47118a5e1c42184c4d3061205c23a1c0a500c51d061bd839907051cfe0fc81be8e730c1c31b472b88360dda394c0a51dbe1a2c031472383e208dc0f541898aea062238cc52f06f91c56297801506f91c4e39a83fc8e2300540ea470f8aea3ca2383c3a500790e7623d839c888f06a422340ef8ca203ba219c47708651aee00786ba82cb003c0b245f58ca617d22f9c6530be505a60d581688c7f193c31f45f18ca617c20dfc1b9037d0e0e1ae8382838306e40e040b7835e02da08cc1ad023104560d68114822f06b408b462d8ca218b236bc7530dad001638380048d6f1c1c35b46ad8e0e1ab2348c7070d211ad63a386b48d571d1c355468f8e8e1a3a342c7470d091c363ca87408e031e5438047058f561c12385c7b30e851bee3be87828d971df436546a98efa1aa237bc78b0ed91a2e3c5868a8de71e843b246838f421a0a378c79d0ec514863af85208a031d5428046e78e9a1402369c74b0a0119c63a4850086771c4419d40058ce2001224bc65109b6181c25b849687fb0d7c1fe440186be10020c5c1a9031502d60d780b483b706ec0ed41d9837607621c2c35d0709063e0d4818e81ef13c407b44418cae1102367c65b187111d60db8474873f06dc1cf41838026060a033c1b500cd08a600a8228815b06bc05646c583721cfa361c02d1f0d1a960088f2a8d3b196479b469b857e3ce2062c1b7018902fe0db80be817b06dc05e40c3836e030a060c1b7018105ae0d9816a82df06cc0b741a5836206920d0c1b1034115be32e856e8adb19742b64123836a048a08ec1b50239047e0da811e8c6f196431b46038cb6180a325c6570c95180632d86008bff196c2ff45fd8cb617f22fdc65b0bf5067e0d8819e834706c40d146498cae1922323c6570c8d191632b86448c87195c32146358cb218d2319c6590c6518c632c863087b706dc1ed4697860a1d422a0c3990a8107fe0ff86758676)) (q (ReplayFast.packedGroup 6 0x39c42b7856b0f06235c49a87670b6a1e2a18ec32503721d740dd8e6901ea0924128c21f047f09ac17c802e81eb06e40dd8e69049202043ae81eb03ce2b4c29a8533051604fc10f8e711cda39d417c865d01be0a5407a8101033200bc325825104de09b42b588af0fce21dc49e880712420ac418e801908e608fc08b823b0df119760b981b90c2638942218a090cb92b6e1ff86ad0e6d2b5e10285230a5a07b46ea8dd30ade0a5c15e856b1bae17a449a4ad383ce2b461908222956b08ac10f475d837606cc0d881b719ba1d743528a51187a305c55a80a5144a316a55acab5037633743ae8a51182e31dc0db81b50f76043c64980c7159700540044ab5837633743ae8a51182e06cc0db86a5187a31dc6558159149e1efc0528c5a94a306dc0da8a50956732a40ac8c7294a300345284a63821e30b2528c2070075293e0db81b1144928ae0ba80a50f85289612480988f431e844b9cc5b036e06cc022818318791e860db81b1013206dc0d8809b043606dc0d881b307921e843528c3d008e32ac0a6815109560f4c063849319f233d464987a7887a3c5a3d0ccc90f4208dc1248cdd0f4e1b6c7628aef19f91e9e1128cdd037e07d467e47a1836e06c404c475d83723322019c35d00651cee1f38abe8dc71c7c3b346d18a6a0e4a1f8c3f10ad91ade278819e8cbb03b41c2865b8d6e1c8232cc47f0c3f13b40374613864a13ac0a481a08ba309b452745bb8172002c2dd857f80f215461828f5e8a83031428fc267043d145e241860089ff13ec27e84ff0c120c4c5284511858e180a284c4ef065a175c32344d98446087c17c826d04691246183863487771244164812286d3124424285de86b71204247810686af069414e824e86a71244301434d89520ed21a2c21f06460882179c4c30992105a143c07d00f209b40614029805228aa142c0290775063601482f2830f00a47aa414180523d62055c0291eb501be014851e805f00a41ad402d850e0d1c142402980521cec67d8029005a00bc29485791a0e00a4016802f0a5215d46818cff0eba00a4016802f0a5215d439d865d0cb6145c288856b0bd210bc5ed403189262822014c03106be00a468487a119c201bc2b98d030c522a1437b8f2d19fe15ac2a98551044a184a037cd09031a341a014c34d068a01bc11182df015600240658cfb0f4201bc014802d03de02ac00481eb16c617441ca83990ae607c41af8acb0a8102ae0378f21043d01be3d0806f0af615cc014814100123424016865b0cb2145c2888353069a3c8400a82810dc610bc0f68ad1072a0d946818629030e02ac5df8587156902ae32e865b0cb202ac2c38bf50a9a2c320c3c65d0cb2187c5a240ab8cba1964583854d17b901be0a0802d06a60d1403782a303da1b8c004406f80521e840a08009049200b41a6834500de088416f80ab0afe11645468365072902ae01481410012004c4b980aa80df00241b48357069a01bc00a823480df01bc0c141418a2e1444284834d068a00c41fb87a70282119c06382df096213620a0c1410f4e00c41af8029005a0d4c1a68345072a0e640c382df018e0a8c0f681f10a8333fc32e86590ad624e454a4187805200b41ca8399072e1e9c01883f7000e09243d0865b0cb214442848353068a08842bf84d9092612c41d780c702860a8c0f681f1030e309c0e28cff0b4e106c1ff8a630e5d13660188221028209243688d090cb20ed45128f7502a2136424a851b8d862ac20a0c7a700620fdc1af80291a1200b432e85170a2214241a98345028212c40a580c708ce0a8c1cb839503da0ebc1cc81f10a82182467f856b11ce2a520c3c51b06ae2b6a0a0c7a700620fdc0038249005200b428d85170a120d5c1a9834d068a061c10d82df0282031c23382a3072a07b40f88ab3005a0fdc284851708ce0e541cc87a10afe0d7c684865d0156181c67f856b12562a520c3c7a1076a00c43d383f70afe092436880291a1219741108ad71eea05440c180ab0c12181c5c98a330ad6061a3d3c7a10ae61e9c565cd090c52340a564c2270bb11e9e3d085730f4e340a512c65d0cb22bda3d3c7a10ae600c41fb865d0cb2145c288842f18f210745128bdc80631e84018857b19f508e60958a388063341c68487a70c7600c431482391a352ade022866c948b2c7458f8607163515162a28a450aa92a6e2f48a9a956b196c32c8bbb17723de45a14ab395b601da54dc56b12692a5677e8a638de61e0a530c9f501c6265251fca3f153604a45c244ad819612b40a74a5d93de29840988a5c945b0b74110497b968615245a747a1805e2bea2a0c541145900ce0dd8443051e00ca3b1ca531592038c4d8473187322ae2373c5e90ad624da363c46105411b0e5cb81291495195e34a808e8c3f2bfc2a68b528b77002c2dd44b59e821b9a22dc45b0ddd03c61af8f0680ff14f40df402f80fe03c411284b50cba19641af8cff0ad600bc49c8b2b0dee3cb42a88613877208841da82cd0926184a017c4b519fe15ac017863b0c52187c2958d2a8c3f15ac01786070a4a00b432d86570bb610c43b1861e83bb08dc10f40f1896a0774078807f80fe33ea078c0f10d8612d41af865d0cb21b1c30385570dee289449c8b2a8d8f149401686570cb6176c21884010e623c0c37b861f0aad1b0e25a8525005a195c32d80f10bb610c41dc83b50926) (ReplayFast.packedGroup 6 0x12ac3d38e6e831706e43584181837237040ba8e4301f203fc736828b0302062c21e84431cde39d4065857b0e59062e1c2865b01d506060dc8dc1030203e407f8e6d051606ec734875d01c6240c1c2871d0dfe062c11b80830fc60fa413a89210ab624a42df832d1cea0a5c017826d043d062e0dc80ff1cda0e1438d843901f237046658cc7037639a43ae80011152023c120824703be00bc43a82b714da097c0c588c505d60b8c448821b11c503e60dc80ff1cda370414581bb1cd21d74000843110e20e1438d871d0872263435986ff0bae0fd411b8241048e077c048808f14da159c13084e3063e0d6c72180f901be03ac0fe82d505ba00bc73b8297160d07f60dc8e4300e606ec734875d03fa00bc14b8e750c7639dc257862115f6134c0a841fd8372332c66382e1068e0a8c2e6818b10da21ec16782b50ea9062e0dc81bb00320ac433a81fc81f306e47218ccb198e06ec734875d1c4a062c14a80f90daa1b5c017870505c20b54167833b10da0ac4400435b800206e46e080ff1cda10c443883850e3610e41fa823701220d6c0ba8e2487eb06e407f8e6d086221c41c2871d0dfe175c1fa84ed1e060f5c11183e3043e0c841da82f90926100473784ab0e4d0fd60dc8dc100e6212c453891301060fd43ee45d788620a2c0dc86390bae16fc73a4871837203fc73686b1879637021adc431037203fc736828b037639a414e8e750d6221c41e483850e3a1bfc2df825106b5237e07a81ea90e306e473681b91b8201cc1e58385114e212c38e80830dfe1f742df83f58ab624241fa827584ea3d3a358c1b9037639a414e8e75052a0a6421880ff1cda37041458ccb198e1d7400082370482077c01782e107960e1453685bd0e3610e44c68091011e1bbc0bd82611cee0b5c12888df10e20b44159875484a313b41eb851507c60d3423140ff8372370414581bb1cd21d74128843115fe03fc7218101046e2c241e483cd161e1ac47128b0b07820ed2358c00102ea03b404884390d612c3e0dc875d037639a457f8b09079a10c42498b0f0e5e1004737844b093601ba587c1b90eba06ec7348aff16120f341e48101046e03fc72180010d2a0b240488e7702ea127c7128b0b88a601ba584cb09076d03fe21881b901fe124c5858401095639ba586c63b0b7d2c2e39786cd037203fc2578e7715fe06ec734875d020208dc2508b0907920f34377806f08a239d2584c3b30da21dee240828481ff06e457f8073037639a43ae877b1cee029c16e8241048e08840a88155060a03fc065802f052e192c233850d15f51dee0dc8aff00e606ec734875d0ef614341da810109a209041238151029e0b5407f80cb005e0a5c233477b95fe10c414581b9037639a43ae83b7079a04041e4806f046e114473a863b0dde16fc37f877a960f18ec73a4aff89ca13b41db4afb85ba188431282210aea1ce2128c1b904a206ec734853507a20e5a57bc2d704411be6495893d0c1a239a01cc1f1073206e40868039004e350a128c6f9037206ec7348535072e0e541f2875d020208dc120824715ee050403784a1093e390c73b8649074a06e46e08073037639a46a180c3030635fc05287c30fe605d431d825095ef06e40dd8e690a6a0e5c1e4839507ca0e646e08001074e123c738856d1a863d243bf87750c9a1bc4047856b0f06282600c8806920f1f1c29d87ea8df306e40dd8e690a6a0e5c1ca83e50eba1a662f283b48cbb3d2473845e587820e8c03742c9837206ec73480010d2a1b3404886ef02ea094673a829d1c49040629a81008293087c19082b9047d04060f582b904460c8407ac251044501ce0dc81bb1cd203d4164810100e6052473683578a6a0e5a039c357092613d40394101865604041a9c4f1034905261a9814911be0d5c24982c9065606e40dd8e6901ea17940d181a5018e0a740808e750c96240c21d89131cde18343c98e768bcb0d4c0a488df06ae124c0dc84f109ee240c489860d1cee18942be85791cde10ec73a435b8c7639da1abc35306ae01cc27a890686af00040dc80f51b8205cc1a98149044608dc048864d0efe06ec734824105920cac27581a306ae12bc73a86ef1ced0d4e0dc875d037639a407a8dc107920f2c73683b707661b4429a84eb050a12041cb42c983721d740dd8e6901ea370437c865d1412091c55e81a5018e0b241e483cb076639b4368835b05090b260dc81bb1cd203d437c8a09048e2af432e81731b82124c11b84af0c9239dc2558e6f034a031c00080910d321934781877f08021bbc2188e75020e14cc2f285df0ae60b241a94a098292088a32ec6f900e705240dc80f51b8205cc0dd8e690002088411183b5076e089411b8247157a0ee41e48091034a031c349800902a61a1c039815700ca35fa0a4c1b90eba06ec73480f51b8205cc00083250cba1be40d181a50292051416a82dd1cee0ed41db83e307920f5c29a81ef03da08dc1208091005e1934162877f020e1bbc2308e748ecf18ec489465d83721d740dd8e6901ea197437c8241064a2af40d282d5052a00ba32ec21f0cba1be627a84eb076d197617c832503721d740dd8e6901ea068c0d280a7052a0a7473b8649005e39d4137863b127a0c762b58e7081eb06e40dd8e69027e06e40dd8e6901ea07c4124831d069e082416382b91ce2350c0f785350a6639b473a839b0372))) (q (q (ReplayFast.packedGroup 6 0x197600a80388cb702941e58d4a8acf003410385668c2b14bc01c45d78e2e1bc43c145b3899201ba2b3c1d105fe074a2a3c2fd0441134e0ea835b85ee0882148caed040e096e29181ec80e701cc47a88890a9623ea128c22f0d4a004418081d483c700343a640ab83763a2431d8e8680e701cc2a68549113101ce449854f127100e63ae81b9000206ec73480ab007214cc09d8dc103de07b411b8241048e0d6c0398d43041200bc73881e31afe09447a4856b0ade1dfc3ba864d0ed6023c2aa8057044a20c417d822084a306e40f18d7f037639a401c8533015607b40398d431ce207bc120875d048e0824017835b046e04ec6e080011e9215ac2b7877f0c9a023c02d805911260c1441841e3837206ec73480ab007214cc0f782410eba091c0f680731a8608240178233001639c41ad8237027637040008f490efe1934047822101460bec03b407380e61dd40f14073837206ec73480ab007214cc0f681f100e61bc43c18e7083c706e40dd8e69015600e429981ef06b608dc32e4073802e06e40dd8e69007214cc05581ed03e207bc1ad8241046e04ec6e0807300020e640f18251000e004c6bf80bd014a1f0c3ea808f0d261a04010810d01c2040c7124251837206ec73480ab007214cc0f7835b048208dc0f6800906f20ddc29280f9083617847388431080a3d2473787130efd078e1dc83c3002e06e40dd8e69015600e429981ef03da07c41ad8241046e04ec6e085af00e6332c66380011afe02f405287c30faa023c18b86930c9a1a04343877f0042018c030856501c20aa412d82f101ff0a4438086f481f30b1c10c403981f206e40dd8e69048e03fc01c809189e6192a01cc251037239d4055803901220b3c2d985b111a9024607c80ff0e7606e473882511cea02ac0dd8e69012223540f18e6d0a6a0e5452181ec812306e473a85b70ad6248201cc25101f20d6c04881b9037639a411b8e75015601cc46e856712521dfc0f180e70d0a39b47128535072a042401c81ec859f236449285b71285094607f80f9037206ec73482471cea02ac276864b04a214d41678e710e760fd62b5831d91ae24f42d9893484a310c407c835b037206ec7348249046e39d47368251070a279c73b40ff81f20d6c0dc82371cea03fc73681e3063a29b207fc0f906b602ac46881b9037639a41238e750a6a07b41cb8aff0c96244c2d980ff12190d6e0dc81bb1cd209246e0875d07920f2c73682eb8a6a0e5c57f8b08812301cc0558845037206ec73480f90492370411b8e750002212c048864d0efe159c37785b30b6e39dc42d885104a214d4167c1ed01ff0b1c28b40f9837239d407c81b9037639a4055818b1cda078c07f83850e363cb4039875d03ce088c10f80f5059a0b6419382db1c8639dc31d88630c2a124c09583b50d2e20ea07cc1b91cea06ec73480ab031639b40f180ff01f1078e0558073037210c4221843b1c4a1e9473740ff837206ec73480ab031639b403983c902da1ac207cc1b9037639a4055818b1cda0e1438e8f0301f239bc07f83fc81f302ac03981b9037639a407c80c903ce0b1408140f9837206ec73480ab1cea0b246a181e301f10b2610481e683c706e47128e711cea005c21484231ce617ec6fb811d0bd2043c405418b8a6a07ba07fc1b91cea106c07cc0ab037206ec73481e703de07c416382bf0412148c29385351ce216a46a18e6d1ce60e6c1c285e90dc6151a055c073037206ec734875d051602ac12480a1144a0f2407c8e6f0316148c29385350a6603fc7388e6d1cea0adc15e843b070a16f438e85e91e0639cc1fe841b0b51062e0c581b9015606ec73482490eba07ac15c80f4831706e40dd8e69031602aa07cc1b90eba06ec73480ab049204043ae81b9037639a4055824901f20a6c299829711bd03e60dc8e6d0eba06ec73480ab00e609245128e7501f203fc0f580f503170c8409f418189ce13b420c40ff83c6087c12f8ad304da00ba07cc073037206ec73480ab049202841e4828b05720adc14a82bd03d638942918527088639c42de85e91ce610a42d440ab837203fc7368dc1079606ec73481811c4a0a7473a829901f202ac481843b1cde062c0dc8e751cee19143b3418b81920b5a055c1b901fe39b46e083cb037639a40c08e25053a39d414a80f9051601cc0c58e6f087621441c28f170e3a124c37f83b50b7e0f8c31c863b07ae39dc2818afb1c8604ac099882911c61a5c0558241043d062e0dc81bb1cd20604712829d052a0a6407c80730eba03240c5825f046e0b241108305029a390c16782d789521e4a167c1b91cea01cc73b86450c76218c41d812911d90b261a481b901fe39b46e083cb037639a40c08e25053a39d414a829900e60b3416a80ab05ae390c73b8645059218ec3cf8863107604ac30a425f84460be410f418b805e090411180f503d6149c35187270831060607c81b901fe39b403981bb1cd21d740c08851088639d414d8533052e062c017824111bd07f6120826f043d062e0dc8e6d1b820f2c039884b037239b4428843d1cde37040c58e4303fa0b3416b82fd05f239dc42f825f0c0e218c13ac4f30c91097e0ee8b1083fb01cc0dc822104660c146bf881302b237da0c5c07301960b5412f814c830306e407f8e6d1b8205d4721818b03fa060212fc305044107f60dc82d500e6088418281510926) (ReplayFast.packedGroup 6 0x9546aa42918152073c123824100721d7410284d283c70ccc27b81a2839f01cc11140ab81561be40e6c4c50c690226052865b1a9e15ac484407381521d740448241048e092410d84d3015200e410281cf03c60f6c05e80c30022143c1f78747039a1ec403941e383c60adc14841cf807202a40e78205054e003401d42a7807202a410282a70a5e2c0212bc2571ba50a9e01c80a9039e197435880a900720814291852d15ae07b42b782bd052e0a540e3825703d20294483825484af095c71741cf840a0b0415d825b039d095e6a780a50f76043c70442558fce282443b41e99aa62a6c6a84089807202a4044820503ce07ac15b8523039300540e941c79a6235d46b88d930ad6043c403416f814a1eec3eb801f0f8d022610f80a900721d74117822b005e0c840f3875d007208bc115802f06420b6c19282d9064e07a411880a9040e07240e281c70cea149c29980090ade02240b78a25018a0fa40b6416f9ba60fd46eb40898ade02a40c5875d005e0c2c04080bd01120aac281850709aa141427684e70c6a05bc1d6825704aa020c45b88bb1142227c45988af115222b415382ef04c2039c2234255907e215c424885108de0952155c0a90316020404483d70a1e14541f183e50c6a05bc1da85a509621034064825702420c5415586010bfa020c2c2885e8113022442586ef0f85022634287cd01121f72342c0830dde229a33ac0a90eba00e4117822b005e0c840f745fd90861ffc3e885fd117d18063f5885b11b2202c2fec08301c236da18acd511b2a37547188a2b1ca50aae45b88a1107e227c3fd88b301c21614718425584aa06bc1f082ab0ab6251a155c31505560bd4177881c862b12fc25b882c8557195430d82a70ab62372153c2a70556232212bc7e70f9a1f543df87d70fde1fac3f1825703560bd429c831483d302a401c822f03d207240e285fd0a5219d430085730c0519d62c580388bfb149c29986010bfa143424486350b5507a6054803903d214cc2c586008c170884111822f045616d6123802e815300e43ae80a907721a621a2c231068915761f3856c886b0c743244345843e08841a2868487f3133c21a42cf84ce025406040ab91ce24f43048938815300e43ae852f002a1a641de83c107860fe424c822f045602a41db86a3059e02ac18ec331064e088a055c0390eba12641158699077a14bc00a83c3045e0edc1e086a3059e3d3c18e821b05b602ac489893d0aba22ea18ec1bb007214bc00a875d0d320ef41e18499045e08ac1db83c10d460b3c2208e8704460cbc1258dcb08ea0c74055891310c602143f9431d837600e43ae849904561a641de8f4f07821294037858b0dae0c722c5c48d091208a2220c32915a10b3e0dd8e871b1200e43ae802f0c16074c13e82b705863a1434e86d50882162c1678e49095e19d449385b511b5182e0dd8e87058e0ae47418f4f08820fd2054c03903761d7424c822f044a1a641fc8e87078636241e083bd002a14bc1d787670152182c11186890d1b0cc404846898c4219c631285750c6d182e0dd8039045608bc3ae82db05ba00bc72486970b16074c16382b91d063d3c2b58921126a16d446b458b83760adc1618dfd02b2207c41485b51069126600a852f0dc502a60dd875d00721a641e084351d120f241fc8e87077a02a4344868d0d1e3b3478187710aae18a4742874d04520e6455c8e7f07a2179221ac4910a8e18d2054c00103761d7401c869907863624032806307820ef43b383af07f23a1c66d8cdf0b1601bc38484d507a20f5427a80ab1cfe372c4a38863126624a421a80a9097e04ac21d86710e1612622c5c1bb1d121d7401c869907820ef43b383f91d0e182c114841b0856162c742460b83763a243ae80390d320ebc74189870ad6182a2c5c6290aae249c3b786fb0b1616d42d888db128e1d56279832d0c8d1d3620d81bb0eba00e434c83c1077a10a42158e8100de0ff41e8843b1cfd182e49589390c0e182c49e88e709e60c9c32346998e9a0eca1fcc0390eba0fe41d983b7077a0f0434c86a389ca01bc240847f04511a660dd8039002a00241fc83b3078219fc1de856d1d0615ac3aa8e270eba1a6473f852f0d462484294843d0af63a021fcc1bb0eba00e434c8e7f002a00243a683bd07821d9c35183f88ecf0634276822908fe01ba3a6c0150a5e1c641da8ac1090e139c26083e500dd1a8e0dd8e83077a0f041e1856d1b1215ac49087551c4e10f474086a30e991d560dd8d89018e1d36724816b1bfa056441843f983761d7401c86991cfe0054004852f0a523cec2b9857b1d123a1474083f904522b0426483af0c6218a44938931087a1254396ce27018e39221fcc1bb1d0a3a241e4803907322ae438e8f030e5a0d841e083af0c6218a4493891b07f224c2396c0150e32260c1da4699802a14bc298871b07a20f343968395030e1a62396c52f070e114411485b315811c6e1d983b707260e5c389c4e50ef51c161f780c489a7134c01747018ad61552278c4f115791bbe0438085107d1b5e2b58e828d0b00441188b010d0a1b5c0ea46d38da618b2371c221043e07440ea86b105ee1b8a36bc2f70dad15162b5854482a70b740a946e386461b5e132802e8dab13440b846b183aa0afc0e846918aaa1a443b946858462004458082bf03a919d63148e8889a700e4117861509a6)) (q (ReplayFast.packedGroup 6 0xd2c2898355140225741888501149618dc2c081c50b32165c5108a4105c60ab4069847717fa0aac50781ff148e098437a823b0dfa046413d8017037a0862155c01904ba0aac08c41c58a260d2c0d98501149618d431b85750362280418884b50a3a0d545248f4f148e19c432982e505c6286c510859f0a520714507853b19f907161a88355038a08440f082228ca706cc0db895d04c211f415a86530b02142c0d383430bc61e6c3d246718366140452585130696170633886348a0306c40d98a01062212d417485c114920ad43b08651036606dc4ae81a70a3a0d547a78a4704c2178c19d80b31f32189c28086208c5715e4311450183660d5428e8f4f148e1ebc3cd81b712ba0f8423e82b50ca220bc0d88a0101fe1d740d3862b0c5a14042c1858502fa05e436080ad022a1ab4775462b88fa142c1a1862b0f4b096c2d7864a8ec303fc0d9851d06aa1d822e0c627036603fc28e83550b8218843b0cf4f1a4e15ac52345c18c4e146428583510686170432385ff0aea188a2e0c627036206cc50084b501fe06d42e085c90b8e28a408480e10c46328a07fc50b0686181432480fe8c1b06c40d98a91025628da2f9c1b1036606d44cb812b133d156e05681590229146e09484bf156112d60d881b3036a26a409489988473194c15a847d096a17ca0ffc51d06aa3d3a07fc5130696181431a81b1036602c428d82390a3a0d547a78b930ab62914289834b0c0a18d428d82390a3a0d547a78b93036e25f4130855b0c7606c454781b314662e5c17a84e3063e06d44ea864f034e0d0c306824f03ae07fc56a81df16b6038415480fe83ff098400c82b10ad607fa306c1b712fa14741aa8f4f172609840d98a3305ea06d44ea81b1151e23943ae81a701020924306856b0d8219cc7618cea8c1b03841548761031d146e0d881b30c1a182428d4239836206cc303823915250c560db81b306960d5418a82348f3f0f0c009867f076a061c1bc479389520d3420884c90ef7095403743318662093c299864a8eeb098c11a4551898e15423b9c6c902711dc612481ea8edf01d436a474d84da0312399c04900091cc6215842d00dd1cbe0dd80048e330e541f283968e1706e4290427f85fe09fa37cc3b507c60eda377c00f06ed1b8e37986da8dbf0e941ca46d7800e3db2363c24b048600ba32cc3c307610bce1f1857d05e615f43c98659082d1a5e35486de8d1f0c1c26584cf06fa1c5456c4685867a0b6c18e868887eb2cac4c68f4880a301441fb85190a26124c1fa83c9075e1a14347841b0d2e0ffc3978ecd085e14ac39883788d1f0fd434283c900a2124c34783f5075e1c540db81b303061a141bf85190a3a0ddc1d6839f06a206dc0d883550bfa289410846b1844e06fa34bc49300a20fd434283c90d1f001c0d881b51e2e10c421e810519250fee1c2873307f51a1667a83f5075e07a44b9467786a206c41a181b502061b1c08246758cea01140248c348ceb30a40238c568cbb010c32dc03d001a084230ac1b1036a2db455380e113b518060d881b516e62aac07089dc8b7b06c40da89a501ca2a721fac1b70366060c1fa4447836206d4063829d02050fd62b8839f987a011462d405187b614640db81b10a3a16f41cf8045088e134c30083ad07ea185402883af0135185630a84ab19660e6c60843f587ea342a028c1b7036601444bf804d1479185660e839b1a3118060db81b10b7a0f6c1cf8045088e2894269835106aa06d42fe8099013607c4108823707920ebc0068009007a0e6438c84071a16339c0ec8f11157116f61ed8351036e06c41aa81b50092011c61484d3144a310461d85710792026411b85bd0bfa07c410881d9001a1bb401e871f0e6117f60db81b5001e00ea2dec04718763104623851906a206c40d9851d06aa300410b83ad03ee0e6c506812714a915c60db81b10135134e0db81b108df0f4c04d444798c212ac62b43f5895632ba1edc1b70366060a1cfc35106960d541a189eb095630d218ac01300f10c2e0d881b5019219da177c57b0a510b3e3148af0855708ec37a42a7836206d452a80e1136501560db81b5158e271c00c897680a306dc0d9805100aa256a14cc2bb03d90a561f482ce822f0afc15b81ec816b0ad423e81171f5202d2148c48108c5020e041831b031d09a615c826503be085a12dc2b50be1095e27b81a484ab121c23f839483d30f4c1d941cf870e1d9c56084c904510726134873b0ae21b420e3c5331e7505be340802481570a640f740a9887a0ff2044c5e70b7901ce29781d280732c4c3bf4001815200e403982910eba182c30a800105820722000c0a9052202ac0f685350a6602242b580a9039e0904124803900e6088411882910eba182c02080bd046e00046c98dd31a9e3a44052816f0796023c1cc843915d1022605481cf0482092401c8073044208c4148875d0c16010405e856f048e08dc46b87e704aa34d46988d531a96196c0448a6d012216dc49e40ab8152073c1208249007201cc110823105221d743058041017a15bc12381e5052e0a5415e81c70ad609540f4870f0c8a02aa0e3c03900e6088411880a9039e090412482910eba182c020856f017a095c0e340ab8152073c1208249007201cc110823105221d743058041017a15bc11780aa8083003402082c10576096c0e9404180760e7c02040ab8156) (ReplayFast.packedGroup 6 0xd0c040823d049e27c207fc5330a51024631186210af2024205ac0e301c225e2059c6cd0ac5012e0d881b302a2012c65540b18c7618a44a440ad8ad62b7a041c1b1036a26b454480e51551012e0d881b30096020c099813103fe280c0da898f0a160d0c05880ad0c96174c2ea810913fe27d4072856b193502b60d9804b010604cc0d8813103fe280c07f834b0a261a2405640b18366012c0418133036204c40ff8a0301fe0d2c28980b10c6e02cc289834b0c6e08ea058c0b50366012c0418133036e06c4098895503fe280c1f082610caa06d44c780ff034e160408a8a07096e0ba431687ad0cf611dc239847d13fa27fc502859b025a27cc05882ad09fd0456289834b0c6a02d40d9804b010604cc0d8813103fe280c34481b30362144c1a586350aea06dc4aa83e1036a263c28581a70686192c2d7852908f216544fe8a05096615ac11c40b58096020c09981b3036204c40da898f0a160d2c289834309ae136c4ff80b10c9619242e785d30a52188c31b859d0b3e27f44f980d318ed020e02581b10366020c4fb812f108e1d7433740838106144c1a585c10366012c09581ff146a020c07f80b38c4202b62b58d26810706cc025812b0a3a0d540418f4f1469020e025812b036602b450e81b712b213742f9850b0696144c1a1864b0c9202d42d785790c1a11f408a84b7147218dc2c080b304b6174c2ea878f1462289c7c880e7010502b6056804b09ba04ac2f9850b03660d2c28983550686192c32485af0af202d4306847d022a12dc51c86370b0202cc12d85d3066217543c78a310102289c7c880e7031d045602585f308fa0ad40db81b3025625641f0865509ba069c1a585130cf61e642f88581016f18dc31140b5868606cc09585f306a206c41a58355036a0b940968a27021203842b58a6e816706cc1a58513096e12cc51c8a2f08f218da056c1b70366012c09589590be606c419b831f02f605dc18d83170162287451381ff05ca28d430683e1016a00641718a0a8097012c28e8355025206d402589d5016e2e5423e82b502d206cc51981b712fa06c45478351034e0d5413083e1016602b417682f102b6057c5a08b031f56005c00c8f4715a902ce0da89d5036e25f40d88a8f02f605dc18d8317016a2c6c5ad8017003209a456a40ad82f20f84130861b067605740b080b31f3202b40ba811482f309840bf817d02f20cec0598f990ab502de0b4804b036a27540d981b712fa06c454780ff0a32071405b82b105520ab456a8b5b168207fc1728b9301620f842718511036a27540d98a3303622a3c0d385810b3616645c586c3097611dc3694169809614741aa865502533d3c5c940b78096072c0e280b7036a27540d98a33036e25f40d88a8f01fe14641a881a706763d2c7cc8f8102d22b5400c8433171604a430141698096072c0e280b7036e25f407f81ff02d20f845c941cb83622a3c0d9831f062e02c41728b5a838b06cc0258a3303622a3c1a5851305da0bd45a083110d8505a60da89d5036628cc0d88a8f0a32069c19d8f4b1f323e042888129171612ec23b80d10c3605e408a41298b02165c36184bf0c5902de0db897d04c207fc5c9404b81fe06dc0d881a7036612d40e2812905ce25ac02584f909fa13ec23b847308fa2a8c5528aaf016e04b405881690396178c13081fa839714640d882b1055a296453a859b0a2105a628c835103621ee43d7863f0b5e17fc2c08597052504b628583430b8e192a05bc1b103660c341898a8305ca02c2025c1b1038a04a40db896b05ce12d41a881a703660d2c0968a59003209741588169016207fc556865507c208041868a8305ca2abc29d804b1f5602dc067869f14ea3d0433385f50396160433c404b8562097400c81b103660d2c1aa804b00ae056452e8119046a1afc0de825303950806158825d00320cec15580b304f505a625a82b1036e06c4094896b04ba006417381a70a3a0d54327831305560cec0ac80b3016e0f840b4412d8362071409481b712d612d407f81a703660d2c2898201025a0cd415482b5055a2a0c5578a7503fe2ab41f082e501620c3c2d785cd154a137c31f87b70cf6146c188c5990c6d0c3e0d881b302520b9405881b712d60f841738519034e0ce43d5851b156218842c08d2d0c5a1eb431e867a85cb142c1a185c90c9504b60e28129036206cc096830f061a0c4c5358a8301620b8e171823b8a160d0c11d42e383be142c1a8834b0a260d541a186350c6e084432585d50e1d08ee325862b0c9104b60e28129036e06c44b5851d06aa04b41308168825b0714094820103620b9c07f8519034e178c3d7812d14ea08ec55785110b02166428d82938c5a2ac211dc1c5025206c40968a75096a069c10082e703fe2ab42f1873d0f5e0d2c28982930c6e16042d08aa309760b8a096c1a7038a04a410082e70dea08ec25a80cf025a0462171c0d108410a4e0e282e7025203fc0d881b30a362ac431685850a96160453a869b14b909ee0ac80b6840306c432a81fb83fe2ab2096c1b1038a04a428e8355025a19540b4cf4f155904b60e281b1025221543ae84b5036e25ac09680050e6e006c54c80cf05ce069c0d985e30dea0cec39e823b03f604541498a3f02d20d84551416985261d740db81b1097608040b48729189e11bc20f8c7b087a10020e2c4b506a206dc0d881a70366))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38c22f1c5ad025e0aa42dd804703720d742f8866d0cf116ee71680c71c9d16b6154812f00460fee6c880c91ae90aa615481b906ba008c09780df0b5a0fec06585bb0c3e011c32f8ee70cc21b3433685ed0a46089c2e481bf1bfa18340f885e303d5187e0dc81bd1be209e411385c90d4e1b6c0228ec50c3e1a3c6dd45bb87f6032c154852b0ca6394a1fdc35d004604bc15485f10b7606e41fd8e4e8b7706e40de85bb076a188c11383b9059e3a7a2f8c12f0a563a6a2d6c1b90a563a640658e511c123a8413c867a8553037c0dc81bd025e008c1ae82a90ce2364c3108d7104f216b46b485f103ea2bac36d8ec50d1f2bbc11b821f04be136411a8099013a0d04344c4f5034119ee02382270d4d19e637085c91c0d19c66bd82a981963642097c12f0046199c154852f0ca60cda333c52f1afd18862958d94825f0aa4011812f0cce0d7401182a9025e14ac31082791591188632986208ccf00046f680c707f637c2097c52b00020d746ba8d95018e35c46bd82790e16107407886ab025d194e023863d80020612315c0451b7101fe113807e8c47149451682dd014e12bc3ba83070c45188671880c71ca5187e72481491b7518366d881491bf917c66c481491ad1172611386c4838b09c40e243fb808e0612040c49306da0ed2035c26b0469008e29783c30b92008c04085f101960fec03545bb8296381c737822104f216ea2f8c67f07860ed4273852f004602041bf85f107ad008e1bf83c3004517fe25483b68b5b16b4024817507923b7c35383b70d9208942498221059a04f22fac4af076d16b602485ac83b7076c0e045ad8d4e0cc42d645f381963a622f8c00702f117be1ae8ae0825f0374097866c8bdb07d437086ed0bcb06fc1988aee8bc708dc1e58f488bb307bc15c81ea8b430d74399457f86ba000419dc0490cdd0aa621e800106ba0cea08cc29703dd03a607480ed055204622b1c00509bb1c8439b8338866f0cdc721443383ba023a0a4ca4f0a46092409d8771029204fa19bc0c71c490a1e1248130804714ac011416983d607bc15c82188127000478040259ce207dc73440238afe0a1c19b843301260ecc1e483b5000e158c064840702d2028c04a802307320dda011c52315721c5c3408ee7004a008c26e81f103f207ac701810f1c51158e2d08e9881270ed41d983c90002001c0b480930ac6101c1ae85ef06ed158e2b18e7c88670ecc1e7816901763d3c6a8802d076a350c6a68d4f1a760d3413c84331aaa18a42b58b528baf0d74290c0010a41173e1e48ab90b9b3b341ae85c180023bf22d0c39b03f2175c55c457f87660f241ae80010bda0ed42498001073203c4003872a89bb001c0f9876d0afe0092268c4dd0aa90a1e2958337078601ae00383b5076605a41f480c3050e0d240a1806a82d3001c0b484c780f601e418284d0866f131c19b80b902ed150613c841d0b41051e1d7814701350cde26380cb018e0cdc2108541000e0f0c1da81430b81131e26380070cfe0f0c1da84e70b920fec0bc83d687f719fc1e183b509ce001c1fd45c9800e0c5427f45c78c522d421fdc49b080e0fec03783ab0ddd170603e85bb844a1762263c3c30172001c1da84c70b7516d60bc83b5094a0f5a2d0c0db0d2e2baa08fc11f007d056e2b2815b15dd167e08789b68b3b07d40fc8d48898f131c03c45998d3a188a03fc07f0aa9165621e83848aff0894051807a8ac70d7477e83f51d9a08dc55c8099073602e46a2455b81360cbc0d04557887a0e0a2a0c35d06be376a19bcdc71b8a370c6d78db5078610f420e833689a33d7c03a84d080d73d7c03584d1898e0ed203bc07700f613447af451b845a0882288c459072914061db83b309ca130c25844ff836606dc03b44fd8df6163227dc0010e9d05f615b817c89f30bfc1ad44e38386155c26ec6f70db90d661ac8ab8877f1c841c14311877e0c421fdc3bf07660fa41fd44d7867a0d241a382a3043207b2265c5250a46112c12a8414897f099410c44b5876e1be430f4209805e0a5c10481ec89672cf453880e3137d1246275819e88fb11f453980e1138111f607380e5133911e619781a488ef099c061442188423752219c4c50c61108613c8db0883f06e4360866b03e61db4198866487f715fc03d43a1893e0ed21cec4c109920ed2013c10d004d0cee77485211e061c7c19cc38507921d5a19bc3b50766124c1e483fa866b07cc3b681d9066308940ee42f389520d3417983b686371304037431785ba1892189c23315ed0c461e2806e861f12c4025430d8e260eda178c4a9069a0f143d942e986be1d2a172c1ad073901061038040839f14bc0e742e38742179215ac1b91dd10ac60dc866c82f30f8c0bc41618aee0582156c35d0e5d0aae295868e8527091c569427b8e9a1502080c1010315096e1208ab4842b14ac3cb40af86ba02ba109c215069e084a12bc0c91d95094e182876e84770ccc12b42398a6a0e52100c4cf092107fe2978ac083f707b40f78205040616d20e5c009007a031c08fc2c5023d07161f480c0831f0c1c265863482ff14d4294417d85ee0a220bcc50f0a2a0f941bc83770a5610ba0bbc3c302d3060c0a183b482c310a420a800706f5057e20e80f082bb110c1c1415b931a1ba2098c533053a07ba096c2730f1904ae29183bd06f204a61f283b2822b075c0d881b306aa) (ReplayFast.packedGroup 6 0x6cc0db8183187a014421b481d861633d41568c170f430e6c67e467786de002221bc83f008e32aa1cfc1b1036a0412198c4d312e50c2e1858cf9036a06c419881050862002433b83c9055a305c2698c5b06be06dc0d98183002a30f41cf80a50cc2204c34a8493011e0ed411b8437043d0cc633b83c9055a305c2698c5b061633e41af81b70366031c63b8cab0092198432f81830d2a1a1c61e80a502b2023c02fc33100bd19de1568c1709a6316c1858cf906be06dc0d983b7076601441dc8183187a029433b80c718ee197c655868702b2018233bc3b3001219dc1b286d0855b0ab410f82370a32142c0db81b1036606d40c18707001e30f467a80090076031c06481f119560c3c02387a119ba20740ef884a8f430d7442881d8855b06dc0da87a110b633240068a51108600ec66e839903e233f43838cf5055a1da43c1485b86960d540de8437046a06dc0d9800b00f1045608a8857995e215663d815918811f5e42a87d719d521560f981f719a1214633686ec8fff06dc0d887fe90270d7c40984009097118c08448499426264c0698a16908f3c3436487ea908b14641a8851d06aa0eb410b8054908706dc0da803c907f06c40d9814e90770d741df483587961c92418c36f082d20b60478f3303b1111e223881d061d20a679d830e903f011c337481d836206d414e81030046071a08acce30a1606dc0d9851d06aa0d0c62f83d7049e08f408a8957010a287a409c0050e6d0c3e285830e877f00141df480b836206d440589c71342039c4eb480b90162d740718a7c901703940708a96900f273c4e485b113a500ce67a80331a0920061478d048e432ae400287208fff2c544b8808514cd16f60ba81b10b7a2a0221bc34b06aa10da000c001156d1ee600087b8870300041c0469780021a5a076c00101d91a9e00086a68bdf00042f745a1800216820afc00102bd0b3e00082ce8ff7000457840f1800203c21fac00107e91fce0008a9488b7000422d47ef80022a822afc0010abd198600086608cbf000432f47eb80023b7a334c0010cd11b0600086c08fcf000477447e380022caa392c0010e491d6e000875a81fb000407e47dd987a31dc76c8caa8e53000462c8729187504f6000813c8faf07e40fb8cc28fab0004394466d800219b23e8c493059a012a217c26b042d019e162806684db1324217420b8a5e0054105826d00851f360f6826503dd1f1e1f2818d070e0eb4295800f1e9918b61958107033d137e26f86090c7e3d74316479d8f3a10ba3e1c5770b551efe29781d08f770a7c08c82a2843b08c410e426d84da0742180c30102e112ce15d84b28f730d7c33647b7883a2b6c77547af853a07b2259c4851f2d11f623e84b28ef71dec1eb4073802a01ca3c9c39d0f2512c67a684b08f5b12c426183b28d130264344809c8f4f13347af47a58aee105a3cdc48d0bf51e662bb842908291e5e29383b5082e1064264879388fe12d21c0c39b07011306260847f09ca01ba3c6c78d06f51c2637c8709076d1e3e38983c1031a0eda3c6c37d0e26105a2d9c37b06f211fc2d9476f87860de23b0c4f507ad0c5e18b85f48cf30fcc3a641b9837219e2104c53304110fae1f283ea85e315f41784041869e010234ec5310d39058629581608e0f003c38342158aee08523a7c6a901b104662998249149e04643a7475d8a6214a21a2c01106891d5e1e483b08e9f1dc4124875701e91d167a4874515711d261e487488acf159c528820715da08ac3a745638002158a174c00105d11d5e14d824d03dd1d3e149802e8e9710ec1fe40ff8ae603fa322c31d0c890c5e18b80a68bcb3b1477385e48c1f18ec307473d84e2030a399c4ef0c851cbe08780ea861f0d0c289834b05be0c3a268c4d1037d145e15e85168ce719cc33585e48d672b9410e40ed809205d40768668827b01240ba813d0cd10cb619685da81db1acc076450f8dfe2c321f5c50f0a0e0fac25883b08e570b7c025411794a2045a186c4d307a60c340f446fd9b761bf472a4717808e35a22d2c23103a9063e2d4818f0b49045e2b38acd040e2bb40f681d304c60ca408b802e8e1f045c01444ff864e192a1a2c345046213fa19dca4f04920402161c5ab0b460b0c28b41bb83760cea385c39d08211bf611e87648deb37bc0648e108d8706e40fa86c28dd3008c73646cd9ba2032c6dd40db821e036a317c62f0c391b0e7698ae28d7f148c1cb87190a4a0f443c941cb839600fa002c001000919be000866e8d5b12bc1da4209848208222f2c1f50bc90c5e34684af062d082612382088d3f148c34d4555877235a41138554807300e47a4423b8476054209ec6cb02791a7622883a707291a6e1e984d30e351a5e21f82e88ce3148c338432d8bc20cb413a468f875e1b4438983568cf711441ca4679844e1ca2338c39d0ef5199e73780c91c49188e71880c91d350aa629282a88c43043401e45f38be639422ddc5bb01960324710461f9c5e18360638e5082b715ac0ad45f18e6a1c2a2f1c5250f6516b66f580c91c0112462d680c91c450aa6248819d047618920fec1fd0add04be38f85568047008c154812f019618f433380470a5e390a097c52f025d156e2ad809c830b06ec0c2412f855204bc73745ad9c7e031c73142a98b5a178c06482a9019638840238ded03720d7433686e10b92178c06482a90a56)) (q (ReplayFast.packedGroup 6 0xf242ff84dd18c104e66268c69190e056409b40ad8afa104202ac043195e215c09b8c5e808704e400a801306860ab4088835105460d2c02182df04461dd41104043802a06d40db870706a20d54056804306d6086402a81ed0c2a103a09cc34b068604e402582df036a06dc38382ad02220d4415183550bb614bc18582170a6a062c02a83970e7616542b58cfc861714bc0198343055a0d4415181d10436062c05681890615176e1a1834b00960b7c05681b5036e1c1c1a8835504320d2c1a1804b05be00cc1568111054606240f6830b8616316a207c5db0c0104e609c84a9055a0334004430f871e3cd41d9413986860d2c16f830f09a60ab4088835105460d54111824f0a6a07b40048139081e14a2364c56b1841176e2ed84468c2b1f5c6108c1303ea3052300c447036206d43b145db8bb6039c072899a8bb7111c0d881b5136a038452b4595888e06c40da8595139a18522cfc447036206d430080e701ca26ba2cac447036206d430a80e701ca26aa177c0330ce90a060498594822b0d440db81b306960d541a1818313d5044608a851906a214ac301852f0a4a148c2d7850b06960d0c0888605061e0b7c324804b0bb61034784811282230444784852f02270d441aa82190a3a3d3c22381b5182e332467e8c7703f215ac2cf411186aa14747a7834b0a2614ac31b851906a2180c2978281036e06d400381390076044460b8cc919fa07e42b58ac515ea1614579411186aa14747a7834b0a2614ac31b851906a2180c2978447036606d466a8d21184a15ac0fc89b714222bd45798111022603ba09cc0230a5e0d440db8355036a08643838cf4822b045417787290e4e33d4032c1b3036e060c1a5834300660b7c0258221092601441128c3d19560ab41a88343053e01940ac8c7680cb0d743f586c90d16111c0d881b3036a04e403283b907660f2439280e714c11c9e3938cf48e5315ec3ae472786aa0d0c127850b069614741bf83d704461c9c1db4115861e15e40d981b703060d0c177850b0a3a0d5429480330a620f5c1d9824f0772087c11281150cea0d743f5868b0fb91b2e003883085df14cc17788288d4b1464289857b159d19964098cf88cbb043c33486a901ad196e31d86008bfb0d7c3374137888e19a436581368ae3196c2fe413782ea04dc3e885708cb706dc0d881b30cb627ec02b89668cb706dc0d881b300ba016c4aa45fd836e06c40d98a5f13de01644b045bd9a160c54657457182ea1dcc3f544ad8cd61b0218ac0cb095620fa185c30b095a0c5422344ad815a211218ac30b015a0c542978054862b337440082ad06a20d0c14f85190c0606c40da8cfd1a0234142f48a87139e038c5b7430b99ba0ab46498343061602b402a804306aa00cc1278315043d0c2e1a8835504220ab41a1829f0a32180c056830b1086200428c83510c0606c42b885bd19fa12b465545bd8362335c6538cd10bd205d454345718362348466a8cb7095b07d40ba8a52862b0d8c18a438b836e06cc1a58355030608d2185c5790bc102b60218033055a0d441aa83430a6a14c41c4838b053e093c0538c5b1926337465581b7036220042de81750ffe021c4b14043808608e4056884306860ab41a882a308ae0a2c2188033055a324c62d8cab19f20d7c07640ad86a2010c29a81ed06aa08e402a852f0f42086202ac2ad0a32142c79d84ac808706dc0da80ad0086305c1858571088e02b43eb82ad0a320d441a1829f00aa337440085790a62062430185e108ae33e411e835f0cc901560db81b500a915c60198c5a80ab01544b7801b13610c2e0db81b30d4a06d4056804300660ab40d8851d06aa005429781ff03a20ee41128f4f108615c41858c0d180a30846008c09182205d40ac8a0313da14f44fc430b836e06cc35282ad036a0c2c6298c651852313c62b81f7021e05644c8430b836e06cc35281bd055a17f46188c47061630d40fb810f02ea266a2fec1b7036a1f5405287d90f92007c3de4571836e06cc60a8c3b18b22acc05287c10e5102b61a881b706aa06d432d821680670d440db81b106aa06d451280ad0ae200cc2fe83890cb917f60db81b1015a02641aa82370ae20f245128351036a17f40f88211001a00f41cc874503b21bb4372871f0de22ae43c18d0e8e8b338c3a28cea806702b40db81b1144a0ab41a88355036a214440585fd03e20844006803d0732324c0198cdc8f4306dc3d04851815a06dc0d88a2506a20d542fe8211108b14bc79d484385ba12bc025480b836e02b43d0c1b50e0d12b657c8466815b134c05642a78cda17b2056cc17036e06c451282ad06a20d2c28e8355068633d442182a7191e085c537839b03ee3d3c05642a799ea305c3d0884319ea305c0db81b1144a0ab41a88343054e0a7c40542a790860ab428c850b06a206c40d9834308621194256829f06a20d5410b81b70366211415387d70d4a21440fb8cfc90a332a461d80471075212e0db81b1144a0ab41a88343053d210e28c851d075920761e48724888f0ab46494437855a322c2218cba877f011c336439f985a0294627430b836e06cc61686a518e10ab628c8351036e06cc28e8355055a305c1858cf506ba31dc1cf80c7019232ac67c8183187a011c0ac86611d9a20744c58d05088e337467e83ad042e07dc506439f903a0efc218839e877f0c2c67a835d077e) (ReplayFast.packedGroup 6 0xd661cd83590e7d12d638687b489331b4411c83e3027111f611384e285ab088410f82d905aa11f20a9c4af02a511f6120802e80a31494028841888f712a420b4473882a126c05a447184b20e944b2426784ce0302232c2df0646087a223c40f0c6510e629585770f2910de1bb8375000e149420b4137864204da219c2f905b600ba207c3070a8d033e06789b901a22bf2067c0d5019e26ea1fec32503490f6e36b8c4a80970fbc025439f8ca212dc26d86070da50e2e17b8323005d0e2600a853503d607b403987bf055f0ca4157436b8846014a048c5f5095e0b74048435584b600bc16c817e86a33b6c11f865880df0ecc03783b486970f0c074409386ba024c4c54343808e18aa199c0970446097c16f431f84c21be422c83d307a2104c1ce820881c7193c23981ad063e038c35e4331891a0c6e1f28052804b00940f981f91d050c660fa8d4e862b18b40d143119c1209e4750430b865200a217ac52708290bce082810b091600ca177c0230a510bae27b83330232192a059c56b01661702173cedb0cfe106c3a442e39aa209e469d42d189da0de41f182ac804315dc2148020857711fc2314021882a00843c642af80421c3a156c0210b650a960108792853f0084384428d804212d2142c0210f8d09860108796847f0084260421780421e3a104c0210ef507ee010868e839f008417541b9804208220dbc0210ce106d601086be8367008417941b180420c420d3c0210e61063601081fa830f00843cf417f8042182a0a5c0210d8d04f60108712827300840e740f5804203d209bc021047d045601086a2822700843b3411180421262080c02105c503be010871a81db008408040e980421a62014c021005103960108284816b00840c6406f8042061a029c02100dd00be010802e80a30084291839709ce1c6420a84cb0635013e1de83b2809b00841c884c1076d012e036874c8087030423a851e80670aec091402187b600cc18a8cf900a200cc0d881b30086124c0a780cb000e30f402783b9009a04940db81b500a616f4383846f183a012c63080a50f7a19843ea81b90d060894667802103e21efa029c1b10086124c61e804f077201340db81b506be1fac3458439076e0f2467a870708de305c62d8743014a0894219405186be111c026843d0ac5013e029804f076a124c028405380a6010a041c52b01fd014e24983b480a301342238cf9087a1992027c3150065013602883b5055a142c01981b1036601440a780cb0a320cc42328151088e06dc4b980990436212c05a808300a6013c0268a1901ca285205ac3c31879014e04182ad0a1600cc0d881b300a2053c06585190662119422381b7016a06dc0d881b312aa014c4b04083855a142c01981b1036601440a780cb0a320cc42328447036e06d40418951129e039c4a64083836606d4027804d1325012e01980cb088e31fc0878c1c8087010c67a81b5036e1c1c2188447055a0d440d883430096038c0728083053e258c156835106860a7c28e8355042e3d3c207859500321b22041c1b5036e1c1c0198447036206cc28e83550a6a08e41ab818309a63d3c0418007002a0d940a68169043615c45318c00810706cc0db81830362002404183af06c228044b58aa301a20e7c604408380660ed40a5822101da00cc18a8447055a0d440d88513068614a41be8f570d4a164415185950106152453f40658a460e241bc404b89a606d40db8707086200cc22382ad0a160d440d881a703660d2c28e851306aa0d0c4218f4f0c92019411c804b01d20ed44a989a91332277c4f2836106c618d41f0826101ce138432a831f13b205fc4f189cb08da12ec17a82a30b86186c07f89e119fa17ac68040e9806606d40db87070296002400a8112809710c41ab8033062a06c40d9804b044205341d7800701d203b6297838a81d310c411c8447055a0d440d881b30a260d0c0da817f06fa3d5c35285810b22164c2c782a308fa03a44ca89c5139e201c4e989d108e20abc30480ee81d310c422381b1036606d4073859f131e268c53d80830b6e0c6417684bd09bd01961aa83431df600cc2188447055a0d440d88355068606d414f8217081e185400a8009029626a407389ca80ab14bc534404380660c5467a83310cc900ce08881b3036e060c0198c4d1976011c0218d1306ba04e40d88a2500c900ce0d981b7030600cc02a81110a320ab4285804308d2111c0d881b3036a215c3fb881501c620aa02ac055008606cc0db81830066207c62040338c7a00cc1a5834300a21caa02ac1b3036e060c2858343022200cc3238519055a010c234844706a206c465f8caf086e015433a8a25054a196a02ac0430c7a32ba019c111008606dc0d9818305de00cc657843700aa20742ff4055822200cc0218caf086e0d740d981b703060bbc2b18cb0806700cc0d981b703060bbc0888519055a142c0218469088e06c4185817506d603a402a8855102901560888519055a142c0218469036606dc0c182ef06160dac02a80e9888e05d430281b1036a0d742d08443026e198439b8725107603b44d386af07920a342ff83b7092604f4074815901a20ff408a40e985ce06c40db8969036a269c00d847b088e03a435c870305a10dae0d981b703060bbc08880431a260d7409c430b888e06cc0db818305de04440218c5f18d20d7422180050e4a))) (q (q (ReplayFast.packedGroup 6 0x107413c8b4f05d20d9c4ba407d80723a0c045852b0a5e149434f804f0c560f440db80db1c1201f411d8ea1062200b422381b91d4901f6704861f06be14ac6df8e650a42000403e40db8d3e022c1af81bb1ba501f613c841d06be148c00382b509f60ba43548ee70862037406d86c5072a1b7c0ab822506c601f469940d7874619ea045c69f0072148c1f8852b0a5e022c36681251b9637446e981f5019200b42b584211b6203cc6db8a77118e0a9c2f681db024e1aac07080d6811700e429183f10a56039c223852b0a5e148c07580cb019200b4079808b1d4217cc1888e2f03da3a92045c52b0a5e03ac01680c90196022a079c6b7033e13d41cb40e78072148c1f8852b0a5e03ac06580c9005a0aa4073808b8116394c3118e85009205d42b588590d85039e295852f01d600b40648e830be60c44717823d02ea05dc532408b811637f472480e71c4d022e297800703ea08f457786ed0dca193477386f115d637b46f88175009215ac3c18a5b01160e6410980a301e503ae7408e99047a03ac0ad41ed82ea18a453c41b9883a171a061c2c5053100e629181ed000e182c0a480ed048200e409280cd03de030c11b852f0a5600b41f8862b07a20f240db823306c60e8c1da84930a16127c0a086190432048c0dc8ea11c120c4474c87b71b2506e612a81b91c0e0d7c1fa425588320b8a119c62b07a219c411c41ef8a460e9436f839309da1a3a0f6c039024a03b412382410a460324027862b07a206d40bb81ed074a1b7c12a844b0cc907b60a4852f0a46001c06184d7005e18641e184c6837315ac34141778a5618ac0da84a9069a1a341e085e281cf15ac0ba827914ed00e607682370a5e14ac01681490a460fc401c80e7037209e407682370a5e14ac016856b118e05da0dcc0e701da08dc6f880cb1c0e0d7c0bbc3f501d70f2431540e7829214bc295802d01da08dc01c8e0904f23944704861f01da14bc295802d0292148c1f885f31ba6107434b8ea301ce01146c9823302ee06e404a862a81cf0d7c33680050f0a1cdc33a40398a460fc42958ea10a56148c0f7856b06be000c46384910d321b3406f804f0c560f441e481b70aca00e448b877f01a61ad440480eb0516039c0f68067124507be295852307ea0f241c98399074a1fcc0fc8d5082d307bc2ec816906820a8a20cc1f908310436023862481d7037c291810d01d610c41ca86df0746047234cce1d019637d2248c491018e032c71f468f8a460e9436f86718ce20956291800706ee08e412a8405073a1e72341cb4f144603444e143f187e215741c94675883a1e042c6843104720d8c1b3897a8ce3114c332c3c100a5196e1f383b287170e2c1104655808a19a2328c23701d9192602485fc8a8f10741af852309f60ba43788431072a0e5c1cc83c90a8e1e0a323c6730d8118b62568aea8c4b089c353418d8b42063211dc6ad095e0b74516862504a608ea315c5230726148c1cb83b7027a0eca30dc1f715c518661a78347046a119411046158936014a195c32b15b908ee063823a82170a74085460b82f21dda0e0c1f903810c7e064831e8c030d7439042eb86ba0baa1ffc35f07fd137e11784de819f033c424404d87a601322d9c00f0b650c2e065830a85f7032c17d4439885210e208bc00f022d11ee2be847a8bf7004c3b74137857204da0e6c2fd039917862f084ef0bb903ce2918395001200f407980668b9b0fcc01b873c89c3001c04dc0a1013613842e68a8a8be3120c02945eb87e602fa270c4e1153d176e113876c859700b4165445188a2014a165c2130595058e74981631cd917361f7837889ff13bc27f45cb894a0eda18ec31d0c95170e26184e500a5127e273849f079a014a2dec78b0bad16ce1d58229091600f208ac0e9077a0f0408a8113076d168614d8297005d167e25483b0865b001c2698394836b14c42bd84570a5206d4196859f09361c2a2cfc45707a214c41988394883315ac1cc83f110f21fca1fec57b08310b5627a809707f901de05c823100ed04ae09581a706f908ce1a3823305a9165629a81ea87030d741c0435382020df2010c52b00410cbe197835287bf07e418841a38212041c06381a2873f0f7c1cf415d8b9a05722c9c0d31c0d073630c81cc8b230ef4029458f8f3617ec211837a897b19fc3b78edb07ca12f22c0c1f503b515c61af84fa8ac708f41fa428186be0a022a8c4290f49013e1e6804e8a8f1c8c1fa451f88aa147621380528a33011c423451387820ef41e881010a6219ec029450b80f2154403d40e58a5a15dc21487150452168c24680e489ef148c29385a889c30f941f9809a85d714841e5879084a30f3c1d941ad89ea025c23c41ab8a5610a42bb83750d960dea0d4c023001102561f4809481ef06b40d581af0352030c4a580f712a90796293852503da074c0f581e503a102ae12680aa80ef094403b41e385d6078a26fc22b063a00ba26dc265069e0d0407a44d389da0ab208bc52f022d130622f83d1072112f60d38361094a0ed2122c24503cd0ffe20e85f107fd11de2bd8417082a126c226805285f712ac1e183bd0782108c029814f02ab13d44c0414f82aa053c17d86d4861712ac130800907820d941ca844b05190af615e85cb0d9d025604a8476855f0adc111830b044107960f282ae897714d40f640bd84e202f225bc6850121) (ReplayFast.packedGroup 6 0x1b7437b856b0aa502f600983c300fa002462580170bf6173405e850b04a902f600983c309620ed202cc07d08a6118422f82a70e660aac02c82730c76114202cc35f04e6379c1f384391b4e016405e8d5e80b3016447b445186be3aec2b588f7087236a42288059801e0e9423886ef038a1e7426680590fd111461af8da91bd2358405ec0bd014a1fa2155c27311fe0aac49f443981163bba139c2730add0aae2a68549113a252413583070c660aac31a41ed819607b202cc059106510962ac8858850b0a1442744198c52006a207cee70d61006e407801b11e50a3614687e0880b18a405287f087bf09e4271431d82ea0c721d4c01700110e2e1c5893711e214f443e438b871621bc29c8878871714fc29d88ee851b1fb42c187f0850b21742c18860810f05d442687c5010e2102067c919119616244a0407f844e033a03ec07f050a0e2c03e857d08aa115c25487b309fe1e8a03ec38b00fe013c146807f0716080c1ef804f07fe0a14240847f090a0d9c784830d002601f2186c56d06be02fc186856b11de20243f4801b1abe17a46ae430d86be3adc6f18da31ab602941d44203809e059c1e9869b03d20c3402684e5095e19fc29182030ef203121efc07f07160f7c027856d126e101402984ed09de243c2ac8944880b01fc027838b07be15b449b848108fe12142298367080a2032206c35f005a164c465440586be15ac71e835f0012386c007810f1ab50ffe22e845087cf15ac75c43df809e120c146c05309ca0a321d4c7e10b0e160c3e987b10fe10e2e1e083a080ff01fc188857d0716127430e84cf06990e2e188857d00fe0a143d984a906210d8e08a8e7886030df409e837a85230ea4029407f850a0d7c1ae84310c7213bc180836305763aac7568463052208a42418e791d5217a42dc88f10f121e1c37b8ee707160ddc1dc83c300fe366a1c5c35d06be004c6cd85c91c210d9e003801706f50d8e18084ef0366001c00b80c9080a11a4240837a863b056440a431b854e109c2cf831b06f10c461af835d1d1d0c062e98f3b002e0d7c1ae81b31d1d0b8e2078636858b2384475858311d10a1629585750a520a142e984ef06390ad63ba8222850b0a1425481ab8872085c0d542af8a560aba142c52b050a0abe00984bc850b0d741af82af031215d46cd82b5058a0b8c2ba82af06ba0d7c0c48d9b056a0ecc2ba80b5050a18ba171c575055e0d741af81891b360ad42958e11058a1ab41ba82611cb210b40d3815902d60ecc1f38ea90ad620ca162caff054d0ad61ae835f0a561204241847f06ea168c27b82290772189c13b847d1cf10abe1578abb056a0e340c442b588fe120c24085750a5608a42d183b7039a088c0708220818b156c0628a8b068228ea157caff05530a8c153c3c10b210a8e1d9849f07690a66249875684db0ecc1da83cd03d5016e08787bc80af016c02b80591115016e412805b10310986272825589da0ec2094c12906e9034e48f80d301a2233c180883c849718ec0ac883c8487056440d423b901e181c408423383d2130c0b3420387a613041de82030721024e17487530125080e229805283fb095c22c8527072d07be2eb83cb15cd07b6255826083d7128c30a41db8b860eda0ddc28f0eca1bac2df41b987be0b8a0dbc203040a00ba0cfc19f168e2d2c2c18b4c833f06dc0cf8bc2836f161c2c48bd4833f16145e2419d86f609b41bc40a98aae1d4c054417d82fa0aba0c0c0170a4a06040bb8473082d060600b8525030105de1ce848700a500a6121824b00520e2a059c63b0165057e00b867c824f005c093415b8a121d541cb415788761372093c45700a1047600b803481e71b84376833481d7004c1e3837681cf12142e14037806e19e2070c3070ee9037633f83cf0101036e6a28dc50ad6360c05f80a50fd219ba045c017030d020600b8edb0bf619fc1ce848700db0f540294039802e3b6c1e184070769008e212844d0821005e29780231ce200e431583c90d3e005c011852f0cce0d7c040852b1ce601b46e040818a5e008c6fb40178a5e008c6fb80170072008c295852f1ce639c472180cb1cde0d7c34f862b1b820f24036c5470ac639a200bc03901be008c2978523024a033404080171a860e9436f839309da1034202843707c6199200bc0390a460fc429780231ce215ac06f85230072049406680810116005c03680f2811714bc011817500da3702040c3a308960e52036c69f0071005e06f8017021e04744d54039804614bc37440318942014a011c0390046381401c852b0a5e008c045803100da09e40168e2b01923a3c20e80db1cfe07f42b583ff01022d3a06dc35f03ea18b2036c0390a56008c7494031807214ac0118e9301b6022c2b5827901be00c409280390a5e008c2928523019a39fc0fa85810ce62bac145828f0ed21b6c74a85431d8a179c5718aef0bba17846e78237086a1904344821f09b201b41a640db811615ac13c80df0062049401c852b0a5e008c016814903fa231c6e7804902ea1a9c53b8225033a0882045c03900463a42018c03900463a4401180390a56022c0658e931d1e0d7c3168023007214ac0458e9301963a3c1af852303e207d473f81eb046e0fd4018815e8117008c01c8e4c80fb0f0c1bb4039811601f401c835f0c8d00e603e808b0072148c1f8852b0a5e37f4742802d0ad6)) (q (ReplayFast.packedGroup 6 0xd7c1ae81da816f056440a882f0266208c41e835f06ba3abc31d80cf03b102c603f83af015a19dc20940ad878603e41ea84f509e6141426a850300360ebc03f835f06ba02b46ed80b115f60fe47578ea90aba15ac49680b7127502c61af835d1c22366c00b8e5902d6056440a883d105620bc0ba817b0266208c058860501d60bf430b86370a5207140edc449096a18fa0e2c82b107a005c00380f70b6e165c41082bd06f503ae0ac882b107a18740ec85790aea03dc2db87ab104102c61af835d1cb2056441e8eaf0c760fe40ec40ad878603e41ea84f509e6140c00d83af00fe0d7407380c902d6023405684090f6618c40588e191c2a36cc0e280ea816302c41ae81711b1e39340ecc15906be205441e882f107205ec24b417186ba37846b58dbd1bba0564314883881630d740588de103b235aa056c16b06ba02b420886310af605c46f08d6b1bbe07666d9824b1b7905c61ae80b11b3e385c72e831d1c7102c61ae8171038a076472f80b11cb507661ae81751aee092c71d41c59bde05d46f9417186ba219440a863b027a3862046c4290aee1042031c00306be0d74052808d0d261a1c0318225044e044473c40ff82b2384207cc01b078601fc1d783c1054e0c4407c842307560cc42478413015a104406480cb0af615dc31880fe82930d746b98e151a7a36cc052828c827b36840ac8e5e81ff05ac1ae864302e204f475a8da11c3203fc72f413d86ba04f40a4863b1ab2043c70b417186ba034c4a28e171c2a17a4709414986be0d7471c86f50c76034a00dc3af00fe0f4400d810101f20a9a09ec23b1009016e052805a81a7034c40840ff82b203da00dc3d100fe006c080823880370f4400d82a6816f181c49f401b8a1a02dc30283d307a20d7c1f183c30202157407f80bf01b608a42c5848b085618c4089813d0036379420c8d3680370d7c6a680a5003618a46d2413d8fd21f6429c87ec82270d7c6f18da31ab6101475b40ff9e120d9c24586bb038a1c1a05bc3d307a20ebc1f1807f07860404153823901f202dc07f82291e12036e1e4800306be157406d8de31b463a346ad8e7d047a02940f9882c81b7084c001835f01b615ac2ce887881ff19dc05bc07f075e0f4408082a701f20f041b38513072a1574244842b0a4e03fc3d9864b067a0c9c05b40ff86be3aec75f86e71d7903e62118367082503de415883d0b6220da05ec0bd127503ae314886080ff0ef41e0807f016a04f41db40e78786032c0a7408786ba38dc72d80871bb901fe03f836d06de134c11f83b6819f0bf431a407f80fe08a41dc805900fa0f0c1e080eb00ce0edc25581eb01ce120c07c837b02d614ac06780f681f303ac03f83b703d6120c1b384e508ee039c20584ab07860f0403382290772016403e837102d603dc10082c3019d03de1ae80f7043e2afc1c58e7b044e367207bc35d111a219c4478887112e1fe440c83d9056614fc00f80d105c903ae1e083c300fe08a41dc81db00b20d7c1ae848301ee03ac73c40f7890a120c02c807d06be1b441ff86bb0e6615b41c58ebb1ab639f475c8e8d0c7607cc43f407f845201641af835d09da01fc153848301ee39e41c683f1071639f207bc4ed054e120c24283c107860ee402c807d06be03ac1c683ff08a61aec1f8873307163aec6ad8eb91c7a18ec70d810f102103ae1af835d1b363aa4113838b0ad226f426888870a7e225a03fc3c109da014c225844f090a120c1b382290772016403e83c3075e06ac01680cf075e0d74110821f05aa2afc0a7838b02d63674709807f1cf5033e1ae8225137a0e2c7598e131d6239ec31483de80b301f402c80cf09da03ac07c80f707860f041d782a7016a044c2278367082e1494156800f01fe09ac11a8347043103fe1d78221043e0b54132814f0c32086207bc059019e13b407580f901ee12040f583b481f311fc28e40f783fe0dd4377821301d6033c276805900ce05241eb40eb819e016403e83e507c607fc07b843701d61bbc2558619097e03d207bc0cf07c6016420183b4819f033c240847f01ee0d9c1d98371001103d607a821f04be0d0411a40f780b2033c28a848108fe0edc20584ab045201f41808351001e14a410981e10c32257c07a40cf87660ef40ed40bd92921564488406b8a922252033c44b08aa0a9c033845508960a9c1e683870a3e07ac21b4067809e07ac1d8405986220454027806b00b20edc0e7823f0ef2084a02cc06b062201641c3804f07fe144c1ce837480b30c4421c804f00d60e1c269800f022a084c076826504320afc1638347048e0164033807d09da10d41e981c508ce1434235847f0c6a05c41ba85a7061a20dc07b81fb11e225144a0892f019e1fb446582ed073d01ae1888439009e045402c807d0a46149400b852b0d36111c07784ed070e10d4004800f06e60dc40338213076a03b41328269043203e41a386190bba08d4250830d112e25042a788f880b30c4402c845308be0f4c15383b280b30d7c1ae8059017a01ac07f8e8a80d70d741af81151b3607c473c86b10db63b140ec8237043e097c03540ff80b20d741af836300b20d741af8ea904aa02f46cd807d1d5e07c435882270db61b7437986f70ad61c043c1855307720e64314826106ea3aac07f82ba84ab01641ae835f017a366c03e8eaf03e214ac2978eab1d5239e431486b1044e) (ReplayFast.packedGroup 6 0x3dc004401d80060ed400c8003003a02041eb867e803b139c1d94019800607a400183b3003e0f4400e80190006013c02a8439006614d40c587cd047207241d1805302f608641a383b5098a1dd40354055803212ec019c17b003a013c05a843901b5007e00e8019009e02d402c8439027212ec06d401d8006003c23880e500ca016402a8164803310e4001801d00b602d400c804f06be35846f48da9014a017405f87cf157e02c43f4401d801e0ea412c40198066016c05a801d0a6a025421c815b017e00640ef838900fa2afc00f851700f5007e1af801f0fd21fd431d83e680fb077c1c4853502b60d7c11c835707461cec561807b003e1f943f687e90fea1f2429d85b11d7101ee1af807b1ab621fc49f853b1289007e1af807d014a378c067801f1b8901f61af8da71b46360c31d801f83f221fa00cc01d0a6a025421c80bf0066016c0ad835f016a01742ec8019117a1f3c11c88ab019e01ec05286cf1b4e16c445a401d800603a4019801d0652093c1a782a0803b02d402e835f003200742918187009e084c05f88690f9e052407180a51b1a07dc6d140198066016c1af80b500ba016421c8509096621a445e87fd00f6006400f87cf0bd6228a03dc63b1abd00ce298807d01aa04f40b2817b087202d400183b3009e036a00ec0d5027a05ec0b280b5000600cc00e83290766093c02780db045a01ea019c0b50026025406d8396803b035402e87cf027a21a40bd816506be02d4071801d0032228c3fe83a30065038e6a48d5b03ea351206ac00300aa016415c85cd04e203940ff820e80ab10e404a826708ea015426c4095879a1dda03ec53101ae10e414b829d0536016c05a800307660ed407480ed0482013c04183d104ea05040be873b088e077c23c82670b42014c0b282e1073a180c089812107160e1c04a80d500fa14ec49f40d586be21ac439881701aa381a04ac919081a203203ec2b30a7621643f489231012097400c80e280b7000c1d983cd00b601f405a80030e2a039421c80db04720e8c151405b80061ab403e83b3076a0e741e683d1093e05dc244848b025a2af4104856d0a4608e405a800301ca17ec07b8133012a0bcc1c5805a825b02d400186ad07660e741e683d100ba05dc45183b5093e122445a843900ba0d7c0968da31cc205ac1218e1a825b017429c853f116204b443440b58006034c05a41758692093a07cc57b08ee128c20b40b5816a000c1d9855d01f101ae001806b02ea152c2a788f682eb000c47e854d127503e600180e900060ed424d835d005a076202ec175000607143d4817b01f208dc1d983b504be087c546849b030202b43d3805d07d2060c0d7819e83030ddc1be83e5030101760018175038a1ea40bd805d06ba058a0e2c1cd038a01740ba817b01f2000c1ae80eb03b3058c0cf41cd82ea02d6001852b085202d41ba41c5802605ec11b821f035f0bfc144834f0469067e00188c3118e152417188cc80db0f3c036417b800603a20bac05d062101ae001889b00d6222a08bc1ff0e2a045c24383ac82e30ed40e6822281030204777405d800607a400180d30872017411b859501d20ecc02784d902ca036a0a4cdcd1a6e07dc6f1405d8ca204f202bc0570fb61f0402e87ca81a7034c136413d80060164099c0e501d2084a07cc56f04de0772028c01700a102d600180eb042a02d41d940f7800e005c1bc406f80de0de2075c49b0769039612c85230dbd034e21183a306ce132c1ba40d1930e07fa05ec40706cd00de01b8390816f13241b5407f8a4e13dc05b85a2806f0d8417a401b8c260eda001c01b00fe000c01b8361072102c62b58eba80b70d7c71e8de31ab6368c02d8e1a815b108c0f5409b82ce13ac04d4085840218d41818710806f000c03f801b07220e94043850509aa0ef41af856d07860edc01b84e909d612941fc827b08de02b405e80b10b5e14c41878573010a37a43148de4810b034404280d30fbd0216327835f06ba06bc042890b12020f8425c846d088902c61af80b1019d0216042842481a31f94482808510a502c606880b11215034606880d38ab21fa2068c08501622162067cde90c76379a058c35f07ce156448285b70b62234c561890e815b0d7c48a893f10ca1fd4042856b1bc5021e0808390806f128c080838f06ce0bd2001c3c1077a0f0c00d807f07720d7418889810bfe02c40b583b707f2128c0f58423006e0b3411080e51c0a000c21a883d01a6252448f848f019e08a407b88ce80070d7470280030c72021c41c86091cbe368405686911db1021e1ae8e05027a021c30484f90506247416080d1101d021e1ae813d0c12247406a88cc806f108c2ff898106ba00dc4478819110a226c23284f91106033c29587c2806f108c1db84a30bfe260407280eb04360be416f833f06820c941908283046a08a42c580730756123c01b8109013e021a075c0eb1045039629580e50aee16ac07bc61904fd03ae47088eb06ba033c46084f9005a0a0c2c582c1058a200c0688e14819f03542c48e14816f0c0c31a40878292021c0b8828d050a02140cf40b1844a0f0c1ae81111b1e0d741138e6c815b209c2ac883c80370f0c07c83d509ea13cc28284d50a06006c1d7807f06be0d74056814f02d602c46cd8ddb1c2239640ac8815107a20ac0ba817b016e181406785af01ee16dc5618820819f)))) (q (q (q (ReplayFast.packedGroup 6 0x1a200fc48f003d086e1c480d103e20822093c57b024e14a2099c6870265085e211831a80ff148c03f4215802e13820fec017065907de18f81fc82530ef40944085899e0212073c4ab01cd077e0af856681d70f0407540d78a62035a0e6c30b1519071629987ae836b06f4005412b8a4604aa071c43103bd025e2fc85a8807b10f405f803d05d1016674780c91c5500f61cc841b06cd00ee38f87508017002c01cc1b3004715f4254823a8017008c04b81d700b200e40da8e791cfa002c0d88d44801739f407180b9001600f41cc848f007607c40b541b5810e00e604b802303ae01640e280391c8d05be0b7813280b3008c04b80911c8e090c6c1402380b2008c03ac4af0d5a17d403a80908047016401181a1895215f40d9834d076e1be41ea80b7042d008e01180971c9d016602c81a107860d320d0c097004601640eb81c51c9d01660488023012e35ec72781a100b2011436681b280b3025c02c8e4e8343068401180971af6393c71084a9076e39346dd81b500021bb437e41a18122008c04b80df0b7606cc7274097839a068435685f5095e07dc03ac2dd014e28b404b807502a101c6625807107b507de0eb81c58d5a0f1425782dd014e1a1428d824e82a71ab40a98075145906860d081c51c85073604881a11c8602440e2c1a101663942048c6ad0782024203ec6ad0bea0f4408083c107c612bc00b832d00fa0d9c29381a7045a1eca048c4af014e28b4342809081c3011400c409181c202420d8c39b03ee05aa0d0c3f7007105e6298869a824b011c0248d66807300e404080230177090c6bf40a38bae1cd438f843b0671023e1dc8ed8807f084473840398046370401c80231ce219fc1e481c48073008c73780231b8200e402480231ce21ee4376804902721a541e5823d039a186c300808f03e2028c6a140398046075c6e08e6d009e010c0e681f1004a05946a14023842a00e407185050a1a00fc1bf81d7024a05e4254857d03660324177800706261a140d08537004611341788411036217542e2848b0596052c05d802e836302e402d4179842a020401c40e381c60ecc1db84a50361038e1ea806d03620e8201cc215043600e40bc80e2843705e40d980e282f308540bc83f7010105e610a83f7007e0dfc00983c30b6a19fa040c0130cfe05e404042158486084e0598d9280b306cc00b8f1300b106ae38f873503550166254857d069a01643a0421187960712101c1f50d61028e1cc80a30ef906ae3a587531315016626484a900b1046e27787b2807f10e41098087007d03ce11f82a8807f00fc0d5822901e6011c0598d6c81e707e43dc80f31a7100fe1098087042608fc154821303ae14541d38043001e00f601e803f0236136c10841cd80920732043c167094a08cc1e981e90406021a109c2150482086c10942159d2208546e74243808e006202ecf0900ba03da120cd8f1d2207d4207811e8437037401a421381ca352a0d5c2130356061c10d423f87a2172a10dce99043636420c3c523030d06ae11f8212811b06ac046423f8952149c0d9823b869a0f0402c821786ce085c208422d8c960cf419385988427084c747869b1ba208a6024801881c7374411e8e9915de1bb402480e28437011c0fc41cd839a2b8a10ac04903f1084e57c80170365083e72285351c8108261cc816a840308940fdc3b9029107e607185ec83c3030c10c411d823a03fa0efc4011e06018a09bc13b04921dc409f8137043d04f609e81048283050408f82cd1dce1aca0eec1a70b45076e00783a883b319ac09041cd81c61bb2059c1030bca047a001c003016507260018654838b000c2b1410d800604320d7c0030a31067e001865c832f000c3ad418b80061a820c1c003077d0006001800082fb000c167417b80061fea0b8c00307e905ae00187f282b7000c22d414d80062a120a4c0030fdd0506001855e827b000c158413980061982099c0030cbd04be00187ea825b000c334412180061b0208fc00309f5044e00187e2820b000c290410380061702002c003000903f600180fc81ff003c36f83a505a20e4a072c003083d02ee05d809881c7000c33640db851e388206ac10309e2041a068c49903fd009e08381f1004d024e21d8092819f143c38e40bf825e175a05ac1f10b2a12ec11b828b07b902c60cb8098812b000c167862907721d642c6407d8a62001c1ca860b08ba0ab203dc43f051e1cbc7928a4c80d7000c25685da80cb14b41a2406380061f9a02ec3ab0521016e2458487007901662be842908460a7c3d94057823e00f202ac4e50be100ce2828122803f0c54082401d8af6105c15283fc803319bc001c033003e007410d8019016a0d741af805504c6366c00183b3076a03a41e484e70e760a5411a830500ae39642508059000e003c0a68d5702e6025c6ed80a500c61fc42a487e880b302d4001817900a6002400b8f5301ed015e02a8019016a0d741af801f00060ecc39d803304c600740748235060a015c07f8d9a80af000c41288330a9220e202ac01f0066098c00e8003060e03a411a4033816a00641ae835f003a366c01980550612007c001806b0e760eca02ac00300ad00ce00f801d00060a541d9401f816a00641ae835f003a366c02e8003003e22c40688e79044e220432d89bc803f000c02e88a50a9205c445c401d803a004c001867f07ca) (ReplayFast.packedGroup 6 0x354a038c0710492087c1128f0900fa3a446a581d90e7d01f6040801a80e3006c00980710876092410f825f0012174404e83c9044a3c24582805e80e310ec124821f04be00242e8809d079e0f24053813f05b61a245128199026e0abc0d38235069e136c122827f0516022427b405f837e06e40e1401b80360374098402b805639e200dc01b04920024111825f05be0cfc1a08293064a198a00dcf090035016e1cd85bc80a70f4c03484390429010e009809f00a6017c038800f074a01a40278439001203cc021805b06cd017e047807100a639bc0058e6900fa10e402f85fc817303b40778237018501f629a85f500fa12bc356843907a208ec289814f01720cbc0b4408f80e2014c19d800b1cd102060eb8249026e029c107813f059a37e40408d81008e0564047801c80a7004c029809f803e39b202bc01f00c1014e029807100ae033c0348123013e02da067c07101fe015a034c1db00d1027e02784390c321dd402180f502c9026629a83a503fa3c2202bc053013e01c402983d30d36059c0f485010a461eb41c883611db60d9404d405380a601c4026c00f00ae0e940278009009a0d9a02ec3c3076a1284253805c80a701c404c8e6f1a8637040298e69087235fc00086ed004a2b8a061c3c902e1014e29a804f087203b407783d1017606b405e84930942014c1d180e3047102f61e8804f076a053c08081fc817714d407783d1009e02e41da84a100a60e8c2298238817308ec22982a6815f08dc1e4810a813301c473783d302ce062c24983a301c60e42038c0131cd9006e1248137027e061c16983cf04f628940c8801a80d30e943bc804f0099015e027800f1eee0e9421c800906ce03dc00b805700a203040ce827109161aea01fc577007d006e124801b00d100fe01f80708027004c01c802a811f05cc07e403f885214ac046852901d604a401f8099017901c60478070803b05b451283e904f5006e09f82d90492087c1a7826b0f76079a009c01b002600ac00e809f9b8208a47214013803604641bf8012803b032c255801c8037006c1bf802b00c237042bf8e4280e30dfc29584290aee023403880eb06ce04a417780998946034c02940718a5602ba030c4ab13022a3437c83d702aa039a00dc02b00c239dc73a863b00e2390c05c8e250132110c0dd83c9046e19fc11184d90036027a05cc0c91dde194c6bf4071819601c44c08e2507920262057c4290aee15443cc80eb0a52128c234848300fd023e064852b085215443cc80eb0252128c227805280c300ac734813f049204dc10f825f03da0b7c19f834105260c9410c82350172289202fc125068635e2015c02b1cde00f400b80071bee0cdc02f8dc100de0f2c02483b907860ef46bf804302b20724300812f0d520e64345836700c2106c05280d90c42350a02fc0dd00be002c03a8e6880bf35fc19b804702620614734402b9cde00ac0488e43015e389421e805f011e370202fc00b1cd2046402f40af801639a4784805f050e035202fc0911c86002c02f8e68805700ac737409988860a3c06780ae80570dfc05d80990026020c08c802a81770dfc00980991c4a046406180bb1b8102660518e7480eb037403a8249043e136412f8099013a08d41ea84db028b0cac0f34139816e1dd411a822306820b7a098c249027e136404c809d028a0c94199402b85020f241e583b3076e37246e383b9092600aa06ac533053a1f340e280d5043228b416e8eef068e0ad206ac533053a04c40e287cd03c20352091c33d0692093c12f410b808a04e2015c197005605f2083c52b0ae617dc0ee40c382323c24299829d0262035406181230a0a10d41b440bb9e12020c14e8eef017610c4085810703260eec21a85de81770f2c1c287250e3a01147818d850f0235ba047c0491069017e7848eef02a635146c18dfb008e0564097868b011e37141e580a500be04e2047c047049204fc10f82cd1cfa089404780ba82a7028c3298d868123054c048418b87660edc25382a680e301c42558191029e2a32038c4ab00e22a32013c29d004e071209cc0a50cae04e20c0c42b085a069c07cc06d0b95024e00b8007012502ee1c08299035d02b62958092802739c40098e691cda390c05681811e12037405d40139cd2004c73680f91a863ddc712803d1e1106061088dc081f306c47384013802639a473780cb1cda39c478480ad8362350a009c0131cd900fe214852b025203e2009ce6f1cd2004c01f8dc08027390c1218d7f0786004c1da867f04a202b40c04175873607ba07fcf090a6a005c07f41278086015e02d81ca80a3003c1d2842b00ae0fbc11940378296088a00fc0510192116400f83d31dea00dc0f440db82b2067a062c017068901de006807680a3014400f401180221692028c69b03da007c1e9804f00a2059c21c84a30189034e246807e80cf350c69d8aeb1aa1007e00f8067039a36ea033c01f01a60f0c1218d68803f08a409380d300ce08ec00f81cd1caa392406d818a816f087c110832302ea1192028c0d300ce013c00783a5072201441bd83d1016d007e033804f0192007c2938257015a105200fc0c9003d08ee11c835707a204020fbc02305ad056e076815b01dd007e38c85111ece0f440fb84ab003e07aa0adc2370792056a093c531024d08ce060834f04e227a435d422d83a610bc0ea406984be)) (q (ReplayFast.packedGroup 6 0x141c15380e8801b081c0af81df001a074c01382b70492079a004c25b002a044407483bd07820024028827b006e013c219817e809f0054004852f038e045401c833f040a1d1c0f28073062e0adc16080cd0212068c0f1804e806f096c01b80830492289410280a702890146103805103be01cc12482b70591002e010800a80a3057c0ef8345004d013e28184a50f65012e1a28d88807f0444074822507720292016c043004b00b4012811900a90096016800f004a351c01f8e851d0601c413c8dfc807f00b4022800e804b14c40de869b024600fa007ce7f005a003c6a380251d0a048433584391b1217246fe4025837a15840c38e83004a36241cd87830dc61ac2007c02d001e3a14090866b1e1237f404585c91b11003e0078561030e3a0c6c4822703f60ecc1da84e7025501162988560807f14c434d801f0d3a013408e80f30271000e0018237028100b60de801b1bfa00b421c8d89037a048433586b10b923a142958029004a351a016c1bd00363a1c73f802d01463a02016c1bd003639fc6fe8e87007200fc7448e85005a111c31d82790c5219145ab404184f20252017c0430043012c032802101d204441dc822502923822010c021009614b4014804f002a03a413d8045022208941dc8061017100a602782590ef20e94034809100a100860748111077208940478111044a03a41dc804b004200540eb80290a6e0624042809d013e0294020802f00c303840a48dd2808302b472a402f822208bc07483bd010201840d382a704fa162c2d34029822208940748253077a0ee4025802f0052028416e85f5095e1d840a840298ae603a41de80150a5a0604014827d012d00be088822f04560894074825307820ef41dc804b002a075c0428041054e026403e802f00da026c050c09d014a39441088dba813b05246c9409b894e065416c815080db01b40cd814b0141026607483bd010a0104088822f0456045400a852d01320eb413e837b09be00bc2cd84410bbd008600a8021007502662b9852d03aa08b42fc818e805300a411584db03a100a60148037845e00da014c02903a901f6106898480970d2c0258e0b01d20ee4088822502fa0f0439c804b1ae2383c05482431be1012e1a5807d013614bc00a80e9003e0264088804b008a0f0439c8225077202e404e80a50175027605480e10139011600f816707a6021c0048045028e1eb204fc1491d31026e04d807d817203a408883c10772089439c80a51ca602a403e8ea68137026c0578e908137027c05c852f002a03a408883c10772089439c80a5013602a405dc1491ca1026e037809b1896052471740b9815e364a04fc0b91d36365408a80e902220ee404f8225014a394a05cc0b91b2203a408883c10772089439c817d1d3e04140c180a91c9d02e605c808d004102e608a80e902220ee404f8225013705f404d8104815f03a41008110815312bc25b40a5808e04cc760409f819612ac17d8412813b05f46ec409b9b32060c72b40218a5e008204cc00d0a5e013c1d280690ef206742d9848b0416030204ac62909fa018a048c4c1034d014e004805318960664258816680470e642a240218046008402ec57d0046017423d408d800e06ca030c14b00c2087a01bc433006d020e28280f8810314141ea818a80ff011c0c240298052087a03ec17d02923a82037c10300c63c0c76680a880cf074c0e88277044a0252030c22304560b6401740418a0a041a013c041004d017e0158e6a8037006c0134055837a009a015c02b004d01161ea809a807715dc2958429011a14a409480eb03d601fc246805502c100c62eb84430075009e0188013008a00c40138dd3001e15ac08f876b001206a4045855500dd017621384a903ee046c10b405780920202022c02700ae003c01881a9001201bc02e83bd008a0e641d585cf03150116022836680af009c018800f0012022c08280190bde0202022c00f024d009e03e803106fe01840228dd1006201f469a857102061a04766805f1bae015c05f83831b6e10c4063802680bf10ec3a88dd280af0e6c6e9404580ae00c403e809100ae00c40418019008a10e46c880a31b2d015e02f805700f9017e018806702ea10e4090866b1b26089c02f40679a9a0bac090843b087a19ac6a98d3f038a07c4033409181961e6421882ea810301146bd407d80fa00c46dd863d008a10e46bd407d80fa0204018803f1ba214ac0418dd70876055c17387170009020621c8421021a35a201fc039007d01f62bf80318062373c21c80e11b1d00c6040807d006210e429a80ef079a0f240768237003e364408580991a9900c607f809d01221924018409d8a6a02e46a74089808a0222048c53501da02bc0774031809e10e429a80ed01de091c11b83c907a205c46d68d7d02b602ec6d581a5017a035c0184089814a05ba03ec07d011239b400b8007011601bc6c783b9044e023e0a48e90811301d403ec07d1b9e02447268049027a39b203ec07d0103374c29a80b880fb024421c8f090a6a03bc1e480ed046e08a46bd810b1a8101d629a8017000e013c0e783d103fa05dc1a9407183b2070200dc01b034200ae19d801b00ea092410f825f0012174404e83c900e200ac1128f091d3235341ac8e8e80e301c403a801a80e304640388e950232004c124821f04be00242e8809d079208947848ea306b2) (ReplayFast.packedGroup 5 0x31c72585ad022203a40458225077202946c640118012009c008800e804f022c0108015019200142dd8e6f07f6011c0fc8e988023001400a80c91d32009c0108043029a1bdc0fa8007002e05ac1cc837907721c0411280150012009c00580c7002202da013c005001201c200ec0251cd1001600280150012031c724808b04863622008c0c9002e001c0438052800b004400a80c9002e001c00580530116031c2b881211dce006402b8004803300840218dd3040635a2008c011004a004400c80091bfa39a408880e9011608941dc80a51b11004600880210026006400881b5003a124c24a83b5078601fc6cc401d80fe040c0788ecd08360d9c1cc8ab9079219fc1094019803200840218019002a02cc306401980121cb2008c015018e39340048011004237fc0888231007e362a008c043004a010c114800b002e001c7028dcf1d2e037424a8d8f0ae2089c07886870ebe3b02004c015019200ac00680090a6a013c1c4839903e2004400e821b1ba6353c0448d928013009c00a80090032002474b401d819203140154011819200ac0068017049204ec05580fb036e007400882f70439009e02c801500520dfc00cc0c90056001c0638019022203a411283b9004e05fc09f874702fa3752013c0c90056009c088822f001a0154074825b0e0a04540638017000e0b7c192833f088200dc084803300d9016600a80c900520dfc02a802b018e04440748225077201640a48e1f014a36b202cc1491ccd00a600a8009819200ac1a58008801b005c039800c802b01dc02e802907ee007c00a807900c61b6471a85bb00b238cc71386290c76183c3088135030901e601483f70076188a00ac02907ee00ec31180770052017401d801b000e018c37d80170b1e03ac3188e351c6638bc00a86290bd215ac1f68bf480ab00ac0c38054808304441178354805301dc02e8017000e38d47168e3300f2389c01080431bda010407281051c6234fc0d580291c5501e631d8e2d1c5e018c08986ff131a024c715804f016a082202ec077002e01740058e271c5a38cc03a80a31c5501de03c804300ee389c29980771c4e096c088807d845e063202ac017000e0f0c2fd811700aa0fac1f281430cb101e601280778042010c0598e2e80e7081c5804029802e022c014402f816600ba038c01f1d010066297834500ae0062036c4b1131101a6088822501d20ee40a4817b1ac618a46b2405d8076023402e4067821e1d3c0964065808e036a030c0771b9501561e3807907e607fa011c3b9004500562978014808310740204015802a019a01dc039007501461a2801a809f007c068802a806f093405840278a2a))) (q (q (ReplayFast.packedGroup 4 0x1c00a80110012006c7418e09003a39c400680051a9e043c2a08ea100f60114751401d803600840088e82803700440048005002e001c03a801580de3a42008c00907ee001400b8007002a006c0158011001e3a5408f843f0de21dac174841b06ce008c1be401b802a00bc0048005007a39fa00ac02f00ea02bc00e400f800a00f4004400d83e60c62004c0090042003c02140098012009400a80cb001a37f47248e690036351c00b804b000a005c003804700ca056413b806703aa106c112896d0149006e31e80cb1c92005c024804700c23622006c01b000a007c704800d002234ec0188e0c803f006c0068009004e006c06580110052354c72a839b011600fc00f40298076006c00284430072040c766875100d1009e31e80170be6011c0288d92803f00140ae8d96802b032c00f8e7f1c9a005c082818300a2363a004c015001239ba00ac01500423a0200ac0050056004400a802708863a72013c02b001a00546a6805b1d31005600a8e8e8023001c00b825b002207541ad825b0a66063200ac02b000a037c0668389040a0102008c53300f9003e004803b0196007c0de800f1c9a058c086808b1b1d003e00f800f0166007c00785f300fe022c6c9400f837a006c0074009837a00ac74080b31d31001600a80c9004e0014008805f0012) (ReplayFast.packedGroup 2 0x59c249811f02063b9c7628335000a00240058d53001a35540018d4e801f003c0028d4a802300240108013002200240108013001202cc03580051a9d004621c82130011003e0728008800b00147844009805a00145654007806a0016008800907ee001406f80cd000e003c0268e90800f00440048005002e)) (q (ReplayFast.packedGroup 1 0xc02180e500120084021811f020604140908ee71d8a000469a8007003100060048ae30ce6003400380011b25000e00880090042010c004800f02f2) (ReplayFast.packedGroup 0 0x90042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28352 : (runProg 6 (evenMask 217) (s28352,get4 s28352 0) p28352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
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
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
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
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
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
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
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
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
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
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s28352 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4077,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1015,Z5068,Z1015,Z1015⟩,⟨(R (R Z2109 u9 9) u57 57),Z5954,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z3103 u116 116),(R Z7220 u74 74),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z300,Z4315,Z300,Z300⟩,⟨(R Z1355 u89 89),Z5250,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2273 112),(R Z6208 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3351,(R (R Z7581 u25 25) u89 89),Z3351,Z3351⟩⟩,⟨⟨Z557,Z4623,Z557,Z557⟩,⟨(R u96 Z1557 96),Z5453,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2471 48),(R (R Z6522 u25 25) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3575⟩,⟨⟨Z741,Z4877,Z741,Z741⟩,⟨(R (R Z1788 u3 3) u51 51),Z5713,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2946,Z6950,Z2946,Z2946⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4143,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5122,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2162 u34 34),(R Z6006 u116 116),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z3155 u117 117),(R (R Z7296 u25 25) u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4373,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1408 u89 89),Z5291,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u101 Z2330 101),Z6288,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3395,(R (R (R Z7720 u25 25) u89 89) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z616,Z4677,Z616,Z616⟩,⟨(R u96 Z1599 96),Z5543,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R Z6662 u116 116),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3651⟩,⟨⟨Z773,Z4927,Z773,Z773⟩,⟨(R u98 Z1845 98),Z5752,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2991,Z7008,Z2991,Z2991⟩,Z3868⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4199,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u85 Z1175 85),Z5173,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2208,Z6066,Z2208,Z2208⟩,⟨Z3250,Z7398,Z3250,Z3250⟩⟩,⟨⟨Z403,Z4427,Z403,Z403⟩,⟨(R u96 Z1451 96),Z5336,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2375 112),Z6348,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3437⟩,⟨⟨Z650,Z4723,Z650,Z650⟩,⟨(R u96 Z1645 96),Z5603,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6782 u25 25) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3719⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4985,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u101 (R u98 Z1955 98) 101),Z5816,(R u101 (R u98 Z1955 98) 101),(R u101 (R u98 Z1955 98) 101)⟩,⟨Z3026,(R (R Z7084 u25 25) u89 89),Z3026,Z3026⟩,Z3979⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4247,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1221 32),Z5217,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2235,Z6142,Z2235,Z2235⟩,⟨Z3319,(R Z7468 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z518,Z4527,Z518,Z518⟩,⟨Z1519,Z5381,Z1519,Z1519⟩,⟨(R u48 Z2408 48),(R (R Z6408 u25 25) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3495⟩,⟨⟨Z680,Z4769,Z680,Z680⟩,⟨(R u98 Z1749 98),Z5669,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z6868,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,Z3774⟩,⟨⟨Z969,Z5048,Z969,Z969⟩,⟨(R u48 Z2050 48),Z5852,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3049,Z7144,Z3049,Z3049⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z4107,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1023,Z5072,Z1023,Z1023⟩,⟨Z2119,(R Z5962 u74 74),Z2119,Z2119⟩,⟨Z3109,(R (R (R (R Z7242 u25 25) u74 74) u89 89) u116 116),Z3109,Z3109⟩⟩,⟨⟨Z320,Z4333,Z320,Z320⟩,⟨(R Z1359 u74 74),Z5256,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2280 112),(R Z6228 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3373,(R (R Z7587 u25 25) u89 89),Z3373,Z3373⟩⟩,⟨⟨(R Z563 u67 67),Z4633,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1561 96),Z5498,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2475 112),(R (R Z6532 u25 25) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3614⟩,⟨⟨Z746,Z4900,Z746,Z746⟩,⟨Z1797,Z5729,Z1797,Z1797⟩,⟨Z2965,(R (R Z6960 u25 25) u89 89),Z2965,Z2965⟩,Z3853⟩⟩,⟨⟨⟨Z178,Z4165,Z178,Z178⟩,⟨(R Z1116 u21 21),Z5133,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u98 Z2170 98),Z6030,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u54 Z3163 54),(R Z7326 u116 116),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z357,Z4397,Z357,Z357⟩,⟨(R u32 Z1419 32),Z5301,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u101 Z2338 101),Z6298,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3417,(R Z7776 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z621,Z4689,Z621,Z621⟩,⟨(R u96 Z1603 96),Z5563,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z6672 u116 116),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3658⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4932,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1857 98),Z5767,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2996,Z7021,Z2996,Z2996⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4213,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1186 85),Z5184,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2215,(R Z6080 u116 116),Z2215,Z2215⟩,⟨(R Z3261 u119 119),(R (R Z7412 u25 25) u89 89),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u65 Z447 65),Z4457,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1458 96),Z5357,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2385 112),(R (R Z6358 u25 25) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3445⟩,⟨⟨Z660,Z4731,Z660,Z660⟩,⟨(R u96 Z1649 96),Z5628,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u54 Z2748 54),Z6811,(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3758⟩,⟨⟨Z922,Z4996,Z922,Z922⟩,⟨Z1977,Z5825,Z1977,Z1977⟩,⟨Z3032,Z7094,Z3032,Z3032⟩,Z3987⟩⟩,⟨⟨⟨Z285,Z4259,Z285,Z285⟩,⟨(R u96 Z1236 96),Z5227,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2240,Z6162,Z2240,Z2240⟩,⟨Z3323,(R (R Z7490 u25 25) u89 89),Z3323,Z3323⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4543,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5395,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2430 112),Z6424,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3501⟩,⟨⟨Z697,Z4778,Z697,Z697⟩,⟨(R u98 Z1753 98),Z5684,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2840,(R (R Z6890 u25 25) u89 89),Z2840,Z2840⟩,Z3800⟩,⟨⟨(R Z984 u81 81),Z5055,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u112 Z2065 112),Z5859,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3054,Z7157,Z3054,Z3054⟩,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4119,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1037 u116 116),Z5084,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z2130 u97 97),Z5970,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7258 u74 74),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z326 u3 3),Z4345,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1384 u25 25),Z5265,(R Z1384 u25 25),(R Z1384 u25 25)⟩,⟨(R u112 Z2287 112),Z6244,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3380,(R (R (R Z7699 u25 25) u89 89) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z573,Z4643,Z573,Z573⟩,⟨(R u32 Z1575 32),Z5508,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2479 112),(R Z6580 u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3618⟩,⟨⟨Z761,Z4905,Z761,Z761⟩,⟨(R (R Z1813 u67 67) u97 97),Z5742,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2978,(R (R Z6985 u25 25) u89 89),Z2978,Z2978⟩,Z3859⟩⟩,⟨⟨⟨Z183,Z4173,Z183,Z183⟩,⟨(R u85 Z1127 85),Z5142,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨(R Z3205 u118 118),(R (R Z7350 u25 25) u89 89),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z374,Z4407,Z374,Z374⟩,⟨(R u32 Z1430 32),Z5305,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2344,Z6322,Z2344,Z2344⟩,⟨Z3425,(R Z7784 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z628,Z4701,Z628,Z628⟩,⟨(R u96 Z1607 96),Z5574,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2615 113),(R (R Z6720 u25 25) u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3701⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4940,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z5784,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z3005,(R (R (R Z7042 u25 25) u74 74) u89 89),Z3005,Z3005⟩,Z3880⟩⟩,⟨⟨⟨Z251,Z4229,Z251,Z251⟩,⟨Z1201,Z5192,Z1201,Z1201⟩,⟨Z2223,(R Z6104 u74 74),Z2223,Z2223⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7438 u25 25) u89 89) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z472,Z4481,Z472,Z472⟩,⟨(R (R Z1488 u21 21) u25 25),Z5363,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u112 Z2389 112),(R Z6378 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3456⟩,⟨⟨(R Z668 u69 69),Z4745,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1653 96),Z5636,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),(R (R Z6836 u25 25) u89 89),(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩,Z3762⟩,⟨⟨(R Z932 u81 81),Z5000,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u101 Z2014 101),Z5833,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z3041,(R (R Z7121 u25 25) u89 89),Z3041,Z3041⟩,Z3997⟩⟩,⟨⟨⟨Z291,Z4281,Z291,Z291⟩,⟨(R u96 Z1244 96),Z5235,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2248 48),(R Z6178 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3327,(R (R (R Z7516 u25 25) u89 89) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z541,Z4579,Z541,Z541⟩,⟨(R u32 Z1533 32),Z5407,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2434 112),Z6444,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3510⟩,⟨⟨(R Z723 u74 74),Z4814,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u98 Z1757 98),Z5696,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R Z2892 u116 116) u118 118),(R (R (R Z6906 u25 25) u74 74) u89 89),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,Z3816⟩,⟨⟨Z989,Z5059,Z989,Z989⟩,⟨(R u112 Z2073 112),Z5865,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3075,(R (R (R Z7191 u25 25) u74 74) u89 89),Z3075,Z3075⟩,Z4043⟩⟩⟩,⟨⟨⟨⟨Z158,Z4131,Z158,Z158⟩,⟨(R Z1041 u116 116),Z5096,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z2135 u97 97),(R (R Z5988 u25 25) u89 89),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3141,(R Z7264 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4361,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1403,Z5272,Z1403,Z1403⟩,⟨(R Z2317 u37 37),Z6268,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3386,(R (R (R Z7712 u25 25) u89 89) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z591,Z4663,Z591,Z591⟩,⟨(R u32 Z1579 32),Z5529,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2483 112),(R Z6630 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3644⟩,⟨⟨Z768,Z4916,Z768,Z768⟩,⟨Z1818,Z5746,Z1818,Z1818⟩,⟨Z2985,(R (R Z6991 u25 25) u89 89),Z2985,Z2985⟩,Z3863⟩⟩,⟨⟨⟨Z187,Z4183,Z187,Z187⟩,⟨(R u55 Z1155 55),Z5146,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z2202,Z6048,Z2202,Z2202⟩,⟨Z3211,Z7368,Z3211,Z3211⟩⟩,⟨⟨Z380,Z4415,Z380,Z380⟩,⟨(R u96 Z1444 96),Z5309,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2360 48),Z6340,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3432,(R Z7821 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R Z640 u9 9),Z4713,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1636 32),Z5585,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2645,(R Z6742 u116 116),Z2645,Z2645⟩,Z3708⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4953,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1924,Z5799,Z1924,Z1924⟩,⟨(R (R Z3020 u51 51) u57 57),Z7068,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3886⟩⟩,⟨⟨⟨Z262,Z4239,Z262,Z262⟩,⟨(R u32 Z1215 32),Z5203,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2230,Z6118,Z2230,Z2230⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7454,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4501,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u85 Z1506 85),Z5370,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2403 48),Z6396,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3488⟩,⟨⟨Z676,Z4757,Z676,Z676⟩,⟨(R u96 Z1657 96),Z5657,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u55 Z2795 55),Z6854,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3767⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5037,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u48 Z2035 48),Z5837,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3045,(R (R Z7127 u25 25) u89 89),Z3045,Z3045⟩,Z4011⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4299,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1327,Z5245,Z1327,Z1327⟩,⟨(R u48 Z2259 48),(R (R (R Z6192 u25 25) u74 74) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3335,Z7532,Z3335,Z3335⟩⟩,⟨⟨Z548,Z4611,Z548,Z548⟩,⟨(R u96 Z1547 96),Z5416,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2457 48),(R (R Z6506 u25 25) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3539⟩,⟨⟨Z737,Z4843,Z737,Z737⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5702,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2930 113),Z6932,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3821⟩,⟨⟨Z1005,Z5063,Z1005,Z1005⟩,⟨Z2084,Z5871,Z2084,Z2084⟩,⟨Z3082,(R Z7206 u74 74),Z3082,Z3082⟩,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4079,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1016,Z5069,Z1016,Z1016⟩,⟨Z2110,Z5956,Z2110,Z2110⟩,⟨(R Z3104 u116 116),(R (R Z7221 u74 74) u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z308,Z4319,Z308,Z308⟩,⟨(R (R Z1356 u74 74) u89 89),Z5253,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2274 112),(R (R Z6212 u74 74) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3352,(R (R (R Z7582 u25 25) u89 89) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z559 u67 67),Z4625,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1558 96),Z5459,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2472 112),(R (R Z6524 u25 25) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3589⟩,⟨⟨Z742,Z4879,Z742,Z742⟩,⟨(R (R Z1789 u3 3) u51 51),Z5714,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2958,Z6952,Z2958,Z2958⟩,Z3847⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4147,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5123,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u98 Z2164 98),(R Z6008 u116 116),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3156 u117 117),Z7304,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z353,Z4383,Z353,Z353⟩,⟨(R Z1409 u89 89),Z5293,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u101 Z2332 101),Z6290,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3397,(R (R (R Z7721 u25 25) u89 89) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R Z617 u74 74),Z4679,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1600 96),Z5547,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2506 113),(R Z6664 u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3652⟩,⟨⟨Z774,Z4928,Z774,Z774⟩,⟨(R u98 Z1846 98),Z5764,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2993,(R Z7016 u116 116),Z2993,Z2993⟩,Z3869⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4201,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u85 Z1177 85),Z5179,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2209,Z6074,Z2209,Z2209⟩,⟨(R Z3258 u119 119),(R (R Z7400 u25 25) u89 89),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z404,Z4435,Z404,Z404⟩,⟨(R u96 Z1452 96),Z5339,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2376 112),Z6350,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3439⟩,⟨⟨Z651,Z4725,Z651,Z651⟩,⟨(R u96 Z1646 96),Z5618,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6795 u25 25) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3733⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4987,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u101 (R u98 Z1957 98) 101),Z5820,(R u101 (R u98 Z1957 98) 101),(R u101 (R u98 Z1957 98) 101)⟩,⟨Z3029,Z7086,Z3029,Z3029⟩,Z3981⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4249,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1229 96),Z5221,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2236,Z6144,Z2236,Z2236⟩,⟨Z3320,Z7471,Z3320,Z3320⟩⟩,⟨⟨Z519,Z4529,Z519,Z519⟩,⟨(R u32 Z1520 32),Z5391,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2411 48),Z6414,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3496⟩,⟨⟨Z690,Z4772,Z690,Z690⟩,⟨(R u98 Z1750 98),Z5671,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R Z6871 u116 116),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,Z3793⟩,⟨⟨Z971,Z5049,Z971,Z971⟩,⟨(R u112 Z2058 112),Z5855,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3050,(R Z7152 u116 116),Z3050,Z3050⟩,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4109,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,Z5077,Z1027,Z1027⟩,⟨Z2121,(R Z5964 u74 74),Z2121,Z2121⟩,⟨Z3115,(R (R (R Z7245 u25 25) u74 74) u89 89),Z3115,Z3115⟩⟩,⟨⟨(R Z321 u3 3),Z4335,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1360,Z5257,Z1360,Z1360⟩,⟨(R u112 Z2281 112),Z6234,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3375,Z7598,Z3375,Z3375⟩⟩,⟨⟨(R Z564 u67 67),Z4635,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1572,Z5505,Z1572,Z1572⟩,⟨(R u112 Z2476 112),Z6574,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3615⟩,⟨⟨Z747,Z4902,Z747,Z747⟩,⟨Z1799,Z5733,Z1799,Z1799⟩,⟨(R (R Z2967 u50 50) u57 57),Z6962,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3854⟩⟩,⟨⟨⟨Z179,Z4167,Z179,Z179⟩,⟨(R u85 Z1122 85),Z5135,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u98 Z2176 98),Z6032,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u54 Z3175 54),(R (R Z7344 u25 25) u89 89),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z359,Z4399,Z359,Z359⟩,⟨(R u32 Z1420 32),Z5302,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u101 Z2339 101),(R (R Z6306 u25 25) u89 89),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3418,Z7779,Z3418,Z3418⟩⟩,⟨⟨Z622,Z4693,Z622,Z622⟩,⟨(R u96 Z1604 96),Z5564,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6704,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3660⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4933,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1859 98),Z5775,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2997,(R Z7025 u116 116),Z2997,Z2997⟩,Z3875⟩⟩,⟨⟨⟨Z247,Z4221,Z247,Z247⟩,⟨(R u85 Z1188 85),Z5185,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2217,Z6092,Z2217,Z2217⟩,⟨(R Z3262 u119 119),Z7416,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u65 Z450 65),Z4459,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1463,Z5359,Z1463,Z1463⟩,⟨(R u112 Z2386 112),(R (R Z6359 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3446⟩,⟨⟨Z663,Z4733,Z663,Z663⟩,⟨(R u96 Z1650 96),Z5629,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u54 Z2749 54),(R (R Z6830 u25 25) u89 89),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3759⟩,⟨⟨Z923,Z4997,Z923,Z923⟩,⟨(R u55 Z1996 55),Z5826,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z3034,(R (R Z7096 u25 25) u89 89),Z3034,Z3034⟩,Z3991⟩⟩,⟨⟨⟨Z288,Z4263,Z288,Z288⟩,⟨(R u96 Z1238 96),Z5230,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2242,Z6164,Z2242,Z2242⟩,⟨Z3324,Z7494,Z3324,Z3324⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4547,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z5396,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2431 112),(R Z6426 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3503⟩,⟨⟨(R Z719 u74 74),Z4779,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u98 Z1754 98),Z5692,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u55 (R u54 Z2841 54) 55),Z6892,(R u55 (R u54 Z2841 54) 55),(R u55 (R u54 Z2841 54) 55)⟩,Z3810⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5056,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u112 Z2067 112),Z5861,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3067,(R Z7175 u74 74),Z3067,Z3067⟩,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4121,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1038 u116 116),Z5089,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z2131 u97 97),Z5974,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7259 u74 74) u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z335,Z4353,Z335,Z335⟩,⟨Z1385,Z5266,Z1385,Z1385⟩,⟨Z2295,(R (R Z6250 u25 25) u89 89),Z2295,Z2295⟩,⟨Z3382,(R (R Z7702 u25 25) u89 89),Z3382,Z3382⟩⟩,⟨⟨Z574,Z4645,Z574,Z574⟩,⟨(R u32 Z1576 32),Z5513,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2480 112),Z6594,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3619⟩,⟨⟨Z763,Z4906,Z763,Z763⟩,⟨(R (R Z1814 u67 67) u97 97),Z5743,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2982,(R (R (R Z6986 u25 25) u89 89) u116 116),Z2982,Z2982⟩,Z3860⟩⟩,⟨⟨⟨Z184,Z4175,Z184,Z184⟩,⟨(R u85 Z1129 85),Z5143,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2193,Z6040,Z2193,Z2193⟩,⟨(R Z3206 u118 118),(R (R Z7351 u25 25) u89 89),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z377,Z4409,Z377,Z377⟩,⟨(R u32 Z1431 32),Z5306,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2349 48),(R Z6326 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3427,(R Z7786 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z634,Z4705,Z634,Z634⟩,⟨(R u96 Z1608 96),Z5576,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2616 113),(R Z6725 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3703⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4942,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z5785,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z3006,(R Z7044 u74 74),Z3006,Z3006⟩,Z3881⟩⟩,⟨⟨⟨Z255,Z4231,Z255,Z255⟩,⟨(R u32 Z1203 32),Z5196,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2224,Z6106,Z2224,Z2224⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7441 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z475,Z4483,Z475,Z475⟩,⟨(R Z1490 u21 21),Z5365,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2390 112),(R Z6380 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3460⟩,⟨⟨(R Z669 u69 69),Z4746,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1654 96),Z5648,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),(R (R Z6837 u25 25) u89 89),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩,Z3763⟩,⟨⟨(R Z933 u81 81),Z5001,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u101 Z2016 101),Z5834,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z3042,(R (R (R Z7122 u25 25) u89 89) u116 116),Z3042,Z3042⟩,Z3999⟩⟩,⟨⟨⟨Z292,Z4287,Z292,Z292⟩,⟨(R u96 Z1245 96),Z5241,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2249 48),(R Z6182 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3328,(R (R Z7519 u25 25) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z542,Z4583,Z542,Z542⟩,⟨(R u32 Z1534 32),Z5412,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2435 112),Z6448,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3512⟩,⟨⟨Z724,Z4822,Z724,Z724⟩,⟨(R u98 Z1758 98),Z5697,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u113 Z2921 113),(R Z6908 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3817⟩,⟨⟨Z992,Z5060,Z992,Z992⟩,⟨(R u112 Z2074 112),Z5868,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3077,(R Z7193 u74 74),Z3077,Z3077⟩,Z4045⟩⟩⟩,⟨⟨⟨⟨Z159,Z4135,Z159,Z159⟩,⟨(R u85 Z1070 85),Z5097,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2136,Z5996,Z2136,Z2136⟩,⟨Z3150,(R (R Z7272 u74 74) u116 116),Z3150,Z3150⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4363,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1404,Z5280,Z1404,Z1404⟩,⟨(R u101 Z2326 101),(R Z6270 u116 116),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3388,(R (R Z7715 u25 25) u89 89),Z3388,Z3388⟩⟩,⟨⟨Z611,Z4665,Z611,Z611⟩,⟨(R u32 Z1580 32),Z5537,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2484 112),(R Z6632 u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3645⟩,⟨⟨Z770,Z4921,Z770,Z770⟩,⟨Z1828,Z5747,Z1828,Z1828⟩,⟨Z2988,Z7002,Z2988,Z2988⟩,Z3864⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4185,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u55 Z1166 55),Z5147,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨Z2203,Z6050,Z2203,Z2203⟩,⟨(R u55 Z3222 55),Z7369,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z382,Z4417,Z382,Z382⟩,⟨(R u96 Z1445 96),Z5312,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2361 48),Z6342,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3433,(R Z7822 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R Z643 u9 9),Z4715,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1642 32),Z5586,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2646,(R (R (R Z6753 u25 25) u74 74) u89 89),Z2646,Z2646⟩,Z3710⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4959,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1946 u34 34) u37 37),Z5800,(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7071 u25 25) u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3973⟩⟩,⟨⟨⟨Z263,Z4241,Z263,Z263⟩,⟨(R u32 Z1216 32),Z5204,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2231,(R (R Z6126 u25 25) u89 89),Z2231,Z2231⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7458,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4505,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u85 Z1507 85),Z5374,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2404 48),(R (R Z6405 u25 25) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3489⟩,⟨⟨Z677,Z4758,Z677,Z677⟩,⟨(R u96 Z1658 96),Z5658,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u55 Z2796 55),(R Z6863 u116 116),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3769⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5043,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u48 Z2044 48),Z5847,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3046,Z7138,Z3046,Z3046⟩,Z4015⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4301,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1333,Z5247,Z1333,Z1333⟩,⟨(R u48 Z2260 48),(R Z6198 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3337,(R Z7533 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z550,Z4613,Z550,Z550⟩,⟨(R u96 Z1548 96),Z5417,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2461 48),(R (R Z6508 u25 25) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3564⟩,⟨⟨Z738,Z4848,Z738,Z738⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5704,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2933 113),(R (R Z6935 u25 25) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3822⟩,⟨⟨Z1008,Z5064,Z1008,Z1008⟩,⟨(R Z2105 u9 9),Z5872,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z3099 u116 116),(R Z7208 u74 74),(R Z3099 u116 116),(R Z3099 u116 116)⟩,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4103,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1017,Z5070,Z1017,Z1017⟩,⟨Z2113,Z5958,Z2113,Z2113⟩,⟨Z3105,(R (R (R Z7239 u25 25) u74 74) u89 89),Z3105,Z3105⟩⟩,⟨⟨Z309,Z4327,Z309,Z309⟩,⟨(R (R Z1357 u74 74) u89 89),Z5254,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2275 112),(R Z6224 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3357,(R (R Z7585 u25 25) u89 89),Z3357,Z3357⟩⟩,⟨⟨(R Z560 u67 67),Z4627,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1559 96),Z5482,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2473 112),(R (R Z6526 u25 25) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3591⟩,⟨⟨Z743,Z4882,Z743,Z743⟩,⟨(R (R Z1791 u3 3) u51 51),Z5720,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2959,Z6956,Z2959,Z2959⟩,Z3848⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4155,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1095,Z5126,Z1095,Z1095⟩,⟨Z2165,Z6018,Z2165,Z2165⟩,⟨(R Z3157 u117 117),(R (R Z7309 u25 25) u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z354,Z4387,Z354,Z354⟩,⟨Z1411,Z5298,Z1411,Z1411⟩,⟨(R u101 Z2335 101),Z6292,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3399,(R (R (R Z7722 u25 25) u89 89) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z618,Z4681,Z618,Z618⟩,⟨(R u96 Z1601 96),Z5560,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2508 113),(R Z6668 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3654⟩,⟨⟨Z775,Z4929,Z775,Z775⟩,⟨(R u98 Z1848 98),Z5765,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2994,Z7019,Z2994,Z2994⟩,Z3870⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4205,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1180,Z5180,Z1180,Z1180⟩,⟨Z2210,Z6076,Z2210,Z2210⟩,⟨(R Z3259 u119 119),Z7402,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z405,Z4445,Z405,Z405⟩,⟨(R u96 Z1456 96),Z5348,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2377 112),Z6352,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3441⟩,⟨⟨Z656,Z4727,Z656,Z656⟩,⟨(R u96 Z1647 96),Z5623,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6799,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3739⟩,⟨⟨Z920,Z4991,Z920,Z920⟩,⟨(R u101 Z1959 101),Z5821,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z3030,Z7088,Z3030,Z3030⟩,Z3983⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4251,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1232 96),Z5222,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2237,(R Z6146 u116 116),Z2237,Z2237⟩,⟨Z3321,(R Z7476 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z522,Z4535,Z522,Z522⟩,⟨(R u32 Z1521 32),Z5393,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2428 112),Z6416,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3498⟩,⟨⟨Z694,Z4774,Z694,Z694⟩,⟨(R u98 Z1751 98),Z5679,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z6873 u116 116),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,Z3794⟩,⟨⟨Z980,Z5050,Z980,Z980⟩,⟨(R u112 Z2061 112),Z5856,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3051,Z7155,Z3051,Z3051⟩,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4111,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,Z5078,Z1029,Z1029⟩,⟨Z2122,Z5966,Z2122,Z2122⟩,⟨Z3121,(R (R (R Z7246 u25 25) u74 74) u89 89),Z3121,Z3121⟩⟩,⟨⟨(R Z322 u3 3),Z4339,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1379,Z5262,Z1379,Z1379⟩,⟨(R u112 Z2285 112),Z6240,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3376,(R Z7612 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z565,Z4637,Z565,Z565⟩,⟨(R u32 Z1573 32),Z5506,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2477 112),Z6576,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3616⟩,⟨⟨Z748,Z4903,Z748,Z748⟩,⟨Z1808,Z5738,Z1808,Z1808⟩,⟨(R (R Z2971 u50 50) u57 57),Z6964,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3855⟩⟩,⟨⟨⟨Z181,Z4169,Z181,Z181⟩,⟨(R u85 Z1124 85),Z5137,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u98 Z2179 98),(R Z6034 u74 74),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3181,(R (R Z7346 u25 25) u89 89),Z3181,Z3181⟩⟩,⟨⟨Z365,Z4401,Z365,Z365⟩,⟨(R u32 Z1425 32),Z5303,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2340,(R (R Z6308 u25 25) u89 89),Z2340,Z2340⟩,⟨Z3420,Z7780,Z3420,Z3420⟩⟩,⟨⟨Z626,Z4695,Z626,Z626⟩,⟨(R u96 Z1605 96),Z5565,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2557 113),Z6710,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3672⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4935,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1869 u116 116),Z5776,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2998,(R Z7026 u116 116),Z2998,Z2998⟩,Z3878⟩⟩,⟨⟨⟨Z249,Z4223,Z249,Z249⟩,⟨Z1191,Z5186,Z1191,Z1191⟩,⟨Z2218,Z6094,Z2218,Z2218⟩,⟨Z3264,(R (R Z7435 u25 25) u89 89),Z3264,Z3264⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4463,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1466,Z5360,Z1466,Z1466⟩,⟨(R u112 Z2387 112),(R (R Z6360 u25 25) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3452⟩,⟨⟨(R Z665 u69 69),Z4734,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1651 96),Z5630,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u54 Z2750 54),(R (R Z6832 u25 25) u89 89),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3760⟩,⟨⟨(R Z930 u81 81),Z4998,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u101 Z2004 101),Z5827,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z3035,Z7100,Z3035,Z3035⟩,Z3993⟩⟩,⟨⟨⟨Z289,Z4269,Z289,Z289⟩,⟨(R u96 Z1241 96),Z5231,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2243 48),Z6168,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3325,(R (R Z7513 u25 25) u89 89),Z3325,Z3325⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4549,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5404,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2432 112),(R Z6428 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3505⟩,⟨⟨(R Z720 u74 74),Z4780,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u98 Z1755 98),Z5694,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R (R Z2887 u116 116) u118 118) u119 119),(R Z6895 u116 116),(R (R (R Z2887 u116 116) u118 118) u119 119),(R (R (R Z2887 u116 116) u118 118) u119 119)⟩,Z3813⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5057,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u112 Z2070 112),Z5862,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3073,(R (R (R Z7177 u25 25) u74 74) u89 89),Z3073,Z3073⟩,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4123,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1039 u116 116),Z5090,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z2133 u97 97),Z5978,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7262 u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z336,Z4355,Z336,Z336⟩,⟨Z1394,Z5267,Z1394,Z1394⟩,⟨Z2314,(R (R Z6252 u25 25) u89 89),Z2314,Z2314⟩,⟨Z3384,(R (R Z7703 u25 25) u89 89),Z3384,Z3384⟩⟩,⟨⟨Z588,Z4647,Z588,Z588⟩,⟨(R u32 Z1577 32),Z5524,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2481 112),Z6596,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3620⟩,⟨⟨Z766,Z4909,Z766,Z766⟩,⟨(R (R Z1815 u67 67) u97 97),Z5744,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2983,(R (R Z6989 u25 25) u89 89),Z2983,Z2983⟩,Z3861⟩⟩,⟨⟨⟨Z185,Z4177,Z185,Z185⟩,⟨(R Z1147 u118 118),Z5144,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2197,Z6042,Z2197,Z2197⟩,⟨(R Z3208 u118 118),(R (R Z7352 u25 25) u89 89),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z378,Z4411,Z378,Z378⟩,⟨(R u32 Z1432 32),Z5307,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2350 48),(R Z6328 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3428,Z7796,Z3428,Z3428⟩⟩,⟨⟨Z638,Z4709,Z638,Z638⟩,⟨(R u32 Z1628 32),Z5581,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2617 113),(R (R Z6737 u25 25) u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3704⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4946,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z5787,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z3009,Z7054,Z3009,Z3009⟩,Z3883⟩⟩,⟨⟨⟨Z256,Z4235,Z256,Z256⟩,⟨(R u32 Z1209 32),Z5198,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2226,Z6108,Z2226,Z2226⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7442 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z478,Z4489,Z478,Z478⟩,⟨(R u85 Z1500 85),Z5368,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2401,Z6390,Z2401,Z2401⟩,Z3462⟩,⟨⟨(R Z670 u69 69),Z4751,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1655 96),Z5649,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),(R (R Z6838 u25 25) u89 89),(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩,Z3764⟩,⟨⟨(R Z934 u81 81),Z5007,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u101 Z2018 101),Z5835,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z3043,(R (R Z7125 u25 25) u89 89),Z3043,Z3043⟩,Z4001⟩⟩,⟨⟨⟨Z293,Z4289,Z293,Z293⟩,⟨(R u96 Z1247 96),Z5242,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2254 48),(R Z6184 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3331,(R (R Z7520 u25 25) u89 89),Z3331,Z3331⟩⟩,⟨⟨Z544,Z4605,Z544,Z544⟩,⟨(R u32 Z1535 32),Z5413,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2436 112),(R (R Z6498 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3515⟩,⟨⟨Z735,Z4825,Z735,Z735⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5699,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2924 113),(R (R Z6921 u25 25) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3818⟩,⟨⟨Z993,Z5061,Z993,Z993⟩,⟨(R u112 Z2076 112),Z5869,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3078,(R Z7199 u74 74),Z3078,Z3078⟩,Z4047⟩⟩⟩,⟨⟨⟨⟨Z160,Z4137,Z160,Z160⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5104,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2146,Z6002,Z2146,Z2146⟩,⟨(R Z3152 u117 117),(R Z7275 u74 74),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4367,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1406,Z5286,Z1406,Z1406⟩,⟨Z2327,(R Z6272 u116 116),Z2327,Z2327⟩,⟨Z3393,(R (R Z7716 u25 25) u89 89),Z3393,Z3393⟩⟩,⟨⟨(R Z613 u74 74),Z4667,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1581 32),Z5540,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2485 112),Z6648,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3647⟩,⟨⟨Z771,Z4924,Z771,Z771⟩,⟨Z1843,Z5748,Z1843,Z1843⟩,⟨Z2989,(R Z7003 u116 116),Z2989,Z2989⟩,Z3866⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4187,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u55 Z1167 55),Z5148,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2204,(R (R Z6058 u25 25) u89 89),Z2204,Z2204⟩,⟨(R u55 Z3228 55),(R Z7377 u116 116),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z400,Z4419,Z400,Z400⟩,⟨(R u96 Z1446 96),Z5332,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2363 48),Z6344,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3434,Z7831,Z3434,Z3434⟩⟩,⟨⟨(R Z644 u9 9),Z4717,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1643 96),Z5592,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2647,(R Z6755 u74 74),Z2647,Z2647⟩,Z3715⟩,⟨⟨Z883,Z4965,Z883,Z883⟩,⟨(R u101 (R u98 Z1951 98) 101),Z5813,(R u101 (R u98 Z1951 98) 101),(R u101 (R u98 Z1951 98) 101)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7073,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3975⟩⟩,⟨⟨⟨Z267,Z4243,Z267,Z267⟩,⟨(R u32 Z1218 32),Z5211,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2232,(R (R Z6128 u25 25) u89 89),Z2232,Z2232⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7459,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4509,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u85 Z1512 85),Z5376,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2405 48),(R (R Z6406 u25 25) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3491⟩,⟨⟨Z678,Z4763,Z678,Z678⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5666,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u55 Z2797 55),Z6866,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3771⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5046,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u48 Z2047 48),Z5848,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3047,Z7142,Z3047,Z3047⟩,Z4017⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4303,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1348,Z5248,Z1348,Z1348⟩,⟨(R u48 Z2261 48),(R Z6200 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3339,(R Z7546 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z551,Z4615,Z551,Z551⟩,⟨(R u96 Z1549 96),Z5436,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2466 48),(R (R (R Z6510 u25 25) u89 89) u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3566⟩,⟨⟨Z739,Z4854,Z739,Z739⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5706,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2936 113),(R Z6940 u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3823⟩,⟨⟨Z1010,Z5066,Z1010,Z1010⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z5887 u74 74),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z3100 u116 116),(R (R (R Z7216 u25 25) u74 74) u89 89),(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4105,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,Z5071,Z1018,Z1018⟩,⟨Z2116,Z5960,Z2116,Z2116⟩,⟨Z3108,(R (R (R Z7241 u25 25) u74 74) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z310,Z4331,Z310,Z310⟩,⟨(R (R Z1358 u74 74) u89 89),Z5255,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2279 112),(R Z6226 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3372,(R (R Z7586 u25 25) u89 89),Z3372,Z3372⟩⟩,⟨⟨(R Z562 u67 67),Z4629,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1560 96),Z5492,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2474 112),(R (R Z6528 u25 25) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3613⟩,⟨⟨Z745,Z4893,Z745,Z745⟩,⟨Z1796,Z5726,Z1796,Z1796⟩,⟨Z2962,Z6957,Z2962,Z2962⟩,Z3850⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4159,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u54 Z1114 54),Z5127,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u98 Z2167 98),Z6020,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3158,(R (R Z7321 u25 25) u89 89),Z3158,Z3158⟩⟩,⟨⟨Z356,Z4389,Z356,Z356⟩,⟨(R u32 Z1414 32),Z5299,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u101 Z2336 101),Z6294,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3412,(R (R Z7731 u25 25) u89 89),Z3412,Z3412⟩⟩,⟨⟨Z620,Z4685,Z620,Z620⟩,⟨(R u96 Z1602 96),Z5562,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2512 113),(R Z6670 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3656⟩,⟨⟨Z777,Z4931,Z777,Z777⟩,⟨Z1853,Z5766,Z1853,Z1853⟩,⟨Z2995,Z7020,Z2995,Z2995⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4211,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1185 85),Z5183,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2212,(R Z6078 u116 116),Z2212,Z2212⟩,⟨Z3260,Z7404,Z3260,Z3260⟩⟩,⟨⟨(R u65 Z443 65),Z4455,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1457 96),Z5353,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2378 112),(R (R Z6357 u25 25) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3443⟩,⟨⟨Z657,Z4729,Z657,Z657⟩,⟨(R u96 Z1648 96),Z5625,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6807 u25 25) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3756⟩,⟨⟨Z921,Z4992,Z921,Z921⟩,⟨(R u98 Z1963 98),Z5824,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z3031,Z7092,Z3031,Z3031⟩,Z3985⟩⟩,⟨⟨⟨Z284,Z4255,Z284,Z284⟩,⟨(R u96 Z1235 96),Z5223,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2238,(R Z6148 u116 116),Z2238,Z2238⟩,⟨Z3322,(R Z7478 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z531,Z4537,Z531,Z531⟩,⟨(R u32 Z1522 32),Z5394,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2429 112),Z6422,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3500⟩,⟨⟨Z695,Z4775,Z695,Z695⟩,⟨(R u98 Z1752 98),Z5681,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6887,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,Z3799⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5053,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u112 Z2064 112),Z5857,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3052,Z7156,Z3052,Z3052⟩,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4115,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1036,Z5083,Z1036,Z1036⟩,⟨Z2128,Z5968,Z2128,Z2128⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R (R Z7247 u25 25) u74 74) u89 89),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z323 u3 3),Z4343,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1380,Z5263,Z1380,Z1380⟩,⟨(R u112 Z2286 112),Z6242,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3378,(R (R Z7698 u25 25) u89 89),Z3378,Z3378⟩⟩,⟨⟨Z567,Z4639,Z567,Z567⟩,⟨(R u32 Z1574 32),Z5507,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2478 112),(R Z6578 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3617⟩,⟨⟨Z749,Z4904,Z749,Z749⟩,⟨(R Z1812 u97 97),Z5741,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2975,(R (R Z6983 u25 25) u89 89),Z2975,Z2975⟩,Z3858⟩⟩,⟨⟨⟨Z182,Z4171,Z182,Z182⟩,⟨(R u85 Z1126 85),Z5141,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2185 u74 74),(R Z6036 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3190,(R (R (R Z7347 u25 25) u89 89) u116 116),Z3190,Z3190⟩⟩,⟨⟨Z366,Z4405,Z366,Z366⟩,⟨(R u32 Z1426 32),Z5304,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u101 Z2341 101),Z6314,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3424,Z7781,Z3424,Z3424⟩⟩,⟨⟨Z627,Z4699,Z627,Z627⟩,⟨(R u96 Z1606 96),Z5573,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6712,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3699⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4936,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u101 Z1899 101),Z5778,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2999,(R Z7039 u74 74),Z2999,Z2999⟩,Z3879⟩⟩,⟨⟨⟨Z250,Z4227,Z250,Z250⟩,⟨(R Z1199 u119 119),Z5189,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2219,(R Z6102 u74 74),Z2219,Z2219⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7437 u25 25) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z471,Z4467,Z471,Z471⟩,⟨(R (R Z1487 u21 21) u25 25),Z5362,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u112 Z2388 112),Z6374,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3454⟩,⟨⟨(R Z666 u69 69),Z4739,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1652 96),Z5634,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u54 Z2754 54),(R (R (R Z6833 u25 25) u89 89) u116 116),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3761⟩,⟨⟨(R Z931 u81 81),Z4999,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u101 Z2007 101),Z5832,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z3037,(R (R Z7119 u25 25) u89 89),Z3037,Z3037⟩,Z3995⟩⟩,⟨⟨⟨Z290,Z4275,Z290,Z290⟩,⟨(R u96 Z1242 96),Z5234,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2247 48),(R Z6176 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3326,(R (R Z7515 u25 25) u89 89),Z3326,Z3326⟩⟩,⟨⟨Z539,Z4575,Z539,Z539⟩,⟨(R u32 Z1532 32),Z5405,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2433 112),Z6440,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3506⟩,⟨⟨Z721,Z4787,Z721,Z721⟩,⟨(R u98 Z1756 98),Z5695,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R (R (R Z2888 u116 116) u118 118) u119 119),(R Z6903 u74 74),(R (R (R Z2888 u116 116) u118 118) u119 119),(R (R (R Z2888 u116 116) u118 118) u119 119)⟩,Z3814⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5058,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u112 Z2071 112),Z5864,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3074,(R Z7179 u74 74),Z3074,Z3074⟩,Z4041⟩⟩⟩,⟨⟨⟨⟨Z141,Z4127,Z141,Z141⟩,⟨(R Z1040 u116 116),Z5095,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z2134 u97 97),(R (R Z5986 u25 25) u89 89),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3138,(R Z7263 u74 74),Z3138,Z3138⟩⟩,⟨⟨Z346,Z4359,Z346,Z346⟩,⟨Z1395,Z5271,Z1395,Z1395⟩,⟨(R Z2316 u37 37),Z6260,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3385,(R (R Z7704 u25 25) u89 89),Z3385,Z3385⟩⟩,⟨⟨Z590,Z4659,Z590,Z590⟩,⟨(R u32 Z1578 32),Z5526,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2482 112),Z6600,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3642⟩,⟨⟨Z767,Z4910,Z767,Z767⟩,⟨(R (R Z1817 u67 67) u97 97),Z5745,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2984,(R (R Z6990 u25 25) u89 89),Z2984,Z2984⟩,Z3862⟩⟩,⟨⟨⟨Z186,Z4179,Z186,Z186⟩,⟨Z1148,Z5145,Z1148,Z1148⟩,⟨Z2201,Z6046,Z2201,Z2201⟩,⟨(R Z3210 u118 118),Z7367,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z379,Z4413,Z379,Z379⟩,⟨(R u96 Z1440 96),Z5308,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2351 48),Z6338,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3430,(R Z7820 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R Z639 u9 9),Z4711,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1629 32),Z5583,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R Z2626 u116 116) u119 119),Z6741,(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩,Z3706⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4948,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z5788,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z3018,(R (R Z7057 u25 25) u89 89),Z3018,Z3018⟩,Z3885⟩⟩,⟨⟨⟨Z261,Z4237,Z261,Z261⟩,⟨(R u32 Z1210 32),Z5202,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2229,Z6110,Z2229,Z2229⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7443 u25 25) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4497,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u85 Z1501 85),Z5369,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2402 48),Z6394,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3465⟩,⟨⟨Z671,Z4754,Z671,Z671⟩,⟨(R u96 Z1656 96),Z5652,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z6849,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,Z3765⟩,⟨⟨Z936,Z5015,Z936,Z936⟩,⟨(R Z2028 u119 119),Z5836,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3044,(R (R Z7126 u25 25) u89 89),Z3044,Z3044⟩,Z4009⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4297,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1307,Z5243,Z1307,Z1307⟩,⟨(R u48 Z2255 48),(R (R (R Z6190 u25 25) u74 74) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3333,(R (R Z7521 u25 25) u89 89),Z3333,Z3333⟩⟩,⟨⟨Z545,Z4607,Z545,Z545⟩,⟨(R u96 Z1546 96),Z5414,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2437 112),(R (R Z6500 u25 25) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3528⟩,⟨⟨Z736,Z4839,Z736,Z736⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5701,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2927 113),Z6923,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3820⟩,⟨⟨Z999,Z5062,Z999,Z999⟩,⟨Z2083,Z5870,Z2083,Z2083⟩,⟨Z3081,(R (R (R Z7204 u25 25) u74 74) u89 89),Z3081,Z3081⟩,Z4051⟩⟩⟩,⟨⟨⟨⟨Z161,Z4141,Z161,Z161⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5107,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2158 u34 34),Z6004,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z3153 u117 117),(R (R Z7282 u74 74) u116 116),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z350 u69 69),Z4369,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1407 u89 89),Z5288,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u101 Z2329 101),Z6284,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3394,(R (R Z7717 u25 25) u89 89),Z3394,Z3394⟩⟩,⟨⟨(R Z614 u74 74),Z4671,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1582 32),Z5541,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2487 112),Z6652,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3649⟩,⟨⟨Z772,Z4926,Z772,Z772⟩,⟨(R Z1844 u34 34),Z5749,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2990,Z7007,Z2990,Z2990⟩,Z3867⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4197,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1169 u21 21),Z5160,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2205,(R (R Z6060 u25 25) u89 89),Z2205,Z2205⟩,⟨Z3234,Z7380,Z3234,Z3234⟩⟩,⟨⟨Z401,Z4421,Z401,Z401⟩,⟨(R u96 Z1450 96),Z5334,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2364 48),Z6346,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3436,Z7832,Z3436,Z3436⟩⟩,⟨⟨Z645,Z4719,Z645,Z645⟩,⟨(R u96 Z1644 96),Z5597,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2648,(R (R Z6768 u25 25) u89 89),Z2648,Z2648⟩,Z3716⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4979,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u101 Z1954 101),Z5814,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7076 u116 116),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3977⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4245,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1219 32),Z5213,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2233,Z6134,Z2233,Z2233⟩,⟨Z3317,Z7460,Z3317,Z3317⟩⟩,⟨⟨Z512,Z4521,Z512,Z512⟩,⟨(R Z1515 u89 89),Z5378,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2407 48),(R (R Z6407 u25 25) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3493⟩,⟨⟨Z679,Z4768,Z679,Z679⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5668,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u55 Z2807 55),Z6867,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3773⟩,⟨⟨Z967,Z5047,Z967,Z967⟩,⟨(R u48 Z2048 48),Z5849,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3048,Z7143,Z3048,Z3048⟩,Z4019⟩⟩,⟨⟨⟨Z299,Z4311,Z299,Z299⟩,⟨(R (R Z1354 u74 74) u89 89),Z5249,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2269 112),(R Z6206 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3341,(R (R Z7579 u25 25) u89 89),Z3341,Z3341⟩⟩,⟨⟨Z554,Z4619,Z554,Z554⟩,⟨(R u96 Z1556 96),Z5441,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2467 48),(R (R (R Z6512 u25 25) u89 89) u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3572⟩,⟨⟨Z740,Z4859,Z740,Z740⟩,⟨Z1765,Z5707,Z1765,Z1765⟩,⟨(R Z2942 u89 89),(R (R Z6948 u25 25) u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3824⟩,⟨⟨Z1014,Z5067,Z1014,Z1014⟩,⟨(R (R Z2108 u9 9) u57 57),Z5918,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3101,(R Z7218 u74 74),Z3101,Z3101⟩,Z4069⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28352 ok28352)
