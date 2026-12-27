import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s39467 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391789) (lf 9076428662987640897544) (lf 90117)) (node (lf 125905692598437) (lf 1144026463994478627) (lf 125905692598437) (lf 125905692598437)) (node (lf 50033081278475) (lf 9150341752166807830558) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638257863) (lf 9372081006510169096264) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3440993) (lf 9002902897670079692812) (lf 1155085)) (node (lf 7583703081) (lf 7896026197850478526480) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 7895990182247599030312) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768820) (lf 1157533965012746248) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 114908697059469) (lf 819734301515366416) (lf 1107970178647638042) (lf 114908697059469)) (node (lf 12416622745) (lf 7600842268271616311320) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 7600977387255553949740) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979451) (lf 1157536165243994138) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120407194837147) (lf 1144006672785104936) (lf 14093533234) (lf 120407194837147)) (node (lf 1056829) (lf 9297870667660967264284) (lf 1056829) (lf 1056829)) (node (lf 14832853149) (lf 7896107283534492270646) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 13288611910) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 945830694041829384) (lf 2483134469)) (node (lf 1384489) (lf 1080981565829988419) (lf 1384489) (lf 1384489)) (node (lf 12249124504285802504204) (lf 7379517371482252951582) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 136905372803273) (lf 9372062994310682837068) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112710479093893) (lf 3244397) (lf 9002749776382260445198) (lf 112710479093893)) (node (lf 1378133375436873762) (lf 6198808653873847435288) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 133605092909203) (lf 7896026211044618059816) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298262528114529304756) (lf 10805673996) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14295474323) (lf 900827138058944536) (lf 90163309232164) (lf 14295474323)) (node (lf 16845856923) (lf 7822239225953552613400) (lf 16845856923) (lf 16845856923)) (node (lf 14564270233) (lf 9371765740242601426990) (lf 14564270233) (lf 14564270233)) (node (lf 1144052310303523002) (lf 1157536165915082788) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 85837127663781805736280076) (lf 981891932828155950) (lf 1044950569250865202) (lf 85837127663781805736280076)) (node (lf 2105505) (lf 8043555121041219354652) (lf 2105505) (lf 2105505)) (node (lf 6375989279) (lf 9298122883533751631926) (lf 6375989279) (lf 6375989279)) (node (lf 3211535) (lf 17248977012) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40134925950981) (lf 3424585) (lf 945830695786921992) (lf 40134925950981)) (node (lf 1044936280432255140) (lf 1135039055815114787) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 6375989319) (lf 7527172388865490616350) (lf 6375989319) (lf 6375989319)) (node (lf 1639371844329504812) (lf 8855419057754612645974) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 43432789794827) (lf 3228023) (lf 1107963581577969678) (lf 43432789794827)) (node (lf 31339772796967) (lf 7600770210677578252312) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206611) (lf 8043681228427855724584) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204310421687) (lf 88520215904270) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 954862087519273092) (lf 1144000075715338268) (lf 134151425392676) (lf 954862087519273092)) (node (lf 16980091067) (lf 9298059816646293913624) (lf 16980091067) (lf 16980091067)) (node (lf 121510733373595) (lf 8855364992568851546158) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513900345000124) (lf 141300800765990) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6375596047) (lf 963877534855512118) (lf 137452510462026) (lf 6375596047)) (node (lf 113812943986823) (lf 8043618171436002656284) (lf 113812943986823) (lf 113812943986823)) (node (lf 729169) (lf 8855355991966666555450) (lf 729169) (lf 729169)) (node (lf 3473689) (lf 1157540566511796298) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110511187435657) (lf 3195219) (lf 9076536751577721241612) (lf 110511187435657)) (node (lf 11879686285) (lf 7600761199080276983824) (lf 11879686285) (lf 11879686285)) (node (lf 1712209) (lf 8043744273325080887326) (lf 1712209) (lf 1712209)) (node (lf 140753663492272) (lf 9372081032898448162936) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 113811198828687) (lf 3309947) (lf 9002920913168100835342) (lf 113811198828687)) (node (lf 16510337207) (lf 7822176175558769311768) (lf 16510337207) (lf 16510337207)) (node (lf 119311441748167) (lf 8043744278822639026216) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950812216) (lf 1098966829294845966) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 972878685320454280) (lf 1080950779504255006) (lf 16375513126) (lf 972878685320454280)) (node (lf 12819325111) (lf 9372026936926361485336) (lf 12819325111) (lf 12819325111)) (node (lf 9224362949183415074970) (lf 8043618184630142189620) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1056895) (lf 108856349179937) (lf 1056895) (lf 1056895))) (node (node (lf 1319071) (lf 963880277192015939) (lf 9076707920249398837318) (lf 1319071)) (node (lf 12101532530700077023240) (lf 9371927859933582409756) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 2105553) (lf 9372080998813587701818) (lf 2105553) (lf 2105553)) (node (lf 3490079) (lf 1126027460996972648) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548875) (lf 3162419) (lf 78074452492296) (lf 548875)) (node (lf 125906229502117) (lf 981897974504865859) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175256454401242972170) (lf 8043555122140730982430) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 66528037642313) (lf 9298086866831360507980) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42332338626565) (lf 3539297) (lf 8560235083095773691916) (lf 42332338626565)) (node (lf 11879702673) (lf 7896107262643771342864) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 6715425583125804515368) (lf 14027399313) (lf 14027399313)) (node (lf 134706483601589) (lf 141296371859464) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 6493974569610265067656) (lf 1080943082922860560) (lf 1107970178647736346) (lf 6493974569610265067656)) (node (lf 16711622809) (lf 8855220865286147522584) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 9298140892434703007788) (lf 5973385241) (lf 5973385241)) (node (lf 1702428837122097210) (lf 1157559254988521498) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 120409073901723) (lf 918828887084392492) (lf 16509747250) (lf 120409073901723)) (node (lf 1564849) (lf 6641584557038233780252) (lf 1564849) (lf 1564849)) (node (lf 16980353229) (lf 9371846809433940754486) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 13557047370) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155205) (lf 3473729) (lf 111059801817096) (lf 1155205)) (node (lf 57727112241189) (lf 1144031966183538774) (lf 57727112241189) (lf 57727112241189)) (node (lf 990906280989769868) (lf 9150404802561591132190) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9150666052579048063176) (lf 9150548944137946316878) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 918820095555379332) (lf 3244399) (lf 9529769998) (lf 918820095555379332)) (node (lf 64324987412517) (lf 7379400274593406222360) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929206032956583854226) (lf 9371765736944066543656) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827109511223) (lf 945844441829752844) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12147957893) (lf 963877532842246168) (lf 1107975676205776932) (lf 12147957893)) (node (lf 4094124077) (lf 9297978751853001097240) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905947) (lf 7527172397661583638574) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732019261) (lf 1157559255659610148) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14832345243) (lf 1144009971319988270) (lf 111063962566726) (lf 14832345243)) (node (lf 614467) (lf 8043591149838238384156) (lf 614467) (lf 614467)) (node (lf 17114587355) (lf 9150666024534118629430) (lf 17114587355) (lf 17114587355)) (node (lf 3375377) (lf 17249026170) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40134926082057) (lf 3195211) (lf 639588116256112652) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 1144046255204073539) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912858300559) (lf 8043681222930297585694) (lf 114912858300559) (lf 114912858300559)) (node (lf 7583948847) (lf 9298239994716249522262) (lf 7583948847) (lf 7583948847))) (node (node (lf 9961593097067841052682) (lf 3375481) (lf 115458251046926) (lf 9961593097067841052682)) (node (lf 4228309043) (lf 8855148807692109463576) (lf 4228309043) (lf 4228309043)) (node (lf 16443482325) (lf 9371846801737359360040) (lf 16443482325) (lf 16443482325)) (node (lf 140204310192311) (lf 9530515470) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5838921759) (lf 783713201077731358) (lf 7748524313849688014884) (lf 5838921759)) (node (lf 12684992669) (lf 7822347312344609701912) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066907) (lf 8855401021365870575662) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523833463) (lf 10805411878) (lf 8523833463) (lf 8523833463))) (node (node (lf 122606218076303) (lf 1135007169977540662) (lf 135254024044626) (lf 122606218076303)) (node (lf 118211393151111) (lf 9371783744745506291740) (lf 118211393151111) (lf 118211393151111)) (node (lf 1827037) (lf 8043735281518988918842) (lf 1827037) (lf 1827037)) (node (lf 3244315) (lf 1157559258209747018) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7379382255801213173892) (lf 3342675) (lf 9395650572) (lf 7379382255801213173892)) (node (lf 103915460010125) (lf 6862900443329807499280) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465169) (lf 9298140884738121613342) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 17247862817) (lf 16577896691) (lf 16577896691))) (node (node (lf 927837191354318991) (lf 3416479) (lf 9002956941965119864846) (lf 927837191354318991)) (node (lf 8120639543) (lf 9150341748868272947224) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068499) (lf 9150566937645734903848) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775554777) (lf 1157562552718147598) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 50029859676187) (lf 1144001175226966046) (lf 945864778902454310) (lf 50029859676187)) (node (lf 12819292335) (lf 6346391615862070296604) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 8855355988668131672116) (lf 6241869901) (lf 6241869901)) (node (lf 2105599) (lf 111061479538738) (lf 2105599) (lf 2105599))) (node (node (lf 303139) (lf 1135017065582231619) (lf 1126008766681940038) (lf 303139)) (node (lf 119310502125705) (lf 9372080982320913285148) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892581) (lf 8855365006862502707272) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 141303753916524) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 9076437670186895654920) (lf 1597573)) (node (lf 1026919682362613892) (lf 1144027563506122819) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 113263389532354) (lf 7379481342685233922078) (lf 113263389532354) (lf 113263389532354)) (node (lf 1621361844068098088) (lf 9298122895628379537484) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 42333143932933) (lf 3260771) (lf 84671925010446) (lf 42333143932933)) (node (lf 16174686381) (lf 8855364976076177129488) (lf 16174686381) (lf 16174686381)) (node (lf 1522263958689046594) (lf 7896017203845363302440) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139104664461525) (lf 725157614727577612) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7674638256168252833928) (lf 756688304778575896) (lf 127553684439066) (lf 7674638256168252833928)) (node (lf 67624193450035) (lf 6715425574329711493144) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384981) (lf 9298276000423524368428) (lf 14564384981) (lf 14564384981)) (node (lf 139105067032763) (lf 90170758316068) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 981886983818403986) (lf 1080958476085649452) (lf 1044943972181000242) (lf 981886983818403986)) (node (lf 1548465) (lf 7600815248872875294748) (lf 1548465) (lf 1548465)) (node (lf 6376087639) (lf 7896134305132256542774) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 14093918290) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 134149546344456) (lf 13355786375)) (node (lf 89464347826477860678582280) (lf 1117012562409111619) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120960239378572) (lf 7600896314765679738910) (lf 120960239378572) (lf 120960239378572)) (node (lf 9150666052579047833768) (lf 9298239990318203011150) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7527046286980976582788) (lf 3408241) (lf 1107963581577871374) (lf 7527046286980976582788)) (node (lf 12416622757) (lf 6198817661073102192664) (lf 12416622757) (lf 12416622757)) (node (lf 64327672045651) (lf 7896044225443127574568) (lf 64327672045651) (lf 64327672045651)) (node (lf 1684415537923153974) (lf 88520082161676) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 14295474309) (lf 1143997876692082712) (lf 90167201644580) (lf 14295474309)) (node (lf 4094074909) (lf 7896044216647034552344) (lf 4094074909) (lf 4094074909)) (node (lf 67626072629275) (lf 8043681231726390607918) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658288700) (lf 17247387686) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14832345229) (lf 1080962874132160564) (lf 134153707094086) (lf 14832345229)) (node (lf 1728707) (lf 7896026204447548293148) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 9372062982216054931510) (lf 14967038111) (lf 14967038111)) (node (lf 3490065) (lf 1157552660871446598) (lf 3490065) (lf 3490065)))) (node (node (node (lf 92918464454791) (lf 3342667) (lf 9076437672385918910476) (lf 92918464454791)) (node (lf 1523884) (lf 1144052852273938499) (lf 1523884) (lf 1523884)) (node (lf 122609439694991) (lf 8043699237328807100446) (lf 122609439694991) (lf 122609439694991)) (node (lf 201218144714798) (lf 9372081014206750490710) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 96216999387271) (lf 3473785) (lf 135249460641806) (lf 96216999387271)) (node (lf 4228309031) (lf 6346436649659320827928) (lf 4228309031) (lf 4228309031)) (node (lf 5973401683) (lf 9371864816135868874792) (lf 5973401683) (lf 5973401683)) (node (lf 9372063017957968232630) (lf 909805195020738574) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 152837888065566) (lf 878304192522305566) (lf 9224480012531250675748) (lf 152837888065566)) (node (lf 4228341815) (lf 9150512885654113337368) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855819) (lf 9298239972726016966702) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711704186634616894) (lf 135250735710246) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 999903581619609754) (lf 963872580610580538) (lf 137454523727976) (lf 999903581619609754)) (node (lf 7896134315035445444742) (lf 9371846795140289593372) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1826977) (lf 9371909862027747311674) (lf 1826977) (lf 1826977)) (node (lf 3375389) (lf 141301337915474) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7379454317793767399556) (lf 3539285) (lf 111060070252556) (lf 7379454317793767399556)) (node (lf 3154436111) (lf 8043492064049366286352) (lf 3154436111) (lf 3154436111)) (node (lf 7583965257) (lf 9372026940224896368670) (lf 7583965257) (lf 7583965257)) (node (lf 16577880275) (lf 725156514947497992) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854089) (lf 3539325) (lf 1125977980356362254) (lf 26939175854089)) (node (lf 3825541145) (lf 7379472332187444281368) (lf 3825541145) (lf 3825541145)) (node (lf 999917878962176198) (lf 9372080988917983051816) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 136905641107641) (lf 141297579245594) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 50029859659787) (lf 918841537642201128) (lf 1107996566926999590) (lf 50029859659787)) (node (lf 17114325167) (lf 7379409283991684235292) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 9372026952319524274228) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 141302814277682) (lf 3162371) (lf 3162371))) (node (node (lf 29140078370853) (lf 963882476215304259) (lf 9076843030437243453514) (lf 29140078370853)) (node (lf 1044953874766045382) (lf 6715371534432717832222) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1892547) (lf 8855401035659521736776) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 1157562559563251828) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 106662426886276) (lf 3424565) (lf 1125974681820905480) (lf 106662426886276)) (node (lf 10846928735012546469922) (lf 1135023662652096579) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 59928820162635) (lf 6862999530218191224862) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803301) (lf 9150666036628746534988) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 95118293082253) (lf 3211625) (lf 738668407570071566) (lf 95118293082253)) (node (lf 32439284441139) (lf 9372026932528314974224) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361361107) (lf 7379517376979811090472) (lf 133605361361107) (lf 133605361361107)) (node (lf 9298276040563618513108) (lf 738678858970333196) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537345171) (lf 878300893584719896) (lf 137449289236506) (lf 10537345171)) (node (lf 12685107355) (lf 6863008534118911098904) (lf 12685107355) (lf 12685107355)) (node (lf 14564368585) (lf 7600869301964008489006) (lf 14564368585) (lf 14564368585)) (node (lf 1144052860663513306) (lf 11007172644) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 51129237069837) (lf 900815587818102830) (lf 1126008766681628722) (lf 51129237069837)) (node (lf 1515681) (lf 9297915703657241051164) (lf 1515681) (lf 1515681)) (node (lf 6376054863) (lf 9371900852629469298742) (lf 6376054863) (lf 6376054863)) (node (lf 3293449) (lf 17248878696) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13745036271621) (lf 3293511) (lf 9002920909869565952008) (lf 13745036271621)) (node (lf 128105521160357) (lf 1144034165206794330) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302214727) (lf 8855274911780210950174) (lf 5302214727) (lf 5302214727)) (node (lf 62129722466349) (lf 9372081009808703979598) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 25840603766799) (lf 3506545) (lf 909805195020877838) (lf 25840603766799)) (node (lf 134702859460773) (lf 6715326495137909162008) (lf 134702859460773) (lf 134702859460773)) (node (lf 1531287651155091538) (lf 7527172394363048755240) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 140204444672215) (lf 1157560353560641548) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 954848893111255172) (lf 963856087936163868) (lf 111061680865316) (lf 954848893111255172)) (node (lf 8389107741) (lf 7896107267041817853976) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439179) (lf 8043699246124900122670) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245757) (lf 2105382) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 4228112411) (lf 927841584031490102) (lf 127556905664586) (lf 4228112411)) (node (lf 1468220762355195970) (lf 7379535384781250838556) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 778329) (lf 8043681238323460374586) (lf 778329) (lf 778329)) (node (lf 3293463) (lf 1157560357452955718) (lf 3293463) (lf 3293463)))) (node (node (node (lf 110512261111943) (lf 3359055) (lf 7748326142271943819276) (lf 110512261111943)) (node (lf 59926403915789) (lf 7895891089861657165840) (lf 59926403915789) (lf 59926403915789)) (node (lf 936862535504150670) (lf 8855364983772758523934) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584194641) (lf 9372081016405773746266) (lf 7584194641) (lf 7584194641))) (node (node (lf 113811198713999) (lf 3195259) (lf 8560181040999756775438) (lf 113811198713999)) (node (lf 135252682408119) (lf 6862945483724127797272) (lf 135252682408119) (lf 135252682408119)) (node (lf 7986667603) (lf 9150512894450206359592) (lf 7986667603) (lf 7986667603)) (node (lf 2039929) (lf 1157540562485264398) (lf 2039929) (lf 2039929))) (node (node (lf 12416393353) (lf 954849988058832926) (lf 13556596774) (lf 12416393353)) (node (lf 4228309023) (lf 8043744270026546003992) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675210) (lf 9372080992216517935150) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099733975230) (lf 409633) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 270367) (lf 1080966172667043898) (lf 137455329034356) (lf 270367)) (node (lf 1646665) (lf 8855401011470265925660) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 9371927876426256826426) (lf 1810593) (lf 1810593)) (node (lf 3490077) (lf 1157562557281550418) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1812062219) (lf 3440987) (lf 135249326424076) (lf 1812062219)) (node (lf 7583703087) (lf 7895963147455695224848) (lf 7583703087) (lf 7583703087)) (node (lf 14027448525) (lf 6641611585233067819048) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 88519813152776) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849072140) (lf 3539327) (lf 90170288537626) (lf 82209907429036952849072140)) (node (lf 12416639145) (lf 6715398552731947221016) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553951430) (lf 9371783753541599313964) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302006923448) (lf 17248239642) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10404369013426366930954) (lf 981891932425502760) (lf 1126034055449444390) (lf 10404369013426366930954)) (node (lf 516153) (lf 7895918118056491204636) (lf 516153) (lf 516153)) (node (lf 8389369885) (lf 8043618185729653817398) (lf 8389369885) (lf 8389369885)) (node (lf 3227907) (lf 141303753916466) (lf 3227907) (lf 3227907))) (node (node (lf 10773132748219717271556) (lf 1080976068271767619) (lf 9076843034835289964626) (lf 10773132748219717271556)) (node (lf 8560262142083443769480) (lf 7600815249972386922526) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241445) (lf 9150566955237920948296) (lf 15638241445) (lf 15638241445)) (node (lf 3309863) (lf 76974940848136) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3440941) (lf 6051171642093026263048) (lf 286725)) (node (lf 99517145063557) (lf 1144026463994478659) (lf 99517145063557) (lf 99517145063557)) (node (lf 12175256455500821782594) (lf 6862963501421172195358) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 16577781959) (lf 7822347340931912024140) (lf 16577781959) (lf 16577781959))) (node (node (lf 15944059559947) (lf 3473761) (lf 9076689873965052117004) (lf 15944059559947)) (node (lf 7583703057) (lf 9150404794865009737744) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 8855220874082240544808) (lf 16174948557) (lf 16174948557)) (node (lf 1675407238955171892) (lf 909815644542287880) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 97316511015049) (lf 900799095143686160) (lf 1125984577425555482) (lf 97316511015049)) (node (lf 16711622837) (lf 7822203197156533583896) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 8043699245025388494892) (lf 5973401625) (lf 5973401625)) (node (lf 68727731871803) (lf 1157540563290570778) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 102814874558611) (lf 1144021519011135528) (lf 15570108466) (lf 102814874558611)) (node (lf 96718788214909369626001440) (lf 9371657643955939688476) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832804045) (lf 8043681236124437119030) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 17248600134) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 1107960283043086344) (lf 9463472261)) (node (lf 26940786663461) (lf 1117010363385823299) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082829) (lf 7527091324072197799966) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803241) (lf 9372081008709192351820) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 112711552835717) (lf 3342701) (lf 9076536752677232869390) (lf 112711552835717)) (node (lf 1482805) (lf 6420169582758764707864) (lf 1482805) (lf 1482805)) (node (lf 8929206034056162730178) (lf 8043600163634562908200) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040562678857908) (lf 17248124940) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14295670931) (lf 918817891968114712) (lf 11006165028) (lf 14295670931)) (node (lf 1126004373065261210) (lf 7896026202248525037592) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711884953) (lf 8043618181331607306286) (lf 16711884953) (lf 16711884953)) (node (lf 2072701) (lf 1044925284308811812) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020239958028) (lf 1080959575597277230) (lf 1108000964973576242) (lf 10478164998020239958028)) (node (lf 9445588753034933305504) (lf 9371720694350722990108) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523603999) (lf 9371909859828724056118) (lf 8523603999) (lf 8523603999)) (node (lf 3244303) (lf 16510099574) (lf 3244303) (lf 3244303)))) (node (node (node (lf 22541666230281) (lf 3457353) (lf 9002956938666584981512) (lf 22541666230281)) (node (lf 1044931881915941000) (lf 1135039055815114819) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5302181903) (lf 7600959365160463040542) (lf 5302181903) (lf 5302181903)) (node (lf 1639378441399271468) (lf 9298140915524447191126) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 43433863536651) (lf 3252619) (lf 1125977980355887118) (lf 43433863536651)) (node (lf 3825655859) (lf 7822131139562495524888) (lf 3825655859) (lf 3825655859)) (node (lf 14832804051) (lf 8855337967672552390696) (lf 14832804051) (lf 14832804051)) (node (lf 135805995245751) (lf 141296774037518) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3691241497) (lf 756691603313459230) (lf 135250937036836) (lf 3691241497)) (node (lf 12685058221) (lf 9371846792941266337816) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139035) (lf 9150512897748741242926) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153060609606779068) (lf 141301337702438) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6375858207) (lf 981891933365026870) (lf 127557442535506) (lf 6375858207)) (node (lf 127008023060679) (lf 8855274910680699322396) (lf 127008023060679) (lf 127008023060679)) (node (lf 1056857) (lf 9298077849736501100602) (lf 1056857) (lf 1056857)) (node (lf 3490073) (lf 1044946175029739594) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261177481) (lf 3227987) (lf 9395552268) (lf 110512261177481)) (node (lf 12684992677) (lf 8043483056850111528976) (lf 12684992677) (lf 12684992677)) (node (lf 5436465229) (lf 9371909846634584522782) (lf 5436465229) (lf 5436465229)) (node (lf 140753663295664) (lf 2105377) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 783713206245908614) (lf 3342715) (lf 9076707889463073259534) (lf 783713206245908614)) (node (lf 1515577) (lf 7895963151853741735960) (lf 1515577) (lf 1515577)) (node (lf 135804250415315) (lf 8855401018067335692328) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445145505848) (lf 1157559254183215118) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1269787) (lf 1116979577060089886) (lf 16509747238) (lf 1269787)) (node (lf 12819325103) (lf 9372062965723380514840) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956382669815962) (lf 7822320306140008218676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056893) (lf 108862456250418) (lf 1056893) (lf 1056893))) (node (node (lf 1319069) (lf 981894683016511560) (lf 8560235114981610897478) (lf 1319069)) (node (lf 99135754527527676485877768) (lf 9298239962830412316700) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1712289) (lf 8855355999663247949896) (lf 1712289) (lf 1712289)) (node (lf 3522847) (lf 1157562558757945448) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1161964990027087876) (lf 3195187) (lf 7453124191697502322696) (lf 1161964990027087876)) (node (lf 810742502202318980) (lf 981897981551394894) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12175256455500754599946) (lf 9371720695450234617886) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642281) (lf 8855392030659290234956) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 24740957921293) (lf 3162467) (lf 9076842996352382992396) (lf 24740957921293)) (node (lf 16174686383) (lf 9150485859658302554128) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 7379508369780556333096) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028053) (lf 1157559253780561928) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674566190327676371080) (lf 1134986279256612880) (lf 108861986488346) (lf 7674566190327676371080)) (node (lf 1531963) (lf 9150368770466037219352) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 9371927868729675431980) (lf 8120901705) (lf 8120901705)) (node (lf 1702429936633724986) (lf 1107974029354909722) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 837756402579759250) (lf 927836086473351212) (lf 16778215474) (lf 837756402579759250)) (node (lf 1564833) (lf 6715371533333206204444) (lf 1564833) (lf 1564833)) (node (lf 14832738461) (lf 7896125297933001785398) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 17248632906) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 115457848393736) (lf 11074117765)) (node (lf 26940786663433) (lf 1080983764853276707) (lf 26940786663433) (lf 26940786663433)) (node (lf 114362968260748) (lf 9371765731446508404766) (lf 114362968260748) (lf 114362968260748)) (node (lf 9150666052579048063144) (lf 9371909873022863589454) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 918828891648401540) (lf 3260783) (lf 909805195020779534) (lf 918828891648401540)) (node (lf 11363464596172608782372) (lf 7600761203478323494936) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8929206034056095482002) (lf 7379535391378320605224) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440148023) (lf 1157540562351046668) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14295441541) (lf 1080947480969371672) (lf 1125990074983694372) (lf 14295441541)) (node (lf 4094124061) (lf 9371765728147973521432) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694859) (lf 7600959373956556062766) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 1107975679092113444) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914386186381) (lf 819754092724666420) (lf 115462009143366) (lf 103914386186381)) (node (lf 680003) (lf 6863008536317934354460) (lf 680003) (lf 680003)) (node (lf 14967070879) (lf 9298239977124063477814) (lf 14967070879) (lf 14967070879)) (node (lf 3408145) (lf 909835987185123398) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9740205152083120300036) (lf 3244363) (lf 78074720927756) (lf 9740205152083120300036)) (node (lf 12550791341) (lf 1144046259834699888) (lf 12550791341) (lf 12550791341)) (node (lf 114912858267791) (lf 9150485867354883948574) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523472943) (lf 9372026971011221946454) (lf 8523472943) (lf 8523472943))) (node (node (lf 9961593105863934074890) (lf 3408249) (lf 127552879132686) (lf 9961593105863934074890)) (node (lf 3691405351) (lf 9150296712871999160344) (lf 3691405351) (lf 3691405351)) (node (lf 1098999269854716114) (lf 7896125290236420390952) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 135805189939383) (lf 17248141326) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 152835740385304) (lf 810734798842003486) (lf 9224263839749136498724) (lf 152835740385304)) (node (lf 16980091053) (lf 7896134288639582126104) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356811) (lf 9150548926545760272430) (lf 138003676356811) (lf 138003676356811)) (node (lf 8523833439) (lf 17247862822) (lf 8523833439) (lf 8523833439))) (node (node (lf 122608365592731) (lf 1144014369366499382) (lf 137453047332946) (lf 122608365592731)) (node (lf 127007486173319) (lf 7896107269240841109532) (lf 127007486173319) (lf 127007486173319)) (node (lf 1827033) (lf 8043744288718243676218) (lf 1827033) (lf 1827033)) (node (lf 3277083) (lf 1157560357721391178) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7379454313395251101828) (lf 3391829) (lf 891789696731332620) (lf 7379454313395251101828)) (node (lf 846773498580074636) (lf 7526983229984559317008) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436448841) (lf 9371927861033094037534) (lf 5436448841) (lf 5436448841)) (node (lf 16846332147) (lf 141303619682337) (lf 16846332147) (lf 16846332147))) (node (node (lf 927837191354310790) (lf 3441021) (lf 9076743918260092289038) (lf 927837191354310790)) (node (lf 3825639465) (lf 9297915701458217795608) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 9298239969427482083368) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456441) (lf 738678859909857306) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 32437539397643) (lf 783718698635870248) (lf 1107994367903711270) (lf 32437539397643)) (node (lf 12819292319) (lf 6641539521041959993372) (lf 12819292319) (lf 12819292319)) (node (lf 8389369947) (lf 9371864822732938641460) (lf 8389369947) (lf 8389369947)) (node (lf 2105597) (lf 141300800766002) (lf 2105597) (lf 2105597))) (node (node (lf 319523) (lf 1144024264971190339) (lf 9224480031222948347974) (lf 319523)) (node (lf 128106595147913) (lf 6346436652957855711262) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990885) (lf 9150512912042392404040) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 137449758998636) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3326259) (lf 84671522357256) (lf 1204359)) (node (lf 1026919682631049348) (lf 963886874261880899) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119860459299010) (lf 7527055295275178770462) (lf 119860459299010) (lf 119860459299010)) (node (lf 1621357445551554600) (lf 9371909871923351961676) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 42334217805837) (lf 3309923) (lf 7748326143371455447054) (lf 42334217805837)) (node (lf 11879653521) (lf 9150512881256066826256) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157712302146) (lf 8043591156435308150824) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139104664461493) (lf 1157503178955145228) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269907) (lf 878294296514854936) (lf 10335649818) (lf 1269907)) (node (lf 67623924949019) (lf 7379508360984463310872) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384969) (lf 9372062976718496792620) (lf 14564384969) (lf 14564384969)) (node (lf 140204578857147) (lf 90170758414372) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 981886983952621714) (lf 1135001672419401772) (lf 108858899480626) (lf 981886983952621714)) (node (lf 1548449) (lf 7895963154052764991516) (lf 1548449) (lf 1548449)) (node (lf 6376087631) (lf 8855364996966898057270) (lf 6376087631) (lf 6376087631)) (node (lf 3383707) (lf 17248698450) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 135249057988616) (lf 13355835527)) (node (lf 89464347826477860678565896) (lf 1135026961187029059) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1695823) (lf 7822257243650597011486) (lf 1695823) (lf 1695823)) (node (lf 9150666052578913616040) (lf 9372026966613175435342) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1171471) (lf 3441009) (lf 1125977980355788814) (lf 1171471)) (node (lf 134702591025317) (lf 6346391613663047041048) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262711230546) (lf 8043618178033072422952) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1684412239320891446) (lf 141296640294924) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14295670941) (lf 711654507528044572) (lf 1107975676205875236) (lf 14295670941)) (node (lf 8389107765) (lf 8043618169236979400728) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357961290) (lf 8855337970971087274030) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672121417788) (lf 311329) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615939724) (lf 1116991671687995444) (lf 135253218738246) (lf 8117414157133615939724)) (node (lf 1630279) (lf 8043600157037493141532) (lf 1630279) (lf 1630279)) (node (lf 17114587343) (lf 9372080996614564446262) (lf 17114587343) (lf 17114587343)) (node (lf 3522833) (lf 108862456561734) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110510650499207) (lf 3391821) (lf 693631310979350540) (lf 110510650499207)) (node (lf 1523886) (lf 1144052856904466556) (lf 1523886) (lf 1523886)) (node (lf 122609439662223) (lf 8855355976573503766558) (lf 122609439662223) (lf 122609439662223)) (node (lf 201219084238894) (lf 9150666044325327929434) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 113809185431687) (lf 3506553) (lf 137448483930126) (lf 113809185431687)) (node (lf 7986470967) (lf 6420223625954293252120) (lf 7986470967) (lf 7986470967)) (node (lf 6376054867) (lf 7822347321140702724136) (lf 6376054867) (lf 6376054867)) (node (lf 9150697582724241866934) (lf 909815644944941070) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1253401) (lf 900806791725080606) (lf 409638) (lf 1253401)) (node (lf 4228341791) (lf 9298086838244058185752) (lf 4228341791) (lf 4228341791)) (node (lf 120410684874907) (lf 9372026949020989390894) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204310257855) (lf 141303753916454) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8191210140627843104910) (lf 963877535123947578) (lf 16509747308) (lf 8191210140627843104910)) (node (lf 8486430125394151096454) (lf 8043699236229295472668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1810649) (lf 8855419042361449857082) (lf 1810649) (lf 1810649)) (node (lf 3391773) (lf 1157559258746617938) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006739467) (lf 3359063) (lf 115458116829196) (lf 1006739467)) (node (lf 11879702671) (lf 8855148803294062952464) (lf 11879702671) (lf 11879702671)) (node (lf 5436416017) (lf 9372080983420424912926) (lf 5436416017) (lf 5436416017)) (node (lf 16846315731) (lf 1157502079175065608) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361898505) (lf 3359103) (lf 9076897040647423164430) (lf 44531361898505)) (node (lf 8120639529) (lf 7600833261072361553944) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568621101266) (lf 9371765739143089799212) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854497302812360920) (lf 141297579343898) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 50031738740763) (lf 927833887450095656) (lf 1126010965704917030) (lf 50031738740763)) (node (lf 17114325151) (lf 7526983236581629083676) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 9372080995515052818484) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 17247862834) (lf 3187075) (lf 3187075))) (node (node (lf 29139809902597) (lf 981896874993221667) (lf 1126010965705195594) (lf 29139809902597)) (node (lf 972891882211819656) (lf 6862945487022662680606) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1990851) (lf 9150548940839411433544) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 1126035157578367094) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1089541) (lf 3359035) (lf 9127215112) (lf 1089541)) (node (lf 1324083581899038754) (lf 1144030862041055299) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 59929625469003) (lf 7379508364282998194206) (lf 59929625469003) (lf 59929625469003)) (node (lf 136904835899593) (lf 9298239989218691383372) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112710479126669) (lf 3342697) (lf 90169483231246) (lf 112710479126669)) (node (lf 11289668611578937106466) (lf 9298275985030361579536) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 120410819158163) (lf 7527091329569755938856) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298276040563618513076) (lf 1157515273583230988) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12147957907) (lf 878301993096364056) (lf 8560235090792355086362) (lf 12147957907)) (node (lf 16845873339) (lf 7379517368183718068248) (lf 16845873339) (lf 16845873339)) (node (lf 16711885013) (lf 7600878309163263246382) (lf 16711885013) (lf 16711885013)) (node (lf 1144052860663513274) (lf 11006910500) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 10478020867438799962124) (lf 900827139535339566) (lf 945866977925742642) (lf 10478020867438799962124)) (node (lf 2105529) (lf 9371702679952213475356) (lf 2105529) (lf 2105529)) (node (lf 8523604055) (lf 8043744286519220420662) (lf 8523604055) (lf 8523604055)) (node (lf 3358987) (lf 1319020) (lf 3358987) (lf 3358987)))) (node (node (node (lf 22541129293829) (lf 3342663) (lf 9076707886164538376200) (lf 22541129293829)) (node (lf 128104447385737) (lf 1117024657037197347) (lf 128104447385737) (lf 128104447385737)) (node (lf 43435743043599) (lf 9150422816960100646942) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792233005) (lf 9298239993616737894484) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43432789811215) (lf 3178869) (lf 945833992576712718) (lf 43432789811215)) (node (lf 16443154597) (lf 6862900447727854010392) (lf 16443154597) (lf 16443154597)) (node (lf 1531287651155116117) (lf 7600959370658021179432) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 140204444672183) (lf 1157562552583929868) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 954862087519273106) (lf 981891931620196380) (lf 115459727441956) (lf 954862087519273106)) (node (lf 12685107381) (lf 8043681219631762702360) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139091) (lf 9298077843139431333934) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067049149) (lf 108862456250406) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6375596059) (lf 954863182198366262) (lf 13556875338) (lf 6375596059)) (node (lf 1468220762757849154) (lf 7527109337371195686940) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 761945) (lf 8855337977568157040698) (lf 761945) (lf 761945)) (node (lf 3326231) (lf 1126008769299300422) (lf 3326231) (lf 3326231)))) (node (node (node (lf 92918464454789) (lf 3440975) (lf 738667307253137420) (lf 92918464454789)) (node (lf 11068316686594672459788) (lf 5829873768000938803216) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 999913480378728590) (lf 9150512888952648220702) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 7584194609) (lf 9298276037806919712880) (lf 7584194609) (lf 7584194609))) (node (node (lf 96217938911367) (lf 3219847) (lf 891790798793261070) (lf 96217938911367)) (node (lf 135252682408119) (lf 7379454317788934766616) (lf 135252682408119) (lf 135252682408119)) (node (lf 7986733143) (lf 9371873823335123632168) (lf 7986733143) (lf 7986733143)) (node (lf 66528440393833) (lf 1157552657113350158) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14563877001) (lf 963857187447791646) (lf 14093533222) (lf 14563877001)) (node (lf 8523341879) (lf 9150548914451132366872) (lf 8523341879) (lf 8523341879)) (node (lf 8191345281055680184474) (lf 7379517383576880857140) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153061709118423230) (lf 1318962) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 270365) (lf 1135009369000796218) (lf 137455463252086) (lf 270365)) (node (lf 57729259986953) (lf 8855419025868775440412) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777873) (lf 9150666026733141884986) (lf 1777873) (lf 1777873)) (node (lf 3522845) (lf 141302814310504) (lf 3522845) (lf 3522845)))) (node (node (node (lf 5033287691) (lf 3318163) (lf 137448349712396) (lf 5033287691)) (node (lf 3288702993) (lf 8855220860888101011472) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 6715398561528040243240) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 88519813251080) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82209907429036952849072136) (lf 684626312694005776) (lf 9076536759274302636058) (lf 82209907429036952849072136)) (node (lf 12416639129) (lf 6862972505321892069400) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 7822320301741961707564) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 891801247240732698) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10404369013426501148682) (lf 1080956277062393896) (lf 1126035154961088550) (lf 10404369013426501148682)) (node (lf 516145) (lf 8043492070646436053020) (lf 516145) (lf 516145)) (node (lf 14832853205) (lf 8855274924974350483510) (lf 14832853205) (lf 14832853205)) (node (lf 3252619) (lf 141304022384690) (lf 3252619) (lf 3252619))) (node (node (lf 10773132750418740527108) (lf 1117004865827602499) (lf 1108013059601694824) (lf 10773132750418740527108)) (node (lf 1044953874766045320) (lf 7822176178857304195102) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16443547813) (lf 9298239987019668127816) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 7305541231908302716936) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 548869) (lf 3457325) (lf 639585916427550728) (lf 548869)) (node (lf 125906229469349) (lf 1144026468625399884) (lf 125906229469349) (lf 125906229469349)) (node (lf 99739700883462732043010058) (lf 7379472335485979164702) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135255501365446) (lf 8855365009061525962828) (lf 135255501365446) (lf 135255501365446))) (node (node (lf 42333143932939) (lf 3490145) (lf 8560199054298754662412) (lf 42333143932939)) (node (lf 11879702701) (lf 9371765723749927010320) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 9150368779262130241576) (lf 14027432081) (lf 14027432081)) (node (lf 136905641320629) (lf 1157540562082611208) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 97316510998665) (lf 927820693310562320) (lf 10335174682) (lf 97316510998665)) (node (lf 12416524441) (lf 7895990173451506008088) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 9371864818334892130348) (lf 5973385289) (lf 5973385289)) (node (lf 69827243499579) (lf 1157552657918656538) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 120407060603027) (lf 783720897659125804) (lf 884786) (lf 120407060603027)) (node (lf 1564861) (lf 6346436651858344083484) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 8855337975369133785142) (lf 16980353237) (lf 16980353237)) (node (lf 3326211) (lf 13556596769) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122437) (lf 3408193) (lf 1125974681821003784) (lf 1122437)) (node (lf 31338833174565) (lf 1135024762163740739) (lf 31338833174565) (lf 31338833174565)) (node (lf 121509793849485) (lf 7896026205547059920926) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789159081) (lf 8855392031758801862734) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112711552966797) (lf 3162479) (lf 9224110705267177717774) (lf 112711552966797)) (node (lf 31339638579237) (lf 6715317487938654404632) (lf 31339638579237) (lf 31339638579237)) (node (lf 8043744303020015894674) (lf 8855256902879259574312) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 891801246301208588) (lf 2023543) (lf 2023543))) (node (node (lf 12147990681) (lf 927848735823216664) (lf 891802890870767652) (lf 12147990681)) (node (lf 1548349) (lf 8043600154838469885976) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 9297996778346138517550) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 1157552658589745188) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361549) (lf 1116988373153112110) (lf 1108013059601662002) (lf 10537361549)) (node (lf 1597507) (lf 6715398554930970476572) (lf 1597507) (lf 1597507)) (node (lf 14967070935) (lf 8855419040162426601526) (lf 14967070935) (lf 14967070935)) (node (lf 3260687) (lf 17248993398) (lf 3260687) (lf 3260687)))) (node (node (node (lf 40133852274697) (lf 3490121) (lf 9076842994153359736840) (lf 40133852274697)) (node (lf 1044936279962452104) (lf 1135039060579942512) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100948774286038799349235726) (lf 7822320294045380313118) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523751503) (lf 9371927891819419615318) (lf 8523751503) (lf 8523751503))) (node (node (lf 43433863667727) (lf 3277175) (lf 108861181181966) (lf 43433863667727)) (node (lf 3825655847) (lf 7895918115857467949080) (lf 3825655847) (lf 3825655847)) (node (lf 16443416787) (lf 9150485872852442087464) (lf 16443416787) (lf 16443416787)) (node (lf 140204310323415) (lf 9529729038) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5838725145) (lf 878294296917508126) (lf 137449960325156) (lf 5838725145)) (node (lf 12685058205) (lf 7600977376260437671960) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066955) (lf 9298086850338686091310) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153060609204125884) (lf 127554154201126) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 86441664369572614550798350) (lf 1080963973643788342) (lf 14093746258) (lf 86441664369572614550798350)) (node (lf 118210990497927) (lf 9150422815860589019164) (lf 118210990497927) (lf 118210990497927)) (node (lf 729121) (lf 9371864826031473524794) (lf 729121) (lf 729121)) (node (lf 3522841) (lf 1157552661139882058) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261243017) (lf 3277139) (lf 909804095509151756) (lf 110512261243017)) (node (lf 11611185293) (lf 6346391609265000529936) (lf 11611185293) (lf 11611185293)) (node (lf 5436465225) (lf 8855419026968287068190) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011328954544) (lf 141300532297761) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 927828394321764486) (lf 3375485) (lf 9224281842053018107918) (lf 927828394321764486)) (node (lf 3825655861) (lf 8043537104443686584344) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415303) (lf 9150548923247225389096) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955257345633878072) (lf 1157560353694859278) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 17044376608779) (lf 1134993975837745182) (lf 16778215462) (lf 17044376608779)) (node (lf 12819325087) (lf 9372080980121890029592) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 7896107282434980642868) (lf 1810525) (lf 1810525)) (node (lf 1056889) (lf 108860308766770) (lf 1056889) (lf 1056889))) (node (node (lf 1319065) (lf 1080973869248479299) (lf 9002956972751445442630) (lf 1319065)) (node (lf 128107132035271) (lf 9372026939125384740892) (lf 128107132035271) (lf 128107132035271)) (node (lf 9445732885817342951584) (lf 9298077857433082495048) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3178789) (lf 141303619682412) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3227955) (lf 7748272096877392019464) (lf 1106053)) (node (lf 1026919682631073957) (lf 1080977167783411779) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 120410416455883) (lf 6715398556030482104350) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129453998121) (lf 9371900864724097204300) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 42333143965709) (lf 3195235) (lf 693632410490978318) (lf 42333143965709)) (node (lf 11879686313) (lf 9298077826646756917264) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 7600869298665473605672) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 1157560353292206088) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252850316) (lf 1143993478645571600) (lf 111061009776666) (lf 7674638256168252850316)) (node (lf 33539064487963) (lf 9297942723055982067736) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973286937) (lf 9150666019036560490540) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140443) (lf 1157560354500165658) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 981871590655615122) (lf 981879282807103532) (lf 909835981346619442) (lf 981871590655615122)) (node (lf 2105535) (lf 6862945485923151052828) (lf 2105535) (lf 2105535)) (node (lf 16980353181) (lf 9150503894947532996662) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 14093533217) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1351813) (lf 3522881) (lf 127552476479496) (lf 1351813)) (node (lf 57727112241161) (lf 1080983764853276739) (lf 57727112241161) (lf 57727112241161)) (node (lf 990906280989769868) (lf 7379535385880762466334) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8855486620552901755048) (lf 8855419053356566134862) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 918828892453732493) (lf 3285391) (lf 1044913185855160334) (lf 918828892453732493)) (node (lf 11363716799950966136882) (lf 7895909108658213191704) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1744981) (lf 7600896320263237877800) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 1044923633632083980) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295670937) (lf 1116976278525206552) (lf 11006263332) (lf 14295670937)) (node (lf 8389107771) (lf 7379535382582227583000) (lf 8389107771) (lf 8389107771)) (node (lf 50033349713947) (lf 7822320302841473335342) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366077) (lf 1157560355171254308) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572230797) (lf 963877534721294388) (lf 127556637229126) (lf 121506572230797)) (node (lf 1630403) (lf 7379517370382741323804) (lf 1630403) (lf 1630403)) (node (lf 14967038159) (lf 9372026953419035902006) (lf 14967038159) (lf 14967038159)) (node (lf 3440913) (lf 1157536168196784198) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9740205152083657170948) (lf 3260747) (lf 7305550241306580729868) (lf 9740205152083657170948)) (node (lf 12483674284) (lf 1135043453861691459) (lf 12483674284) (lf 12483674284)) (node (lf 122609439695047) (lf 9298059819944828796958) (lf 122609439695047) (lf 122609439695047)) (node (lf 201219084517454) (lf 9298276023513268551766) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 9961593105864873598986) (lf 3424633) (lf 9530343438) (lf 9961593105864873598986)) (node (lf 65424633258023) (lf 9297870665461944008728) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 8855355982071061905448) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968363734) (lf 891801246435426318) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 152837887868952) (lf 819741998096760862) (lf 9076707901557701165092) (lf 152837887868952)) (node (lf 16980091037) (lf 8043708241229526974488) (lf 16980091037) (lf 16980091037)) (node (lf 122610245001371) (lf 9371909855430677545006) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523833407) (lf 134151224066086) (lf 8523833407) (lf 8523833407))) (node (node (lf 855771900802187406) (lf 1144021519950659638) (lf 15570141288) (lf 855771900802187406)) (node (lf 127008023044231) (lf 8043681221830785957916) (lf 127008023044231) (lf 127008023044231)) (node (lf 1827025) (lf 8855401027962940342330) (lf 1827025) (lf 1827025)) (node (lf 3293467) (lf 1157562556744679498) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7379454317793297612932) (lf 3424597) (lf 945832893065084940) (lf 7379454317793297612932)) (node (lf 1433647) (lf 7600770206279531741200) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 9150666011339979096094) (lf 7583965261) (lf 7583965261)) (node (lf 16443662547) (lf 141303753916449) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 3473789) (lf 9003056021156922195982) (lf 1187857)) (node (lf 3825639449) (lf 9371702677753190219800) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068487) (lf 9372026945722454507560) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775325369) (lf 1157515274522755098) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50029725442059) (lf 878301994170105896) (lf 945866977925742630) (lf 50029725442059)) (node (lf 17114325175) (lf 6715326497336932417564) (lf 17114325175) (lf 17114325175)) (node (lf 6241869853) (lf 8855419039062914973748) (lf 6241869853) (lf 6241869853)) (node (lf 2105593) (lf 141301337702450) (lf 2105593) (lf 2105593))) (node (node (lf 417827) (lf 927853678659469347) (lf 8560235117180634153034) (lf 417827)) (node (lf 128107132035209) (lf 6420223629252828135454) (lf 128107132035209) (lf 128107132035209)) (node (lf 1876163) (lf 9371873840927309676616) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 141304022384748) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 90169080578056) (lf 1597575)) (node (lf 30239724216359) (lf 1080980466318344259) (lf 30239724216359) (lf 30239724216359)) (node (lf 119860593516738) (lf 7600842271570151194654) (lf 119860593516738) (lf 119860593516738)) (node (lf 1621361843598065704) (lf 8855419052257054507084) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 80999653353768227677749252) (lf 3342691) (lf 9002704740385986658318) (lf 80999653353768227677749252)) (node (lf 16174686377) (lf 9371873810140984098832) (lf 16174686377) (lf 16174686377)) (node (lf 1522266157846519874) (lf 9150395800859894513704) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 139104664330421) (lf 725164211797442572) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1728659) (lf 783709902542848024) (lf 134150754304026) (lf 1728659)) (node (lf 94905178124558541550665754) (lf 7600869289869380583448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 9372080991117006307372) (lf 16711885015) (lf 16711885015)) (node (lf 140204578660539) (lf 90168610930724) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1286173) (lf 1144008871808360492) (lf 1098987168514752562) (lf 1286173)) (node (lf 2105533) (lf 8043537106642709839900) (lf 2105533) (lf 2105533)) (node (lf 8523604059) (lf 9150512902146787754038) (lf 8523604059) (lf 8523604059)) (node (lf 3178761) (lf 15570575464) (lf 3178761) (lf 3178761)))) (node (node (node (lf 108861181722759) (lf 3227975) (lf 137448081276936) (lf 108861181722759)) (node (lf 128104984289445) (lf 1135026965952036954) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535523139599) (lf 7896044219945569435678) (lf 44535523139599) (lf 44535523139599)) (node (lf 68727060930637) (lf 9298276019115222040654) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 25839664226315) (lf 3457393) (lf 9529868302) (lf 25839664226315)) (node (lf 16443187381) (lf 6420178589958019465240) (lf 16443187381) (lf 16443187381)) (node (lf 1531274456747122770) (lf 8855274917277769089064) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1684415537855774774) (lf 1157559254048997388) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 14295670917) (lf 878288799225069596) (lf 1125990074983792676) (lf 14295670917)) (node (lf 4094009373) (lf 7600959361861928157208) (lf 4094009373) (lf 4094009373)) (node (lf 104575551798932480008470554) (lf 9150485876150976970798) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792886373586534460) (lf 1318950) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1302559) (lf 1135006070465912884) (lf 137452242026566) (lf 1302559)) (node (lf 47834058006599) (lf 8855256896282189807644) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 7822320309438543102010) (lf 14966972575) (lf 14966972575)) (node (lf 3211543) (lf 141300532609094) (lf 3211543) (lf 3211543)))) (node (node (node (lf 92919001325703) (lf 3457357) (lf 693631311784656908) (lf 92919001325703)) (node (lf 1417261) (lf 6715299469142098378768) (lf 1417261) (lf 1417261)) (node (lf 999913480378728646) (lf 9298077834343338311710) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1974385) (lf 9298239996915272777818) (lf 1974385) (lf 1974385))) (node (node (lf 96217938927759) (lf 3539321) (lf 7453376396575170412558) (lf 96217938927759)) (node (lf 7986405415) (lf 6641584554839210524696) (lf 7986405415) (lf 7986405415)) (node (lf 65426781003847) (lf 7896134297435675148328) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957162926262) (lf 909805198712061966) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 3825410057) (lf 918821190502998046) (lf 111055640870950) (lf 3825410057)) (node (lf 8523341883) (lf 9371873814539030609944) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855771) (lf 9298276001523035996206) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153061709118619870) (lf 137449758998566) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 999903581619609742) (lf 981886979388497978) (lf 16778215532) (lf 999903581619609742)) (node (lf 8486466154191170060422) (lf 8855355975473992138780) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1810641) (lf 9150566947541339553850) (lf 1810641) (lf 1810641)) (node (lf 3440925) (lf 1108000967859552338) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1812045835) (lf 3424599) (lf 127552744914956) (lf 1812045835)) (node (lf 12819226767) (lf 9297870661063897497616) (lf 12819226767) (lf 12819226767)) (node (lf 7583965201) (lf 7379472340983537303592) (lf 7583965201) (lf 7583965201)) (node (lf 1126035163149394130) (lf 1157503178686709768) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 44531361882121) (lf 3383707) (lf 738675003834531866) (lf 44531361882121)) (node (lf 8120639513) (lf 7895981166252251250712) (lf 8120639513) (lf 8120639513)) (node (lf 1108004270019068102) (lf 7379535393577343860780) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445854497302812360888) (lf 10805788698) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10404224882845128286218) (lf 963862685005930536) (lf 1108000964973576230) (lf 10404224882845128286218)) (node (lf 9371806279240076607646) (lf 7600770212876601507868) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369933) (lf 7379535399074901999670) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 141303619682354) (lf 3195139) (lf 3195139))) (node (node (lf 10773132750418941878306) (lf 981896882039767116) (lf 1044950569519480914) (lf 10773132750418941878306)) (node (lf 1044949476249747592) (lf 7379454321087469649950) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 133056343867586) (lf 9371909869724328706120) (lf 133056343867586) (lf 133056343867586)) (node (lf 3227943) (lf 1157562559697469558) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 872488965) (lf 3391803) (lf 891787497708077064) (lf 872488965)) (node (lf 1324087979945549858) (lf 981902372551442499) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 59928551710733) (lf 8043591150937750011934) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835899561) (lf 9372026965513663807564) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112711552868493) (lf 3178861) (lf 7453223274187839537166) (lf 112711552868493)) (node (lf 1378131176279400482) (lf 9372080975723843518480) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 133605361377491) (lf 7600878305864728363048) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618382004) (lf 88520081588236) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14295441555) (lf 837753098071392280) (lf 9002956948562189631514) (lf 14295441555)) (node (lf 12819325083) (lf 7527091320773662916632) (lf 12819325083) (lf 12819325083)) (node (lf 14564368537) (lf 7896026214343152943150) (lf 14564368537) (lf 14564368537)) (node (lf 1144052860663316666) (lf 17248321572) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10478164982626875817996) (lf 927837185984978990) (lf 1044946171204288562) (lf 10478164982626875817996)) (node (lf 1450145) (lf 6862963500321660567580) (lf 1450145) (lf 1450145)) (node (lf 6376054815) (lf 8855401025763917086774) (lf 6376054815) (lf 6376054815)) (node (lf 3244301) (lf 2105452) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133315338245) (lf 3375433) (lf 9224281838754483224584) (lf 40133315338245)) (node (lf 128105521160329) (lf 1117024657037197379) (lf 128105521160329) (lf 128105521160329)) (node (lf 52232104534031) (lf 9297996769550045495326) (lf 52232104534031) (lf 52232104534031)) (node (lf 1639378441600868428) (lf 9372026969911710318676) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 43433863553039) (lf 3277173) (lf 1044913185855258638) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 7379409281792660979736) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771155) (lf 7822320299542938452008) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775308983) (lf 88520215805966) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 954862087250788484) (lf 1080949679992627228) (lf 127554355527716) (lf 954862087250788484)) (node (lf 12685107373) (lf 8855337958876459368472) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439131) (lf 9371864819434403758126) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 141300532297766) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 52228882915343) (lf 963870381587218467) (lf 134153975529546) (lf 52228882915343)) (node (lf 118211393167559) (lf 7822257242551085383708) (lf 118211393167559) (lf 118211393167559)) (node (lf 761937) (lf 9150485882748046737466) (lf 761937) (lf 761937)) (node (lf 3408153) (lf 1157562556476244038) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261111941) (lf 3293521) (lf 90169349013516) (lf 110512261111941)) (node (lf 90673421238059478307602444) (lf 6715317483540607893520) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 999913480378695822) (lf 9371873817837565493278) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 111225898279994892218925104) (lf 9372063014101892137072) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 113810124955783) (lf 3244411) (lf 7748542316153569624078) (lf 113810124955783)) (node (lf 16510288055) (lf 7527028270378879615000) (lf 16510288055) (lf 16510288055)) (node (lf 7986667591) (lf 7896161319033439420456) (lf 7986667591) (lf 7986667591)) (node (lf 66528440393785) (lf 88520216379406) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14564139161) (lf 981871586225709086) (lf 15570108454) (lf 14564139161)) (node (lf 8523341871) (lf 9371909843336049639448) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675162) (lf 9150404814656219037748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153061708849987774) (lf 1056818) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 270361) (lf 1144016568389754938) (lf 7748542346939895201862) (lf 270361)) (node (lf 12101532535098593321030) (lf 9150566931048665137180) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 2105561) (lf 9298239979323086733370) (lf 2105561) (lf 2105561)) (node (lf 3359007) (lf 1157559260223012968) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5033385995) (lf 3375457) (lf 7453376395475658784780) (lf 5033385995)) (node (lf 7583703085) (lf 7379517363785671557136) (lf 7583703085) (lf 7583703085)) (node (lf 16174948559) (lf 7379481348182792060968) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 10805641224) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907429036952849055752) (lf 711647910458277904) (lf 10335076378) (lf 82209907429036952849055752)) (node (lf 16711622839) (lf 7379481339386699038744) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 7896107278036934131756) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 1157533966220705818) (lf 2056315) (lf 2056315))) (node (node (lf 87421711769747) (lf 1116985074618228776) (lf 13288128562) (lf 87421711769747)) (node (lf 499769) (lf 8855148809891132719132) (lf 499769) (lf 499769)) (node (lf 14832853197) (lf 9297996782744185028662) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 13288128545) (lf 3260675) (lf 3260675))) (node (node (lf 99517413531813) (lf 1135019264605519907) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 7895963155152276619294) (lf 1663051) (lf 1663051)) (node (lf 134155989721252) (lf 9372026963314640552008) (lf 134155989721252) (lf 134155989721252)) (node (lf 3424553) (lf 7453115184498247565320) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 286731) (lf 3506477) (lf 639585917232857096) (lf 286731)) (node (lf 125905424130181) (lf 963883575726948419) (lf 125905424130181) (lf 125905424130181)) (node (lf 12175202411205714526218) (lf 7527046288075924013086) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1908841) (lf 9150512914241415659596) (lf 1908841) (lf 1908841))) (node (node (lf 15944059559941) (lf 3514795) (lf 9002920912068589207564) (lf 15944059559941)) (node (lf 11879702697) (lf 8043618164838932889616) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 9371729708147047514152) (lf 16174948553) (lf 16174948553)) (node (lf 139104664576213) (lf 1157552656710696968) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114908697043081) (lf 981863889644314640) (lf 1044919782925025306) (lf 114908697043081)) (node (lf 16711622825) (lf 8043564126041450856472) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 8855419034664868462636) (lf 8120901717) (lf 8120901717)) (node (lf 1702429936701104218) (lf 141297579819034) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 120409073885339) (lf 819749694678155308) (lf 16375513138) (lf 120409073885339)) (node (lf 1564857) (lf 6420223628153316507676) (lf 1564857) (lf 1564857)) (node (lf 14832803997) (lf 9150485880549023481910) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 13557309514) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3440961) (lf 108860778528776) (lf 11074084997)) (node (lf 22542605918217) (lf 1144031961552699459) (lf 22542605918217) (lf 22542605918217)) (node (lf 120960239378634) (lf 8043600158137004769310) (lf 120960239378634) (lf 120960239378634)) (node (lf 136904835670185) (lf 8855401038958056620110) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 774704907479523460) (lf 3211631) (lf 78068681326606) (lf 774704907479523460)) (node (lf 64325255864371) (lf 6862891440528599253016) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929188018558074372242) (lf 9150404808059149271080) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69827109511255) (lf 909815644810723340) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14295474329) (lf 954846689523949592) (lf 909817289648685092) (lf 14295474329)) (node (lf 4094124085) (lf 9150404799263056248856) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978123) (lf 9371783754641110941742) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732019293) (lf 141298250907684) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12684861595) (lf 1135002771931029550) (lf 1126035154961088562) (lf 12684861595)) (node (lf 581699) (lf 7600842270470639566876) (lf 581699) (lf 581699)) (node (lf 14967070927) (lf 9298140897932261146678) (lf 14967070927) (lf 14967070927)) (node (lf 3293455) (lf 16778535034) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134926016521) (lf 3539273) (lf 639588115450806284) (lf 40134926016521)) (node (lf 1044936280432255112) (lf 1144046255204073507) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 114912858300615) (lf 7896107270340352737310) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523751471) (lf 9150666042126304673878) (lf 8523751471) (lf 8523751471))) (node (node (lf 9961448981879765196810) (lf 3309943) (lf 111060204470286) (lf 9961448981879765196810)) (node (lf 34638307680295) (lf 8043492068447412797464) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443449557) (lf 9298059825442386935848) (lf 16443449557) (lf 16443449557)) (node (lf 140204310323383) (lf 10805690382) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5838921753) (lf 774706001822973982) (lf 7453376408669798318116) (lf 5838921753)) (node (lf 16980091061) (lf 9371864807339775852568) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356819) (lf 9371873826633658515502) (lf 138003676356819) (lf 138003676356819)) (node (lf 2089087) (lf 141302814277670) (lf 2089087) (lf 2089087))) (node (node (lf 105014032031887) (lf 1116992771199623222) (lf 134154512400466) (lf 105014032031887)) (node (lf 127008023109831) (lf 9297996768450533867548) (lf 127008023109831) (lf 127008023109831)) (node (lf 106390194915959185433296928) (lf 8043708259921224646714) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195163) (lf 141300801044554) (lf 3195163) (lf 3195163)))) (node (node (node (lf 6198790635083801870468) (lf 3293523) (lf 1107962482066243596) (lf 6198790635083801870468)) (node (lf 12684992653) (lf 6715326490739862650896) (lf 12684992653) (lf 12684992653)) (node (lf 7583965263) (lf 9150566932148176764958) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011328954544) (lf 141302814277665) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 927837190414786694) (lf 3391869) (lf 8560235084195285319694) (lf 927837190414786694)) (node (lf 3825655833) (lf 8855193843688383250456) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631495) (lf 8855419032465845207080) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775554793) (lf 1125988427059118094) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 32437673631771) (lf 1134993975838007326) (lf 909835981346619430) (lf 32437673631771)) (node (lf 17114325179) (lf 6198817663272125448220) (lf 17114325179) (lf 17114325179)) (node (lf 6241869909) (lf 8043681235024925491252) (lf 6241869909) (lf 6241869909)) (node (lf 1056881) (lf 141300532297778) (lf 1056881) (lf 1056881))) (node (node (lf 1319057) (lf 1117002666804314179) (lf 9076743949046417866822) (lf 1319057)) (node (lf 128107668906183) (lf 9372062967922403770396) (lf 128107668906183) (lf 128107668906183)) (node (lf 23757078562) (lf 9371864833728054919240) (lf 23757078562) (lf 23757078562)) (node (lf 3195173) (lf 135250735710316) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 8559928836122088685576) (lf 1204357)) (node (lf 1026915284316102788) (lf 1135020364117164099) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 981897982156300482) (lf 6862972508620426952734) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66527500509225) (lf 8855401037858544992332) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42334217707533) (lf 3228003) (lf 693632411296284686) (lf 42334217707533)) (node (lf 11879686289) (lf 9371864802941729341456) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 7822230227550390878248) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641074869) (lf 1125988426656464904) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850312) (lf 878288798956634136) (lf 115459056353306) (lf 7674638256168252850312)) (node (lf 67624059232307) (lf 9371729699350954491928) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901657) (lf 9372026947921477763116) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140411) (lf 1157562553523453978) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 981886983952629915) (lf 981891932693938220) (lf 945864778902454322) (lf 981886983952629915)) (node (lf 1548473) (lf 7379454319987958022172) (lf 1548473) (lf 1548473)) (node (lf 1826911) (lf 9371864823832450269238) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 14094180434) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9127690248) (lf 9597689991)) (node (lf 57727112224777) (lf 1080983770423492698) (lf 57727112224777) (lf 57727112224777)) (node (lf 120960038027404) (lf 7527109338470707314718) (lf 120960038027404) (lf 120960038027404)) (node (lf 9150634525732254580904) (lf 9150666037728258162766) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918828892453707908) (lf 3309935) (lf 1098956382188912654) (lf 918828892453707908)) (node (lf 11363716799950966136868) (lf 8043483061248158040088) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 64327403610195) (lf 7822257249148155150376) (lf 64327403610195) (lf 64327403610195)) (node (lf 1684415537923154006) (lf 1157552656979132428) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 12147990661) (lf 1134990677303123992) (lf 909817289648783396) (lf 12147990661)) (node (lf 4094074925) (lf 7600896311467144855576) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694811) (lf 7896107279136445759534) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658419772) (lf 10804936742) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12684861581) (lf 981891933230809140) (lf 13288439878) (lf 12684861581)) (node (lf 1663171) (lf 7527091322972686172188) (lf 1663171) (lf 1663171)) (node (lf 17114587351) (lf 9298276005921082507318) (lf 17114587351) (lf 17114587351)) (node (lf 3457297) (lf 1157540566243360838) (lf 3457297) (lf 3457297)))) (node (node (node (lf 84122371432583) (lf 3293515) (lf 7453124193896525578252) (lf 84122371432583)) (node (lf 1425580) (lf 1144050653250650179) (lf 1425580) (lf 1425580)) (node (lf 113813078204559) (lf 7600977379558972555294) (lf 113813078204559) (lf 113813078204559)) (node (lf 201219084517422) (lf 9372062999808240975958) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 87420906365063) (lf 3449251) (lf 134149948997646) (lf 87420906365063)) (node (lf 7986405427) (lf 9371657641756916432920) (lf 7986405427) (lf 7986405427)) (node (lf 48934106587207) (lf 9298077839840896450600) (lf 48934106587207) (lf 48934106587207)) (node (lf 9372063017957968363702) (lf 1157533965415399438) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 152837888065560) (lf 837756396606275614) (lf 9224281854147646013476) (lf 152837888065560)) (node (lf 1564735) (lf 8855364980474223640600) (lf 1564735) (lf 1564735)) (node (lf 138003676356763) (lf 9150666020136072118318) (lf 138003676356763) (lf 138003676356763)) (node (lf 8523800671) (lf 141303619682342) (lf 8523800671) (lf 8523800671))) (node (node (lf 999887088878043278) (lf 927843783054745658) (lf 135255500439656) (lf 999887088878043278)) (node (lf 8486466157489772093634) (lf 9150485866255372320796) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2105567) (lf 9298122885732774887482) (lf 2105567) (lf 2105567)) (node (lf 3326235) (lf 1157552661676752978) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7379454317793767399558) (lf 3473749) (lf 108861046964236) (lf 7379454317793767399558)) (node (lf 3288719375) (lf 7895918111459421437968) (lf 3288719375) (lf 3288719375)) (node (lf 5436448785) (lf 9298239963929923944478) (lf 5436448785) (lf 5436448785)) (node (lf 16846348531) (lf 141304022384673) (lf 16846348531) (lf 16846348531))) (node (node (lf 9346855575561) (lf 3506557) (lf 9076842997451894620174) (lf 9346855575561)) (node (lf 8120639541) (lf 6420241640352802766872) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571270) (lf 9372062974519473537064) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238745) (lf 88521021112346) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 50031738724379) (lf 900812289283219496) (lf 1098989367538040870) (lf 50031738724379)) (node (lf 12819226783) (lf 6862900449926877265948) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 9298239976024551850036) (lf 6241820749) (lf 6241820749)) (node (lf 2105585) (lf 127554154201138) (lf 2105585) (lf 2105585))) (node (node (lf 1351717) (lf 954875276826345539) (lf 9002956974950468698186) (lf 1351717)) (node (lf 128107668906121) (lf 6641584558137745408030) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990887) (lf 9150539933640156676168) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 1157560360539963508) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597587) (lf 3391797) (lf 9127116808) (lf 1597587)) (node (lf 10846928735012546469922) (lf 1117009263874179139) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1679437) (lf 8855220868584682405918) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 9298140910026889052236) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81000834017446539126980612) (lf 3178857) (lf 738668406764765198) (lf 81000834017446539126980612)) (node (lf 16174686353) (lf 9150666003643397701648) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 9371756729744811786280) (lf 120410953392339) (lf 120410953392339)) (node (lf 134705544077493) (lf 1157509776025010188) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14161240211) (lf 878297595049787416) (lf 135250265948186) (lf 14161240211)) (node (lf 11585104751533025091610) (lf 7896017195049270280216) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384921) (lf 7379508373079091216430) (lf 14564384921) (lf 14564384921)) (node (lf 138005018534075) (lf 141298250432548) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 33537051025421) (lf 819750794189783086) (lf 1107994367903711282) (lf 33537051025421)) (node (lf 1515697) (lf 9150341751067296202780) (lf 1515697) (lf 1515697)) (node (lf 6376087583) (lf 9298086854736732602422) (lf 6376087583) (lf 6376087583)) (node (lf 3211529) (lf 15570313320) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3260743) (lf 7453376393276635529224) (lf 1122313)) (node (lf 101716168319113) (lf 1144034160575987779) (lf 101716168319113) (lf 101716168319113)) (node (lf 52232104534087) (lf 8043618172535514284062) (lf 52232104534087) (lf 52232104534087)) (node (lf 68727060930605) (lf 9372062995410194464846) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43431850270731) (lf 3482023) (lf 891790796242960398) (lf 43431850270731)) (node (lf 12685058213) (lf 6641539518842936737816) (lf 12685058213) (lf 12685058213)) (node (lf 12544308438262711230546) (lf 9150422822457658785832) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905775538391) (lf 1107974028415385612) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 810733705035399300) (lf 878304192388087836) (lf 108862657576996) (lf 810733705035399300)) (node (lf 8389107757) (lf 7822320290746845429784) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357961242) (lf 7600977388355065577518) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245789) (lf 1056806) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 2080595983) (lf 900819985864613942) (lf 115462277578826) (lf 2080595983)) (node (lf 1468216364308684866) (lf 9371765730346996776988) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 17114587295) (lf 7896107285733515526202) (lf 17114587295) (lf 17114587295)) (node (lf 3277079) (lf 1157559257941311558) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110511187370119) (lf 3490125) (lf 84671790792716) (lf 110511187370119)) (node (lf 59927477723173) (lf 7526956208386795044880) (lf 59927477723173) (lf 59927477723173)) (node (lf 8191291231262545068174) (lf 9371864810638310735902) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194665) (lf 9372026973210245202010) (lf 7584194665) (lf 7584194665))) (node (node (lf 113810124972175) (lf 3187075) (lf 7748524301755060109326) (lf 113810124972175)) (node (lf 12752191671) (lf 6715371531134182948888) (lf 12752191671) (lf 12752191671)) (node (lf 5839151175) (lf 8855364989270316662824) (lf 5839151175) (lf 5839151175)) (node (lf 9372058511608756486326) (lf 1157536164438687758) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10330573028833030774792) (lf 927828389891956766) (lf 13288128550) (lf 10330573028833030774792)) (node (lf 4228309039) (lf 7896161310237346398232) (lf 4228309039) (lf 4228309039)) (node (lf 138003407790235) (lf 9372062977818008420398) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153061709118619838) (lf 141304022384678) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1318945) (lf 981891933633462330) (lf 135256305746036) (lf 1318945)) (node (lf 8486466157489704943750) (lf 9371864809538799108124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105565) (lf 9298140900131284402234) (lf 2105565) (lf 2105565)) (node (lf 3473693) (lf 1157560358258262098) (lf 3473693) (lf 3473693)))) (node (node (node (lf 5033271307) (lf 3359067) (lf 9396125708) (lf 5033271307)) (node (lf 104465417232526) (lf 6715371526736136437776) (lf 104465417232526) (lf 104465417232526)) (node (lf 101553901283135817486237712) (lf 7600833269868454576168) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007157) (lf 725164211529007112) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398537) (lf 3506559) (lf 738675004639838234) (lf 44533509398537)) (node (lf 12416639157) (lf 6641611576436974796824) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568621101254) (lf 8043618180232095678508) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445854497302812229816) (lf 10335821850) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10404368998033204142090) (lf 963877533915988008) (lf 1108019656671526950) (lf 10404368998033204142090)) (node (lf 516157) (lf 7822131141761518780444) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 7896044233139708969014) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 135250735710258) (lf 3219847) (lf 3219847))) (node (node (lf 10773096719422698307588) (lf 1080976068271767587) (lf 9003056058540317540434) (lf 10773096719422698307588)) (node (lf 1044953874296258696) (lf 7527028273677414498334) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16443580645) (lf 8855419050058031251528) (lf 16443580645) (lf 16443580645)) (node (lf 3260711) (lf 5239505895649074839560) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 2483101701) (lf 3506491) (lf 909801896485994504) (lf 2483101701)) (node (lf 1324087980348203042) (lf 981902379597906006) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 12249052440094493458444) (lf 6863008537417445982238) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 128108474212521) (lf 9298276018015710412876) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95118293049477) (lf 3195245) (lf 8560027918612425900046) (lf 95118293049477)) (node (lf 1378133375302656034) (lf 5829873772398985314328) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 120410953375891) (lf 7822239234749645635624) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150688575524852891828) (lf 88520081686540) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12147990675) (lf 900803493190197272) (lf 9076743924857162055706) (lf 12147990675)) (node (lf 16845889723) (lf 7600878297068635340824) (lf 16845889723) (lf 16845889723)) (node (lf 16711885001) (lf 9150404811357684154414) (lf 16711885001) (lf 16711885001)) (node (lf 1135045111048782010) (lf 909817295487451172) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10478164998020239958042) (lf 963865983540813870) (lf 1107996566926999602) (lf 10478164998020239958042)) (node (lf 2105521) (lf 7379472334386467536924) (lf 2105521) (lf 2105521)) (node (lf 8523604047) (lf 9150548930943806783542) (lf 8523604047) (lf 8523604047)) (node (lf 3293453) (lf 16375881844) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40133852209157) (lf 3408201) (lf 8560235080896750436360) (lf 40133852209157)) (node (lf 828759099802157192) (lf 1117024662070427760) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5302214671) (lf 9371783745845017919518) (lf 5302214671) (lf 5302214671)) (node (lf 1639378441600868396) (lf 9372081013107238862932) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 25840603750411) (lf 3211639) (lf 78072573739022) (lf 25840603750411)) (node (lf 1499191) (lf 7526983234382605828120) (lf 1499191) (lf 1499191)) (node (lf 14564368595) (lf 7896107275837910876200) (lf 14564368595) (lf 14564368595)) (node (lf 140204310421719) (lf 141296773939214) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 954862087519223940) (lf 1116978477548462108) (lf 11006738468) (lf 954862087519223940)) (node (lf 12685107357) (lf 9150485864056349065240) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139083) (lf 7896134300734210031662) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975676) (lf 111061479538726) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 4228112399) (lf 963870381587324982) (lf 135253487173706) (lf 4228112399)) (node (lf 127007486189767) (lf 7896044218846057807900) (lf 127007486189767) (lf 127007486189767)) (node (lf 1056861) (lf 8043699252721969889338) (lf 1056861) (lf 1056861)) (node (lf 3424537) (lf 945866983227408458) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92919001391241) (lf 3162451) (lf 7453223273088327909388) (lf 92919001391241)) (node (lf 11879686309) (lf 6862891436130552741904) (lf 11879686309) (lf 11879686309)) (node (lf 999912930287337614) (lf 8043735266125826129950) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663492304) (lf 9372081028500401651824) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 113811198697607) (lf 3277179) (lf 8560199055398266290190) (lf 113811198697607)) (node (lf 135252682408119) (lf 7600815246673852039192) (lf 135252682408119) (lf 135252682408119)) (node (lf 103367511432038939215151174) (lf 8855392010868080934952) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950943288) (lf 141296774512654) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 119309428007049) (lf 981891931754414110) (lf 884774) (lf 119309428007049)) (node (lf 8523341855) (lf 8855419023669752184856) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029609626) (lf 9371765743541136310324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105473) (lf 2105394) (lf 2105473) (lf 2105473))) (node (node (lf 270353) (lf 927851479636181059) (lf 8560199086184591867974) (lf 270353)) (node (lf 12101460473106039095304) (lf 9298140883638609985564) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1777825) (lf 9372026955618059157562) (lf 1777825) (lf 1777825)) (node (lf 3408159) (lf 1157560359734657128) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9814001127880497659915) (lf 3408225) (lf 8560181039900245147660) (lf 9814001127880497659915)) (node (lf 3288670225) (lf 7527091316375616405520) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 7600842277067709333544) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 17248092168) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 79724190736521) (lf 783705504496336912) (lf 945840589646381082) (lf 79724190736521)) (node (lf 12416622761) (lf 7527055291976643887128) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 9150485875051465343020) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979483) (lf 909815645750247450) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 102815008792731) (lf 1116999921246863400) (lf 13556596786) (lf 102815008792731)) (node (lf 499761) (lf 9150296715071022415900) (lf 499761) (lf 499761)) (node (lf 16980353243) (lf 7822320307239519846454) (lf 16980353243) (lf 16980353243)) (node (lf 3285391) (lf 13288874054) (lf 3285391) (lf 3285391))) (node (node (lf 95119098552453) (lf 1135019264605519939) (lf 95119098552453) (lf 95119098552453)) (node (lf 50033081294923) (lf 8043537107742221467678) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577798375) (lf 9372062992111659581512) (lf 16577798375) (lf 16577798375)) (node (lf 3457321) (lf 7748263089678137262088) (lf 3457321) (lf 3457321)))))))
set_option maxRecDepth 524288 in
private def p39467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52c3db877f0fee08723b9c8c311b9085e0db92b3032a00e401d80ed003e006c10b82cb1e2a4ac419c8773014e099489847738076000c10d801b01da1fc43b9889d0152105c3214f159e2a4ad613280a6a56300ec01c81b7042e0b2c95980f103be007400192b1104a1e243e981a30aee15e410d87f10ee622743219184a5670654076801b04aa029a958c2c505a20e0a957c5fb0be921ce47a887290b323d442c52ad91ae2272955c2bb04254aa6933821aa54f22342f345bf902e20643c4878b104a1f541c185bf0345085e001821702964a963fb92a3915a1eda6a9c76f0ed61da471c86471c6134f63b7876b0ed235646a986351a794a860118430996f17841d0839f013a043265ac76f0eda32dc6558609196948263389208a53f21ec41c5239a472102a3bcc77900151e1e3fd84950f0e21a294ec02f01c94a6e92487f0a5031dbc3b69280a533002c3c1c7830f014a5e2059223076d4a563c387faa5271fec948c3bb251f1e1c41d527d875649f2946c1b702f603343e3928b91b61e82944c027041d4a1e1d3843b245d3c860f58f21043d494e0f582cd24a63eda942c83910f61fe2941c76f0eda18343078da8a4ff0eac93f52818c1a183c723527f89aa49f61dd8495106649ee46d8860a4f3230c425449b8ed61da424d871d0e3219cc7af830b03d63e4c1d582cb24793ede0f58fb69a23074461547ef8f0e1fba24dc49b1ebd124e1d584928ee31254432877f11220eac2f3471780161dc40fd449b893614943b587690e2e17bc38d830b1a22486c7c952778c96191c6c9521b8bde17a40f5876d0ed60eac93b849509261334256869924f20a84407877f11220eac90d526183d6498293cc76d0ed20afc16686d11fdd49de0f588670f06204416582a0a4bf0eac33d8679053e498c249524790f6219a688c30b24be0eac2f48d11101e1dfc448921a9c6b023c7594d11871a0c2c2eb85cf0ab60ebc29281eb0ede1db43b58769073e0a7c920927524ee396c73086470c8a355471a824b04ee03642068d111536387c04786391d66491c7935277875619f49395271a4e2179a93ac3ab0cfe49ce2f3849324e32244937c8ad10c949a60168212a4bf497c3018faf074e484e1659212a4bf07ac3b6839b071a0b647eb82cd0542202c40787770efe1fcc419889124be3f3c36d89c70bcd497e2f481eb0ede1db43b485dd0b9e18042778faf137e087410f82210c660f641db86490c9636b238bc49b24be1c5c9348f92a4db09dc129526b8ede1db43b48db11b5219146ca526985960eac0f585e7111a1ddc12987f304da087a933c5e70fe6236c446525f89361dac3b4871b0616497a932c3ab092a0a84931c86710f62042930c271043d497e3b687690bba173c1cd838d05ae1b3c16584f3242626fe3b687690756271c4e589bf0d4e3f5a909c1eb2479126e0f5876b0ed20e6c1c686730aa21c6c185849b24120b647af82cb24263f2c1d4923ca42707ac3b78769249a0a844e289cb1016191c909525b91b6202a92ac2290439493e21c8fb8a49b07ac166923d8bce48f415052098eda1da44d8c39b071a0b5c367449b9ebe0b2c24d82a30ce615443b587690e363e7418589b10bd207ac016821104420874790c7f30eee202c1504ecf805a04fa24dc6730aa21dac3b4871b1f3a175c18589b11e420e541d081b309360c2c1d885dd07420e6c08a802d0272129c2668019079a058401782cb240e07ac14d9255101609c43bb8ed71d9e20cc9044f2983d60b2c927449b9f3a0c2c4d88f210762125c24d92570bae17840168395074206cc2f4830b0eda1da42e7839b071a496c794820f0496498422a925f005e0b5c368924ca4bf497492f52618c0600cc1e5924da49a0b3492a82711d95497e3b6876907360e3430282d70da149762f4876f0eda17842ee860107e618ca92dc5e90bba0e841cd8211026e496602a8160a4af00b400c525583d60a6c929c21f24a3482c4054f29854608840fe8f29049d493e14d880b0eee1fcc10e524d8bae17842168fcb1dca3ae421f8271083a34da794c30b03d609b410d87f30eee202c14f4f218bd20ec42f085d7084e491a4d8c5e903d60e6c1ca923f057a26c47e48f211e523fbc7dbc2cd05413ca67e4876f0bc2173c1cf839b0c0617fc22a8fb704823ca47ee84390cae335a790c3a9248526d644885e693631dbc3b5924d1e420aa49208809101e1dcc3bf87e51122179c00289b1136a18dc0fd524d8752179c448877f101e490478e524b9012492646b87e4a48f0e7c1c6802b04ca02ac109824f015e09dc068811f003149169209243a47a179a920c2a9053d48ae1d4922aa47f1db43b584c50d3148f6448923b915a203a91cc00b109648de4618778a46b03fc01780e6a4671ab46ab52318d5638da917d227081548b6205884f90f6213a915d227081148a601980189e533ca41148fdca44f1dec42552258776488e90b8848a4431db43b484eb0d99487e1d485e69aa31dbc3b586390c7635423b8c7e511ae1dc290ec02f0031486e0f585e6a433223490bc8db10651dee3bd9215911e179a68cc76d0ed634646a1867b1a89484e3bb87f3043d484627886cca41f18e431d8e54a41b230c447520b91b61fca904c4390775481e1d383a91f5948160f5821ea40707b414e5201873e0e6c12051ff8bc217748fec3bd07e1) (ReplayFast.packedGroup 6 0x301497d8ac3157a215c99692d7017a2b0423d838d153e078c00081b1014a2afc2b7838126620c2c9998acf06ea1d8415f814b0f6a1ddc3e381770b2a4ce456285130b5a179299cc4fd091e4cde2e384b5266b21fc435c8e910d54cce23d838d069e0db42d98ab90bca4c3428f876515954cc61a78001157605d41b083670f8e2ae4567877705ca1d843da8383029a20ac27e859b110b1e3c44285c6a65b0d8c9968aba870315bc42b834f039a00dc00f801d03be03cc078803b007200f40b181b7042e30140008381064e2aec0ba836106ce0d8c3e38ab9159e4b5c3bb80bd0f6a053427e859b0d5a171c43e887f0f261e2447988530ea2107c298889ca5f7215c0db8039006e007c00e81df01e603c401d803d02c6085c60281cd153e2af448780b30036048400c92fb265a4b5c997c0bd26574cac560532d869e0da41b88ab9159e4ca63b0930ca5f700dc00f801d03be03cc078803b007200f40b181b7042e30140e68abd0a32215c55d836325ae02f4560847b25f5215e0db8039006e007c00e81df01e603c401d803d02c6085c60281cd153e215c558813315864c7455988032651201e2b78639100d4cae1e08034a65300e401d8ab1153e0d140f183a3050e007c98e824e90071dac3b6876f159a2b2c5648571066e19e428386370976097443688cf10054c761a2828d03fa4be242bc1b7007200dc00f801d03be03cc078803b007a058c10b8c05039a2adc55e8ab1153e006c98e832506920d340d78ab3159a215c55f8481264e41741fd861f04254c9e27d85130a3e14645628acb15860bbc33e857109b5215e2ba863b100f09742108807110e215a98ec1df01e200e40db8217006e007c00e80f3007600f40b18c05039a2adc98e8a9f03c62af455880ed00360e8c1468295050e2acc56492d7065e1d9c05e8ac1264a4c7c0d985650b0e162c2c68ac3157e2b3433f863b04ba1cd440288b711d94c7e0f181b1263d4c962d98647159d4c8e411932191ea23ca98fc47b156e179427d85130a3e14645628acb027a2b0c17781150cfa136c0558567158e10342ad531d803e00043af87690ed61db45678acd15960ccc33d82ef055e205c3c4882507060d541ad817502961f1c98dc8db0f694c663af87690ed61db45678acd15960d7498ac33305de4b8633d930e839b00dc00f801d03be03cc078803b007200f40b181b7042e301405981e1039a073c1b2836b06de0dcc970834f0b6a31046268761261a2aac98a8ad3017a2b7a98bcafd017a2cd298ac389006e4c4411f53138d521ab45ad531183fa0932986c32705ca0a641c1930d0555313658780bd16a9310657c80bd163d2aae57b80bd16292a8e55180bd1555301605981e525a213ec2e585d30bba147429085230a2e073c5fa8c47188a312c5b88765024a306c33e82ef2616136c2b78571188231341a683a303660d3c0528c05065e4c3e1578383261b205c474882489b71d9425d886b0f1221fc46585c709b61b82985c28d180a0cbc15788190f16200c12d530984962aca983c24b17d54c160bd88630f93230c3e452f99e3a3c641d152ed83fa029a973c01d20c516fe3128666842f007410b85bf20c54b560fe826a9d371f5c3c6880504b53a6631386fa928b0a341a181fd1d363a641d145bf832a06dc0b1803d007200ec07881df01da02cc00e801f006e006c4a280a701524b541718387071e0e6c97292e715620bfc17c8ab715720cc497592dd04962ad41ab92c10b7e2b34157867725b14bae19892eaa5cf0b8c180830505f60c249768bf318022fc45f7824b06622fb41ab811d0b7e2fec33e82aea5ab03b40ca80a703be02cc97392d507124be45588265047d4c0e1b08252a603187c2fa52f9a5a24be408d85210662306a96ac16304c2099c13292d4a5ff079496885dd07454be6968811b023a14842918c1b188a312c17785730cfa4bc60d182af0faa233c40c4945832a06dc0b1803d007200ec07880ed0166007400f80370036029c05492f9070e4b944a292f0a5fb19bc2fa494583be0c149768bf3128a2fd412580190a4212045f680bd17f24bee1e083f2a5f3065407680a704ca098497392f9047e2ac297cc195014e099413092d10a4208fc5fa52d5847e4b5297bc66b0be94b9e0b180b303c207340b192e102de4b9a97ac1fd25e70d0c15e52f195624bbe17f8136a5db0cac1718301060a0bec5f78bf125d70a641a885bf05554ba61a1828d07454b9e1c580b3039e0dbc2e585ab0b6a4b4458380bd16994b960f081cca5c7146424083faa5c30e2c05981cf06ca0dbc2e585b525a24b7e59780bd15f54b765f9830515754b6e3ec83830f1e20aa96cc5890e89331e57592d3198d4b5696a81cd07462ac42ee92d0a5ab07840f28ab09d9f04dc96a8ecea5af30449698ab4a4f749ec3da52d58a3a4b42969c1e50a420582968c1e502c14b3e21d91aa8f431e8446d8848a59b17c430192cb806a0062964d27b0fe54b1e93c8862a58b007483447b7a57620d210bc217007600e40db801d20d2000c3db52c3a4162122960c33925614afe06692bd8fea4aee46187a2a5730ebc20a44d389a613442e352b7822a0062959c8f510350f3e1d683cea5631d8c2bc838303462094898c8e90fa53c561c188b5116e20a210bc271042d1ede16587b6913b0014000817b0f961dfc426840a8f6f)) (q (ReplayFast.packedGroup 6 0x77c078836525be0dac6208373189a1d8442b8aab007a4c5c01b838910360784059801d0036073c0be8c8f0a26147c98986d1034a4c448304c8f989a31040598aa3191e324c3548b8499271b4496686cf0be619c400c83c509e12e160d290789547189c123481b8daa0dcc1b7836b06ca0e341a7800303c2073401e8039007603c40ef801d15462b6c5508aed15b22b5c5698761065602f40cd8adf0fa21f4c2da847b0f261e2440d882507060ba41618ae9062a147c38287010bca2b942bf8aea95471b541b9836b06ca0e341c2834f000607840e6803d007203c40ef80b3003a00dc5c28c97154616d464981ce95470dcc1b7836b06ca0e341c4834f1545325e5548b43165a2c6c3b0832b03361f443e987930f12206c412838305d20b0c59f83150dfa1c143808b3b16821a342bf87409927324c0898519003604e2649c47b1926179264ac6690d9d324e00d8113032215ec09c4aa383be310498b8c4d25be2a8c3b0832b03361f4c3c4882507060ba464786270492147c15d8e98991f2d4405e8b0a970b1b541b7836b06ca000c01c80f10166007400f8b850b6a323a3dac7b51685323e0f08beb039d31e61d683c100312fae00d8b93822604da5c2c1df18824b7c5518aab05ca4baa36ac00303c200f401c803b01e203cc0ef80b3003e00dc97281d50b9617342e785ab0b6216d42db8b8502fe2e4c36a8aed15ca2b8c3b087c702662b8236ac34507464ba4143824c8da31b442f786d49727077c5c98ad515da2b643b0885705ae2b5a5c9cbeb0ec22e2c5c98b4297d7077c5f5828715564b7c42b82d718812fae0d383a29727189c74c83f90df219a430182d70dad2e1605981e103aa16dc2d885ab0b9e17242c78003039a00e401d80f303be00745c28b9315422bb45728ae30ec215b43e3819d15c21f443e987930f1221dc43f85c709a6140429b8ae90dfa1c1437f868f15b22bac19d87409727007c00e80f1007207340018b85172602cc97281e103aa16ac08981908d0b189c74c83f90df21a145d6c6030dad2e4e05981e103aa16d42e781df06760e8c146828715462e4c5ccc3351d36066a5cbc66f0d992e4e57780bd15e52e1605992e502262e125c5c7610eca2d8a5c4c79111112e1600d8003026d23b634587408f6b1d8412dcb1b1626215c596400383c206d40e6803d007603c407981df0166007400f80370036096c1718387071e0e6c180830505f60c2497281d50b1e17242d585b10b6a16dc08987b5000605fc09388ed170a215c6518ca10f8e327a5c2ccb119661f1c65748ed9926323c3e38c90800700ec3da800303211ed63b0876519dd000e18581cd007200ec07880f303be007400f88ed170a000c0cd8b9317122e2c5cb850105a619ec33b8b9906421d02001c01f00061f4c3ea87890f16209440c8383175a0aac164814b0542496c3da4bad992e0d6c6444b85975a2e24197824b17092f3e3c588cc975b0cc46498c95192215b42808b9f833a2e1e2e387d311d221fa476c1df11da2e1c198819b0fa61f543c4878b104a20641c182ab059232a41ae8c7a970f2e4405e8b8691db31e405e8c8c84b7078496884fb0b96147429085230a2e073c0ea8113069e0d941b5837304b60604092880510aa085c3b087651bfd085e4768567042e35949868d8091db359c9868d8290ab37bc6b18d7f0eca4c32402cdbd0eca36d46db8db90f8f159c10b425b869e096c6558cc519322e3c195876505d20df696d819a84b704fc1c4834f06fa2eb45e88bcf17721d84174823f03fa2e7c194838304b62094474880086fb0e241be819b0fa61f543eb87890f161e3443f886d100a08fc0fe87c70ae612d412d8cfd19fe1d9426947c784b633ea1bec38506fa0cac19a8db51b6e36f467a857309b607f433b82bc870315942c08587158e2b0c10bc591267107360ef80f301e200ec01c81b7042e07340598163070e4b941c08ab1060e2b2c000801f05fe2adc17c8ab90eca215c0ba87c70eee1ed40a68501153e0e6c1c782e310aa0b4c33b867d0cf62b0c56685870e89215e1a8930c90ab077c07980f1007600e401e81b7042e07340598163070e4b941c08ab1060e2b2c17f8ab7157a2a7c1c782e3006e006c000832f064e2acc96e8175083e1f1c55f87770f6a05342808807158619f42b784da900f243c05981210032092c9978ab487030e3c1718163003e0004180830505f60c245b38bf117de30040938bfb0cfa141c169832f064e2fac0ba841f0f8e2fdc3bb856f0f6a136c0a642d38eca0abc40b8789104a232c1c182d30dc107360db8039006e007c00e81df01e603c401d803d02c6085c60281cd00362a7c55888570702047c55e890f016600649958389157a02f496b8371159e091c31285bf8c8a2b2225cc1fd047d107e0f1858b014a06ca1c0c037003e00740ef80f301e200ec01c803d02c606dc10b8c05039a2af442b8ab7265a4b5c05e8ac108f60e341c48385153e078c55880ed00360e04559832f0b7e2b24992931f0366161c2c58ac3100e2afa1c0c857070a06dc01c8037003e00740ef80f301e200ec01e8163042e30140e68a9f03c64bec5619333036615942c0858b0b1a2b1c55f8acd07021d8c33f93310e061cc447588ed0f161e344368855097214b420f5333836e00e40e68037003e00740ef80f301e200ec01e8163042e) (q (ReplayFast.packedGroup 6 0x84a1c0c1df01da2cf41c092d691cb1d4439886d591e623d44724381956e4c640f186d515960bbc1c084fb0b96174c2898519264e2b1409e8ac3159a044c33e834d0366136c98f856f0b1f107c55f438183c62adc98c86d515961d9423d88ed158a2aa42c783810bc9163e17787650b1e169c2d98ac7159e1a9c1ae899b15922aec342c3270e0a1a12564c1e3067e0d841d148ed88f623b2554cab703c64c6436a8acb0eca0bbc23d8ac50a022aa4561867d09b61f1c2b28c43158d2aa65658ab9158a1aac23d81e30b0e17942d98aa18da221524cdc2950c8e2b2242acb85222d1b5623d851f09a7189c1fd42ab83be4b449698125024e046427d85cb0ba6176c2918517055602e40df84d3050e2a844cd86d510aa0b941778d8693370da416b48558daa266c42a87651be605246c34aa1867e0d8c97f4855a61a21541938d870cfa4c3a4cdcd75029236da36acd5b02923592269c1df09a634b4697899b1a2e34d433e82ef0eca136c3e3856f1a6234a420686d5034a10b236ac6d50ab50aae96885170a46049c09292d3032a311c6228c051836312c33e81a705de1d9498587c725fe31241a78187185a0c9c98741818006073401e8039007603c40ef801d03020b8c1558aa115b62fd45c78301061206fc6458b9919892a8617182ff060a0c1c5898abd15522e7c59f42ab83020b8c00181cd007200ec07881df003a007c01b801b16020aac5588aa1017206fc05d8ad315be2e441be832b066a2b641258ad0972311ec1cd83970eca1d9c5748ae70ccb188433242ab85c6077c290830105f60c2415581bf01762e4423d8c930226323a649c47b21f20fec5f5c5f904212e466468cd917322e42155cb6717de30045f883310eca066c3e987d50f121e2c412881907060b241554b9f837e2e66198876506f92ad605e80bb15692c060c0830505f20bfc1cb83870006073401c80ed0166007400f803700362e4c0a081cb0152415413b8b008397146424090f904720fea0c0c003039a00f401c803b01e6077c00e80370396060456d8bf5171e4b440e084fb0a3a148c65e8cc50ae61d945cf41818396000c0e68039007603b400e801f006e006c9698ab1017202ec569818115bd25161b183a283034b4c55892d3128a32bc0c0494588f60da456b814915c6144c476c3bd07e5085e12580a68303060414282168397000c0e6803d007203c40ef80ed003a007c00d81cb11da2fac55e80b9037e2bf455481131726324c4a28385071a0dc41b18369192d25165cc894515e1324e053824b0315310e2d385e497d7072c00d88ed00062fac01b8039007a044c09c818b06c6324c59ecb3d15d52fae5f588ed0396000c01e803901da007c01b801b0226310c67d8cfd031533fe2d285e499fb0a1c00e833b19e933ee59e8aeb195f044c657813899eb3a8475183a29963173c2e883a2995f044c649c47b0a32323e63c83f29887029c14681fd06864be25f5c8ed03962faa620c5a708f63046206845a8ccf1dbc3334b3d817a02ec96b4b3b890231e42d38b2d881a115a3dac37106c60da43da4b018a6e0b2c8294aeb958202e45804aab904a0e0a476c1cd003a415c00d801f01da073447642179df243e482b8ef5042d23b695a90f89037195c328480582922c7a29bcab901722be210bc2690745072e00181cd007a03c407980ed003a007c01b801b25a2147429085230a2e085c0e583890a6e044c09f818b06c22014368906920f20b3c6c38d810d4e3622402c4b9014d1b5625284a70ce6157a29bd0f901da4ad482b41cb806e4b4428e85dd03ca000c0e6803b01da007400f801b0396044c09f92e9014e062c18582a3003a41a47949062839703b40e5421783be03b429b86d5069e0db41b382170f27044c0c54217a1f24b4428b85230a4214742ed85d30f26415c77b80a9084e1034402821710a91e4e97690568dab4b442ee85cb0396044c0c6818b0e2a1d6a29bd2d10a42147407684d3050e0dc497f81cb022604fc19d818a89a7134c05e80bb1821134e62180b91a55072e0c0828d25fe43e413490568303029c82b4003839a00e401d80f101e6077c059801d003e006c0f0800303020b8c1c392e503aa163c2d585b10b6a16dc0e5817f09a62bb45728ae315b21d841aa87050a6e0bf417b8ae915aa1a9c19386858ea24c8c1c1453795da1d8457187c715c22b5c42b813315a9134e1cb838701660bfc17c8307171609dc0ef8aab1882215c96f41cb816607841c381d50b6e16c42d585c90b1e0e6c1c781df03962a845768ae515c61d842b687c7033a2b843e887d30f261e2443b887f0b8e134c280853715d21bf437f88ed15d5072e059838725ca044c97741818006078401e8039007602cc00d86d506de206c0c08adb15a602f456f85b508f6073c0be86848303206c36a837306de0dac1b2838d069e000c0f0803d007203c407981df0166007c00d81cb0b6a073c0be8181189a2d0c5968afd16361ed459d87610e0a16540d48b3d0bca13ec6478b3f0d520ba43a888f30f26208c46483830dc20ca433b92f515e1323e28d8515166e1f1c59c4b3d88fa191c59e4c4d88f61a1663c845c83971b541b9836f06d60d941c68003039a00f401c80f103be007c01b8c41262e313496f876110ae2aac64785cb0b9a16c40e5868526261b4488b4c8f8072000c36a836f003e) (ReplayFast.packedGroup 6 0xd1655a8aeb08f60be429b83070736078c2c385190bca23b42d98ac5159e1b44356885485570e6c17181df06020c1417d830905560d140e080bb0702322c64c8cc50eca215c6558127197a141c33e82d3065e092c63a438186120bec182830107360b8c2908127070211ec19284d311da32446728cdd19c21d94283867d0ccb159c2cf44d38292328c6448c9f194e159c283867d09b50e061718cd9191a327466987650a0e19f442b82d3195a0cbc1258c76868b0c2417d830506020b8c5f78bf118021d9442b812725ba2fec283867d05a60cbc98342ab85562fd405c8c7c85570aac0ef8521024e0d1405c8c7b029223b4640434588f60c946008bfb17fe23b43b287c717f90aae15580b9017631fa155cbed017a2fe212ec1810006073401e8039007603c407981df0166007400f8037003609741558ab115b602e40df80bb15a62b7c1a2891309a50d1656a83450ebe1dac3b68cc7262a2ba21a2cad515b611ec1c0834515c2108427d85d30a26147c5718ae90f8e0bbc33e8ae509b615bc56c8adc88432b8423d832511da2b943e38ae2868b2b6c28c834487031d94574847b0ece2b9c1458664868b2b6c23d81e30b0e17942d68ae302922b5c1b4834507460a1410590f9034a41721a2c3490416069c87c42ab83be02cc96892d3024a049c27d85cb0bb6148c28b8bf5191632f46628cbf017619f43b282ef0f8e32ec26d8cc10ade304465c425d8302078c001803d007200ec07880f303be02cc00e801f006e006c155825d12422af405c81bf038202ec57e8b35050e0e041a2842107460da458d81491672047c00c85bf879200d2210c75f0ed61db45a08b3f026616fc59b4381850e078c58987b507020e8c3af876b0eda2d0498a8b3e87030cfc1a4825084bb006c01b801f003a03cc078803b007200f400181810556078c0e6825d068a0e0421085dd0a26147c402828707460dc41b486d110a62c8c5ae931310a9214e1b883690da205245958b270d4e2152402c0b901662cf448b84d3823e2462210c0bb038206fc0ef80b309a610843af876b0eda04cc4028af716a22d4c5a485bf8a0e16fa402caa90eda1da4368880516462d749898b08900b1db43b4814916562c3c5934803964205245ab4421850e0d140f183a306e20d8c1b488f31716200c57b8b55165e2c7c5a886a905d204cc5a4850715de2d342c085a50bca12042438b45169e15bc2e3887f11021e243c58853119a2b442104803868a078c14383a306e20d8c1b488f31716201423d832502661a145918b5b16ba2cc45ab8b590a0e4c4c577468582922c843e38b2489a7070405c81df01662cf455f8b0502662c0c27e84d30ebe1dac3b68b0d161616fe33c85710b3f171c99a84ba89a711ec1928b070f8e1d8c3b28b0d16161a3474c4381868a078c0ef80b310060a1c5548ab907021774289851f07462b1456583710d562a821c0caa91572167c5608af7158a134c56586ab0d0a0e04562459f93362aa455c8287068a078c1d1834f06e20d8c5678abb0b3e2a8c4728acb0d5204cc56185070b7e2bbc563858119fd2bbe3b085670e0a25162e389450ea123963b086271d321a3c37c86770d1a2b0c3528acd065a1c042b888e495470d140f1828707460dc45678aa915722b1435688f3154116fe24385be928b4c8443e48f3850e2a8a401c1df01662cf440185cb023e3132401c47b157e2b144798acb0eca04cc56187c7158e0c941c68803263a2aca48ccc79259523ce23d876d1d321a3c192868d15862b1c56687630f8d1a163b486d116110e06565876508f60c9456387c702662b0a192c1e31601097600d8037003e007407980f1007600e401e800303020aac0e681df01660e040df81c10176097434284fb0bba144c28f851915f62014554828703c623cc5918b5b16ae0b943b2867d10ae0b4c5988325128923ce0a48b2716421d94177867d0f8e136c592856f18822c72402cb4b15522012342c287123223cc23d8aef15ee2aa43424af78b5a0ef457b8aff876213c2342c1e30d0a2c8c5ad876510ae2cc419f836307461da43688b5d0d522c22342c149164e2bfc342876916561b44587c6a716133c340d28eb88d0b078c1d1837106c62cac58c86a70d0a2c94580c58118852bfe1778765064a0d341c18b29104a19ec3c48ac9902e0aba479c28703c62aa458f82e515fe23cc5a8876510ae2cbc19f83a30ed62b245a94aff86e20d8c5aa9329165d246648c8b1515ee2bee58b814916222aa61b48aa895ef11ec2d683bd09e213dc1fc86710bfe4c02577c47b050e1db43138e9911e623b437c83f90cd20dc41b48bac84bb02e40ef8b3d15ee11ec12e84fb0ba6144c28f8519160a2c2c581876505de19f43e384db160e15bc57f8ad9881a109a400c18521f1097623d80b9038206fc0ef80b309a62c2c3b282ef157e2c140a48537100209743b58b0d15930ccc970425d83c609742f248018b02161c58387c71605097628082ef0eca169c2d98b07161e1a9c3428afb15920a3414a8aef16120cbc1c18825104e1e243c58801119a0974568c6570dc51a1617787650d092afe23d85ad077a1172269c47b09a50e0600d8037003e007407980f1007600e401e800303020aac0e681df01662adc1c0932d15530a1c13b499b8ed21dbc2df8ace91e7078c3b686271d320e8c12485fb0692)))) (q (q (ReplayFast.packedGroup 6 0x197413c82831a422a1407f82769233077449488b290a71da43b68db115462cac17a81dd12363624285876f1b5a11c44298ac10102029404e8bb7150a0a0c48c87ab0f5e1e243c687d31052220c0e14ac18bc2175c2184aa98ed22a8c59588570ede36b43b58db30bc2175c7f286351b1e214c561843090a71da45518b2b1236362401b804510a62a12551c9cd0ed21dbc6d6876d1b62246c6c486090a161dac6d9875f073e0e545608aa9025a049c6af8bb706660bbc3728aa3119609ac3c481ef15912aa64e687690eda36c43b58aa91b652b0642b89cd0ed21dbc6d6876d1b621dac6d98cf30c6e3f94554c67b1551215e4e687690ede36b43b68db11236362430484710ed636cc3af8677158217dc31485ef0d36215c679827d0c6e0cdc32e88b10f12239c39a857902662eda42bcac10bee1db43b5876f123618a42f7869b0c6619dc4e68769073e0e6c1ca825d03fa00dc1358857158702043b4876f1b5a1db46d8891b1b12182428584710ebe0bd437288cd0f162a8c0ee87ad176e0264542828301f92a8e04087690ede36b43b68db112363624304850b0ed636cc3af88f3154618d4542809d1b1d2b0633b89cd0ed21dbc6d6876d1b62246c6c486090a161dac6d985e10bae3f6c31b863519e6363c2188081013a02945428bb715460bd41778b2b155304b46af49cd8ed61da46d9876d1b62366433c876f1b5a246c6c486090bc2175c1cd89211b1e10c404089cd124a3f9431b8cf3013a02945428bb715520bcc1778ca925ea357a55fc05525a127362eb85e10ed21dac6d9876f1b5a246c6c489211b1e10c4040876d1b6218244e6839f07363f6c31b8cf3013a028c0528a85176e2aa417982f505de32a45958d5f03fa092402a8ab782360062492c76f0eda1dac2fb86990bde18a248dc7690ede36b43b58db31236363c490c6351f39246e3b4876f1b5a246c6548925006e1dac6d985dd07363e7431b8cf310a62a140218920956b181c1fd491b9f3a249401b87690eda36c43b78dad0ed636cc2f085dd0bae0e6c31b891b19e6214c542843107f60fcc04080a3014a181c5db8aa91b322ad4551867b04ba357a55ac7690eda36c44e685010a1e368c59583c51567047400c4aa38ed61da46d983390af21dbc6d684750506077c3b68db10ebe0e845514aa98ed61da46d983390af21dbc6d684750506077c3b68db10ebe0e8433c850715471b9446588cd0f121e2c3e987ad1102068407c85c702c606f4059803b18552a862df8018933703f43d689298f161efc0ab41c38ed61da46d9875f0b9e0e841c685790672171c0d083830386058c68849258ed21dbc6d6876b1b6617842eb8f9d0c6e18d46798d8f0862020404e80a5150a2edc0ef82830af20ce448c87ab0f121f4c0d1491b8ed21db46d885dd07360bd448d8921a5a22caa48cc081013a2a140ef891892370bcc17a8ca900ca2caa48cc47501f9245e0188018922714c47e0490f850611d432e48f3867215e4372873511db232c472c8e911cd215e0968b2a90a717841d0839f10a5215692e862a90a702740884807896e21ac46548058cda48fa3e2c7910f89200e3b6876b073e0e6c34d880183fa09023e3c05d00311ed615d869a8f2b1c0c787468591ae222a2dfc5d707420e5408981b28b1f495c13544db872a0e3424d8322864b19cc19244d3875201ec20344b988723ef2210c5e10bba008c1fd438191ae1e521abd267043d0d163678fe8864b1dac3b487190aaa126a174c7fb251e0ee2171c2cb1e410b4e08b801885571da42d985e484bb0a3425c425b8eca14042c885c6839b14043b282e906ae1aac1c186e3179e209a0e5c3ad07ad060624083f281e72e1c0d140f18b9e117201dc38d0b9e074a001c03d007200ec07880f303be02cc00e801f006e006c0e6800303020974171839b0556072c5588adb01762b7c5c8847b04b62b8421084fb0ba6144c28f8ae315d205243e38ad715ca0bdc56a867d09b615bc56e840d0852029410588011675096e48984d283970aac1c782e303be03b405982ff05f20c1c19281cb01760e044908b1b166a2c4c59f81490eca2ce412d85bf0a6e163c59b85070cfa0b4c197833315e22d0420f858d0689163e2d6839b03c6161c288834508f2179229bc18300310d161c781e3068a06ca1c0c30705f20bfc17183810a6e163c342880316462c5c5ad85070cfa0b4c1978af5064e092c59846858a262bda2c7c30705f20bfc1718b15163e2d445a487650a0e19f442b82d3165e0cbc1258af28a6f13340a48803163e2c4459385070cfa136c23d87650aca15bc3428ad916390e0628c853707022bdc49484d2870324945a581210702006229bc2f902922c7c48d84d3824224620e5c30705f20bfc17181df157a2adc55c8acb0eca215c96e81cb1586141c33e82d3065e4c220e5c3071596243c05981210396140400c8ac507030f1401a41cb8b0e0c1c56582f915720bfc55b839b071e0b8c0ef80ed0396201c559832f06420b4c33b867b0e822b320e5c587071e078c0d981cb068b092c055432585f20aac0598ab50a6e2bac19280b902922bf455f8b04864b0aac55a8aeb05f214dc18382ff07360e3c17181df157a2adc565876510ae4b741a28ac30a0e19f4169832f15660c942898ac50f8e136c563856f030e163a192c47b11da0c9456287c7158d) (ReplayFast.packedGroup 6 0x1dbc3b685e10bba0e7c1cd823f11e621541fd48f387360e7c11f876f0eda1da43188aa90c6a23cc6ff8b6319de183455148f387360e7c11f8aa90ede1db431887690ebe23cc6648bd116860bcc305891891e70e6c1cf823f0ed21d7c28586091e4a3d1c743822717362bb417a88f295531dbc3b686310ed239745b08ced1bfa183c551c0491d0d1b7e1cd838d05ae070c01885dd0b9e13c401783a103aa017436f87b2940b3de41658f528dbf1dbc3b486351c96052463841cd8f6609ac058c6350c76343a02ec76f0eda1dac3b48a05039a01740588a8f155217dc36f8019154618c431585ef24ba1a6c34c8053026602a236fcab7155219dc547808100ba181c3b687691c421dac711875f0bba173c1d0838d022604540e88c5703b22b545eb85790672068c3e9878911961b9436f85010d4a13cc7094ad58eda1dac090811f0d452a8e1cf839b15aa02a44928059047d24962fb876f0eda1dac492862902662a8a570c39f073608fa56fc39b071a0b6a55fc32304a52ade3b480b1140a1db471082f305ea0bbc6688b471ad62afc55b4ad5873e0e6c028823e957f1db43b48e210bba0e6c17a8abf168d2aa63b481cd07360e5415e8d6b0eda2aa2547c1cd0ed21dac711876f1c3a0e7c1ca826b1a0a18dc3d9cf7307360e347a582c785ae0b2c0e140b1839a1da43b58e230ede38741cf8395016200a41358d050c6e0094744412f8f221eca058c03707360e7c0e68769016208fc66840b1806e07343b4876b1c461dbc70e85e107420e7c1ca802904d604446828a8f0c6e3c9c75981f1011635ac0978bd680bb073402e8769072a0e7c135876d1c421dbc70e80b119a2182c733828105e602043b58e230ebe2b540b181a517ae0ce41be8f7107360e347a382c715bb0b5c0e14ad58eda1da4710876f1c3a02c4668860b1ee23c147a3849b09b63f8c1898dc48407010c74340b1839a480202ec1cd0ed228143b68e210ed6388c3b78e1d073e0e6c68286371fb618243058de719a22b0c124806300ba2a3c0588bd701562a820e6c7690eda38843b58e230ede38740e6802b040633443058ad51a0a083c31b85f91fb52b6690c85e695ab09940e64ad382460062551c5ef0d35080e0e6802b0ed21db4710876b1c46080c33d86791ad638340fe8133015d080e0e6802b010207bc3b687691c421dac7118203151e2a8c5eb80af0af20ce40fe8d6b05de076c9784aa3839a00ac3b4876b1c461dbc70e80991a0a18dc7f288178bf64aaa101c7690ed6388c3b78e1d040607f4682863705763f92101c7691ad61db43b48e2105de1dac71183330ede387423a828303be073404081ef0ebe173c1d0838d055e205c3c487ab104a03e41c180b3037e075462b41cd83de1db43b48e210ede38740e686090c16379c6688a01151e080c0ef8aa303fa35ac3b687691c420bbc3b58e2306661dbc70e860b19a218246f382af102e1e243de8ad3006e01945a3850f02ad2b4e3038ad18bc217741fd4ac3873e0e6c02c82469547080c3b4876f1c3a1dac7118d050c6e3f94494c5fb057649a2101c7690eda38843b78e1d039a18246f3860b19a22804547876b1c4619ec33c8d6b1c1a07f41018d05016224a2500c5e107420e7c0318110839b1db43b48e210ed6388c3b78e1d039a35ac5518ac303fa28046828bd70c6e3f9409986791c192b0e7cc87690bf21db43b58e230ede18ac2f785ff15860e6c1c682d903862b345688f4b059a3fa2568c7251e722b3e3b58769059a2b2c7fa4acd8ed61da47b98f310e4a3dec565c71b0642126a561cf990ede17e43b6862b15462b347ba4aa38ed2073415d8d6a94031da40e68d6b1f321dac711876f1c3a17841d0839f03fa080c11d8d05022202c454741cd9f3217e43b687691c421dac711839b071a0a8c33d81cd1fca1a6c7b986691fd221965658f4a839b1db43b4876b05463e642fc8a0114061dbc70e85e107420e7c1cd838d15861a6c2f786690cda18ac11d811105b22a3c0e181df0506179c151876b0eda1a8c25687690ede387471186371a0a0ccc5018e2111221dfc4328aa3053237141258d3d039a12447c94aa3895a3de45518f6c959b0e6c1c685ff1e9e3fbc565c2d915930b340e14ac38eda1da4554ce210ed6388c33d8fa095471aac2484a85901e0a7a445c88b0bcd27360898018925304cc5eb491b8fa623a43de49198a1e23ca45ac02304d502c60ca82550c6e022c0588eb291631dbc3b6862b00ca18a2319c76f0eda1dac3b48e611cba344c31a809d1c4118c631985e90c61215e45b88428d471a8c2f5869c90a70e7c1cd8241048e09f6013921c83871dbc3b6876b0ed21d7c6d98dad1b62246c6c484710a1618245518b2b03ba0bd44298cf304fa18dc32e88b30f161efc0ab81c301021da45518b2b123636242f083a1073e00dc02281111509070e3b4876f1b5a246c6c484710eda36c4304876b1b66214c67986370ebe09f432e88b50f1a220c41488b10f121f4c42b8fe50cf6357c5518b2b05ea07744e6850b0266070c5db48538ed22a8c595876f1b5a1db46d8891b1b1218243b58db3073e0e6c1ca8aa90cf6357c4298d8f0c6a3f6c494826b123200dc024825d195124a63b7876d041207f431949198ed21dbc6d6876b1b6618d4744876d1b62246c6c4860915462cac17a850b08e21d7c1cf838d1232)) (q (ReplayFast.packedGroup 6 0x19e40d281cc967717842eb84270c6503c63b4876f0b9e0e341d081d518e22cac5b080f1166b051472540f18ed21dbc2e7838d07420754638876d1cba2cac5b082f50a1e1d7c2ee8b3709e213dc24686a501e219dc26286e1100e38f2078c5cf0ed21dbc5958b61071a0e840ea8c71166e178459a80f125712cde3b787690bc20e841cf83c900620f14719810f1bfa2a6402280bb1ce92cd63b4876f0b9e0e341d081d518e21dac72f876d1cba177427884970aa638f433c81cd9e1206dc77141bd8ed21dbc2e7838d07420754638876b1cbe1db472e85e10bba165c2d0859d1cae38cc72583c909e2115c24b8553081a38f40e686791e1206f47714b318bf218a2597c76b0ed21dbc72f876d1cba19e433d8e3d025a35c2595c39f07360e541c692ff004602043b787690ed6397c525876d1cba2cac00c805500ae2c34027802f19da18c45518c7115320bcc7338edb04fe06fc0db92c11e0a06945f24b2b87421dac3b4876f1cbe1db472e875f0bae173c1c68113022a047408d811903a238f46b886a317ca31c42b88679066639ac58c8f090fb205a43c78e5711de157437e873096532e1c0d04b27810210c2592c4d71c952c8617a86e102ae234c58fc8870f852c6619c81a2962f1dbc3b4846d08c638ca58ac115094d2c4e73f8f8307b63e62163cf751e9e0e6c1c682c695e31e3c0ee87c302ad2a8e3b7876915e218245514af18ede1da45788dfc8407182c1014b0f8bc20e841cf80d302191e363c687ae961b17742e783a107360e34968802f03a928a621c8e368f6723d43ee47778bba173c08a84f08c673e743d98a290ed61db435182bb0eee009401b81cd0cee01742e783a1073e0e541c680b104aa0064135811315aa046c04080a903a218cc58681d9161e1dbc3b587691cbe38f45f28b610aea141c19c82f51623055c48d81a2961f076402e876b0ed21d7c31a8b651c7e142417a81570f861e3c46986570dc92c363b7876b0ed231cc31a8c7096171ad4584c80b117f236c45f4a298eda1dac2f685f30d311ece02e876f0ed61da42ee85cf095a13143d983a5075a17b42f88a4b14a618d47da8fd11ee60a742778fe909aa28a2583c31324792ba60f481ed1e2d0a760f6876d0ed61da433486cd0d9e1a6c26682bf05461244931829c95a71c6c7f64a058efa002a3d9c4c500ba2bec0e187b30cd221942ee85cf09e62b4c50247b38f662bec0e184c500ba17742e78b0309e62ba2582c45b03952c0e3b687690c061b3a580c76d0ed60aec2fd869a95fb009400c4afb87360e3416b4af7873e0e54054826a95d328144328ad38ede1db43b48ae88f6713140e687770f662bdc2f585e90eda1da42ee85cf07360e3427886cd15a52bde3b6876b07360e3434d866915a70b6c0e188559ebe0b3c7d247b3804a2b4a3bbc7770f6a17742f083f300ba39fc7c18f9907b61ecc7ce47b58bba17841f9876f0eda1dac2fb86310c522b842f787b48f671dbc3b587691c0218d46fe47778eda1dac3d985f71ebe1ddc34d86691f4a2b7c3cbc2cf03851dde02e81cd0f6617dc300876f0eda18ac31483d9075a08841cd839f1ebe3e7473f81ed072a0e3415182bb25f21b7c00f802903f21f9c3bb879700322b5405480ed009502c63b7876b0ed202c442a8e5e95eb1a6c34c813515a51b7e1cf839504d602c436f4af38032044c2ae48659ee63fa41cd838d10c92b9e0888a988f6701741cf839b072a0e3497f87b2825304a400c4aa38c1e33b2490c5fb0421246692b82488f670e7c1cd82470bc217741fd876d0ed61da45548f9d0c6a39847008b6519e2182455141cd80ba17842ee839f073607343d98ae712320fec577824712422aa2578c60b19912bbe3b6876b024e04943514919839a1ecc3b687690bc217742e783a107360e342fb892512320fcc1e2866900660b7c0ea92d1038628145778b630d562d72577c769028e050c6314ae78ed61da42f085dd0b9e0e841cf839b071a2b9c019810f03aa4b4454e8c7316ca2bac49283c515db05147284aeb8ed61da43b68e610ede397c2f085dd07f6380430480451d0d2b9e3b587690eda39843b78e5f0bc217741f9892515cb23cc70047b380ba1db43b485dd0b9e0e6c1c6803115d617a42f582d703861b3c3d98a0509ee2b923d9c7b30ede1db43b48ae70c6a3972573c0310ede1db43b485dd0b9e0e6c1c682d70f66070c3678635140a13dc5734aeb8062073402e876f0eda1da42ee85cf07360e3448c86690cda13bc16f87b303862814574cae50c6a3974573c6ab1c952b963b6876b0ed239843558e5092331db43b5869b02661a6242ac6391a29073648c802f00621dac3b481cd0ede397c2f085cf073e0e3413b845d10a92ade009800d057617ec09b8055042124660e68013001a0e6c48c82bb1d9d2466006805d123202a436f49198ed61da43b78e5f0bc20e841cf810f01a2034c42acd590c9238e236fc76b0ed21dbc72f85e107420e7c1ca811104d62a7468a808f0c723aca0e6c013001a0e7c1cd8395071a073409c813f05764bfc006805d073e0e5402780a912310736009800d00ba0e7c1ca86df026e215402a804f015207342fd891984d61ecc058c76f0ed202c20e6c00d0ede1da41cf83950422073242ac39f07360e541c692fe8dbf131433b805d05761a5c09686df10a923ce3048f9890ab) (q (ReplayFast.packedGroup 6 0x1dbc3b480f71cae154c07885e10bba175c14d40f381ea044c3b7876901ea04d471e839f071a0e541cd92ff01ee395c2a98a4b0eda03cc2f585ef06fe2aa4361862912310dfe3b7876901ea058c09a8e3d01e61db472e839f071a0e541cd92ff16c20bd428780f71cae154c2ab876b1cbe0ce42bc81db0ebe067c3e9878911962b4430386e50dc619dc3528674826b1da43b6876f1cba0e7c1c6839507364bfc5b082f50a1e17841d080f102222a643b58e5f03b61d7c2ee8679169a1e243de88cb02ae1b94022860707f637f2079c7690ede0e7c1c6839507364bfc5b085e1074203c40888a9901ea03dc72b8553149617742e7813500321b0c1bf804319da2b0c492861709e203cc725814518e10dfe3b4876f0bc20e7c1d080f102222a642ee8e7306fe02340c08a8e8d871da43b7839f071a0e541cd92ff16c217841d080f102222a642ee85cf1bfa01144928e8509e22c9474041358ed21dbc1cf838d072a0e6c97f8b610bc20e840788111153203d407b8e570aa604d46fe80451cfd12de2ee85cf09e613c430183d2826b1db43b585e10bba175c1fd84cb026a17dc34d40f78a4a03da079c5cf071a0e840ea876f0eda1da42ee8b0d00662d8427886cd01e503de07a819501e21dbc3b48a4b0b9e0e841cf8395071a4ae4089818d03aa038406e858f049d03d6078876f0ed2173c1d0838d03a231c407b8e5702d2165c74b84b716c21da43b6876f1cba0bd4287876b1cbe0ce42bc81db01e21d7c2f083a1073e067c3e987890f7a21fc0ab85c7006e03d457344b78ed21dbc1c685cf07420744638816901e217842eb86c281ef1da43b780f10bc2175c07b84b716c21b0e5978b471e1112de07b87690ede0e342e783a103a231c43b58e5f0eda39742ee85d7028a050c72581c3096e1df471e84970aba13cc361871a8efb0bd428783390af2076c3af839b071a19e40cf87d30efe0b6a25bc7690ede0e342e783a103a231c40a181450eda397428780f70a4a1dac72f83390af2076c523830b101e38f433c819f0faa3bcc3c59265037b21b425b40f78ed21dbc525877d01ee06f400c480f8ed21dbc1c685cf07420744638876b1cbe1db472e875f0bba175c28782f5028a392c24b84f30aba1a9437e880f0cee132a407c3390af21cc447686e08efb1da43b7838d0b9e0e840e88c7102ce377c3b58e5f067215e43b68e5d0ebe17741ca83230dfa15443be8e3d024604746b88b610cf60bbc28781450e62392c47384f30eff1e2435288cb0dc11df63b587690ede397c19c85790eda39743af86790a0e1cc4475812b8f1621b425d40f78ed21dbc1c685cf0742074463881bb037204ac71e87690eda1dbc72e85070ed6397c19c857903b603c43af85e107420e7c1cd8395071a009408892ff169a2a645b0878905ea1ef4412887f02ae0e0c07b85c682571da43b7838d0b9e0e840e88c7101e217842ee85d702562d840a28e4b092e0a6e5a384ca837b1da43b7838d0b9e0e840e88c71036e03c4525839f07360e540de8b5300ba10445878a99011a3a4c01792ff1ce608fc5a78b60837b06dc0ca85dd073606f414d92d1165e2adc771429b8ede1da45248a4702ca17841cf83a101e2043454c81b71d26021c005877d0efe203c009800d02ce06545b0813702860a8c14d8ec2837b1dbc3b48a4b073e0e6c1ca838d005e00cc97f8b61037a05140a180f30bf2392c0e185ff0d8617d25a9c0f115812d4621680b100b90abe33d82ef055d2d3e0218cec969b1da43b785e1073e0e840788111169a2a625a5c3390af22d2a5a6c7d30ed6397c19c85790bae2d2c0468431151d2d2e0ed81a29693392c35581c2968f10c43194b4583ba15e458c479582d21e525a1c7c10fff22dc3ff4b41805209941074b1183ba2c4259fc76d0ed2325259ec66d0d312cde46787be966b00a44e64b2b805200621ffc827070503c601480f10ed21dbc5958b61149600643b787690b9e0e841cd838d02260ffa58bc265049d2b761cf838d04ed24963b787690b9e0e841c6803303aa31c459b8b3486ff004c006876f0ed2173c1d0838d18f200cc7198e7503aa02ec63840f18ed21db43b78e5d16562d8417a850f01021dac72f839b072a03c41bf833906660cdc5f28d711a1e069420f809900ba2a64237899b006e010c12e8cec81e31da43b6876f1cba2cac5b082f50a1e02043b58e5f0ebe0e8407885bd0af215c42ba8be51c7a01740d28133014a026c6b88d0f153219ec13d8925007631c40df86e50c0e266c02280431bfa2b0c676499b83ba266a0dfc1dd119a1e2c3d6882701f206fc1c149258ed61da43b78e5f0eda39740998d710cf62d842ee8033005e06040de8dfd124a011474540f18ed21db43b78e5d16562d8417a850f0ebe03c4019802f037a181c56e86e30d4a03ca56ec7690ede2cac5b081dd01021dac72f85cf07420e6c1c688cb0f121f4c58c8be5034a0ffe0e88c7102862b720e6ce3d026635c20dec5e10bba0e7c1cd824707f22aa2079c76f0ed217742e7839b071a13dc16f8e4b028e070a078c7690eda1dbc72e8b2b16c2143c0ee80810ebe17842ee85d70b9e0e841c681d518e206f407881451c962cdc22b84f11c662cec0e684971cae109c02e83ff162e3f1c76b80f3016202ec5f2809915310736009800d16561dac3b4876f1cbe1db472e8e3d0272) (ReplayFast.packedGroup 6 0x6fe3b58769037e38041d085e10bba173c1cf839b071a043c54e816103aa2d9463980451cea02e414d45358bc20e7c2e7838d055f117413b876b0ed238e402a86491ab106fe0df876b0ed20abc71c4337910e1ec2157c76b0ed201541cf838d0c920a6e13b8d58837f17842e783c108b9068e3b7876d074217841cf810f00a60144318419b850611d407c412b874217841cf8111005e0432094c76b0ed20e6c1c682db0335048e3b587690eda398452980550bc217743198123025204ac0d185f715820fc40148e010032182408a87771f623f3c26b8e50834720140d181bf024604a4095876b0ed217742e7839b071a0a6c2f78669116213bc16c819b16c90a6e3b5876914a604a43b68af4837f1dac3b48129024604ac3b68e6100aa17842ee83f115c9068e091812902561dac3b485e10bba068c1fc8b131c01068e091812902561ed2094c1230ed61da41d085e1073e0e6c0068817025200cc018823f021e2a740d185f7055d04a63b587690eda398402a85e10bba0e6c1c681290bee0fc470086091e8e3dc416b82cb1b6504a63b481bf0eda17742e7923f0252096e27881cd95f61b420dfc66d0cd204a62e785dd025213bc3b5876907360e340df41298ed61da41d085cf071a04a20dfc73505b631cc6d98b0d0535066e3c58db2825300cc39a83368247048c0e6411b823604a2091c6330cee1dac3b4876d1cc2294c02a83a10b9e0e340408029013a029454e8be9050611d434b819b003204540e88c730e6a19a40ce81231c7e1a74283811b16ca0bd457580371335048e08a87350d4a015423a82830ed61da43b68e610ebe048c08e8d7316ca0bbc198850f037e1b820cec6690bee17fc2fa419b8c662cec02a87690ed6027454e8475050602945f4802901021db47308a530026066c5b281390d1204da0cdc3fd00aa11d40ef876b0ed21db473085dd0b9e2c34639819b1c72103472c856d0b2e05a40ce87d10fb623d44178877111214d412d848d1ca20f24278419b80aa11d4141876b0ed2066c0b38de10c92092c6ac4697967601543b4876b0c66027454e8475050602945f4808114a6058c59a81130d2e2c34639818d0336103471c4697822618cc02a87690ed6027454e84750506029401480810eda39845298b65172604e4344c2f50a1e1a5c344899b006e010c0228aeb19e238041bbc6170be90cde0ea8c72853b17842e7845a8337077c05d85a101f21ea43d788f5116e1f743eb81c506ee066a101c5e10bae109a0d1c76b0ed21db47308055074217741cf839b006209040b08cf104062d92095c3ad0cee073459a802901021dac3b4875f0bae173c1d08395071a006456a8115014e074414e8d1517460ce40ed857903461f643c788ef0e621bf4191855d02550a761c685cf074207440e6808100aa1dac3b4829d0c6e31cc39a8669066d1cd63b587690bba173c1cd838d09e60b6c728814903850cde3b4876d0c0626c214ec38d0b9e0e840e8876d0ed61da44328f071ee63f4433486030d9e1b340f682bf099a0a745f48c7302d2059c932429d866e19dc3b6876b0ebe21947348f731fa219a430183ab16021cd43bf85f705391dfe3b6876917ce01541cf839b1fb6182c3048b9b17a2018c12447358af22c643bf873481ef03dc02e478b8ed61da40a38e50853b0a7425686988f13044c92b458f8226163a3bfc8ef110e1f623becf7924ca3f5a361c6690be90f5e1d685e10bba0f5c1e8837f8c020fea157c76f0eda1804315429b9ca2051c5b241cd958218ca0dec6571e9503ce0798be1179205cc5c140f381e630fc0b48dd8833f0eb42278414826b1e443f1412b8ed61da468a8c0b1a161e5467c40f58c160bcc78a865c81e705bc0b38c6a81e33d1c7ef80b1859a3dc202ac76f0ed2292c078805517ca16fc0588025122e1da43b6876f1cba01545f280f301ea2bbc5b081dd016200dc3af850f16421a942ee85cf07360e3416f84f7169103d607982c6816303c42eb80b10bc210c2058c7690ede17841cf83a101e2044454c80f30bba0e6c3198e8b016233b402192d116c103ce3b4876f00aa2f943b58e5f0eda397433c867b039902c63b4876f0bc20e7c1d080f102222a64058876b1cbe1db472e80f51ae219ec3198fa081630174078876f0ed2343c0588e3480ab03c43b587690ede397c3b68e5d0bc20e841cf839b072a0e34079811125fe2a645b0805500ba0234739804319da18cc75a867b1ae203d407bc0b11d6503d61cf839525a901562f080f100aa175c21640f38ed61da43b78e5f067215e43b68e5d006e03d471e80f702562d8428780f2825703dc02a876b0ed21dbc72f83390af2076c078876d1cba1d7c2f085d7073e0e54597812d1ae2067c3ea87d90f161e3c40c88ef055e1cd40f7826b16a103de02a876f0ed2173c1d0838d02c6074463881691cae203c5b08b2f16763e8207ac0550ed61da43b78e5f067215e43b68e5d0ebe175c2e783a1071a19e428380f502c6074463881691cae157c2ad86fd091a1cc4475878b037903d63b4876d0ede3974283876b1cbe19e419c857903b6067c09587d480ab03d4089805481e7076c17a81571236067a02ac7690eda1dbc72e80f71c7a141c3b58e5f0cf203cc07a8163067215e40ed819514961d7c012819f003204e43e9805500ae1e246768aa311960bcc37240f781ea))))) (q (q (q (ReplayFast.packedGroup 6 0x38ba3e9c76f0ed21f4c69f4a998ede0b2c547cf2124ee070a53dc8cb1dd1294e1368f2094971db43b480551c9e18246fa4a479b221aa471449258ede1db472386a91b39246e26c8fae91db1dbc47649199a36493c7e5490f8fb61dbc3b687950e0232d46ed860f1b751e563b7876d0ed61e52479c4d71fad23b667192811be11f6e3b6876900aa2a8c3ed860d1bfd23ae305860d1a69239e6a78c830c1e34ca466c5f10bde154c25548cb871a0e6c16c8ebf1dca3b0c45bc74915911e5e3cb8fde91673fd47de876f0bba173c27b84dd059e3672458d25f2435219e1d383bb001620cc46d8774902f1dbc3b68817250636143058d869087219c24a4825874e3fd47bd8fd9059a13543c3821e90333fd49298f7a81e33d1c0788f211ee1205e3b7876d194a329c3048c98901f499c10e47e39b3a32843058d9e8fbb335c66c860919751f6e3b68769154633ba3ecc7490ca51f5e25c8f7b1f7a17742e784f709ba0b3c6c845358eda1da429a47d58ede1db46a18d410c1234aa3cbcf710e921e5a3e9ce2b0c8e389a29ac5350fa61aa43538d1c8fa71da43b6853503861aac6a647d191b6229a3e1c39b071a0b6407881c28f7f4a4c10f47b58c1233923d8c2cd1ed91ebe72187011c891ea644a85e68f47009c00c47959cb633ac3078dfa8f2317842ee83f08f1f3d2c7f482cd1ee51e2e3b581c31af21bfc6be47038e0a1c0c030477f8ed601746e186ff1b7d1dde3228a7b0176305a39acebb083a3fb2399c64b0c92015236fc88f243d1b760f592a88d3b1dbc3b48c5d18b2191c60a46979c2e385431b8d028d1301743b7876b1c0a191468086371c111a1e6958ded0c8e37a2038c1b7019a002c91b87a280df01c4006806e8cbb076c17881568b831a1c34885f485031d9c140860d0cb916fe147810c8b7b1944203884f115d14d668f92331a950fde1d88193095616c40ea43f589160a5c08742c787ea176c1fb429b88f22cb20b0c4810afa17920a0c489021904ee3b583030d1a1bda094c3390e65048e0a0800f027504761cb838704ed03de0168bea813719b41d88115098a12a2030c7690ed603dc5b28061013600bc091876d1cc2294c012811b003235cc08e8e3f0cfa0b1a07bc061013600bc01b80b30ed61da43b68e6114a601543af83a10b9e0e340ee82f50a1e055c3e187bf110e233c46987ad004a006408a811303a231cc39a86a50dc618243058e0119e20a6c0318a9d08ea03ea04dc7690ed617841cf83a10136044454e81df0eda39842ee839b02c22d9417a850f01ee233c3df81291c0201140ab41298ed21dac1d0839b0bba05845b280f7119e1efc2f0839f0136044454e876d1cc2143c17a81df025233c4021815682531da43b585e1073e0e8404d8111153a0e6c2ee816116ca2bac1f9806100661db4730875f0a1e0bd430380f7119e233437186a514a6173c1c68ae1005a0b7c00c8db30f16045427940f78ed21dac2f0839f0742026c0888a9d15d6181c02a84750506077c03080b30ebe17742eb87ad116603ec0cd890f008a010c7008cf108620fcc71180f700661b7c0ff868881371dac3b48a53074217742e7839b071a04a459a816103a2026a094c0610ed61da43b7876d074217842ee85cf073e0e6c01983f302c238045b28b130c6208fc2fc86290bfe13dc09442e98cde1c6a07bc7690ed6388c68a808f01ed0abe174821c8383180c2de406180c23b2a0dfc4cb055d018629a83a10bba0e6c0df806107d605843b5876916ca1da43b585e1073e0e8429a81bf00c20fac0878a9d0b9e0e340ea8c73017638e41de8aec80c301843b587690eda398402a8f990c16480467841bf8a6a0ecc3b587690eda398402a8e0108e2182428585bf07c6210c45b87c10b82399c0df8b6505ea055a0dfc7690ed606fc6b980550eda398470086090b7e170473384710a1614d41d983e31082233c440875f0742173c1c6812d024a075471f8be918e607042b985c6837f16fc02a876b0ed21db47308e010c12170474380251cce048c7ee84710a1614d41d983e3108622dc3e081bf14a60bbc33e81571c7e2acc5b245c18eda1dbc29a86010c5217ac0df876b0ed2294c1ea80551c0211c4730850b076618241f18843116e1f0409183a10bba173c1cd838d03aa31cc0ec85c1022a13ac34b8e8b02c23a345b286dd02ad1a5e3b58769037e294c57e45c18a6a17742e7839b071a13cc16b8b028b7f1dac3b48e01074217842ee839f073600dc0878a9d008a05845b240618ed21dac1d080610bba173c1cd838d02c2075404dcb6518e6050c16b8db280c307bc3b587690eda398402a80370b7e0a6c04d806300c233c45b2860b05e618cc0ee850f1686055a04dc5bf01360a6c01b802d037e1dac3b4876d1cc2015454e85c10c1633c40328b6505ea143c4cd868981021dac3b48a530bc2175c550843117d20234711463385e608ca2e0c5350b7e0fac76d81bf0ed61da452983a10b9e0e340ea8c73036e1e2478245bf8a6a16fc3b587691c0201543b587690eda23cc73045bf8ede1db43008b308b7b19c491042af827a16fc0a0409b806e1dac3b4876d1cc201541d085e1073e17042de847508da2a74711810d00c6018404e809b010233c45b28d1517d20bcc19a8b10853701543b5876905020a0c6788063153906fe2e7838d037e00c42f0839f055d) (ReplayFast.packedGroup 6 0xe341cf82770c0617742e78685148f13cc3e9468581ea02cc1c6839f04ee180c300839b077e0f1c3428f471fbe09c44dfc2d90a69239e5238e2a8faf096c3eb47af8eda239a343c0b3071a0e7c13b85cf0bc211743b7876d1e8e2acc34387db0fba191c3d747dd8ede1db43ee47d781ea02cc1c6839f04ee173c2f0845d07360b642ee84ef0eda1dac3b48253061626fc45b8ad10f6a225422181eb04e214d46a38d431a8a3de43eb8fd6937f03d4059838d073e09dc1298321137e136c5594ad181660e341cf82770b9e178422e85dd09de22dc22187d28fc71dbc3b687e2959f155c38c48959f7a22547fa47b58f6a3d4a566cacf1ef526fe2f7876b0ed21c64190852509b63cf44df8f52959307b47b84ab388863cf2475cd490c8a3532473c8e711d632143048c7c94f733a43048cc08f6b3cf426a8f428d0b1db43da8684937f49fc7a149138e921c9403048f3887e110c7d648ed950202e4612489589aa3f623dac76d11da4a043da42a183da0a823f2c3a7076d1a164768df30c1632fa1ebc1fb0bce1a143f240f58bde1dac3b480f50c060f5c38d87190642126c79881ed101a204c4108895114e154490f8f40914f3d0c1d59242901b3cc40f6830b15990f5e07a86030c0217c44068a7b0066214c00c88a707ae1e5e1c6839b05b21e5a1ebc3bf07ad229e301838d07360b6430083c30f2f215447988170f2d0f5e01283d681631d240e187db01623d1a448c89112263c0a448c52f0a563c02406c0f50c0629ec40681150be2004c00785d70b9e2bca426c5d70b9e157c425c1170ab120360cf811510951e2e3c587031019212e301838d07360b6430088550386212c7ab87491ea5212e1c6839b05b221540e185cf0bba13cc4df876d10963f8c7fa8fd909b224946cf86470c162244650484b83861dbc3a48f791fae3f2c295880d1b4a0c2c3238f20901b1dac0e1878b0e02369a0dec76f0ed6015472a87011ba503d62f7876b0ed203d438d87190642149424d8ebf1de220342ff8791037a154412d41bd9e8e3cf41d3830b0bc2173c22a8f41087201f42058849109a236c45688a70f9605ec0da8ab304da06f4328480d8ed217bc3b5871b0642126c7988ef103da3cf438c852506163d4c5648f3103da3cf41d38f41087201f4205884b11862034566c85505412b262a88f4309aa2154932488f8e4a179c3848773111d2ace55986869587195c7da4ac18c8e191455bc3a725264812343c76f0ed21a1a559c0eb005e2c4a3bdc76b0ed21dec3818dd10dfe373a554c8c311512a6654c84b91f992a667fa8fd91e1e3f34296927e950b070c3228d9c91bb18d402e47af8c1e38ba3bdc76b0ed21ebc6e546cb8e161dec46e40f5953203d4365825a921f07b491e48919eae20e60f58221255120163b7876d1bee394c3078ce684b71db43b485dd0b9e096a365c5ff0be21b2c79e8fb11ece201408b8afb10a61e441658816900b3ef47b38f3d072a0e341918efd04a60c4c13682e28d9717fc2f885ef0bd21db43b58769074e1b2c08b88530f222bec36888f3107220147a38f3103da243c18581bd0f2a3d2c39285e71e9e224434d88ad05462a12473c76f0eda239a487c5f110a61e447a381bd121d201608b87910be2214c2f785e905963dc47b986570f2a2b344028f74907313341d388171e8e3dc40f5883906163c8415087332522204a479cf571fc623cc40b46cb8eda1da436581cc95470c4c78248cd843e1e0e00587830ff11b2e1ca838d064617fc36588cd15463d5c7a38f3115523bc2551c38d072a0c8c3b7876b11e60b2c7b88ab715662b046ee8aa30dfe127c6e94ac18be21dbc3b587030e02395424f88530f221e5255bcf7100aa2ace32b8f7295530c4c08a8aa38be21db44298791196a243c306860b1b7923ce1658f7a919b0e541c68323074e20e47ab8f311de222c60f68b069073070c266825304da0e9c2f8876f0ed607ac10f87f910f620e41dd83b9086610e432283d91af636ac3808fe31f9a205c95c849f10a51efe18982e281eb2a643b7876b0bba173c1cd838d05b222dc1d380f509de215447981c31b42367445889bd0e92191432387bf1ead22c61c6839b05b2070c7fa8f531ef23f5c55181c303d61dbc3b6876b04da191c1298dab1b520c2c3ebc6ff116103d645b838d07360b642f085dd0b9e03d408b84f710aa23340e1845512321d243eb8fcc95471c047904919871a0e6c16c885503861dac7fa8f531ef23f2c21c8a8f0e02365a07ac0f504da22dc1c6839b05b2246442a83a703861d247ab8aa183d60d5a48cc855025522de1c6839b05b23ef47dc8f3d116e3d9a3c0c74904f3230c454865282d7179c00587831125027e1d3801b071a0e6c16c876f038604ac3a48f571e1e07ac10f88190ff221ec41c87810776002c322807502d63aec04f8bb482573fd47a98f791e1a0c4c79040f5871a0e6c16c85f10bde17842ee85cf073e0e5412782530646045c27b8855119a12ac22a8189030e03a4075812b005e099404e823f01ea17842e7845503861dbc93592770d4e246207ac1c30ede1db43b5875f1b42364468e8d9f1b3a30945d88d8b1942119c1ae827903b20ce431a80f4923723cc48d8fb891e713744794a998bc2173c1cf838d1d7e09dc22e8a98951f1dbc5474a9984a60c2c7618afb15312a7671b8d430c8e)) (q (ReplayFast.packedGroup 6 0x1f4c12943cb84da068a10fc49b0bae173c1d785590ed2087c7dc8fbd0e92224451c421f8bae173c1d785590bc211542ee84ef153222444f18a0b076a287a078c5dd0b9e13bc0f5876b073e0e6c1c687fb05b203c40b1825304da09dc05988551236070c10f8d771b421fe41aa8701065a21ec18b87b9103a23a43ef81a31f7239943a781c502a1068e42a838d07360b642ee85cf09de246c3b781a281e30e341cd82d90bba173c277805903d6175c1ca849b0aba22dc129826d01e209441e58f7b15323c3c7fa8819112a209420982cd02de107c5d843cb8b9e175c24d855d071a0e6c16c876f0eda1dec3c583cb1e1a3f5c7bc83130a5e37546e9860b0db91fee2ee85cf09de1dbc1cd838d05b2136c19088b70fa609b442a891b03472a140d147d389b60c842ee85cf09de22dc1c6839b05b20c2c3fd87d30e6614d47bc8855151d1f4e45b85dd0b9e13bc3fd891b0fa51fee1c6839b05b217742e784ef0ede10cc42a891b03461f760e186471b3903d60f680f48fab1dac3b485570cde1c62342c5dd0b9e17ac34247b19ea607b479e83a70ed61da42ee85cf09de3d0c3da83bb1066236c4058861092a124429287b1053e0c2c381871d1ead1ec6256876d0ed60a8c3518f4f0db61e9e33f8e4c8eef0c2c790469da57e4812343c76b0ed20c84523871c879713543d841a390aa246c55b40f5855207d2078cfe301e23dc2032c87b0f4d016e26e83ba80b30e9c1d58fae807701942f88059073600ec1cf8601048e00c412080270032045c3018855071a0b6407a80b304ee17bc2f4876d049e094c401830b09b63d3c7a98f471e621b6c0f689c72479016603280f5016617c42f085cf073e0e3422e827704a601644798ab315ca136a02cc0f501660e341cf827704a6173c2f0845d00ca17c41d080590796045c5728321240e068c0ea805a834717fc07a80b3071a0e7c13b803b04421dac3b48f790fba3d4c7e58ff503da351c6a2821b00f61bfc3fd840b1042214202dc0f5071a0e6c2ff82d901660e7c13b803b0ede1db43b483a10bc22b8402d823b021e068a02dc38d073617fc16c80f501660e7c13b8ae100761dbc3b68769047e016c0d1c7770d0e1aa493b405b807603d405985f10346016c00c43cb871a0e6c02c85ff05b203d4059839f04ee094c2e785e108ba136c79e8f53074e237c302922480b303d4059838d073e09dc129824f0b9e178422e803b00ca17c42f785e90eda1dac3b483a1073609041238a4b04ca07f40ff810d0d361a7426d811715ca006402c82711a8e35143ea83ca8d3b02cc1c6839f04ee1dbc7a38f4b1e9e1a7432b8d1901722a42541cc2501762a02525c0f50166292a4dfc0310f451f761388f528eef317405c8a948d0f316c05c8a928d0b13dc25546058eda1da430292310385181635386ad1b290f2e3028f46877f0c8438d407180f201c201dc0f501660e7c1c68277007503c655180f0876f30a405d8a82837f312c05d8a8a81631dbc3ee80b10c1e182c6f440b18ede1db4717860d1bd500ee03280f5016617c43b7876d0ed20e8412780b1076e18043018f531fbe09c43d783bf079610fc7e5841115ca32dc01d8777037d0ede05880f5016617842e783b70d0a3d4c2ff845d15660f2c7a34685876e02c4129806501ea02cc2f8876f0eda1dac3b485e10b9e0c9426d845d15ca481c4798d470796351430285ff0c623ee47fa8fcb07b21bfc03d92968c0b03d4479920700ca0c943b687690c0a3ec47f18fc50dfe01ec205884911b620cc3f983bb24c2133415f86d0876f02c407a89bf1e7a3d4c1d385ff15661a1c1ec83b71066236c4468f3103da179a058c0650d0a2b443008ae70a6a02c41e183250f5e3d1a573c6a515bd02c6300853507861ebc0588fe295cb154c20a4ae19a361db43b48d470d52350a568c6850d4a0e6c1c682df0d4a17742e784f70a691a1607a876f0eda1a14300863107b226fc79e8ab31e620e9c1db81ed15b1237e07a85ef0ed61da41ca838d06463bc438c88df00f214942058f4091d717842eb878984ca10c2342c6a504a603d405983a111d626fc39986850f120c8401d8ef1036e1a72342c3bf15a21a124dfc27101e923ae352860491bf01942f788c58ed61da4453c5510e31203645688c48faf22b446f43cb8ede1db463f8d430c1635020dfc0551aae182c643406591d6133407a80b30fae0e341cf82770c0217c42f785e90bba175c1cd824f079620341208247100609940fe81ff00620f4403281be901b03d405987d7071a0e7c13b82530c06229c190880c914f1f5c301838d07360b641e580f501660e7c13b8253061623ac26686010f1214d47a98f7910aa3c823c4c76d0ed21ccc1388f471ea63d5c3a480551c6e182c66d43cb81ea02cc3eb838d073e09dc12986030c020e6c1df83cb137e09043c4880d89b63cc440681ed114d26fe07a80b30fae0e341cf827711d61334301860107362b4413887af137e3f7a568c39b071a3d1c7a987db0d5a0b6440b4a4b8742173c1c681d4948f155c24d48eb8fae180c2ee85cf09e6291c07a80b3071a0e7c13b876f0ed21ccc4754a4781ea02cc3eb838d073e09dc30185dd0b9e2b4452380f501660e7c1c682770c020e6c12082470062094c30183bf078e0b643c484db1ea63d2c7a38a4b0cae24923c4c5f10f112b4607a80b30fae) (q (ReplayFast.packedGroup 6 0x7da1dcc3a7077107ee0f481fa83f307a40fc41f583d207d207ec1df01f903e60ef80f882af07740ab47318ec61cc2203c3a9080d10261d48408880b0ea420244038752100a205c3a90815208644388448fc3221c3f0400b9042002a409c82110251f3e41087ce8f7720843dd447790f611da3e6c87b0f991ee643d87b88f3f21ec3cf479990f61e6243ac8cf10e921b6467886c9083233c420407f91ea01fa42ec8f510ed214e45688bc8f9722b43e54843918622823cec8c30f3920ce46d8898905f235c45d482d91ae225a2f3c8930bcd171e44485c69057220c2e348299102171a413c87f0b8d1e6e43e85c688ef217423b438390560e0a3c2c829070501fe3cd807e80171e1400547758eea002a248c3ab092112561d58494838b07640e240fb83be03ea412c1ed24810a7e0f6829e843b07ac10e421983d6086210dc1eb04350eee1d383ba850311c4140429b8b4e0a6a2dfc1e70b7d05060f381408337077c0cd482387622c520c0c5190301097617f825c903b00ac95a48198ed64b623fec2ff25e91fee3998d528223079c088410b83ce042a084c1e70211043e0f3810e821b079c08641b383c606ca208c3af082107560f081d483a307840e846638ede198a330c76f0cc1197e3b7865e894f0ec425344a587621292251c3b109450f561d683d487a30eb41e843d3875a0f4a254c3b1095112ae1d884aa881f0ebc2074413875e104a3a2c76b0e891bee3b686fa8ebb1da43ae46f98eda1be237bc76d0ded1bd63b686f48de71db437941cf83c2073a0e9c1e103a51d6e3b4875a8eb31da43ac47578ed21d5a3aac7690ea91d0e3b587428e831dac3a0473f8ed61cfa39ec76b0e790fd60f383f48fbb00ec59f423184620e0c41387d3919e1ff23e3c3830b8e2e24416478b834a06423bec82307051a161c1882f1059117e01981ca88b3044c0c943cb83d64952192c5e7241a22a204fc45f0b9a116202cc059013e04ae01d9208813f3e0c02c809f064a1da43b586730e32154437e87fa81e301ec943409f916e01641d885e10b9e0e7c1ca838d0796027c22e827715ca2afa04fc5dd0b9e13dc02c83cb013e0ec45728395071a0c8c129826d10aa0e341cd82d9038649ac09586a70c0a1914492409f871a0f2c02c83b1072a03c42a9832304a6094413680df022a006442a809f09ba04aa078c3cb00b20ec420980f100761dbc3b685dd072a0e343be8323022e1a14314862b030200bc3e3477d871a0e6c16c88550f163dec3e98f568a6b181439985348d0f0e9c40c44ef8cda17d21e5c5e10b9e11542ee84f7071a0e6c16c891910aa18140e184390e923f3212dc02f15f9016601d876d0ed217742e7825b0fba17742e784ef04b617841cd838d05b201647b38fb91e7a0b3424d81c30d0e1154302926b0c8a1a9c49240598796096c1c6839b05b217742e784ef00b21dbc48d8855038626f46ce877d0a4a291c7a98f430c8a49fa3bec76b0ed21c741858321093648f479843cb84b61bf402c80f100761dbc3b6876b0ed21fec0f583cb06421c6c2f586290c560f64110891b10aa0aba12dc25b0efa22da40cc1eb055d1df612d85dd0b9e13bc3b7839b071a0b643be8f571ef63fd444a82cd03862b046ce477d871a0e6c16c85dd0b9e13bc3b588551236070c4de8da10e921c0437f877c8f630c2c20ac25504a103c60788f3d0076105490487b08fbb19bc90847b583da499220fc1ed00761db43b486cf057e107a3d8c25b082b1dac3b48819082a1ec433988a68f631f747d4441590320ebc3d884150a4a0e9c0788f310f6a3d0c0f687708f6310cc0788f470f623cc240cc7dd01e21fea401c90f1ed91fee2f085cf08aa0e9c3b587690bba0e6c1c68f531e823d5c21c82d91e6207b430284ef0ce61c6429285550bce3bc4449807d24591816302876d0ed2239a3f9c7491f491f760788f530e9212e21dfc26b06af028c00c41a3875e17d2078c76b0ed203c42f583bf03462b2c7de41a3834600ec0f580f1074e1db42f587690d9e0afc36684cd06ad068e1df80f10bd60e6c1c682d903460c947bd8acd0fa7070c7fa88b309ba2b020d1c5dd0b9e13bc1c6839b05b21dbc42a891b0fba068a26dc32104a50f2e24d8a98877f03c42f581eb00761db43b483cb077e1b3c36682bf099a3d9c90480591f5e107e2f38893247a21ec3818842879703c42f5803b0eda1da43fd841f0fa6136c1e581170aa61fca3fdc6cf0d9a133415f83a703d60d5e3fd835707751fee1d381eb15b11b2e3a486ca8fe703c42f686848fa700ec3e987f3077f1bf41df47d380761fcc3e943578e660d5a3e9c38d07360b642f085cf08aa1bf442a89190e92070a1e5c3cb0fa503c601d80f10fe7482412d47df89360ba6190876b0ed20ba23e1c3b10be91e463928fdc897301543e1865710c903c607887df022e0ec42f085cf064a12e4572845d10a61e443cb44b9871a0e6c078803b076217d416c866d064a1db42f085cf08aa1fcc7e68f7b1fea3f8c7f884b9059a1b6c6ca47f38bc2173c22a80f1064a00ec1d885f5116e19b448c838d07360b643b687690e921f0c0e182cd1eea3dac36d8a288fbf136c24d88b7083f094c13683a703d6179c44688db0fe6215490243bf9f723ec47de8ac3043f1d2402a40f18ed61da42f085dd01e217cc1f8821f083e0f2c1df88b6883f) (ReplayFast.packedGroup 6 0x19bc641412b87a600c412341258ede1db43b5875f0bc2175c2e786fd0d5e01547ce817f0e021bfc39387290e4a0494095850b084e27e470a89f71b8215642af85e7030e06240b1884f17aa314c2d181a109322cf47e4449983b648ac201807708ca2ca20d0c76f0bc2175c21385cf1c2a156402a803b0eda1da424c8c730d9a12dc707412b8ede1db42f085d7084e3862092cf9d02fe1c9435780550dfe1bf43b7876d024a394c2eb85cf0ab21db43b78a3f007617d43368fa0824b05fc35780550dfe1bf42eb85cf072a0e3409281630abe0c8c0de41258d5e01543a58f9d02fe3be4731850b08d61c9c3af8827024a44c437e86af1f3a01540bf86ff0e4e1ca409587250bae173c2ac805500761dbc3b6876b0ed23e2c7d0841d0cda1a640d08c730d9a2f6425bc6a71f4904ae3b78bdb034210747c541259f3a05fc393850b0ebe11ac44287250d5e015437f86fd0ede17742eb85cf024a04ac2ac8fa50d4e13cc720412b82fe1abc02a86ff0ede04ac0c38fa50d522b7c6d2412b9f3a05fc39286af00aa1bfc38086fd0ede1db43b581bd1f4a1a9c6e6849d18e61a647d0412591a61bf42eb85cf0d4a1b8417a82ef024a04ac2ac41258ede2d7c0928d6c82ff3e7435780550dfa0f643b7876d0ed61da43af85d70b9e0e343ca8a431cb62904522850b190a156472a87030b2a22444458ddd02c64ab431e863f08d615a464387b317c605fc63784b710ee1b423d9c1db066a024c59444b78ebe17842ee85cf03b20d7c3cd87b3038a02cc22d84f1096e1fec6208d50990f1dbc3b585cf00aa1db472d85dd1f4a1a9c2798e48826b04d42e34c858ed61db43b786af1cb6291401d812b0bea19b4641cfa50db63e82640c4cd09291abe64083d90c12195c02c83a9007617842e78a9d08b600cc1ea84cd18ea4a9c4da88bf24de1abc7f481c118023f42357c7490d5d31d60f58f4a953b00ec63a8a9c8e6700ec2198c750e652b9e57386429903195c7e34c4b80620eb46254c7f859a2ada63ecf3909363ea263dcf4f09363fc263bc229043531d662083d285d301640e085d70b9e1564174855a98e7175c2e784970ab131c694d821a9137086c94a889a9677088459d4c6380622c4a62ec013001e01641d68395071a14dc1914c5b83da485262cc25503ed315e0e584cd145328a495c48c58ce62312626c1b70199312e01292b6988b072c24e92b898874a7c3f24c41873e0e34019827698531ed47af4c1b8bba175c24b84ca982f09c410d4c1580f24a6257ec3ad00622bf2608c11304b5302e4728826953b1ccc3b7876d0ed22a72602d29524093006295849497f707ac90a4bf9a5a204f25f7c7f31f512fb6206855897d73dd41658f4e812f01cc04b4a018076113c0738a0107a51e76039879c97d33f5c3a48fd8960b038c2798b0497cf3f8c3a48fde97cb1f9c905821c97c31e0c10e4af195e20e0a399c7330ede1db43b48d4f0c8a355a3d7c7af0e6602c20bec17d03a12f5e2bd855e97a3094c20880e1176d2f261458662976f0dbc0e94bb58a3214441e74bad8cae2b9c3204ba39d8e3b2c2f24b9f8ce6155408b84a897370f643164b99805a083a5c8c28902212e2e2e684f297130bdc16d4b878e6223945554b858bf208ec1f58b19041e0f4c1488ac296cb0b3410e4b6385aa08725b0c555022e2b425aec2cf05410b4e1d882d296b707440754b2f89ba2cba5abc343050a0e8a5aac7210e3615fc5834b539d563aa41d14b51859a08625a7c22111cd2d3616692029693109c0544b47883a41a25a1c41d20c52cfe148866296770a8c1084b31901a1fda548c4d915212cbe16a86b4965b13541dc42b384720acc4904b25895a14942494b21890a16fa58cc5f904760fac3164b158c020f4a589c02300312c462928ad1099a2a3a587d23b14092c36390871906821d12583c3470e890b8617e86f685bb0b841c382dc960709b49024b01845a087257dc115098612a257ac525099a2b42579c85710552bbe29d85470bc92bb638f8745070a1d72575c2d507952b9e956888a95c349244674ad18ce612aa566c2b50d3d2b2e21d86dfa53e0eea203c40724f21b7a561c47d0cc52b0694f83b8957f48ec1504ab394521c72551c6570c252a660c681e3035a179254ac66b0bee17d245dc52d11752a4e16789e295230b540a848cf844e233a547c43907752a2e00f9298950b0b54902481fa446102a3f0c7e1103d292e28a86f69453149424a4a1f803e405a4f1c2a9240526f611386dc924b1d1c38d491b87b60ee244bc8970bcd246694c88f59022480a479c523027923a615b821291cf0a8c10548df86d6075204bc0ef012d236e151869e91af08bc467c01f03ed230e2668433039522f629683d307aa10cc26688bb88164b1c44448b786961d1239bc66b0e6e1c7a3cec0ef003a1de43ce809691670aa490188ada49607ea454c02103ed229e95388a1917e1aca44cc1a5015d225e9238490912b49c444448938cd64aba3c5c1130f15223620e8406911314b424a488788760eea3c3c3ab0f0d0fde08b83f6910715f4579437d83b60df22dec3a90b7922063b28b2090ff076c958487d83b64b0232ec5090cb921ee182925882531d8c094487785f20b5a422c76d1d311b963b286e48dc71d9437141a183b606823a8c7610ea11b863b286e08e5f1d8c39741f783d2)))) (q (q (ReplayFast.packedGroup 6 0x17ac3b587690e321494201927915d24852174ca9d0bc202842eb84271f3a17dc40286570c6a01741748a4517cd0ba67ce88050cae17dc31b86350bc202842eb842700ba19dc02c85eb0ed61da40e082e9068a1c647f186ff083d20164028a9d02fa28ec78e81e915bf1da43b585eb0e32149438d83a9242a49e4190840b00fa3be2402c05502fa01645f785f71f32175c05085cf038215642f5803b0ed21db43668055100a1bfc7d448058ede38b41de880492cb17ac01d876d0ed21d2437f87011fde1b3436781c1099a0afc4b28fd291bb01f420543d7a44e100a0bec0a10ede1dac2f085d7084e05f402e88dd0c8a386a0bec3d70bc202842eb8427153a10fc21980591f3a28ec2f685dd0b9e0e7c1cd8395071a10745d18f9919ea00cc3d7842107f6006407f80ab01ca05f457b48dd9f3a178405085d7084e237451d83d70ede0e7c1cd8395071a33347cc92f904523ce21ebc5e10142175c2138a9d00b23e7451d876f0eda17dc31883eb1652237421f8433073e0e6c1ca838d25f2178405085d7084e0ea43b78b3d15be0f5c66f4b3d8bd600ec3b587690bc217742eb85cf1f422e8c39280331f52072c60d8718947f2f3c41443d783d23e8473f8a3f0cfe007c31d83d696531dbc3b580610c8a33ac78e8adf9cfe089c79c47af80760f4c62087ae91bb191446e4325864a1f62569c9b5159f48ec9014a3b94763e72564c119015128ee0508a3b1f152a760508f8a947717e451d8f98948b1da43b585eb0e3214941d48645080649e45649214947717ec050876f0eda1dac2eb85cf0cae28ec7d08059148e396c36d8fa5038229147c98fa90ab214ac72a4a4787360e7c1c68395083a33d42fd8fa10ede1db431d87251f5229147d286db04ca3432522c7690ed617ac38d830b0e32149401d876d0d9a1b3c0e084cd057e30a47c94a3b8cae178405085d7084e17e42fd876f0eda177451d8e19199a183c6f183f11f421dbc3b68e190bba175c36d8a3f099629060e08fa4947f1dbc3b68e190cf2382a51dc76f0eda1dac70d8ccf0c16387a4fbc39f073600c411f49b1882e0944209830b0a4a1c224b2d2651ee9218e136824e868b3f3c2fb8fd2814302841a28f928f6700a40d28113027d1e3e0da826d01d5107e2f5803b0ed21db436684cd092a218c93788430f66190a1a2c78f083e0d123d9c3ab0eda00ec3b485eb0d9e0afc36684cd0e4a1c043da8f750bf62ba44da441f875617ac01d87690eda1b34266841f1ebd0d163c787b30689219602a863500c11ece7d2874900c21c943d985f71f411fee15184ad0d451e4602a80610cae1e423efc88b175a4ab47ef86430bee1c947f7478f8f1e1da43b585eb0e323ea23c7c7df0a4a0d1405085eb0ed61da42eb85cf0f1e157438d8a4706163d7c43281ed0ff521961d58f928ff71ea42f38813248e1fec4328f5f0bf231ec4128f1c90cb179c92387a910263cc4487829f1e861dbc3b6876b092a124c432865700aa1ab47f792750cfa396a432cfdd1fbe49d435680608ff73cc43b6876b053e0a8c35184ad09263d0a3c7c7df0a4a02843c78fd91fea3dec1d581ed0ee11f7e3b6803b0ed217ac4d847d583d61dee9339260868b02847e883ab0ef60d147b9478f8bd61dac3b48ace868b3fa42f5876b0ed20d14432830b0e922b4a3bdc77b1e0e17ac0508fd10f1e0eac3ea8fed083e3dca3bdc5eb01423f443c7803b0eda1dac3b4877b0d9e0afc3ef89651fda1c6429287fa92cb3f4429787fb8f6a3dca3efc5eb0ed61da4185871b1fda0c4c7b9477b82c617ac7e8878f0ed61da42ee85d70b9e13cc3ef830b0e3615743bd8fec8fbf0eac7b983458bd60d14487478f80761db43b484cd09b21b347f4434580761db43b482bf059e0d123b8c4d90ee11c0e01782d2814323147d48059038202841dfcfe90e922192050c3bf00b2113c05088c503821e3c2e7838d03aa1da43fd874900aa018431a87250fbe0174784840d036e31ac38186af187d1fee1df8059089e028446281c10f1e173c1c681d508661dbc3b58f0d00f206dc3fd8fef0e4a01844b28c6f12ce191c2f388a780ca0332050c0a107ed1fee02c81c11f4a1f7e2fb87490f67015432b8f988f1f3b7c7748ee50e92015403086570e4a3b6c2fb8ee28e6701e494643f78aa6104a1d0c431034a0632050c5e10bae17ac1df840d022e10c425585ed0742173c1c681d507ee0634050853707920162357c395071a0c8a1dfc8c50bda0e541c68ae5064600ec02c825104a610444758c41039617b41cf839525720944208849f077d0b66218841282ff019c30f8068824b0164092817f1f51085632b861082ff085416c86af02fe0f64399876f0eda195c51d83a90bae173c90a8aa9103609b426d849b0ab63bc47a1852d1ca5085616c86af075a05fc1ec803b0ede1db42f085cf1f82195c3998a9d075628ec22d803307aa13342fa866f242a4a9c7e58aa9106622fc40d86110d6608547a046af875a15a601d84b78ce617d20c3c03b030d02c6303812b0161126616788a685b30eb40bf83d900761db43b5876907360e347a5849b0bea1f7c190866b0ce6136c7b98fe90f1e0b6438e82511fca3f4413692831b5e205c2928b510ffa1fe46ae92470cfe124a0d0c66f09e5061e1d685f4825700ec1cf839b025505fe0928fa900b20eb401d85f50cd6) (q (ReplayFast.packedGroup 6 0xe6c31586fd1f16173c02e8749047e04647d280a1038215647c9852b04ca048208cc5e10bae0164213805d0e921bf42e7812b037a0462095c5e10bae016402a842700ba1d343a580630ede00ec3b686291f161dac3af839f071a149c29886ff1c36387c32386590c8a34ec704827701c20ef40598c551c2207640e2850102690176432805c82431dbc3b5812b1a06342431a8d0682331dbc02e81190242385412586471a7106f65208558825709543b7876b241e0462092c1eb101d015602c805503820efc02c80550382018c1d6803b025604942778fee824b049432b821e82571c94030805900aa07043f9412580b201540e08fdb1fbe04944898fdc824b016402a83ad00c600ec27740558162092402a8059075a3f3c7c5852b1fb6175c37e85cf0ab200ec3b58395071a2cd478283231ee20c4c0de81ed1bae18d41d4921524f226d493781bf080501561248059075a02c402a8b35112101562eb86fd0b9e15647c583a90ede1dac0928fd10cae01540de8e5517d20c2c3928fd30fba0afc401412580c6049412485d70dfa173c2ac812b1f1601641d680b1075200ec3b7876d0ed61d7c7ce865700aa06f47298e5514561d243a5874d0e521c9439392a7136a179c1e0883324de141c00c861318ba0bcc24a8bdb0dc213340ed88d311aa072c44286850866106413f84768493175c37e85cf0ab2092414e8c751f163acc03b80a124550a762f085d7085a3e2c1d483b7053a3aba1dbc5e10bae10b47c580a1076d0f061d49272876f1dbc32b8e14853b01dc20e840913e6489a124c5e10bae10b47c5876f0ed60e7c1cd8395071a14ac7e78fd116a6107402e86ff0cae386a0e6c40b037f10cc64081ca82571dbc3b6839f07361084011802b1bf237dc124860b14f502c602c83b700c600ec3b7876d016207341e483c50c521ebc7a340b1876e00cc75f85e1073e00c408785cf071a0754031803b0ede1db41cd82df1ea60a741e483c50c5204ac7a3812501621f6c40b86a9037d0a761db8f5307360e3416f80331d7e3e2c14e843f0c090ede031803b0ede1db41db862900b200cc1e083c515ba07347d2839b071a073416f8534876f01647c585e10bba173c1cf839b071a00c401992d103aa043c123877b07820f140e682df076e1f7c73a8ee5045a0b545f88ca1028a2b5a3efc39b071a073416f87df0fc6201411682d51d1920165fe8cd5017629e23efc39b071a0b7c2ee92d10fbe0b540a481471d1a08b455847df8ede1db421f8d93193a182c6ca43b787360e340e682df0b9e07543b68edb1fbe181416a81c315061a9c1db477b9f321dec0e683c90f5f0e7c1cd8031048e1eba3bdc39f073600c412380331f160e3416f877b10aa205a3bdc1eb07523b6c7ef82d50ef51e5616592028eff018c33781868d2f1b6c32b8a3c8d130c2c55f41cd8eda1da40e6465b8542202c9059260883f375c0b38bde868b01641d685d7072a2cac0d9420780f231320bed28b019504863b5805d1c2e1c043bf41198ede1dac34b40a1873e0e6c1ca838d1f3a107467a4063953a0484050834502fa046410082070bba187c2f083fb00c602ac2fd8f991f423e7432b841e824317ac3b587690dfa1c6c1908c7c823302840be839b073e187c12040a1953a0ea40be82210142093c13686dd1e7102862f080a10b9e04842fc817d00b227dc01d83d308b6175c21385ed073e0e6c11f8395073e09ac07f802315ee006408c806885d349240fc412182fa0e7c1cd81210bf60902090cf991f3a3e840be82e9040a178405085d7084e081c10085ed0ede1db43b585cf073e0e6c1ca838d0cae0164095845b0066196c20e8a4719ea35bc72d867d003202bc0908e3a8cb71dbc3b6876b1c36386433d8d68883f1dbc3b5839f07360e541c68fa919ea1c9420e8e1a85d348040bec76f0eda3e7420f865702fa18c47cc417d9f3a107c0be86390cae016451d8a9d1f3217dc1f58f1d1f4239fc00f81e907521ea43f781fb05523d7a0bec0a11f160ba4030841f0c8e3e7432b865b02fa016451d80a10bd600ec3b6876b0ed21d7c2f085cf07521a241a28e091a76333c70f89fd08b60ef407082f30d9a384462a86a70a02166c0ec835f1e5a1b8c46488d526421a143a882570fbd1a2617480a10eda1dac2f085d70d12109c70f46898ede1db431882e901421dac2f085d70d12109c6f246899f3a107c32b8a3b1e4a07a473383a905d20184323865902fa01641d980a10ebe142c3448857242a291493c8fe308061d2c293882a8d131dac2f085d70b9e0f8c2138e091a76333c22d80d9008e2a3220fc2e902fa01641d980a10bd600ec3b7876d0ed61da42f085d71cb638c467582f3083e1a9436683bd1bf61e5428586e311a2215c34484271c351a2623583dc883f1dac3b782e902fa38c43b68e5b00c2016451d841f0bee3e943538e4923fe1e547cc441f8ed61db43b78e5b00c217f47d286310d4e0ef472443458142080a174c17d00b23e7451d85eb0ede1db454e82e90bfa18c41a28055083e3e9478e874903d22b7c7d4441f80761dbc3b687690bba175c36681c1077a132c7178e250cf23e821a2c5e10142175c21385eb00761db43b587690bba18d402e8647068a1b340e083bd099634dc34489ed1c0e380c12586790e3625947f843458c6a178405085d7084e01743f98fa90752) (ReplayFast.packedGroup 6 0x116619084588e6b0c6c12845dd8bba094a394c36b0d5f16c40ea46758b6a075232dc5ab03a9181620587a1019917961b281d48bc3099c12845dd849e0a3419e80548baf07b47ad45cf8bb2178c21845c58052029a2c7c4d724f915a6113821b0a6f2b843f8453583c2079490b920b077608740a381491561121e243865e8a4f16c40e7450182a20eec3dd883a89a3144425cc5ad00b1126e1b285ab0312074223bc531081510861d4922e8837482c90b83b90d56087220cc1eb05962f821e2c289049d0f0635e82e0877f145437c43b78b76170c2e2870106aa2e1a1d1c30710890bbe177867b0dc10e7e2d7836d0d921d621cdc34b0e850dde30f8376872b00a409b438d8bf208321bdc55108250d16127836304a1070e2be85830951070605780a9051e043a0b0c5d30362130c095c13f02720c049684119a5164c6c06688c302a100ee01d8b5681f300ec54c406380762bba02ec03b02c1016601d85e480ab0e8c01dc05500b223147c980590076018c02a83af0bea19bc7d2805d00b200ec0318055075e17d43358fa080bb3d7c02e830b04a607b41d5839f071a26d493781c304ed01861d5927280bb015402c83af023213640f683ab136a1db43b5923b24de0a7c248867d0f4d01667d4812b00b23dcc7a581ed077e19c47e883ab05964a9c2f3920b248e49840e18ede80b303e4030805903820e7c031876f00761db431483eb073618ac11f82211ebe07b41d58fa9071a4a9c2f3920b248e070c13b88cb049e305c4758f530e9201720e1c05900aa00ec227803318ad070607c848d0256018433a8f5f03da0eac7d480550eda1dac25c8be70e92195c7a98bfb0f52179c42187731026491c0e087010dfe0a7c3fd849280c304ac33480f91ebe07b41d58fa900c21c940e187910e022fac48741c39e9e016402a806300761dbc3b6839f073618ac31483eb044208fc36e826d04e2093c771826500662802030c3ab00c600ec3b7876d068a18ac11081c300c23ea402a8f4f17f6210c3b986dd0c8e07021a2cfa900aa070c7ee86571116485495687730381070e7d4805900aa0e7c1c6888b255a070c12a8643082e104c2088525089e223c13b82038616094a0e1c05900aa3ea41cf838d04a2093c1858277111e113c29292b8838318fc31e8255136103e60958fa901f23db433686711eea244c7bc40f980b200ec02a80f9089e04ac0198c451e860b2c0e581ed1f521dbc3b585dd0b9e0e6c1c682d709e6070c3349277240a3f4c94a872513921ea207cc05900aa04ac1d7806300761dbc3b6839f07360e541c68277049e094c1858323040607043388ae507ee03e400c8c79006218a4123879683830e7c1c6827704a60c2c0e04203822e07067a18ed9037f0b2c32d4187883e31a209ac169178d0486039929881f317842eb80a30861035e6928d270dfe348a050c813053d026621987e480ab01641d6876d0ed6026402a81bf0142046472640a1837e015409080a1013201641d6876f0eda18d408c8e468163168c1af894480ab01547d480b109b204d47c940b1899a015402c80b109a2035c0e081351fe9035e7ec81871fad02c602a84cd04060164058803b0396048405088650b363e2c20d841d083202643b6876b0ebe17842e78885105623dc3c6875106f60d7c1ae845b016603e406b86351aaa036454d40d78ede1db463680d7152d080e7378e6d030f00ec3b68769172d04d602c83ad02690466031803b0bba173c09a81a10be9028610180551f52026402c83ad00c600ec3b6839b071a17d433782db10aa363204cc099023206fa04cc38d07360b6c1a28099030e3e2c2f085d7084e0edc01480a0876f17742e784f31f4a1a9c3548d8a868b015409586731f510a7695388331545087e5bc8143155906f65b681451549026602c83ad0162006408a8098826b018c2b4409980b20eb4031803b01324bf40df409987360e3416d80590162173c2ee84f3075a00640de8099043e061c02a8135109a3f647fa84d90d522ec46128d9b02d22cd4787413580b202c41d681bd166a04d20dec059075a018c01d81bd053a17d4339866f022604d602c80b10076173c2ee84f3039610cc7c5849b1de23d0c7a9807d02690a7604c85e10bae10b40de821f00aa3e2c39a884d053a3c3c35783b7030b2f4c62881671b7d060e08b85550319047e5b48c0902de300a04cc1bf043e01641d680b10ed61da41a281850e3a006429b809906163e2c1d480630306047c56a82131de63c2457492451dd9061602c83ad0162175c2e78019030a04542ad434582c602c41a2816309363e2c03e8059075a02c4031803b0bba173c08a85f50cde13cc0e584331e8604d47a940998bae0e540d98059075a02c4031803b0ed61da42f085dd0b9e06f404c81150ab61c742fa824b0cde2c121dbc52d022a3f62179c0ff00d1087e2e7838d03a2087c14ec1130379087e02a8fa90b9e0e340e8821f04930c84128421f80b20eb4058839f072a00a42c741bf80aa3ea20dec059075a02c400c41878bc2175c090842700b904d626c88ba825701640318186824301547f68059075a018c01d8121096e3f42090c0551fda31d47c583a90ed61da409085e7248e222478383211565048609084d91fd1048602a8fed02331dfc02c40559f3a17842eb805900aa109c031876f00761db431483eb073e))) (q (ReplayFast.packedGroup 6 0x1744278839d16a6030c1cc82470bc60fe45948b93017e2a2473c4b939cee2a261ed84d7151102fe05a8b530186079c0f080e5161e2a645c385df0b8a12342e884f1073a0e6412380130bc60fe40f1852503160c2c26b80bf15120f6c73d4a99816a2c3c7bf4a8983ce078c0f28a8916722f2c65f808315312e1e0618f94816b030c05a8f94970b48141508b5f84da080a539c02500d102de185829e816b177c2e885e30bb22e8c7cd80b50186178c1ce8667000e002490a8aa903ce078432b881b018202dc53940c3818617142928fa309b2125492380070012179a577c4d90f691e1e3c3821a81870ebc0ce85ff018617d42fc85d90726171424685df09960e640f181e515c1030e29285c50bb21744246866f0aba030c24685df0bb2079c0f184cb07260e640f2881d15c30af409140c381862c3c75080730bbe17442f185d91745030e0f381e103c6030c7528f3b1ec601cc76680e901ca09b4009818b14db0c2c17140c3891a177c2e881e703c2078c0f280c31d3a3cbc0398ebd01ca004c0c584f10616135c57787b4818707840f18ae101860c2c3c940c396ae02fe26b82cb0f6902d60f381e1017e030c05a8a6c96af3a7c0398ec095ef0f64110862e95c312342ef85d103ce07840f181e501d20394136800d0026062c2788ae109ae1254430920b240a2bbe10f808309f117165778ea11f1e01d457b85c496a7079c0f0929c96a32cf4120802707e201a259ec5df03ce178c0f283f100dd2ca603a8e9d1d4a3ab42ef839903c2078c2f1839d1ce2091c1fc822d07b62e3c0b28bf4961f079c0f08b058066113c0724ab38062177c0f385e303ca0fc4559806e95df2bbc2e285df0ba2178c2ec8ba31f1e01e457bc5531de92bbe2e281e703c620741d78abf015a09b412a88ad15ce028c90e8ae99cfa3c642b48f3495bf4a6c0fb48ad83ce07840f1800f002622b405440ad83ce07840f180a7015a0034456c40d01c917162e281e703c2078c56f8fbf1da601cc03c8ea71dfe207408b8f1f03160c2c7b4802903ce078c0f280a704aa22b41518b92915b00044564ae783ce078c42448ad915a0a7a56fc5c503ce078c03b807b1d22212456ac5e30bb2109a424c0290151171642485d103ce07840f185e30b8a115407480e504da003400980a915be3cfc753807515aa3bfa56fc1e103c601dc03e8e9515c2062a2e2c8490732079c0f081e307260e741c5803301c609b42e2807700fa2b7c74e8b531d2a045c0c5830b15cd2b7e0f381e103c602b4054824b001e062c77a484983ce078442480e501c617442f184550b8a079c0f080e50866105c29283d695bb0b2c90245c584da07840f18fbf1e7e171475380751dfe045c56ac18b06162bba2e2c39903ce078c1ce81e5103a1714011806700d20fac12045c583ce078c40e8f1f1e7e09b4741822704361fc49248ad50496171256ac1e703c62074128825515a9212620b81e703c60004292800d005e00cc56f8add04a2094c12a826d10923bfc79f8e8300ea3a9c40e8f1f044e31c40fb48498732079c0f1839d00ee01f474a8eef1cee3bec40e8439047e3bac20182270a6a212256ec39903ce07840f1839d15ba01dc03e8e951dde39dc77d80a7103a092c11f8eeb01d2089c21985351092100a56ec1e703c2078c77f80751d4e029c40e8255049603a42198adc95c30c2c0f381e304da092c0538ae895bf2b7c5704aef85c63da2574ce9d15cf0b8c74f4ae18bc617642164add87320e7411f8f3f1d063eac78f8add15a92b7e00981e303c2062c00681e7014e0c2c20b85251eb6092c074843300120f5c9098f3e95bb089c29a87e687af001c00483d695b71c945734ad59e7e3a0c4678f1e957f079c0f081e301c603a4006840d01512ace1cc839d04812ab619c8730954717dc373862e953b09540fd4a9b961e0a8254cc1e703ca0884021806f1ce12a5e2568122951b07840f28bf502862b6a53ec1e703ca326458d804314f9230e23f88c291d3098c4744a6f8a5e125252cc3eb00620f4a27cca6f0286296227ac4f90b9613d253dc46f0ade20a2523c2f50dc129162db81d494830ea48d44a3b8a3214441ea4a2b8b92175422d46c986da16bc364875c9403113c20849fd8a2a1bca4fbc489021d27ce0d2818a93db120c5e448a7914e22ba4d8c26504a1244e489843f088646324b2c3730b6e074a4a2c57f0e85244e85b84392171084e132821291d711f432f48cb8bf223262ff92fc918b21943ad46c38bf61b0a109c24f04a20d14109480f8b12203a461c28901b20432448c5c9086121961b8836704a521561b49302909b0dc43bd48458e3a205e390866b0e89203e1cd842f0e8520161b687588fb7104495c83d303961d7e2d2875e8f430d1413b4213805609945a087a10fb6084a401c7250d051fee60587308fbb14ac24947af801a0944127820f04261ebc19d87dc8fe7148c96847e38c02009c0188b848fb70cec3ed47df864206423eec3630fb70a1c02a47af84260bfc10747a7856208de013823704211e86132802b16820bfc109479780262b44254851109ed1e460f581ed22a51dfe95c857d086110be1a08250885710bc2ea842a8ef716cc3ae476f8a2e4b423b6c55115a11dae129833d049d122e2d9875a834f0c640d3818a852f122c14b86628ed31d2435a475f8a2601723a6c43f0815) (q (ReplayFast.packedGroup 6 0x7840c2816703ce29c431180d703ae078c1c985d90c2e0ca41bc82e705ea0bb46138c67183a055463284750d7603cc09d86a50d7a31842cd875111ee2214415872f8d1a1d1209dc1e103c6059c35d80f303ce29c423a832b0bbe075c09d82e1105631a438e86771fe61cc4477874f11091aee2e8838b0d761d72194c18502ce07844af81e306520d441aa8c2701e61cbc33dc5d1071619ea397c5d107320e4c2ec839d07161d0c3a2872b04821d7436388928cf71d745e6875a865306140b381e703c229c42f1839d06520a0c3318c64865306140b3861703ce0784538832b0c46035c2ef81d70d0a0ffc4788b370c3e31241948c1d0cf6319c1d186770d1a20ac34ac73118d119ee0c2816703c20ca460e862303ce29c40eb861706560ffc59b861f18921894632868510e223c41c985d90cf61d1433b869518be15cc25d432983ae06140b3861706560ffc59b86230652055a33dc1850656059c06b81e103c620ac63481290e6219ec31b8677183a1ff408f46258bc60e7431286668c3f01140ab461783c21d9c3b28c6502aa319a194c18503c2059c31181e714e2011462480370546257c06b85df0bc617641948c5f1f4e0fec30f86170bea2a5433984ca8653078c0f28a96830b078c1c985d903ca06145ef874506521a34345812286a7010c13f8af0865317641c981e3030a2f7c3a281e116f60d4c31185e3073a2f74397866717b624ec46a8329064e0c345d08ba910022e543058f6e90030e641ce880091ab078c0f38a630506143c17a87650cee17440eb838b0d0a235455d493b83c606145ef85d90726205e40b87428eb319ac390472f83c617641c987430e8a19ac49d87210e5717441c5819d0eb906160f081e316f60d4c0f38a630c46178c196818517ba0bd428787590e56181c5d987230e3a143c17a87630ba2075c1c5868511aa1cba395c72305ea143c3ac871d0ec6078c0f38a630ba2075c2f1839d0716199c5ed82830d0a2354395872f955e1b8a395c8f10e461c7406b872b0e5e1b6c7f38bcd8cde1c7a395c1e3073a178c3338bdb11aa079c53184750a1e1d8c0f08b7b03ae1cac0dd85c68e57143c2e8838b0e562aee5238aaf8d4a1d723acc1e303c2035c2e885e3073a0e2c7f58aaf0eb203cc5e686070cce2aea5e6c1e103c62dec2d1876303ce298c0eb8bc517b60a0c23a86850f8e235439586e4978b178c1ce8662955f1d8c0f181e714c6075c2f186a5155e181c37188d50d0a2ece13d828317422cfc5ed4aaf81ae3fac0f185e3073a2eca0c2c72303c6188c06b85e3073a2abc38e8feb030a2ece3338fe11577195c5ed418581ae3fac0f181e714c607845bd8abb17b618d431b8185174222d4747804500862f343138b94916b079c2f185d903ca2ecc45a86272542019a45ac1e707260e740f2806f00d208ec45a4bb3805e06dc7734abb83c6079c53181e502aa18845ca806f00863a3a557c7230bbe17441cc838b155e1d6437b866b0e3d2abe0f081e316f6188c35d81431765035e2e8838b0dfa1d6c06b4aa783ce07845348283187128fe0f081e3187605a45e2413583c2078c09a49d583c2078c0f28aa702d22aea415c1670af231a2311c1e103c607945638167155d061e3b282f50a1e28fc37141558bc60e74311866681af17641c986fd0e8607840f180f3030e2fa45e08dd70af20ce461b85a306be079459981e7150e1d842e881d70bc60e743318dd30c8e0a0c23a864501ae371c4ea845508b602cc5f5882b0f8e1e340aa80fa97d7140c2868dcb077a36e23c2c78d0f0927562ec83930dfa1d0c0c38be90bc60e743318dd30c8a191c3a4838b17d609dc2f1839d0cc6374c4eb81e51666078461b89d50bae2c3c0a18bf50cae1ea494a92051e8a06747a84beb8bb20e4c37e8743030e2fa46e381e1186e375c0f28b3313aa175c5f5814317ea1c943d48c051e992fd67d98f4917df051455b4beb889e2fac39281b71db92fae0db8ee0830f07840f187050e02061a5f4c1e103c61bfc09ac13518792f9e009855106f6128c2c18be3947601625f0c28504d52f661d5902a97ab0eac8e14bd38b4a13c25e5c58103652e8e181868f0df52e4e1478110970f14742654b5780f2002a594c1eb001522ee03e88ba963b111c95c4605887e09c43024ae987aa11ec0e54ae58a3a128a568c1b702952a66209847925712a261d4843f247122a61d78ae4909309d4139805486ff172c2e681cb06fe0f423f0c1fb0f271ec414f44d188f219cc0e1867315a2134425445c58046487218bc27501fe01540ac8066838b0e1418f8865108906f690a80c39552206a05fc353062e1f840e240b5801e02a2003c0070bb217442e2848d0ab615640f181e106421e4a056c8131709021612c88a8800f02b400384330b8a14942c74007815a10340f381e3017e280405a80ad081a28041ce838b04ee17141cc81e703c2078c0f280070a4a2b9c1298b5706160b5c0df8e910596499406181bd028a02140418a6a8187078c0f28b1d010a2a9205fc0ad081a2b9c79d80ad081a17141cc81e703c2078c1c581e5000e149475280751df63d8c061818b06160b5c05f40c39d4a01d40898efa817f0b2c93281bd010a020c53f40b59d7a01cc4248e9c815b02d40f381e101d209b45a981e3017e2074056825515d102fe54c8b870bbe171424680b5161e) (ReplayFast.packedGroup 6 0x75c1c985d901e621141aa87431fd62e0432b856b065a1cc47f088ef11e2180444286851eaa3eec281850d05e20b9c157413b824617bc09481e3023e00e40b981e703c205bc52d8bc516fa11d4141876703ca2a7c06b85df07320e4c2ec874502762e0438f80f30ad60cb47f583550cae05547f0850f0bfe1bdc5bf41238252078c08f803902e6079c0f0816f14b62f145be847505061d9c49a81e5153e035c2ef8399072617640918745170215ac196813b01e61c741aa8feb0cae3f840aa85030a1a143c5bc8b7116fe1bdc30d86b70be905560f081e503c62a7c2ef81d70f361f1c99082e705ea1d445b68b7f0d4a0b8209dc5d907261d1433d413583c607840f28a9f0a06143c5bc832916fd048e09481e3023e00e40b981e703c205bc52d8bc516fa11d4141876703ca2a7c06b81d70cee048c5c0856b065a1cc447788850a12140c2878b7716f22dfc347832916d603cc17683b68247078c08f803902e607840b78935072617643a1866b02461a4c2fa4123823e00e40b9816f03c6078449a81e50b82048a094c11f007205cc0f181e102de24d40f285d1072617641c585910b2a2de4079875d0eb61afc36285f50e3e1d1434886930245028e0f081e503c62a7c17a81568073079c0f085e3073a04ec534803908ea198c61c4039823e27540518a3f0a1e075c0f081e302762dbc2b68135025203cc2ca85c705ea05b40f38a69129e175c01c4129823e27540518a3f0a1e0bd409a81e103c604ec5b7816d0ada079c534894f0bae075c09485c70073055401c816a82ab1f140ab4129823e028c51f81e103c604ec5b7856d13aa16442948c350a1e07844a885d1072617641c5875d0eb61a9436286bf0e3e17d43a286770d22291c4038c32814704d40f0813b023e078c0c280a3025216442ca8c35065203ca09ac1e1027625440f183930bc617641ce87670ec21d8c61c80f3187a199c39587448147078409d81e316de047c4ea80d70bbe0e6428485030a1a30cc61a8c2d065203cc0aa8aa7032e028c37c86fb17461af43458c19183e04d419982ed06b621fa051c155154e078461c8329030a079c53485d10726178c2ec839d07160794303862717e6010c17880fd0f5a1f4c11981ef0c8e19146078c3104ee0ef406f845504a22114209826b1d1e028c033419783c2079c53481e316de178c2ec8081011a10c461741558bc60e740aa418583c2079c53485e3073a11d42398c39185a055631086668253047c0f081e302762dbc2b681e714d227540eb85e3073a221441385c711de44c443587c5025230e433381550c422fcc61682f10c3d04a608f81e103c604ec5b7856d13aa035c1c985e30bb2061433b8745026a04a431a8c2f164e2d120c2c1e103c62dbc1c985d9155a30f43a2868b097630ca09dc13b0bb20e4c40b81e703c6047c0b48a5f178a2f0c23a828303c204ec07987610372165c4ea80d703ae04d438e856b1fd618dc31a8657173a2eec7f08185147e0bd428787c7110a1cb446986e4830b079c0f18a5f116a3a3c02280431772189c5c6413b83c6047c0b485e3073a04ec3318bc28277047c0b485d103c60e2c3ae875b0d4a19bc0c28a3f032e04ec36286c7177e05245d54197823e275428782f503ce078c0b48a5f08ea1d9c2cb81d70726176444288d30dc219dc3a2871e830b078c0b489d50d76050c5d5413b83c624dc1c985d90ad6159c5e38bbd0b821d1208fc11f0bc60e740c281e5023e2ccc09d8dd50a1e0bd419581e31782079c54381e1186e075c1418475037606641988335032e358467b899b006e010c12e8cb2837707840dc8c36833306ec23a82830f8e0e0c0cc8337036e066a09dc32b023e079459981e31782079c54381e1186e035c2ef839903ae0e4c2ec833902760bc417382ed196635e46b081550d76374c07984750b460d4c3a286f70746107c3528db90af21434058435383ca2ccc0f18bc103c230dc0eb86770d1e1a346e4841f0ae614243fd432b823e178c1ce8767030b198c6e9413b823e0d6419c813b03ca2ccc0f18bc103ce2a1c0f08c3701ae177c1cc81d7072617641ce838315560ffc19b8b1f065623943e98db906a632cc021865d1b9206143a286fb083e181c3108579025208cc6e981ef08ea18dc07e8cf7010209aa1a9c11f06b20ce409d81e7150e035c0aa835308ea374a1acc1e1186e078c1af835901e61aec6bc433983c6047c5e081e1186e0e4c2ec833106723584397841e86a7079459981e31782079c54381e1186e177c0eb8383155623941958db9074606146e485730a1206ec3e3432b963e143430f41858cee1a2c20f85790e6104ee0f38a8704fe0a0c65981551ba5047e06b81e703c2075c0f18623030a059c1958a71023e16e42e185bb0a12140c286850f18be31846248c6702760ca4079835306f21a1413f828317fe189463243798bbe078417882ed17fe307434783a286a7177c1cc81e111f223c43a886a50dee19dc3458694865317441c586b90eb904ee0f081e306a20d5461386bb01e5047e0f0818502ce079c538832b0c46075c0f1813b17fe010c13f82f1065203cc5e28c650ece11d41a98351184e1aec633860b13360bc413f804303c2078c1c9839d0102022c08f815704d61f040f787ff0c650d4e17883528653188c17881e703c2059c538832b03ae1d841aa83528277)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d40e84aafa38e17dc8e14aad822a4682555c11322092a9e1148adf18ed22f645e86d6953f0ed43264a9783da14bc189888e91a32344545c2cb150f1fe44088b8494f716ec92882e694d304548c04a6382f61f344084a5f8aa24ae2400c80125712966123820a948f0e9c221827100e128a61658a28948b13740a84a4182a6052a51fc2cb22b5226e32b822d1136184a514c1eb074e15862b087a893ab0c2c487495f8aae4ae24a8c5eb0bd21ba4366493b859624de113893597ca07e247cc4bd094523de1d38c1491e3120c32f48ef84521fb43fc88e783ee171c63b48e59f2a17dc7cf48e390260884473829e91ab1e442f348278f22209a469c61b0ff10b9e11482e691a3135c30d48bd8e8e194a45ac2cb1169209e1d38443104d22d60a892a3263620dc4308614913303fc033489781fe029a44ac4d70c2f1e441d3861685cf0b2c10e415780f205aa0a6d31b029a05441738156910b044c8834881907621a430a487f8886163a3f0c7ef10261f8238ac7150c8121ee90b87d290ef0b3c5854871801e041c5648013001e041c23d8068905f0c4c1d1482b9026238a0bfc013001e05fa413cad90ffd206626b852d24f9205e2e485d508a920060098800830f19440c38c76900f206438f480181fe1fec2d580e48ff7004c3fd47ff89ae0eea3fdc0ff246a03943f5c36f03a11fa626b88948fa7135c1dc47c78b92174c27847c584c209423e0c0551962177c27847bd8b4e2f5a3d6c229044e403a3cbc1a502711e5624c8059088e10423c6c5ed18c51dee2ea858303811dbe95c84110b4a15f42ae4767889a12623b2c013001e0fac036476386021dba39ac1e303ce029a397c19502f10d0e1a1833b04a11cb624284268e571c94384464383f6190c38ac8430fd11c3e9058b03049d1b9641d83b8835f00a40d78267014d1b8621381c08d8f0dc436744998846126235fc5eb0bd21afa35ec7110d791afe2708a3b094d1af61a0874089734ae454c84b88d7716ac0e741d586de07520d8c1150052130c0d8813e8d2b07940f181368d1f0a24087468d83f22b3c3f5468b86e21d6a342d27b029d1a0e0f487a90fde089c46785c70db9188600986208ac707ac2b1467b8a7e104a333c4cb0a3a04da32ec57b0b06104a327c15900d918ce03e800a8c470aa45a64621897e129a30fc5250825186e94f92470c29185e4da85e724de4a7c30ac3bb086628a22ebc227119e086c2e3c25510c513462a8837b09a24ae22e1c57b00b1170601883eb07a916ee154879485d3480c11382e9101116e608a8b2a8b2f0c84390459385962e122bcc2f30f51159e29580608ac71ea41658561a52a243c294cb5f240902de05b82508a1309441a2c345064511a62f584690825140e133873489770c4c29787b48933109402c44778ebe4ae2239c55106f611a62128b0c883f2ed4265441b8c0e17f21f1c1ed15a50f5e0f6849887830eac44b43b780fa22f2157c509055d0e8e0f49244873700cc3cb40b183b202c21c1c1ed16ad0de60ef8a7a82c300a40b0435f83d22a2a0eec1dd11010bce1d38b28812f007404b424580460bca02dc3a700b505562ff8154848709141cb824286b700a444c435980fa11da1aac60116310d4e0f2887a86730da443b412986ce04a219bc60114b10cd61b98a4486670e9c52043318a2a0f02195c58907350ca620d861485eb149426684aa85df11fc08642ed8bb610c215cc5fb0572083214dc44304e22ada119c389072e0b5a102c5630b9215820ebc27124c2194c0c3caa90fe904d6018829a82531c54079c5a90eb5028e01c81e103c62dec09481e103c604d41028b810ec615ac0f38a5b16ea11a40eb85930b8e1f140798b7f014607840f281e3153e08145c0856b03ce296c23481d70b26177c2f18037008a2dc411986a5156a061a119c5d107161d72102c3930bb21c3c3a1412983c6078401c81e5153e24d42e8838b0eb61d743898205025217d2102c1e103c62dec01c85d107161d6c3878b810ad61d74352871303ce296c5e28b7d08ea04d40f28a9f0bbe075c2f182ed01e62dfc1028187065616441198b7923fa2dc2102c1e103c600e45bd8bc516fa17441c5875b0e261c3c5c0856b05da03cc5bf875d0d4a079c52d84750ece04d42ef81d70bc618243058b7116ce081446988850b2247f45bc420583c207940f18a9f05ea0bbc3708b6b0cee08142fe40f383c207940f180f3153d0bb62e8838b0eba1a940f181e703c2296c23a8283026a079454f860705da2dc4119832b16fe03ce35d832901e50cae17a86e28467078c0f381e114b6079454f8045050608cc46942ed8c0e07840f281e3153e079c52d89350ba2075c2f183770c362d9c5bf82f10086061c371859111a22de43c683bd01f602cc22e42af82ae12ec43587bc8467078c0f381e114b611cc0f28a9f0a1a17442f18337104203ec1f180b30766110c22e8b748377494410e41b9905e1a0a0ccc71f0e3a19bc3bd419784da03a20c2c433084105be33884eb095505562fb86e70c5104ee3e8864e8247004c09c411f87ae48aa06bc657198500e60f081e3031e3bd40f081e3023e00e40b9816f03ca2a7c2e8838b0246035c3ae81298d8a1b1c079cb79028e2db206bc13b0cee048c09481e3023e00e40b981e703c205bc52d8bc516fa11d4141876703ca2a7c49980d70bae) (ReplayFast.packedGroup 6 0x333e17b823682ef14b40bb4ccd89820702664c1b71285331e1d5929899771f643a48cba998b04dc09e85870365330e30085f4998315ec2d4805882f701e40bd4cbf997e14b429791c0997f472c29891b697c72f8c22e45118cba144265ec47d179132ee38587d7115515762ae8204990f13646438150996f1fa45ed9156956b13d4279851307a515762ae857d08211df60718ab501cd0bae19382ea8b1b16340d942eb85d61df20e0c66d0951034e054847f01a6070265ac5ef082612a425585830a23144425c4cb38af614442d2805891e723cc34f47078a561c1a3c1c4cd0dad07ae0f580730f0532661428c98996306dc06345978b2e257a657c6030d85248615d8920995b113c4af4cab8b1610c2654c02d18512b0e2ff8ac297eb01ec5fa40638ce6018a54bc3ab152d329e1d487a88bcf0ea42f34be797ce1db2523c1eb148d18ce1d392988ae70ea431942af8ae60aba302c07b0c090e6e339839a81631d8405844b7875e12da652c3af25f91bbe30086ee88e719cc2394161822a0582638c5f718e123a601688e8993f0ec425b4bbb8c062eea5bec60116f9091601782448b8318042e04c9d804603fc017806a862f008c18b4c998326324e1b78276990b324c2a68bbc8a6f0b2c1138c8505420c2c129825104da095429b8218992f0f9c02e42bd86020af264ac30b036a064a649cbbd0a821e52644c14f1912480a648c3af0031206621d8818991f0eb491448cd8596294a0f6c1ed11992e561658b94991b09948284c8b84522f925cac2e704521fdc5f2923b1729084e0158212849b0954185824c99130a8c0a9813c990f4c6c4308494990b089c40588092416492410c85c7119d24660f68918990706dc1658a62905720ac384445f889e117a62cc03316552eae0198baa9737316490b920b0fca2e6c10d40ad89aa0b34056888099030aec3504c7d8e2617d2584cb090d6530560f58c1498f71b643174c798b5e1a2a63ac62f052b0a543314c7389aa1242638c6690dce1a6260dd23b0fae0a7c60d870895df0b3c5774b2989ae14ac59448e7a52a239a2cbc59709b531be4268720973b2e7494c4c6d8e921c1a5dfc4d9177d237629688dc98d716bc3aa4b858cd21b9c5c24bbf85aa2efa5f9c52d17e5319e12a8a5394a6094262fc82b0e152e6e1108b9a98bb09b492945298a523eda5cec4d917390dce1b9875c973b1ee49238b9c98b3195432847838f06498262bc2cd24c104660db8118977f14ac3b48bbf092906162f39247111214b403e818498ab08840a987648f2701f403c90dc8a1f0aa4287417b836e05ea287c1ed06be1c5c408879283bb143c0ee4a9b83da2a6a026c14700992e163018b84830b13340c281ca951301ec5444c538c06005c97e4be597ca07da38ac71503ed313612a826d154d239e11488e6989331641264c1d859e307244cc013001e2262622c2a907c52e765ce8a90988301e40db8c4114091bbe1f386ef0c511f2e03c81b70f9628125c6cb8d0d992b0e37381550c5e0a5456148db8db2236a620d2a302a130fe4da880d0ed130f603d8077208d30ee33486e70d3d11de587844f08ee280261cc26d043130de1328928981f01e40db8c0e986b1b9c366456183d61582619c0171529128625085f4970b1b4c3668b85039530a60f69267185130c638f8719185f0d9c3ae4c2d8b1210c2109c21304ca1cd2269c43f09a530a616583e316760872613c69906060efa0abc1eb02ad307e32e84a2983b0b2c8804c1b8e460a8c35048cd8596233260cc60325f92ffe12a824883d307a41148bfe95c307942ec839303c60e642ef84cb15c1305694c8a8a92330b2c48c4c0f84e20332605c26514a626c2061cba104e2030c3fa4c09899a054254dc2cb1535301685d8117211d018e02c80630982128a601c4eb03952ffe3c18c168897114c225805897cf004c2f481cb15d217ac2268be694c7298c1504bf5887e10825f9c86910a2222426681cb086623725f5c55708252fa615487e097bf07941c981e307322b822cbc84d0aae165a5eec075209d2f6e2f4801317552f3618589b0924b1c8c4924bc7887e16f2438c47910e12f165de854b0a7e1e52453c8a710352f0e19a818e8f971f2c0bd4bc188660332529c24f0616294a5dfd247118d2ef695c876708252eee27283e907a92ee636d84d907ad2ece98284929757113c58787da975320742184ba389b20f025d0c2cb24c12e760b88494972b1ec41504b8d8da62e161b6848a96ff0b3c3b44b7d87ce13941ea4acf86ca0742148c2910cc11fa656787e914d22de63f4811316ce44125bbc439103e1ffa0c3c657030d2dd626b83a702d6179c94f924708031ffc200849496e304548cd4acf8fd22b3c8bf47e9945204543f4915a96df09b458b4b6d863e094a5b5c5eb16192d9e2968b038872163a3f4c1ed074e2c0c3f48acf145245625abd1c5022e444a5a2c11523852cce2968b29887249f258fc4d711112c6608a811321fd2c2e0898115221d2c0e5148af1822643f220dc1ef0cee106a56fc11522b521be08a91b682e712540a881730541215e42b886e95a7044c5694099813248d256cc4d703da0e9c16580ad150e21a43dc9299092a05c40a84ad3822a446a567c115159d02b694a80ac959f22548c088951452456a522c1b714892b268e385fb22752aee08a906c956b)) (q (ReplayFast.packedGroup 6 0x1ddc1294455961e1152171c39307160c8c129826d1eb63bd47d3831305c63cd227cc01b256d11562c78f7e881333d4204442d8862104220cc7ef0f510fe60108716847710cc4544197822e154c68140bf9dea1f2c763403f836e3bd201ec03f007a00bc0f3839903c6178c2ec839d017e065c59e845504822ea41bd4197807a312c05fc1e703c200f401780e304da07947ad80bf161e2c6c79a8197001e20e4033419783ce07845878f35075a00bc071826d00320b2c3bb8b38817f00fc01e802f03ce177c1cc85e3073a07945a8403f832e00f4017803f08aa02fc2ef85d10ce608ec1bb85ff001e13dc3b64197807a00bc01f80bf032e17bc012837783ce0794034837700cd08ee01e802f007e115405f81e703ca0dec64f85cf02fe17120cbc03f017e2a5401e802f0bbe079c2ec81e5099600945ef823b00cd00fe0f3803d005e07941f58a72807b079c0f08e7d007a00cc58780e304da00fc79a81971f0e0b2c902839ba4160ea467041979ed20eb40cb83a919e62a8210fd20b19c1065e1d488cb137a3c4a01fc1e703c200f401980e301ca10cc5878e7d007e065c7888f3f003e0ea40b5800700fa00e41908eee832f079c0f08e7d007a00cc58780e301ca10cc01f8cd907320e741238f5b0732079c0f0838b03ca0b2c16b8ad717e229dc0a2804519420ef453e416580521cd201fc5e3073a0e64123826d03ce078c2ec881d085a087c01f8f9b1636079c0f281971f863ab403b801d083a0594023804914ad065e7c38ea100ee065a10fcf451d3a3cfc03b8f49032f195c20e85bc807f079c0f1881d04da00fc7e18ead075201dc00e8cdf0ff248141658f6e82cb10647b7403f845a086c3fc87f50f322aa440d803e810701dc446403f83ce078c40e85df0bc617641fd8429171e32e4758801d011a012a01ec0bf007a3dfc73e8399073a00fc0b28f35119608fc78c8227010502fe1d7801508a9020e79a839907260e741c580bf1016065c3e08f8f09ae020a0cbc5ff07b60ec464f88cb11ca3d6c2dd8f1882cb33c401f40bf83ce07849058535043610cc0cb408383ce079453c804515c500fe01f8f7f1cfa0e641c58083017e0b5c55e40bf807e177c2e8839903c2078c1c584cd09e2060c16b8399073a091c0f381e307f22a3466c881d017e0b2c1168f6e817f3bbc74e801d00ea1b92041c03f01062af401e85d10bbe13c41d888cb099a3dfc1dc88311076492494a8cfc81070e641c582d6807f177c2f183f2807b39f47bf85df0ba213dc01e87f91022231c01f8cf31e5e0b3c7a8403f8dfa07841cc838b05be02cc0f1803f0616094c13692051e5e3d4426e86b5240630945d8874f064e059c05f403f87320e2c16f803f05423dda01fc1e703ca13745ae8a8116463cbc021821c807b079c0f08e7d253e00fc1cd83bb077210cc0728013074e0e640f381e103c60e740f284f9043e00f40228047158a2b8c11f8cdf103a001c04181651a063a521cdc4dd19da3d4201fd29f07320e2c16f803f03ce07945408b23008a0ee201fd29f03ce07841cc838b05be0e9c2e881e319ee060c52a803f0fca10cc072839b000e337c26e8d0a94ab1374785403f874e079c0f081e303ca00fc52a8aa5157200f40b28cde807f0e9c0f381e103c600fc0228cdf14ba05945334b9d87562e7257cc1e103ca30345f78af888ab17440f381e10bc611540724d0f845207d2686c3a71efd342e0f381e3003a007c75b881d1e553426905877499b3342466c8f449a13089c1168f229a0b0eac6824c4f817202f46274d07a42e3382682cc4709290fe62ef83990bc60e741fc824714f91b961d386e491eb337c47a4d0383c2078c0c64d0181964af410d4cff803e089c3c881f89843209400f8c2081631a9c0584cfd9cfa3cd42eb8f1899f73bd42968f8699f3007466f4c47801621a2610ccdf10211b9600586e49673003c2e881e103c6176401c818b0ab52c6e1d48f86957b07840f28c2116362af40a48b389843311c6c081451841311e0a38143188d33de26b84dd1fa933d693c877899e333c47bf4cf385960b547bb4cf19f2a0f6c73e4cef901a26d2676c2cb1eed33ae0f081e302260632674c1e703c602d2673c1131de933962e881e103c617640c6818b064215623c8ccdf0fd904863c88120998f1e446634c3f8f2230fa5cec791173915e63c88578830b1e440c245678f22159a5d1c7911745329e3c88ca68ee31e443b84c418f2231025fac79117e9179e3c885e696eb1e445ba47178f221c5a47bc79111ed18ce3c886328ae71e442b94adb8f222b6a0b5c79102d52a263c88a8880c31e4403041bd8f2206f2210c79108410a763c8829c87831e441e043258f220c925d6c79117591b2e3c886ca880f1e4420347758f221dd23bcc7910ef128163c88a048f531e443d449b58f2226d2445c7911115338e3c8921499c31e449534cdf8f224a62005c791001501c63c8807090cf1e44433488f8f22223a078c79101e133763c8922a99b70b5426e829a8f971e443e54cd9845e08b4788479d8f221e7266bc3af24391a562ef81e30bb2079434a81390576132a0e6d247109e004c0e6411f8f22047a146c307051a091a66ac7490c99334e2d684f28ea3110c32947318e7e2514666874285cb145c28e84a6855b0b9414c82ac8dab166c38087510daa1cc2668d2bd018d) (q (ReplayFast.packedGroup 6 0x28e24280a28e13148c18486f6828f051c3848ae302922b5a384c143028a32820a3cbfd1562051c5f846e58d72292a07dc47501f51afe33884e909551a8619d836300a91a562958cdc8c4b008412c841d0cae1c5230fd23b24de1f5c14f84930cfe1c222f1c95f0aae0c840cc45df90ee2d7223dc51f08f601622eec4970d4117668c185d187b645f22e7c51f07a9170e8de852d222916fe8ea8313230903ee14180fa86ff169c1bf458f950a06dc95f455b859614d690292a502a104ee32b813b19c1144625387bd095513461f5803100d50bfe1c782ff1989086e10d84b9a50a0eea003c0070a21126600384b888af001c65a444b800e3302202c00719650f160038be28733001c64b4393800e3212031c00700c50e2e003844a86ef001c5e24317800e2f9a171c00717790abe00384d08557001c24c41e7800e1d9a0f2c0070f29078e003884883c3001c18b4197800e1d7a0c1c0070bb905c600387ae82db001c3ed403b800e00ea02ec00700b9059600382aa80b3001c02c4055800e0152086c07b001503f600385e90396169c57484a70d7e170a05fca910f1e2a12051c09d1725024e08685bf078900e601c83d2811b13ac5b0408b8ce6128a01fcd070ffd00f621c83588073180c2794007807e2b540038525007200f4045801b011a1cd412581e703c6207478c801f1cfa028c95c85d10bc6024c22e40a383ce078401780e281273cd40498b0f04e23b1a049cf5b007a022c0f381e3011a207478c801f1cfa001c292803900361cd412592b908660e640f0838b1e6a0b5c1658ba5181a2be40b48f7f1dea023e0898afc811b173c01f403d807a023477a403d800e14940f081e30726176403c817102da3b1c0518b83007a1d0c7d386ff17010236003852519d5022e2ec85e3007e10c40458f8702d60eac6868f8f161e065c7638ef5036e05940f080070a4a00e412585351291022e01f85e30bb20ff42134007807e2b540468ec7007a001c01c808b1f1e065c1c9838b0645001e0468ec7161e34340478ea1012600fc0f381e3000e103455f877516a609b49058e7d1e6a086c40e82271e3102360478ea1011a03f439a808b1f1e065c77a81b7007e17440f381e1072617641c580bf12ba23f4206855112ae3e9c3a180bd12ce2524125894f0e021d6c4b440bf811a022c7c781971dea02cc04980bf061600e42a88f5b06263e9a07ec08f00523a82049c08b1f1e00fc07e8ec701263bd40cb8ad481fb00fc00d808f1d421cd47cd8255000a022c7c7841703c6079408a8139098a3e7c56d803d1f4d024e0b1803f036e2b547cd80b3003600140458f8f03ce07840f183930bb2079408a8139098a3e7c3a280fd1cfa000c0498a750aa21c947d340fd81163e3c0f281e30036045409c84c5011e3a8439a8255000a2bf47cf803f1f36022c7c784170ba2178c56d8fa70aa2117495c408f8bb2178c593803e811717642f1803f164e022c046cad5007d022e75083ab03c2078c1d7808b00720c2c0478ec7030639f401180fd031a02fc046801881fb3a840c18e7d0046023c763808b00720c2c1d781e703c2078c1c985d903ca004c03480670c4a0b8c5638a7116f6319423a828301fa1eac8988b3516963bd463480790e8a19dc7ad8a6317660b0c15742e3811e3b1c0db8ce68307023c04583ab0bbe17440f085e30126044c07c40939d8e00e418581e703c23bd405f81b7000629c2047c08b00720c2c24685df0ba207840f28b0f1efe13c426b8b5918c2050c3da8f5a81170ebc246808b0036023c76388ad0b8a39f400f86951e31023e046801b0e6a00fc1d782551f3612341d584170ba2079c0f1881d1e32007c73e888315c219ac1bb8bad1f29023600d83af091a177c2e8839903ce07840f185d907160794009881d1e32007c73e813915fa2acc2658f351efe13c40ce84d71eb60b5c7d18cf311da2a0c63f408b800e021e1d5816a807f00fc5738ea0807f00fc30f82e3007e2fac77a80871d8e06dc0f0808b075625742a88f8e81170b8c01f8beb1dea021c76381b7073207841c58f5b01163cd416b82cb0dca308a045c0871d8e0b8c01f8beb1dea1044219808e810f00fc1718b0f0822104c1bd8f7f086614942c78f8e807f0b8c04682e3007e00f4763825515ce3a8458d85d103ce07842f18ef5036e022c535879d1cfa021c01c8c51049633ec6098f8f189e045457e8456810f3d6c77a82e3007e00f47638b1b03ce06dc0f0808b14d62b9c75081e316e6021c1c1885104aa1e7473e8f8700ee17442ec85250ab6101408a843b15fa3dfa045cf8715ce3a8420e8f9a807f2b9c750808b05c600f4124803f1d8d0236089808c811f1f2c5af8070811b07840f1818319c9022e045808c80df1ff4037408b83ce07840f1808f16e6022c535408f83ce07840f18093011e296a204c52b08111d3e29887ca8b7b009466b445589b23412046c1e703c2078c6038b69011a29921cec1b70e9225a2171c2e30732079c0f1838b1eb60e7458d8f8705ae3cd416584550b7a0c2c54d801b01523a843728a7f010e2eba372c1e703c602440448a5c8b7b17440f081e30bb200e4425818a88ab07840f1800700ee06346748ea0873b0b8c20984110aa614942198f8f08aa3b1c1ce853584e23cd21cecf5b08261494208843305c6154c7c78455073a0e2c79a82770596) (ReplayFast.packedGroup 6 0x17ac40588610542278c24a830b23b214942e182510e3e1fac209417f8bd2004c818901320122e3c4f140d982960eac2f4801317b606bc06c9013030a40a206cc2750bd617a4009800f066e0fac2e080d9099a05fc268815302b6056430e833907162a040f186cf09160c6c39d871f0a4a1a1424a41af875605ee4ea8252829717dc3f48013235e442c8d8902713c6202c408928b26361f340f0802120de05ec86280ff02fe06bc0a981590296078c0da80e282f700043f481b715a2054c0bf80ed0192031c219826d049e094c04e830b082205ec29691a883c31fa415483ab11661a3412a82590442093c83781e1218a01e447a41e183c203fc0d742e9968a2a842fb87e9003e0ba48d882a90d1a089c8ab42e9968a2a8400f85f70bd2004c5c982e9175315cc5f942e9803e0ba25c9c01f0bee2e4c174d11521fa0aa41744b938bee007c1d585e917620aa48de916117b62ea41388b929763007c1d588f50d1a01e41138bafa1522f6c8ac4ba9875617dc62290ce9727004c03c8b92968b2a842fc913b07562d125d2c5e9002606125a2c56122452a865a28aa0972704643ba4b45968a0c2c12987e9235a17ac1d48bd52372045c5c491832222184c426831323a215443904aa1968a0c2c129826d22ba460c1658aa0968b2d148c183ab242645725c7c11910152e262f4801307a617a400981cb2572065c208462998ea18a21cbc397071e09ac2844139827204fa5c1c53900b12dee5b282cd04421ac436c863081e71b9c4fb86d306da03ca53fc2a914fd20ce03d8271178d0ca61ed822d10660ca249bc01f126d2dce28c844a876b0ed427f83de96d3053c952920496bf094c28181e294ff08bc00f81f89093044c42446d5871229fa196c32d0da923ce26388f2959b0eac5dc41e184e60782098c55502611b7e1d386de8b1f01e42c74a5d84c629722e8c5d120351d7e2cc875e8e9f0ea43a74ac38bee2b0a563c3a7136929ce1d38cf882ef01f40bb4a6582262b321cac11307291af656386bc833700a40cd49f78cd227da3e0c6730f811c461b08b888ddf17dc377434186821c423f9c67114e51af62be8a648b6f045c3f9457f8afe1af21b9c5b706e52d660188bba83c300bc0f04579874e15e25a9c6e70cd217dc34c834718752d4636985af0d9d2d2e0188027192124861d5892095e70b3c8b1440595721012024d21700920ee20e8c113257216ac35d849b03a209d412945b18dae1b3c3e38ab90b62145402c4049a4164c6c0a780490439205600180c68f43096446744098756107403b840886a30a243d043278ade2bcc1ee4135805e04d218ac47908ba0ab6272805885330c9c1a882ad053220549598314967b465c26b91a296732ce48b584d722e92ce626c84dd22d104f628c813c8c2320b43084b278a9e0162591c5ab06ca06240e94b1b8b5e30ba587c54b25712be6432875c95cf15f42d280588ee30eac3b84ae3958a40b4114901695c3169c29f844700b12b5e30184eb079d2b06560869e95ab152402c481f8872207c5474acd8a7a130c25248318a5a2a2209cc139094d1f4e01287028b1f09c42c7478598be2d72343c0330c06300a08cc0790231184e30183af0ce213ac2fa8317171a121c29c8c1e890f13ac22684470c06016423d851b07aa004c476438189062cfa14ec65707b2121c4bd829c865f19c4255427b805e03fc3be419b834a029a025c01f045a0f6c26b87d30d0e20c416882c507024924416804b11ae07e4309827b03360cbc3c248b784a21c743f5c589116d1abe29580f081cb03943f580e682630ec4098832109b600640c980db06de1aba563c5cb0ba62fb2562d015227a08b48914abf874e44da4a2c46b0ade1d9a388c71112892af6012902920560dec81a4ab98b9a176c2784ab380ee3372494c271037900fe1d5803e8d3f0e9c46a428d857624a4446828d0d3d03f62f580fc872b06941ca4ab18aa2026a552c4c50bf62a463368c808bbb19b438885dc951b17a42f7869e8dbf235422186de90a315cc4284a8388921042540c3d519a60f4a0edc553094905de0ed81d902ed22b6069841088ff11fc456436b86c20dac0c54a7f8d420dbc0c54605836e181253ec2d50a6929e621f81bc8e9b01ec3a64a77859e321a53ac5ab176d29ce007800d14e3180c2758a6b8956129c533c1cb15d2169c2bd8a3b00b129962d3847900b1297612f886500a9296e28f86f683070a1c1cb83890305295e951923b191129561d68cc293ef17fc61a4921988e1242378c66b0de2131c56648ed8ce212a4253853909c60162472c5b5115122b606c868e911b00b449048838492313426d487780da019c24483f0909706342f28190909300a40d2878b191e17940c64131973e15541908131032120ee2f584db064231ba41cc4391886179a3efc5570fbd034e00680d28fe717ac2a987f309551d8e29e8afa81fb03f425541398ec604e23f9c5eb0aa6001c25440d3834a034a3edd2cf219105960e58ae902c91f062a884a88f7b016c26e8837101a2dfa3dac3a9083a2b6a3d7c28913ed1d5e2448053021d1cfe182823e8ccf09c43a4899713960dc43ab442f885e1cfa008c3b1002e0044333813e8f570ec41d785a90ab11e5619e878f863e01523bbc66d098a208a3b3c5050b3d1d7e1da8444885f0d2c217473586121fca02bc05725a5)))) (q (q (ReplayFast.packedGroup 6 0x1c5489d88930c0647245718adf04422232571c30b075609541278c5d23012b7e1d58641113e482c5b291808e2b001412c82290e292b163008a9495431974540c41115c2104a379c7490de60e7253cc4110826111c41b4a6f8e92462a1ced11523b20e748674a5b8ce614ee29d8afa8de7181c36d86f3149d295e3a489ca93ab13ac58d4937874e241e189917c8bcb179412948f587560ea48db819f0126241a473ca010afa067a402c3350b610cc63008ae906620f5222bc55308ad12c600f84b08d43150495c422f95c62b14350822f22b91b063608804917b12b452b48a78b9616941fd83ce90bf4ae441bc545170520a657392b88fd70b543f58a8490130b545b187eb96621ad2207c0590862169420747e18fc2008400e90148fc3417400f8ff88d43089c562433187ce016217ec33105fa296c1ea465d87560ea48db4275a2ca14ac8ad42738cba146402c403b84e609d401d86a104a11df603c9046820701540f1802f02061df23c8c74902751cee57d80588d1309b441b868904a51b8e1d4807b19bd143e012850e8d1b01c400c468580623242161c2c3194d18760388afc8bfb08a416a89348b8f0ec40ce45c38d3e491c53745bd80660b4a2b1c1b714f914d61388ba10a534af4103450f8bda00bc4e644ef8fda1fe42eb44b18f22233a257c0710b7912461e780330c0200c408e824688d31214573443d875a2bfa01cc5db0b9a00e455c405f80be0c1408785db25a110d604e8b2088370d2c5f043f9860200ea1aed0f123d210ec8f9431b80f20d7a074c24f014603a2186c5fb09dd0ba60698b34854b1b6c67786b080b710e402d426f859a2a1a0ddc45100b106be1668528830f1ee4923881302e5054e29381cf0b6a072a086c10d194d053e0db8960829b01d40a7414b875226d206ccbcf0dc5032643984de81870b340a54071818601c40648153029a0a9408a8ac922b62abc8e28271030d030e06487e9063501c606487e9063601c415281af0192054c0a680d903762d5c0618b1881b303240a9814d01b209c456f40d982a6053403c8163054a03640db80cd114e01948af85e704dd0a960648153029a17a40098433087e072c5c484cd22b246dc138811709d601c488680f5036e14d20f0c3a914f106be064841b01b229a20bac3f92271032603881e10756054c0a6811302ea06bc87e80d900f206dc0c29159171210cc8af86070cee054c0a688d5037a05ac2fe806504da2c5c064824f20c609540448bac835f054c0a683ab035d09be0a9814d04e22e843fc91bb222601945c48079036e2f020bac3ab02ea054c0a681af8f524a545d04175822607841d58153029a004c8b0915f21fa17ec06c8079035e06dc8918657111623540b591590f52338c95687cd00422e244098aa9086619340de835d04da09bc127825304aa0c2c31f829f02ea0a9443e41e18fd201c41d581e0830b14b45fa4153830a2b7c0c28af1030a0ba43f4815322ad061617483a90ac60612174c071061a2f6c08a91b707560ba21fcc5fb23790c363f491a900e21fa4186831b822a46aa186c3ab0ac632da174cbdb0ac645620f0c56322ad053603880d900e205340f090c684630084825414d829a42a20f0c6070fd243145c484470cbe433432b87e9218a2e2403890a90596158c1d589c52192184c16e414d8752158a038ca69155601c48c385f703c101c60c290b500e209c48a940718226441411881ef030a42d40db8079029a10cc33b83ab0fd245f403880cd0042007c3d29069203649bc186852d22fe1134174430d8cee125426685c10bf90ba6292852f05c6462c2e98b5908d207143ae414d955605343f4917d171245fc00985e90396133445d414d830a42d43f4917d171245fc03d80130bd2072c26682311eba3d6421a843d05d212c4257882902262cdc882852d111206dc6828861003e0532174c3ab0cee1fa48be80130bd2072c266849110d2061485a87e922fa2e248bf807b0bd2004c1e9823103de002c00f901b07d617f2118d12d04622aaa164c26d030d0b0e3f788e6830b29a43f4917d17b645fc1d485e9002606145554231846229a213fc58f231108c62fc81e1a30646143f4917d00260eac8a981af22fe2e2421981bd17b609c485a41bb954217e406c912c835f0eac2f4818482ff0eac0c2417b857e22f20a9c3ab1749052e0dd89e282330b3449b40d9822a036207ac2cb15e5036607a8aa10bf20364165912281eb046406c82cf05960b241618aa10bee1fa4009814b006e455c8af91611e6e3ccc8b1833707d617041548b7d086613340a9886110be21a4945924910261f8414f800100420c2c831811304a6094487e826d04aa0c3407a82210462327413f80cb2151054e3f4915707561254292811321fa22248ac8bdb05c642a48318079029f09641fc414b8232036416587e90296455c80b83ab022643f40a7807d00f22eba0a7c01f0a1d052e55085f722c1046651f80d9954217dc5a280d9238e0aa44f1880924920464815801f03f2089c8ad41198bee471c4f188092492202c905931b0fd246ac2e0915b099a053c0a98765044203d42e3821881b3044c5a28aa105d2052c1d580d9023209b40bd41198bee05fc2e084cd0232445487e89e310164c6c90581e08233170426685e9002612ec0d7931b2416046485481e1843231540a741af8bee) (q (ReplayFast.packedGroup 6 0x145c40788e70a4e445c86881b712ba259c37f896883fb050c1d583a703fe46d40fe91ca85c702ec53e41ff84420eac26681ff0e9220248ad42ad8b9217342e585a50b5a0b8c207423f8c9226a20ffc50b03fb139c270842d074a29e428b81fd04a6094414382ad093a11a4206823f0bd20f34300849f01ca07fc08e8240847f0a1c0b68bab0bea00c413b8201070e08fa156c42d03fa094412985170286138453c880f09ce0aac1d2819f09322a6495c80070a4e0f1c1e483bd0672128400c8ccd03fe1ff41cb82ac894301c425041fd885a145c0a184e114f2203c27382ab074a2b3c1ce853b070a0e1c1c48361068a09ac10081ff03fa127c24c8a992572001c1e383bd09420ab224fc49d093e17d41e680188a77138453c84e70a2e2b3c1ce814306460f0e1c882770ed50e760cf846916090ab60a18c6b199a070c525839d0bd618a41e182ad0db60b3c8c1451789c229e427381170aa6067c24c858b1095142e11083a7099a1d244049156888b20fc43584b4834306844ac4045925e01144f4442d8cba0ea41d3842d09d646a2216c3a9028647048df8221099a1d244049158882b195c66a41678e9229220a1c14302ce19721dfc3bf147a279c306897c877f0efc4b7860912f50efe307860b13c90b6e0db894c828719cc29d81428343258c33c8966829f0c0c5254143829e139c275867302ce050c1d4828b092e0684364875d0e1a0e1c37291bd077e46fa0d0c1430ce6053c27384eb0516125c270816703420b6a1e1ca17136619fc52642db8ce61c6c1d491bd237e0c7c16d83c3075246fc8ac82d505ba0ab21e1c3a906060bdc1df42db875246fc8de86730e361bdc16d8711077f456416a89c7139219e44dd42db875246fc8bf82db059e0ab64e489bb0cfe26aa0d0c1430ce6053c275816707522c1c3a2838507220e3c16d81a114aa46f48df917f0bf20b3c89c82a9135506860a1814f09d6138437b81670cc20ea48dc91bd237e1a5c8dd4167829e050c0b381a10ce6139c275855105172c3458d8aec83af13b415641a182ce053c1d58143238e06844af910f077e47243018ca51756107c29390c9036e075c4b189570d7225a4322864b12c2252414586190cc10efe1d5814f238a050c35283bf07862eac5008601238627f432b88f114790f0e1df86a5075606844af910f02ce053c8648527036e258c28a83771716103a1dfc3ab0342257c8878143238e059c0a786db238618045d5841f2192075e0db852712b219f433c894b160e259a0d0c3ab0286471c0a78167086616b422383c7089e0ef402c90c90a2a13948e481a10c52456c16a858f03ae443c3a3855716d50cce0148c90862b09c48ad41a18756471447586972385059e2e485d302ce19cc0d04167829e14fc0b3871907561c7c1b389d511ce432495c85e302eb4604219910f0a6a456a0b3c53f0b12104a0a7c14f14b60a420a7c2910ce6053c0a18167161904fe397813e82cf0e9c1d482910aa246a20a7c3ab074e46ac0a780710666059c25b414f87520e9c15791a88287050c19983150286053c1d283bf152a050c1d491b9029e050c18a83bf09d61d1c1d284cd25ee19dc1d48175237e45641148808877f13ac2d783a9078e0f0c300875d06e60e1c1c48371077e19848dd91b907520e9c32b89e512c2268c51e8a0d0a1616843078465018a25ec222824710b600dc42083de862b19740a1c14f0b5e050c5f5895f0aae10b41e3841517560c8441d8737062910b60a18557000e2e7c148c3ab074e46aa0a1cab1082a17dc2f4814f0cee0eac1d391c5155e46ac5d586c912ca195c14883770bb6145c32f892b138a050c4b04291875619dc20a8aaf238a0e9c8d586570bd22eac864814f12ca443c56485f720e609640db89610522251a20ac14f074a19ac2fa81678d8a16bc57c414f829e2ac40a7866b082a059c5cf85550d221c620b3c4150bee17ec1d48333221a059c0188033048608bc2938cc9218d059e20a8167074a10b22c6c029191d10b60388b2a882b053c0b383a5022a2cac19983a5079a4bda16fcbe104a5059e1d48167029e0ccc27591bf0cd619dc1d284cd158a46e404d849705be1c6c185841502ea10b4351917f0db20b3c5848b5c885b0ea48df8005054617f48ac4415892e19ac61385dc85bf053c0b383a923760ccc275809b093e125c2aa83a5158a46e42159071099a1c8c39c83411796195c16f83c3082a0ea48df915905aa46e431f889f241622fc10e86b305ba183c4db42df8e460ea41d28333158a46e433586fd0756224c2fa91390d26096431f88a30fde235c55e813e82cf2ac40a7c3ab074e46ac32e816709ca145428985db074a0eac562865f029e47148e491c30cae29244f28a3d0d52183c4e2897b05f210b450682df0c960da44d1442d874a2b1433583c7112617d4038878d0485053e2ed83a5158a197c2e983ab085a113c8e291c30862432432b8beb0a4e053c887411181ca04445c8838916b510b62ed85d30859059e1d483ab02ce17242e685ad236e0ddc2074167911a19ac1d483a5075647148db8377158a1c8438d907323862b842ab853f0e72163402c8a810756443c32b83a9236e0e9420b848322b627645248a0d127a1c5432581672276268c4b08bb701b6074492b488d87562a8420b865d06ee41cc8ad83ab238a0e9456291c30cae) (ReplayFast.packedGroup 6 0x9c40e08721038608fc10682010b2e074a100c271001208044b4895b0d5a1a72106c30b075643248ad8271127208344a0423f86160eac864915b04e2287451b820d8d5a3c848c042018756472c0f2c16908b2443a0e1c36306ca0d8409741c186e61d74426836d025f25244cf8149132d03ee22683ab081a11e402280590b12160c05191cb01f617bc3018c3081f70eac022840d089a11e402c858b0b06028c22790c9239616242b283a501f60cd4097910f031e212c389819780e217d2097c3a9075606dc4ae895b12b2164427e8533096a21b443c40fb87561c6438e866f2302472418583ab16ba202c9058ba122b5028e08a84a4808b0e941d5814301f6065c0e081c3078e1134206844f000e01148e590d309d613848ed805914de16242c582cf0942333442591d92232073c0db81a105c22532022c0a3032e0eac0e081c3078e1134206844f077a03ec022874903ca472427281d7025e162410086ff0e4a28b48e386571586470a100c993148628cc3238705134e092c4ed41e5874a13ac27090d100b216242c584a1199a212c8eb9117039e1c940db8966838707041d5819701f61d1c0228143040219540f2820d23961d248e484e506562b9c0e183cc841b065c0e0820c840303ec02282010c96262c1c08a0c8403011405184170c82227c905819701f608fc3a48200847f07040cb8143075608348e481d70d421dba106c4e1105108060a183ab2396459454284eb23b507061d5819701f6028c02280970286105c23c8481090612140f2832b0382472c8b284eb23b608043208a0d113e192c9058a848403191432b890512e6277c8e88047066e40d20e0c48308f203ec3a38045040207940e086450c8e1c044e7824b13390806241847901f601145218991141a1c044ec824b0c96268a0cbc0fb0ec21d1c051804502860eac1d38f7d236a46ac3a4874b236613a433884e3025e065c23084790902079419581c10e4a1c9c0e191b1092e31c48d6865713ca1d9c50a41e5932208044c541c38dfe0e5c51641c1879a290a0cbc3a7075646ac573873a825f120c1c08ae700b226342c486ff1325046e1df8631235903ee07d81430b5e231207dc045132a03ec1c08a4881f7050c02289950656294405183ab074e03ec8da91ab0e4a46c404d8143008a26541958a5101460e9c07d91b50e4e1c941d591ab012e26042068197092e28444f58a1b08ce183428283dd10ae12ca07dc045132a025c4c084cd023610340cb8a1113d6183407d803317562c5430191cf22ba19243f540fb8c1a119c1d38435121a011c1f08847025e03ec05d823f12d20a14649411b828601144ca832b14a2025c4c083ab074e067c51b84350ad6243423a92b9077a27ac00380470c1a286c1f085050889028e0a191d507560e9c8d791c509d6474c3a48c6b008a26541c08a49012e26040518037023627ac0cb83bd2571046e1d3860d050211c445c882107c1028e02283ab074e46bc0a191c509d631ac8ea91d30e92265404b898109ce13841559077205e028c48680ef008e433423b89ea808b0eac12a804504a2093c1b1811b0a76471208dc3ab008a095412789ed0236050c156868b101e025c1d282590382070c8e5913b0e92472430186c3238e1c945218657079a470c1de85f90c59070e0228255049e27b41568143101e09442708517159e0e740e1911921a606dc4b0863712cd070e02284e104aa09441568517159e0e742758143101e093c34589ed03821d2488b90d1067206dc206895d0dfe259a0e0ca510c6e292208dc143008a0ab412a824f0d16094408d84eb09c20aac28b907b20f2415c5678749073a25a40db904a823701141568255049e0eac04b9073084610940f28bc90a2614541df8631238501161d383ab235601142a9910b028646d449b811b085a45f208dc143008a095412881970b4a0e9c1d591ab0aa646bc04b8ae70556120c8378259226e0d141d3838f06760ae41c691ad0df60efa022c3a7235e050c8da8255012e4ae41288a99101e001c12785ad061645f421682ab00b241bc4618259226e01140078071041d01161d383ab23560e940e181c10bd646c4106817125121c9408d83f3204e0114485442d874e0eac8d58143236a133427191b3081f1d242ef43cd94a2191450743978dfe1914504423f8c8a08fa1aac635132108060a186450c92265463c898483ff03bc48441fd81de24020d6c02b1921025e216814307560e9c0fe8097235646d4338915701f30e9c1d591ab044200148be82cb14a6087412a87f717ca48ec89b82a104020c4c0d1910b016b045c22b409783fa10b411083ab09d61394276809703fe0aac8ad8411055601641d580090866113c8648271182e34043fc80ed00ca081c066910f036a150407c81ad016907fe21683ab012e0a540fe84eb0442050c8ad83ab20e6472c8e28603074a2eac8648093182e1fc4924808522761b0c21791c70e4a290c485865701de470c1aa8bd8812f0eac21681fd09d613b42728603044217542238411175605b40f2841722b643240189073182e40ac8c087f90596294c3cf8255012d07f621681fd03fe0e9c8d984470756050c63591c909ce138453c85170906121419c803301c90ce688b90d10a4e06dc4ab89690c8a25820ffc143085a0eac1d381fd236631ac8e484e709c2476c02c883714f2))) (q (ReplayFast.packedGroup 6 0x1514345810b0bb61204241848508460f3c1e88ad70c0200cc143811d0df20efc81690cb20ea03bc11f410b82ce011405192b90a8a0324454883703fe1a1c22f80330bd218041e885210222039416e810b008a084c1178243028d07fe0b3804501464ae441b81ff079e0f442f7862083ff028c0228167257215144548bb7106e297c345857d019209b41ec83990a3e14843d7865f050207fc18582510f1208bc1218975128605144884281a036454c8c1889b230907fe0ff8f2121524574100865722bd07fe15f86d101e9042e06a8bb6819300dc051804502ce297c45483a702160ae488591b5055a11842e684830d1646bc0ff8a0713be13fc06441ff875207fc14a84ff076a20f442c887305010ae601883d0855b028c022816714be22a41d3910b236a46bc4f6885f07520e9c2e584fb0d1603240ff846507be20f442c8873052a0a063af8281016606dc3a48bb712d10a56513864514410a061d583a70b32137a0ffc9eb0c8a2792064c3ab074e284450389df141a1d2c3a4865901920f7a085c0a302ce0e9c2408281235e028c0b3848105020e9c085883707de07fc32b91ac85030fa442f41ff93da1204051816711520e941d381ff257220dc53a83e912c2442c0db90c483ff120445492b90afa151421887fb0b89059e02283ab074e46ac8ad81ff07b20a548e282ad04da059c22f819f0c022f5444d902b01fe0fa458285ab0555059e051829507560e9c8d582ad13da47140ff804525720a0401885c107d2072c5ea82ab06ee180c32b85a92396059c8e4428181460e9c1d591ab055a4ae4864829513da09b48e281ff07b2456c5ec87af1136470c1f38399072616ac140910f036e255a140c5a90b5608fc1408200855b028c95c82ad0756028c8e281ff09020e9c8d5915b05724324138899d11fe02ec4a485ab07322f5432f865713450ae601980e6855b0a5404e824e852b07fc24080a30efd07fe1d583a72356028c022915b07a200c40198bd9219209c414a83ab074e46ac051804507a200cc864803117b20f3c3008bd50906121421191c520e6195c0ff4295875647141d391ab22b60f3c1e8860117aa197c32b822d134625ec143c28709210a0632280bb12d108fe48289090c8a2432100ca0d12c202ec484416990ea137a093c3470e85042e95c80a3821616d42d980a3081a01141d383ab2356045419791b3024e1db43a491b4824f0e9c1d591ab022a129451b8a2712d2049c4a0818d02d2442a093c12703830514498410b874e028c1d591ab022a028c1d391af075646ac2068479008a1db419784ab094a46d48d9866d0b0646c439e80590e4a146c5128a4d0d561a9c4e486c114a1033649589310c8e2452051c40d0216011406686fd089a028c0e085d3040208363018671090e2e32100c5d304020cc400984bf0949080637e87552306473c3a482cf03cf0b744e541c1881a042c2268479008a079a051c10b089a103423c80450c0e0704051805907f6160c25284a3002617bc1ea40a3881a042c02284bf014503ee3a480fb144e1aac4e541d3836e06820e0c1c104da0114085840d089e113423c824f086a074c0f3c0590b06028a0e9c0310ba60fa421883d5004617bc572806883830114085840d019a113c22680310c0e11e447581c10ba60fa45ac843107aa0b7401185ef0946146c28e81d300d210d41a841c188f2105c02c8583094a128c08b86710cda1bf43aa81cf03821bcc8e9410b819a1bf4227844d0756103423c8045082e08040f38059238a43248ad90730b1209c40e091c30b822f6408580ef11ea23fc485868b0dfe2432100c0cd089e11341d5840d008a43248ad8271075611e420b91c50382470c2e083e717b2080414a89ed07ea23fc4cc804712d508061d591c307ce471427d85d30dfa0e9c37791c70e7a1c9451989a7144a27a4521868b0b2211c452883dd0e920326064883c83831bf421986071036195c47588a5145a268c956868b0c7a1bfc52440fb949e288c35689c6819b113c20684790866011407d80cd03820804869918b22ca002429a82cb22321a747908117192908062e9808b0a32146c25e8317096e180c33982dd14aa197c0e9884d1619074e4cc899f134a265c4d186090d56473a0e0c5d3089e1134206826d024619cc18b808b096e12f43018253063e1d745864123a1a609c48b240cd81f6113c1d591cb2192048c18a85d303821d1c22783ab219210cc32988af00ca0334103910e819b10cc004844f075643240e087470ca622bc03280cd036a10340b183211616064a0e0c40d03a60c840e041e5875628fa0e9c44f02eb0eac0ba90c88387443c8ad85352301070638e834d1089048e07d81c103a6146c09141c1808a10340e083ab2396113c1d281c30fbe01c463e8bc283870eac22790c9221e25940db840d03862572091c045081a03ec0e081d30a3e148c1ea800d0245074e1008045081a07041d591cb172e074c8e481c303ca08320e1c1c312650806022840d01f6174c0e083ab2396113c22681b5040211ec5cb81d32392070c106c93912821a9c49f420187aa004c42581ce83a728dc50e83ab14622e5c35391c88387113c1d590c901f613ec219915b0ada0eac7c88f8d0752002413880cd00ca22bc32986510b2a14cc42e879b0cb247120e0c44f075643248e5844d086617bc301915b2392) (q (ReplayFast.packedGroup 6 0xe9c0a28923124e24b447d81658d4e05a41bc40b180860dec06283f7017a111c41b84e104060c2c12882850a8a2f4429c820d0eaa280413b834f070a0e1c42a80b1144e25a40a489ca81631384411876109c213ec02185ef0cda0f543a0803108fe0594058895512b623f44a989590342166c0ef894481631d8402181d90b46059c05889ff13de27ec33c85710d4e0cb2058c5a303b21d840bc81b11432285c2ba8701016106c61d5856f266d059e02189f113c2284c5128a2302f215bc33c876682cb1d8427d8043074e148c37a860702ca07642d1816713e227845098179064d059e2d18761008606c40b381451245059e0bc816683630514493417988d611bc481416783b20e9c1938145123d05963b08043074e25544ad88fd12a625642cd81df08de0c9a0a9c04306f602f42a280c50a72111c41b84e1041a1d541fb8a010a4a046c04b89dd13520d8c1918129872209da08dc12914de1d248b290d302364462094d18921a2445c08d9162824f0704513412393a2051448e40f98ce223b42a284a8818b010c2098411074e048c8d780c504a20d0406440c5874e03e404b800504aa03142fb85fb235a2afc5539156818b0e9c0218411082603e48d783f7221603148da81230a8a14942198097118a049c24b8937197646cc4fb91ad0cae268c12589d8824f03e433681a300860fdc1d38411082614e488580c5236a14942198097024e45f41898c1b0e6622ac86280cd0dd21f648d9412388fa32f459f824e81f3010c2088123197a03e41274123818a10bc07c81288193010c06481230c6e18ec4fc41238086048a094c043074e46d48d791b10e4a0324091c9ff0c72290a07cc0c5085e010c1fb8097074e46d488591af23621c944d3824b120e276a066c44903750326021899306aa262204bc09704da010c00483ab074e10442098253049e1494185812902461a940a98f7d1f0246ac06283f7236a442c0b28a83106e13ec2718167167e03245138a030e1625a452488e10b3a11b43e684df02f221cc2bb879a8193054c1d38097075646ac06291b50c8e010c208841304da094c09183f702ca059c541883709c6455c33881291442258407c8145019a148429180c882cf169c567416582a60e9c04b8043075646ac1fb910b082609b412981290822169c59190c508ba11f40db89690c8e25820a9c1230086025c20883ab1402184c0d84123812e010c1d58153140205940b3874902460dec0d8c3152191059e02180970822111c500826d0826094c094824f14060d0459f8a51149218d48af827121990596868827122c5054e04b826d0086104c129812906161494208843307560e9c8d591b3018a46d43a4870b11b21f44326804314060e9c1a091af0c6a29420a7c4e114f1025e13683a907560e9c8d491b7029e13340a1809709ce13ac8dd91c10eaa46fc3a4915905aa09c44e586b5218e231c46080330f722aa40a881b501d610cc1de83c7082a19348dc86550c6218b42fb82fc829f0ea41d591b7074e46a41d2915904e2431c019814f0fe64ada0a7c3a904da0e9c8d4915904e2431c019815306e603ac229814e82a70ea48bf83a9237e0e9c8d483ab236e456413890c7006603f416681530c02327c16e8a572381054e1d491bf04da0e9c8d49159059a0eac8db8271218e00cc07e80052372054c32387492382094c127830b04aa3edc645880b2272482c12f8b010cc21e548148ccf1389054e1d491bf22b20b340f3414f985e094a07ec07101f9051e2e688a6825f010c208411b8012320a062c04306f502f602184128173180c338832f0d9a004c0b24045859a199a021c045008611e408d8a2b084d010e021804507520eac8db80b9025e01141d480bd00860e9c8d491590236431c1d591b70396180c8df82d5018a045c16e82db2219031602283a900860e9c8d481cb0c0217bc1e880b9075646dc1d2811d094e10a458992e2817b010c02283a9075646dc1d391a902360cd406280bc825f004c08e8426818b180c33886d70396237c00985ab0d7d02f6022811b0752431c8ac8271017246fc16a80bb0b92109a05cc3a9008a0e9c8d491590236431c1d591b70b9a120456b91bf05aa09c405c80bb91be07544cb40b9808a0ea41d391a9008612041e7860123721214241811b218e080432b91ba808702e423c8042817301141d483ab236e04541d391a90856138427584e70236431c2138ae70b12160c0b081b115f633344248031029e17bc8de910d02a6074a021c045085602041d483ab236e0e9c8d484eb237e025c0a184cd0236431c2308481090612148ac82d5017a0e7c3948201047e0a0c0218957018a29f2021c0b901762da44b989df00861434178899a817b0b544dc8901017a0b8a08dc04502361972093c5ef151a049c34c411d8afa160c252411b808a0ea41d283a7235200cc2dc842a81930e9c08d40a380660f42022c0c9014601140b38a5f11520474129876b06460d8409780450146032408e81671152297c129876b06460d840a38a0712ae05244dc41478146059c52f88a90192094c3b5832310ca093c1c08146818b031405e88fc828f192c3248a48823b0324051811d04a5032606480a302ce297c45483a7236a442c8be8313028e0b2c8ab414784da0e9c7909156823b126c95c410b890a1a3a064c0c9014601140b38a5f2572) (ReplayFast.packedGroup 6 0x404c58583b108722a3c04184cd20ae0ef425543bf89d61704809810905521ddc88a43bd8b8a14940789090828f13ac338816f0a22051c25343b5852a1fe21d5c2290175051e5338bd70062051a1d4c4eb01e605ba0a9c1c3221a43e40a98380874f43e41c0d11103b308a48828155859604920a9c66f220a076488582e32476054c2dd911482a70ab43e892170cde054c3a384390c9a1f9432a83d902a907668828a55019201c488a82a903b20eb403d80772122316482b41d9875a08348098031070200840ec41538dce17dc06489f70d9e442c26682bf02a5098e13182ac800b001425843a5800a1e4218dc00506350a9600282a487470014494439f800a26f20a6c0050299087e002821e821b0014086439d800a20ba1ccc005111d0e5e00287d48277001409d438d800a3082090c00502410e2e00287ca8707001460a41ed800a07b21c0c00512310de6002856086e7001490941eb800a07aa1b6c005187d0d7e0028a9a86ab001461441e9800a07a21a6c0051881055e0028156868f00144584341800a1c5a19cc00518b50cd60028382865b001456d41bd800a06f2195c00507ad0c960028324864f00145fd431f800a2eb218bc0050d950c56002835e861b00143ba42fd800a1de2178c00514090bbe00287a885c700144da42e1800a222a16dc00519c50ab60028ce0852b001466f400b800a002a148c0050f390a1e002890e850700149264281847a019a0b5c00502d509fe2fb83b11191098e3e88b9a847f1a7c94f805a8437088463d420d800a33fa0f2c0050d05075e1548118838744340e1911721f243f40f281d7000a446488b87a9136a4a54937823f2026083410d910a847f089c5b141e5a22e43f487c81e503af075c88841e5800a43f488783b1222e43e488282cd0f52204c0f285f50cda2a4c88a41e58bee079210dc4d51801080610083d4841b1704100c4cd180107fe00283a283cf1e043fa40b9806602e41ea41c3a22e070c87e800503ce443487c910b220a135416683e319c226d409281f3242e49bc200857883fb485c54741e783ce44440eb90f883cf001487c910f0762441416687a910262a540f2c9e32229077e00282a9059a0f8a0eccb2b20ad070e88b81c3222243e487e81d7845207060e0910483a708a409241c3a22e070c002911521f243f44da923b0c4644120e1c3ad1529070616681248377098c0f141b1855204220d0c2d502490656116812482f3110c138821a82eb001420c87a0824b00140924169800a089c09241678552059600283e282a7001434f8ce1253e482c1dc8af70439053e1d8825a828b17dc33687c2828714543144141800a3424930412f87620c3205cc0b907a5049e275877682470014654411b8bf22952084c01f127503ee384862e819317dc52a40c5800a235205ec413153230b205dc0050db902e6270838a812f09d48ac40458596011204ac5b30ea9011625c821c800f19c42548007065d010e26c8013242e4c6c90583bb086602fa004c0050c3e26d2002c3a90086456405e83a9008645fc63383a9008645641d48043001244e40628097017a0e9c8d483a5000a265c4c3828504ca41c402280b92052495c01990c7012a07f205cc3a900860e9c8d483a5137d0256084814105de0ae2022c115008900260628097017a48143f892490171001604b8043075202f490287f724761fc492487f90f3e0e9c8d48045074a45fc16e82a10fe60c2c064910d022e16f40b78019218e152401880bb2052062c4678195227200144d89070800b002400280ef0129032602183a9017a025c90287f7247645fc15083a723520b7430180c5008a0c4c8e08c9f00e203f40b780330a8e02ec04b8043075202f490287f124920e9c8d480330062431c81481b7119e25244a3913906d2097c13b40c5812e010c1d480bd240a1fdc40683a723520114266814309d647043b491be817b0ea402182cb22fd02e61d48043074e46a404b800522b22a9c46791b90b8240a2058c6030ce21b345b980b8808b1974021c04301620a42021c04314020eac058915b01620eac04b918114da02c41d59181018a43241298251050a09dc42a80bd0756472c02291c8817b0eac1298251050a09dc42a80b1219203140218411089a231406484470866104c30180bd0a8201640eb85cf0da103261d580b1230202c41d5915b00622f6402184110866025c00481e517422a1c52987f100ca095492480cb119e03bc89d826520e50316021841100862fac0588174817b0eac0e190c88163010c0628a0106f6010c20980bd019202c406280430a8a104453c80fb097a15fc12840c98162010c062841314f2094c25e857e817b010c06283f7012e02f4097844d0406104c46286130a4a046c4d440bd818a04bc65e80bd0192113407dc043018a0fdc5db868b050a10cc0588a79029e184c125851b0a3a09dc42a812701f6048c4a74127a2ca434c8c58535223103ee09380fb222d049e189915304fe42d205ec0c50866010c1fb809723aa444c20986130a4a474c2df8cba8163010c2088043017a14e406283f70a8a28041bd83ab074e111c41b84fb09c208343aa81530616080c5e880b107d20f9c23d85210f5e197c093895512d2256c4ac896311fa1d842cd8164824f010c0ec81270ec2168c0a289f11426288423681b0828b168c3b080430756))))) (q (q (q (ReplayFast.packedGroup 6 0x1243dd881310c205ca022c3af07561714219815b09ae0f4c0224241a26e08540cf8525030f1dc48a140a38146061c05940a3809612340768241226e028c3f0424181da02cc0259137042a0912051c19f0a9608542278a0103ba028c12084f2848b012c8a1804b0932417210ac603175507761f4805c82f7094c128828504ee0e1416f40ed82f602cc02580ed213505ee059804b213644dc03c827103ba06dc5d0817b0ff200c4032881520290776138807903d905ee13881b70a6a156c21984d902da180c8a1414d8c06329206bc69f248e4a7c26a86148167012c896406b8c022eaa025c1d7016605340bd80cd0bb6012c035816303ba197c10a82432056089c1d991c523860b1c1ed80d6842b140c06684af02061bc48e18a7b238d0776066853720560fbc0ad8244819b033420892b90a960aaa066c451019a0aac33d417b83ae02cc025806b219205ec13d826f0596007c8e191c504520b9c53d87f90fe21ee44168ad103ba08520bdd0c904de05ec8e4426f859609bc3dc8a4484f7291c86440b38096075c8c0404b829a01ac1bc842902c6119c025801f0a06460c8c2901b02060eac1c38433059209ea025c0b30102460c7ae8f5911de012c94f901b0ffe10cc1d54467875e140c0b18467003e406c2e2810302b208f444c4467875e119c8c488c9095e032a1bcc06b085211a20bdc5ff0cde110c13886df064e13341bc8aa902f511a603588272169119e5ce869e88532b6416584d711024a54409821d03e6480a09fc4ad091e04fa1d5c3af100217120a6c4910756053455d82af20d90eae035814d20d2061e16584d71516061c440434184b20d021c1d1fb0f4241121bbc4d711a60b9a0a6c0750851050e14a8811055211a441240ed89ae06dc45a40e7852a1fb2049c443074501ae0b1849f01260ddc0358bab0952180c06581e508e640ca065c1e5203501ae03580cb01ce079480440e780f209c41da83ab2059032e035849f075e180454a80cb0946433c85a81b12011032e00f8087a0620efc80d406b8126127c1bb814d0062008c2338b5907d2039c0358351013a104421980ed028601e404382711a02032c11481f30f4a460c8e7923b16990d461a8824e8287434423990b481cf0fa42ed860102861702049c49f029a024c1c18bab00662804227819f0c02149411784b1090212141e880e704da13343c344b191ce10c4500438381261f84251904b216a01d41c144a380f20ed41c1901a88ff11ac66384ef201d024e24f849d02c600c40498a01089e239c120805905db1214072424191ce0bb45004093893e05340498241209611fc8654241810e128c0afc22905f9021e03c808681270cdc2238093004a0cdc22383eb0b820ebc3008a95006232442688071047a3294525862880d701a4035815f03060902254c44f0b961fec57e44a3804241d2106c2a904191286010906e893f45f4248c2cb06f111d603c816a829b05340eb849108e9040e08181e316d912762268b0e893301d41de44918c06460423991c8890f01e40a0447583ae46aa239c2cd06f10ef614a826e866315441bb84730826172c19840638bde15441de92b915320f1c2268062877b138447c43318eba0e141b3880683af0454157414d875e0ef454a8475029a32940eb91e523ce077c8c741d7994a2eac0eb8013090e0ddc2e985cb06622ad421990c90b1e4722243c487219241cc8e48021059a07aa243d0bb20da468c01082d503d5075e5d583af194a2a548c08afd090e43a487581d7201905361de847523562eac0a684672192121e03c83b5205505361d78a9517564324138861d230205341cf8ffe829b008409087ed0ff2175c82190410552053223ec7c10eda19cc2a8816f09ce11f21dec47523560ebc5d583bd0bea19ac24390e7217629ec8744487994a0ebc2fa866b04e20eac8fc91a123ee0b3462b925113c50ef65d583bd219111fe010807508d50ef603c8271077a119c23f8c770ff20c54815447f80f240fc1dac01f044e0ed460b43bd84e201e4038847f18ee1fe41de831515fa3ffa23fc27100f2422401081ed234111f614585850e3e275438c447b85aa0d3223bc07908d511d625b8071055d11c6185831688d70a5447741d9a1fa11bc0ec90f885870f6c41c41c188de44341e690f90382180c161910b0002045423541c188de43e411481c1183a04920e0c1c1221111be88883e3879a0f8c2ff911688bf026c22f877687c744341e6860107c511b603b905688d710e40628421253e2c42234c7b10681119e038878c88c30b3c0b2445b8b5a116a22fc4cd0a4a207a22cc2cf050d115e565869e889313741b6444589b23002216c01b02d510ae00f816a885300840b54419862e0b841859249189110562958a8888170a54408440188761b7c21084cd0a4a0cba1fdc86715ea070a1facaf508410f8e11f910a87c3007c80943df8cda03221eec8a105590f5e02c83e501710f4e1108898875313ac33883a900262e121e6c15321f90ef60108120874f0e0453f41fd83fa0ab21c0c7ef05dd0bf613880ba8387102c93c82fc807f10e401f4153874e054c1c081c3221a43e488283bd222a0efe15482cb02c90ef688c80c505b6491c3b98567180212b42668c7113ee1c8c3a387068703070c87c8381221a443c33890f9222644141df910b05b6031493c929f03ca) (ReplayFast.packedGroup 6 0xfec228852d000210a2228c037003e008400d804b086e48741d6828120dd10de00d8c8f204d0fee01b80450096007c0109071050240a21e9ca5304aa22cc5f28227207100de01b804504f60762120c07520e1028e0f29028806f0f4c02281d915b20f4c02281d9009600dc12080a307f3079481b40a38b1a028a120c0750482050c1db9038848301d42fb83f9075a09021fcc3b7206d00de02280368147181c051907c87a7012c1e98021003e41a4140901a87a701140ec83bd84f645fa140c02f0a0600a407f810302b20a021dbccc709dd081e281878f16bd012e022804b03b2044c09841f380f601cc83841e980521e2c4f981e90a4a0dbc24983f9095a1e5a0f4c7b3164a1e2a084c8832371028e0518afd055204247fe417ba07e2bf48f141738642136c3c589f30a9e0752098c0450096076419084db049205ec142827706de27ca070c32109b63264124408782622d82025c087009642d40aa90ca810f0114043804b01c20b240228087009603840b98aad045210fc1388529182d05ce022808700960614070415180e2314a070c15101c2431a0a8c15122fe431c13882cb17421fdc91d920303e602ea0a8c15102e6437c0aac22902a905ce038801700f20a543fc817318320f4a0a8d0b900f207a48ce404b810e04540438045009605441038b6721910bce21c88dc840f431c0a8c0e10592061421d8071002e06dc17988c9234503861db8b710886081a025c087008a012c0708151003e4314864826f2011054603e8071002e054411382950ff242d45b288c921a1054600b90c52192402485a852d0b82133424a8ac510d22fa486740e1810e0114025807d076a021c022804b01c20b2480d826f230103860c291aa8097431c03c83b50096008481491a920e20cdc2e0887108b5012e81491a922fe1704266804a810f0fec0008151010e038402290c708be0ef440982ee87f7054404380e1008a431c1d5c07d07550ef685a85bb219d0eae21c83fa82a3021c0228151218e01f42154151810e40241de808781c2054423a808707660ec41d587e0810f11d40a880e1010e007c816901b036e0b2c1738a7b0ff240c43dc8c090eed021e00f8673204e0324043428b96c646220a8c28b0592054220dcca707bf4a5440981ae859310fc29a427f8a4a05ba0a8c28b01c2011413f81b7059646e41738a7b0ff21ee40a884cd0eee46f201bc037059109fe01b82c90596336c8df827f02ce46f21e9c1e923bd0a2e070828b077210ec1e984cd110e20d495d8c0e87a719cc25585250c090ee6022917e85e7137416a8500851703841d8828b0036245c8be428b95fa0a2c23b91908517011407082f30ce645f42e083df09d6139c52d828b0a4a21443a642f3a31a170426684eb08f6467a070c2f321920bcc070801f2012106c17980e1008a0ee41e94429887210821dcc001218e14b41dc83bf219d0ee67628ec9218e19dc1dc441b85e6038400f900705e60384000804507a642e42968b768773337421082ad00c2118c21b92170ade25141dc84cf0b3d0f4e17983bd95fa4312179c0e1003e0bcc81583bd05e6038402283d287370e6c17343d3804246dc839824507a50fa618581fe87a71f6c29a43bd85e646021d5c03516550bce17980450755081e13882070f6e1ffa1d5c3ab076f110c29a43aba2fe14b4078917e86f32bf480d437796da0152198c2cd01590bce0708045030a0b7e00f82c9a3522bf4814426f80620fac30083b6841b180c018817e81c30114070826f0f2608341798ca721b902ae1a880aa858f17fc551426f81c20114106826f00fa15e2155c26100a909be56c90b8841b038447b869e81c30114070826f0f260aac86b820d08d6439a106c3ad0f262b1412290e92176083480642ab808a09bc3c980e1058e011415586e308ee1fe440891e323420eb40a181af23f2180c55792fc858f1e4c16391ab048a0eb456286e309de40840a19042858f47748cd83ad158a050c8f742ab88d647b2137c0e1008a11d413782ab058e091403e847e858f01f423590d88557435412281e5201509be23a80e1008a09bc13dc07d02d509be86a83ad158a091485c90e10362402a122c3ad18c5090630092f6831f09c41cf417383d2467462b91f082b70eb456240e1808a05ac052c07d00f22f72051c3ad210a2b14843404b85960d32022c1d7008a44ec05180a503ae012c022910e814b155c5f5895f014a0122051c1d70145018e1578071096e19cc0a680630661028e022804b0146056c88740a38092012c02280a303ae4164849802100e60ebc0a183bd08d6447488f819d2235028e0259104808b028c0228beb12be155c0ad80a58642136c12480e1014a063a0adcbeb084a155c19084db038a1f1413b40ed97d61f7c0528248819b07948094045808a124488240a38092028c022849121ed02b60b281f30249028e024804520ae03340518045015a44141bb9110815b0ebc88280ad222e2324257911302ea404a066c0450146033488580a3033e14945008033089e0084076815b045207dc3f69247092a13341e884810961056e022911081db011412c9112819b01ac88540a38092028a059c2cb09ae2ada051c04520ae0124022802102d601cc84840498aae0c8426d82490836178c1b8871c808b058c02580ed0166028c0668241008a0b2c26b90151102)) (q (ReplayFast.packedGroup 6 0x1b4c36c810d217a42fc84c82e10452195c30842bb853a043485e81d3213106c607d8119053a0b2c0d8829d07fa05ac177812500fa4a540a98117035e00c43d690031602427a0d8c2cb036103ee14e80fb0596043485a40fb82320a740d8816b07fa01dc03e815301f6045c0d740fb89d617041d6801302de0acc2a480fb15ae0ba482541b180f605020c7c115035d04660c7829d07fa0bbc2b9811902a5063e14e81b105960b5489990c1031e408a0d8c29d05760e5c0d842bb85760a72159c11d05650aee177929510264814136825306162d7480d816922590ace213848108f20f3a0d8d0c121e640440d890a2854b1d24152429d821a42a2149c6e321510a3601685f90cda0aec15984c511e62fe2079c5ff01e50a06303829c82e7044c0b94263870e1b5211ec30505fd07fe0898796839b16941bf41af8ce229c20d4c11313e5017e149805e829f125c202400583de001209cc5fb0519034e08a8138810f034c1fe814f2256021c237807d02f7031418a8c4b2031021e2de87f322f60b3c0b282a922f21ddc04380a2829f034c1fe814f08de14c40d48687086605ea0d4c1a90cda17dc189853100fa1804019817b0866072c05184c118360bc20d4c3130a6206a418b912883530c4c29881ff062e45da0bdc07d0385053e3008033022e053c336808714d6028e27080a2829f16f43f986010066053c0bd9128829f06bc0a784e1014614f408b81a907d206420a7c6010066053a0d7c5bd0fe61804019917702f70b3c1b684cd029f072c1ea8ae908a60f9c53280588233045c57e40d381a6043485640bf80fa02fa084c14322c103ee1f283e70159034e30083fd01a611bc03e80fb214e42cc84b83130a620c5c85884eb07521704857838d200903ee8b2915306261d3a069c11701f613ac338832f0b8229c425385250a9212fc05683e515ae10cc23c80d3187a070a07dc10d214e42cc84b90b1059e0db40b284cd05521ddc85740c98636031205fc5310385021e08b8086815b016408b853d094a161c42540878a7a3332034c5cd0dc100de01b80450087001489c40378026001402280370226076403480870592054484d80432285021e022811303b201a42968005160644da034c005227500de002912c80230ec408a825a800b001406180ac800b02fc00880452372001401b804b8226021a01bc0050226012c05f80ad006e004402282490642136c12a826d03da01dc8448029034a1e2c4f98b5f0a86036c06a8569015240fc213848102b201a2002c0c9022a001402283ab03b103260088037017e470a002c0bf015a00440258045000a0454064808703b103268d6807d052a20443fc87ed035e04542c68673006629c48458afd0705001605f80ad006e0044025804523c60eb401980c903b22b4c1248b3502f609548448077000903268f183ad00fa0a543f687f9102206bc8fc8151165605ec8fa87a1211102fe5ca80ad806e29a402580ad017e008400f83b1017341a42e2901a815b00dc8c0403ba0d6171480e4037806e011401d80c9017201f41658a8b015a0a52064c037008a00ec06484d7166602e2064c037008a00ec05c80fb0452032401b917d02a2462207dc0b9006e004402588850026010c8c881512349032626c8b632592222205cc3b90596074c0228011237100de05c80c3006d02e605c8b750172032405c804b002246b42c68afd20ea40b403b82950fda1e848e640c9808a032205cc0370022011405c91a902122b640ec40b9802201148dc804b0b1a2bf483880b920510326235888300fa076201bc04b008a02fc00d8037007e45fa05fc045017e11ac44181d900fa45fa05fc011230502e6022888303b201d41db4037991e45f2008c0110172032401b8071002e232408a8331239100de05c80370022011405f8a8b248e2c7c01d40bf8172032401b80110096011401d800100e2005c464852d002602fc5458601039903260088045007609ec01b40c3859602b205cc0b914d2004205cc0370022011405c8b67007502e60088037008a02e401d40bf808646ca05cd17d0c0202e42b9801f04de406a05cc01317e5010e26c888911762184219931b241602fa01bc0110096011401b83b910de01c400b88c9237e46f41548623018604644058221205202e402191a8817301c4300876507d603ea01bc011008a21bc1dc8011002e01c40228037119219dc7c48f85237e13541668a87253e491c59683bb18e6125423285050882199201dc11303b100de00b8ac523510046008803709b609b4156920b15b9004601b824904aa136c136804b0172032412484db0642096c2f9814f03c600ec1a583490e3e150c008414f804a00bc11e8159029e019c1f783ed01aa062c0c981a9164d053e012823d0c9d02e601b824904aa136c136804b008a02e4064c569203502e633580c909b645f412d85f122fe17dc136843904c5028e30084e707ad00de02580a30036011401b814f0762487400f8021000202e4814901b08be40c42dd814ba476052a0a7c01f004241cc140902a81730ec421b85c520de18041f58a5b0171028e02281d90096053c1e983ab0762096c05143d3806e01140ec827b236d053e02281d904f60fec0a7804507f20eb456282cb07a5053e0258037008a2bf40a791dc87f701141fd81e5203d0fee0228afd231900de02281d9006e) (q (ReplayFast.packedGroup 6 0x6c16780ab0e920a1c0b5830b04a2094c1368285064a09dc060836f06e230aa055c2cf001e0abc00d80ab016a440c03c834d028613343bb91788157003c157800d02da111c22680ab2206154c1fb884b0b160f1402c84e1094902ae03c817a80ff45c4167813122e6012c0ec80790155010e056807f00860334861909902a7429c1d68153218202c63018671032e02c2066c0ad00fe0334890811501620c5c89940cd815a01fc8a98317091a462453480cd02de154c88240cd80f20ed4342901a815b01fc02180ad019a03ee2489096819b03348a240a580f20c4c05240cda24604541388ba105961fd47908aa901620c4c8a190f904761f62056c11500fe010c05690d3192200c406682e1055a0bbc924920b0162175c1ef9010819b02c485882cf08b2059418982a9211a03ec85740b18c0613ac338816f0c26129c2a28411079e2ed402e40ad80fe02b4058807f02c20a9401881af019a43f20d7c07906260d7c052838b04fe458a0b0cc91006206c41f082710f7d02c603f8043016102b62a98c9125722a641e4844d094a12fc05640b1a2ca2e843fb923b0b764764058911901f7154c04d40b18596121c342838c80ff0454046807f01f602c4897905f213a449c039827103d902c604680b1011a01fc1d6816121560b2c0b489172015058604680fb05de05ac94a80731742419203fc08d00fe44bc84e810f853a449a03fc08d00fe02c68aa90b904e202c418b919e816302348aa81af00620e7c80f407f8102010c04683b305be02c48558ed51da243941658165050e05ac0928313062201fc11182ea8163023402183b305be02c40d7803102d601e40ec82b306fd02c605881d905a600c40878161053a45c20b0c2cf02630db41cb8165099a0aa408cc77722dd043e8b98537207902c603c824501620c4c052835f22e102c68b983b5207902962058b5c8087045402187c1098a11f2021c1150086012c0ec80a5011a02c407d82950ff204640989158815702c414a87f9023202ac266810e823344bc5d09126821f0a54408813122e245543bb8a9322dd03ee8388021227102c68558005213902ae1a680ab22e20b3c8aa4043811a018c0219158815700148a682710ac5023608780ab0162046404680fb04620cbc1828161003a0b2482b41618592404a087c10f023102ae0b083fd0232043c07d801b064e0acc055416187fa02c408c810f011a03ec159801b02c202ae13280aa82c30ff418a81d90592077a08cc11515fa04620a3d1230042418a099c68d042504660998119026603ec0a38161231244140db81c1a036000c182915316de00046688a8482c304cc0b080f5057505860a380fb06960b241974147809602c2099c0b101f60c9c0ef80050836450a058c1c10162043e018818e81630ff40e086030ce213ac07d839b021e08c408a882302c20ba40b781470a2212fc2af85f915ae173405886271681043e1cd83fd0382180c33884eb01f6006c08a882302de130c25f83a9028e14445eb85f915ae17342d480b10dae189c1198211021e04cc5a481c109d619c4301811502de208c1fe83a917ae16a436b82bf01f6000413d8305024e0d2a1d4c1c101f60ba4197849106090e6e07d831501f61f840e086030ce213ac1fe811502c205bc0ef82e90abe16a436b82bf072d0e368a28383803e40d2174c1150ce213ac41184bf02de03ec00d83fd075a06942a480ad05660ba4054848915ad0ace27581150c060aca1bfc1a5022a06bc1d682e906b602a456b82610ead0d2e809801d20ad0d26166812516760592197d2e7202d0c9e896801f2035077e50f91228383312c0ef81c1023303ec8548231216a04648684231a096007480441df81f60c9c01881c103be08c484d4327838203ec18ad009003e426a0e0c31503820c6e8c4831785aa0e5a18ac1c122a50c16962901a838312440e041398cda131409c42ffa066007483c42bb979a0a1a0e0c1c122c909ee81a801d20f5070662581c083bf0eb40ef41c18382458c07d8001059e049c80b80fb003a418c87e81a504ca0d4440e41e786260a0a0e0c0fb03820a7413d9135226610fc13881e7150909ee14e827a854b0eb400c429d85960e5a0e0c0fb038244b413dc48d003e29a41bc41c181f6448c1d6801f004206c40e0907b206a077e08a8b128383006c1fe82d303b206dc1898531087e22720d8c031143d049e0db83130a62298a08cc265059a294a07dc119021a03ec1fe848d024e05ac03b807d2092423c602826509d6180c159835a824f124414e4119821a42d4086829d01f605ac03b82ef05960f7c6468a5281ef0ac407b40fb853a03ec1fe804b04f6070207dc0fb024e046408690c12186426414e815385de4a5416a836d02d20f2c26690070b8242f20a0c2d50281046607d829d07fa043408c85e90c02054c85190a50e920b343368327055a0db43b988bf099a1ac436c828702ca0c4c15181d90d36045c39184ab0a4a31b20a9c29d073611cc8774119821a03ec84d82ef053a0ff4165816b0ae605a40b2807702a60a8c08b8afd1fee13143d940fb853a03ec301860102320bbc94a810d218242f45759098823303ec3018601053a043408c8ca70362428c85090a5059a0a920d8d2950fde0a7411481f905522d948794119a1de427c0ef90ec81f70a7408c84eb0ce203ec0d882bb057e) (ReplayFast.packedGroup 6 0x9c09381292066434411386e3004904a6019800507fa009c094822716ca1fe492386e3088a434a09dc08502760ff40138127075a05ac03e807702a6076209dc3fd004e04640428127000a0eb409d816d044e2d943fc9247052a01f403b83e3088a2cd483d416d810a001408c83fd004e2efc81a41298252402209dc085059a0ff40138119024e08bc0b48005206a14ac6538419252a30e2093c001003e049c819408587fa009c0ef811922c602140068013006642a403d813a810b021408c800f02da09d4087416d87fa009c0ef811902b64584154860107fa05fc17783e30fde2a7412441618a56010a0a9cb3520f1052e2968770810b0ff401381df010a179c0198292810b0ff4013822f03be04642f38ca70fde052c831808522bd052e1fe83ad166a07640a1c07d198d050615490308233003c08c913a804b0b2c3fc821904da009208cc0b103ca0462098c43f06b1046600783fd004e40aa066c131019a2aac08c413b859e136417888bd124104c60668027011e4432097cc572586134a094c07b024f0cc40b5411980620eb43d180cd011e0762013c08f0222033408c81d9001e443c09490570156009c88c9113083a1a52013d111075a04bc0138603222e04c4848814b024d04c621f83a32225009e01392fd0692445a097c1290156415c1d68071222609f420e8407087e4242094c031075a2c4c038821282331f8c1f14111819a03f604790fc819b03348bf81110c3a03f40668119075a180c97e91c102520c4c16584bb0542133440585c124160b9c8dc41198222187406680fd237e046489c8027069246fa094c12922710466166800523820c4c25d8fb7099a202c2e0920b079646e2088c0cd22b103f6066800f236d033607e80cd001e0eb48c0811104fa01c48c2852d00fa33741098b46822303f40079181006244b48a9826f230608a40bf82ad0c06482c14540fd822203f406683ad04fa04641d6827d00e204a60138354824f0a0c5a6830b05460944129823703750466038852d00fa457c66e82131685044607e826f0a5a00c40bf8603021e14b403e806105b603142108cdd0ade1f24923846302ee125427e8599022205540c3411185c648ec7cb913d239e188c2cf410f8ee2458a07ec00f01cb12448ad40cd81ca0334296802700fa00c41d68185219a337420e8133209503ee32b883281cb0334007915b0fc6003c864800f2386003c13881e12389033600780cd197e03945fa90b481cb03941068bf5215243440f390d281cb003c8e590c92302456c03e82cb024d033600780cd000a44ec0c2909a819b02c42968bf5215102c6007915a80871074559400f801e00cc0c78042815701f4236409d85aa0db2021c00f00660eb403f8042812b08b405d408785de4a5416a8b6304360f72035c2ed0221010e021806b010e312c8968043230a41a40ba901a80d7454c021c00f00660eb403f80950086027403582cb015645340b48c4b2075027604a800f006602c42278a01033e239c2a288a901ca1214218809d119902c60218095059602ac8f881d3229902ae0078033075a312c2dc82cb09f205ac03b906102d2400204ac04322c5021e0078033075a16e2021c47301620bbc171880d0156010c4098c4b059e01ac30381df010e025489386b51526133408c40438c02003c01983ad0ce617d402180fc8183417403b9138815711cc05540b5859e059446d832a81630eb4007803300fd02ae16780ab050e0c2c129916522ba02b68af826d074902ae239867322ba0b3c19c828710860c2c128825304aa09b48af86570276249431f40a3822a0a32035c06b001d02563a4917280ff045492b406385960d1a021ca5b0145003e03f80ab00c6010c007908f09224232031c043216a010c031831308b2124485840638086018c869400f80fe003c2a983f7022e16dc4548a9904261134655884a8087010c03f80ab001e025488b91632312045c2db8b4b0596084c17f81eb20f10256056874900fe02ac16e8043012a454c8828271150a22a43fa843304f102563a4807f015603d418b807f0156018c00790fd22be0fdc05a88a9101e04bc04a8db30e4a4582056c04300fe02ac031800f223245948ed81170b6e2d2c16a821304f607ac83d404380fe010c055c3ad01610296127825106c604a41a2404385ba018c03f800f014a02ac8c4915314de06dc13880430b1e1fac0e08433099a00c495c841107a215140ee40ab862602ac0df916281571d241898163036e03d43c285252572113404a81cf185502968b291db23160b540218c0b189609ea031c07f00c61544157837b25722c7403884b708620f1c2c1808a811b12448bf407f811a45fc248808d22b1010e03c8140804b1fb440881f7049a0a82007c043001e009403f9099011a42e41578153218501fe02180250fe60c6c8a9402580fe03ec248802500fe010c3f990b1059e02941b68165050e13341548313015602d484640ab801e00341ea81cb14d62ba4226866d04e6076c84a40a5801e0abc859402580fe010c3f9808d21c60b3c8558169004a402a03fc04300fe124400780ab0fe6003400d80ad22520eb4052845902d60c2c03990f520b609441ab83f6815b0abc89540ab811a043a03fc29d00861fcc007800d0036023416e807f015610b4039807920ce44041c98553016a138451d84a48157)))) (q (q (ReplayFast.packedGroup 6 0x5ac06281b7063e019404480c6817f002c8c5808f220a14bc43f90b4811f42d4047882722f901ae00580f70bda01c42fc801d024e01ac8c0401d84ca26c4595801d049e0d1405f80f0824f03dc038800b005a049c647849120d246148c5816103b9049e07b85f90922049a05bc2a3041202da090d18b230a0e648c340f7842603da081c6af22fd03de07b80fb805a0d548c040f7805a03ec00580f703e605d4091810281ef048409180f682430ff409181dc8207406c8c5906922fe08e48c240fb818a048c8348305024242d207bd17f060a2dd48be407f8a1e23a403f40f184ca0d6c0cd810b049d02ae191926c80ff1e9c03f4095a572104c54c87890b921172046c3750326062c3a9812880ff078c120824e803b00b41c8838f056e09a452c400b803a075c00e800f011a45f4016809500fe0234078801d022a0bbc02585f9001e0ec48d7906f235a02ac20e800b204e09f407d90c481e30074046800f2351025613289b1049e0c2c13682ef11c602ea046c01d0ce60454025808d012a441403e81c4812b023400e804b0ce600b41778813012a09944d8824f061609b414f8b4f017501fe00e800f01e245f4078801d0096003c8d4910b01ee01fc16490c481ef007400780f104260ec407b88cb025d03c6091801d0096084c339811522fe02ac0e2407f94b6012c10988e9036619cc08a83b1005a487403f80d302e2060c12f8103042102560558039822a071200ec01d006312448c0401d892203c401c801d006201c42fc8afd024d00c607880390426124485a827102de460c0ed8095086600c480d416f892241a403980f10fc60c140b5403981e21244016803900e2323c2fc80cd22fe406c85a9183045a031405d826d0dc62c5c182403981e20334248802d04260c1401c8c8f03e605448c4910522fe2e742f34039892203c401c80cd024f406c85a8127230500e606680f704260c148bf8213007103c6248917d02de12448be80f1216a083c2f680710bf209f415691830ba221ea107c213041b41a48c28b47041903c68be80f1041e14b413282492209083e8be843b00f646145a3840683e70eb412241dda2fa05be44a917e80d740ac0b791c2807305ac1fe81f30435007624e83ad140200740198cad089e04cc03540318062127495c84110a7e077421880390571040e11e8246803b0ebc13e84af0205002e00e800a825f43148d491af236641bc20e812e8207044c081420d80ee0832081c8e90f4e040a07bc8e901ee08d40f1837683070ac4137820f0306091a137c25f14ba1e545aa423584be08d45cc426b8e922cba12cc31d072a056402a424d861604fa122c03313990906129825f04770c7402a4239803a10220bac00f02e908de007841e81e719a40794133805604ca012c1ef004904461fe811080ff0ec403f41ff805207fa07bc23901ed07a608981e88467160c21840698b9201a2118d123045712448964227863217820a1c1430189086e03b904a843310ec03d845705ea10820e2c1fd05ea10a20ccc6e70cda1a645a98730809301245f5842512be155c2818321038a1d140cc40f981f2001a009c013055d083621c840683db00a40ff82bd0f6507ae03b834081a719b426280d283cf0634472884a83c320ac41240e7803e01cc12c80e683b746140de9182839f01048a340e781ce235a0e6c6b5117e0ab20e5c01f205106ee5379188832f01f412040b3816645220bdc1c90ab105b640b816c82ef01d453941758066113c0cf81cd0ab905be165819482db169c2ac41298b021562060c185032d02fe068819a80c714c4214404789ba2dfa020c0b3022a02cc0238041225a05ec89c84390002448c16583f50375010602380b3022a018c89c912d000205dc02084012135010621c801b0762487480a912305960314092929f00821f92031c115225a45141d88063213602fc0e1800721f21494189913f073245040ce913d0126448a05fc44302dd018e00d83b1243a12440ef40478166011c025912d21f205ec89c807d0c662a2c891404780c60ff421c9145008e02fc0ec404780c6072c0598117008e05d484d40478166045c0b18063039645148968f1b08720ff41d8816d018201dc2e2901522460b2c094913d0b8e4504062837302ca049494f830b061e0c44153822b0fca2cd40d281a906fa011c06e80cf14c1072e0318177887205ba031d139016605dc0e1912d228a448c03190f88387045c2a980068383045c2a988a907ee2a6422e85c911ca0e820bbc0b302ee07048a7912f229a0b3422441c1a25a0704239915100c643ea0e0c8a9086605ba0bbd121016644e48959129038243d41898176838322a421987bc837f104c95c8a99112211720ddc439151e1a2455b40b3816644b20d8c1d90a4a038204ec4dd013906be3ac88b6832f02940c7cbe104d6094c1c48322816744ec26b818f227210e459488bb228a43e426d826d0166448a0c7c4d711024a544098593224504a680a8129250a2c020c3c5d30b9615620c2c385078503be03980ee82fb03b4024417b808a448a0bbc4dd081d05d603d840082df44b48a287bd228505b633881c305ea219a0a9c19b019e06a2077c01d01de05f418640f9906e12fc07c413b89ae170a094c7e507b64052093c22d05f9021e19482ac810b0154130824e804f13640434025827600cc042811907fa) (q (ReplayFast.packedGroup 6 0x13d404680c9232e0b2c04a89c0811b0ec48e4405f87620eb402f84f505ba016c04680bf013e479c8d182cb0131027e1d883ad075e03248cb91eb23c20b2c29589c3013e05b491a40c989ae27041659188817f0ec402f82dd075a13d4057c3b1075a0b544e084dd09b211cc8c7408d8762017c02d82dd075a13d4118808d138202bc04284dd09b2463a057c09506620ec41d683af09ba13648ee810d21ad02561d891c9075a135c8d9408d85960b541d883ad075e468c8cb91a721821abc8cf408587620eb459e405f8462025402f83b1002a17cc1d685f1000a021407f923501c6071c16b848b0b61021604a8017010a0b5c0d2836a810b001404a805f076217cc1d685f10046201404680850762005c2f983af0be206ac0c5818d067a02bc2be85590f56169436b408d876217cc1d685f1100a001404a805f002e0ebc18e808c812b016c02f83af0be20f342f985f1075a0ebc1d8820501ae094c3b5832306ce1b3c36b851509e216b465f89a11472192c505405f8046027c02d805f044e02541a8819a812b0ec400b85f3075a17c4142824b00aa0da41b783710129027e01181e304ce02fc128405f875e0ec410285f1079a17cc1d6805f050a092c133805506d20dc404f86d715721f1c3318743084e03244eb8a35141628bc51c89f50e0218d41ae405f84a2142419f833b014e08c41d783b1040a17c402f83cc81930ec41d78cbe80bf0ec400b83af026e017c65f80c8812b025436b81930a2a2f4a06bc2530ed6093c1b082aa819326bc4bc81f1131d02f61898398816308941628934811701e4658403d8082452a009c3af002604cc01e404580160112041c00b008101ce005823080b7002c0028230809700141c14049801644dc00291b4807b0abc038808a805f454c012c02f004a00f4066804b03de012450f860322b2457c039916502a2056c8b0808300b642a2041c2a902a216340f5906280e745641d681ef082a42a40198073166a2ea40ec40738812418a02dca89106206c2025c02f007a0334012804b02a207bc50f915922be457411785e70c4a1b8c831858d2151012e0f7802f007a012406680250c0607bc121915922be457411791650a562fd42f382812152491c05e4049801e04648b6403d804a00bc3018bab075a07bc01e819d009605440248afd143e42a487e80790211012e012802f0c062eac0c281ef0162457c8b290a922c21c9402590fd01fa044c50f810900e6418c19981ed072622b42e58bb5081a212201ec025005e180c5d581ef007a054457e817d2152405c06490fc807b00bc058803d22be45948ae9161152e0e9c07e9016807b00bc0128603175619a40d1807115fa00f402d915f22ba42a4073901680b7287c83190a907260bbc19a90fc807b180c33481a30b9613944628950805f00bc8ac9157007a075c023403d807a455a025c3130a5e078201ec02f004a00f48ac916522ba011c062929f158e19c40e190fd06260e748b087770136131426685250dbe246c60d90a9095e405a01ec02f004a00f48ac8047912a456a01ec03d0386456201ec5ff22ca43f41ce814522c100be012802f22ae00f433783fd03de012c0ec807d007100f60629247109e10e41fe81ef22be456c04182f320c60764124832103d2136a017c02507fa07bc8af915722ca10e459480c503fa456c42784cd076219c4041803d20c6076408b84a7043212b485485c5202e0b0c8ae802f22c20aa40484025a2a6011c02d802522b1016e8b1804722ae031494f805b22b1011e8a9804722c6003c8ad8461055245841518ba309b21dc422c82cf065612b4292830b039a1b6420987470d4606bc4074047a2c60b8c40680d722b6455c0eb804722c9035e06b915681ef418c03990a881e703cc846807320a503ce03a877c81e306942a981e681d7069401487d301a5037e067810115aa0632063c00b225902fe19f889681330ab40929217241608849028c9d04da0f6404c40bd8066080204ac3690d8d021e21c811f05ea07f2015d1832312021c80d401d842617e413282510056025400e408b86f615443398c9f153202f438f823301161c643628b1a803b0e3c1a1801c812b084c03881ad136209940158343067e082c028881c812717ac10940918e4a06e4170404d980245fa017c66d01e612aa00ec391067a2962005c02f001e127c00584910bf2460c8c2801d005e04541d8802d243a024c85a400b8426048c005820d22fd002e09190690016462c00e802f022a003c0168cd7216a01cc474804d0112461c2178509230a441412a80950e4a0cb40b581b70d762f2c0488b80809b23a408a87310099028e0d48395036a290203fc11501f101362628a90803b124403f802f022a003c1d8800b014645f480d80c5253e1e6405f85f9230600742ec8195045a246c182804c817f00b4007917d022a0ec400c80bf041e45fa05fd185230e462c0b88255065a105c208841301be149410181208147028c09c4089801e070203fc02f005a045400783b1259501ae03d807720a100be018802f00e201ac57e800b005a17b490e8491231642d48be80c509ae186c081402f842603ec035808911d21e9c0f1802f00fe002c091918b220a023e09d917c805f00bc57e80cd089e0744075408981f6048c83490b500e6002c0359185011e441405f917d0fc602948c1825504e2) (ReplayFast.packedGroup 6 0xae13280a4805303cc00b4003801601c42f4802915fa2eac854800b21fa405c03c80c502d60194001832f16de022a014c00b03ae00760239156803300741328508802f0cbc0b54015806a005c0d28029003207fc1ca801502e6136c281832103c61e2c0d482b50a86035426580a90bb6109a00ac019072a0a8c0ff84ad006a005c0d2802902260054015858d009e0c6418e80510ba6160c2bd84c901520d6c057818d0ffa095413280550606014c01e4051806a034c01a801903fe00ac027831d063200a4089858d002a0e5415184ad002e069412a826504c2097402a8303056a132c2ed8519030e109c0c680a9019e2cac2f885ed0c5e00f617782e30fde49bc043803c8057005400c81ff006a005c0d2802902261dec03480be802b00641ca81ff006a005c0d28113002a008c5898227013e0c7401580c909960ad402f402b8b9215ec4254019806a005c089802b002a008c589801902b205cc1138099013d00ae01a8017034a00a4089802b02e601a44258559030e1dec095404f802e1e2c0d4857b02f500ae089858d00a2013c1308735012a005c0b1802b0dfa136c19082070f1606a4180815d0a4a150c06d87b317a6038c59584ad0cee19ac2f886d300ae2ce400280610165015e4e989ad0532270201ec0b3039e1f7401e40538b1a040406783f3165617c42f6862e8057044c2c68051009e098439f82670e6a00d40d2802900a6105c05481010056015c3c5818d063a033c02a8b2b02ba17c42f683f30c5d015e39a8017030e0fcc14b8630805700a40d28053082e02a4080801702261634028804f04c21cfc39a8095006a0bbc94a8057030e08bc0958bd308961b44015821d1672328202bc051045e013c130873f04ce1cd404a8035002e0694089878b031a0c740e480cf00aa2cac3ad815d087a25e44bb897f12da260c368809705961a9c042405382261634028804f04c21cfc1338735012a00d400b81a50052014c3c5818d063a072402a830102ba1ecc02b83f300b2160c05480cf165617c42f689710c5e08ba02bc1c909e204040548181090618c43ad822f0da200ac6518125012d014e01a8017034a00a40898053030e04aa029c04f00a2098439f8735012a00d400b851d0af6053c2ac85cd0b56109c1f98b3f0c6208bc64d8ccb02922fda027c035034a00a4089835b00da013a015c0f522a600ac8be4051806a0694014811304ca0d6c0368019009f109c2e98583025500d60d28113009e00d43c5818d25720d9433a4035809e153401a818903aa094a01ac1a9063a044c0d38541009e03b4199801700a6093c12a826504c208c402a8051006a22b41c986bd02ba07fc1ca84c7046e0a8c300808c80a306a418e8113034e014c127826100aa03b4185852500a1014e0d4831d0616044c0d38525009e03b4125819b06b60a24085805500a3096415a82a305de0284090404f822603b41998017034a00a466b88ad009e1af402881a901d2034410b405181b6126c1294017834a00a408982d3002e154c078804f831a037495c401780a61e2c01481a502260b4c02b84c3097e013c06f80a9001e1c0c20b80a704aa1314190826500a245840ef801701ae0aa48a94051809e0694014811305a6015c26184bf01be029c029878b098a0994185870304aa02040288373064d014e01481a502260b4c02b84c3097e013c06f80a9082e029c12a8703098a003c040852504ca019c028800119ba072c0e7405185de1fbc00783b100a2010489b4051919e07ec0a080b8809f015c26284bf098600a416981a50136039c11880f904aa017405480af009e041c0298051072a016415192f30a920c0c3c5830b0cc60e0431882ef005e204c14f80ea80bb015c04d84c301f210d402e84270b9a03ec2f2405d898a12fc0d281130352063419e854900ba098412c812d00dd03ee07d824b035103ee0ea85cd084d03e602b84c301a70d6c0368426813700a4007803505a50266130823a811b0bbc3f78087845e07d2036c19b090a0d6a02bc02905a6039c04c808d034a07fc3bb80d30136013c0548135082e044c33682e506a61ecc18080570b4a003c27b82c700322e7c1518255101e098429284cd0462089c02a834f063a098c0d481b500da021c48980eb0fce1fb490b884f0776100c8c640eb9a1e460a043c777099a19b404080eb010e431c138829b088605e45d38d450582088c43e40eb801e03ac138855a81d7436418f90da80db026c292800f22b242a4036811e81cf0694132881d01260d6c3b1872c81c71ecc5c3839481af457c8b287250c8503262e985cb017f156442540af834a00a4054828f06b5027e0d2802902261e2c0d485ab0ab2174c2bd857d03fe02a4027812a81331ecc0ff830107622cd407581ed25e60cec0a940198226066c0278018811b07b408981a50f660e1419d808c812b0694089836b05ae0bec17b8394804700542e240198046005400c408d8322196c0c540158bda084c00a406d888610fc8b34015802a0eb4033c02f002d017e02a810504c2066a00bc04122490056011805f011a025402d83870be617c400a86cf16a21d6a00ac02300be005400b82f705f60be4036813d011a017c0118095002a0bec17c806d00ce041c1d685ed0be20fc414b862a812b00541d6830706121bb43758876811b0ec41d684f505ba02bc1d882dd075a))) (q (ReplayFast.packedGroup 6 0xe40138003005604940f881d30016001c1fe801705de15cc0ec8025003a0014007802d233100ae001800b000e0ff400b82ef0ae607641709249004a007401c8005001e0b2c8cc802b03ee08a4016d1910b8e464c8ca87b5005d00ae0018027007209540f888630175009e001801705c249241718853004a00743528039000a003c05881f903f608a4111802705960b448cc8f651ec246442e39193232a095c392809107fe1a0428380d8804f005c1709249007207ec12a80030e1e0ab2012c0030016001c1fe801705de15cc0ec801d0ce2011c012803900220ec485a8c11203500965148002803b001c012801d047e462200ec025000e08fc00182cb0016001c1fe801d00fa076403b803907620ab40b2816906e64c6c151830b014601ac6089000804b000c005800707fa007403e81d900ee003c0128027002a420a013c0030596002c00383fd00fa076403b807b0072003c1d882ad02ca05a4141931b05460c2c051904d18223fea012c007003a01dc03d80390006003c1d89197216e0b540b4803a803b05ac00bc0390036001c1fe80030016003c1d88017005a0314061884f216a00742508049002a04c40ec401d800e115c02384dd0ce2462200bc0390006007c00790270096000400383fd00161f8400a806303b1001e001800b006601040018017006e01140198007003a000c0089023013a409200ec007002e00dc001804500660ec401a82ad003a22fc861826b2181007615687d1000e000c00b8037008a00cc13881bb0ea1001e001803707620ab40089217203600d400390b502be460a003c5ff002e000c02280070a8a231403f81c30ce200cc1d88035030a00742118025082200ac21988550f060eea00bd17f000600e400b81552371005e8dd917f000600e40028017095a009c1718853237a47041548802804f131400bc03922fe000c0028033007e19b42fb80272382208c8df84cd002e2b0201fd17f0072000c1df91bc807300cc0418002806700cc01bc491000500ce007917c805f0054835402b8006061402280aa803b000c022800b0181005e1ec82ad24160b8c40682db15521d241668b7b06da195454f401183ca000e001801122b5000e00e8003007e4562009c2a3006d0046008800f22ad0046008867322ca19c400191590872454c3de91628023000c8ac801100ee000c01c91588023000c8ac803900fa004c83140038006005c008855307ee00ac54c84310ba600ca008c011002e031400e906321fa05dc80b40118006075c008804d014a000c0eb8011030a00bc00b804d031e2a9400b8003001e00440df8525009a075c8b2916122be43f405e91528067003c03f805909ee00ca026c011011100960eb87c504c20d1200bc00303ae005c0124027804e0662023c027043100ee013803a807b009c1bc4037804e04fa01ac02704b5001e01380068067009c08e402f804e1cc2011c027004500b6013921c8007000c8ad402b8b9217342a682d88007000c44a9156803b000c8ab4019804e2bf200bc0150031003602d90d28013009c2c64003804e003400185252572104c0cf8433082e42a401791231696405c004824f04da03bc831809322be046c0de915c80130954132829120c5000e007915b002e000c8b28025186e26c48b0830b0012454a001c02701da00bc89180030425005e013801d175600ac5a58016805700745d580f7028e05aa00ec01d004b00bc891401d804e418c00e90fd00ea003c8ad860322c62d2c1978454803b18048ae860322c617bc2cb9165003a02b4129401d8c0617bc2cb916508e2458a006c00f22b6456400685e90c06458c8a980cd004a448c1099063065e01dc22a802722b2003c8ad9163029643f4292809701c200b4647400da2b203340158033006a43f48a9800f22b614b485481b714ee458c0139153001e456c1d6915f003a459400692fc806b00548549017001e456c8af906304722d0c8b28bff052100ae0139153075a009492b9122804f00ac01a8047004e458c08990fd02a2459400e915e804f00d401b802700562b348b082cf09b200f40e6804d05c619ac93784950e0a459201bc035006e4572026c02b09b2009c03883c1095a02d2023c0350fd2455a01ec459004d00de01a802b006e135c01e861722b100f60158b79006f00d40159157006e45948af801d15e100de01a91570c02009c0388037029a2eac61980f522c2059c89187e30426005e07b8016806f00d48ab803702a200d4087802a806f00d401591590a5a2bc201ac21f004e0b2c902826d04060dcc013c035005600f48be8601006e44b48a9807114aa079480d85c1066e0fac0668447004e18a435b9188807b031401584d7006e44b48a98005007a462a01ac035230500de0059152806b454c015803509ae123400580372316031401ed2470c36013201ad17d001644b401a80cd019500d68be800b225a08a415681a12416462410a8c17216900ae08a802981ca4602006c11100fa14b466e82db05c601840bf816b16861f2491d926f001a077c4d880b7049a125200ed153062614bc0179123073245841d68caf15de458a009c01521f9000e001800b22ae457c87e85fb22c217ac56387d7003a004c8b2915306261cac292801908262a6457d8430803b000c005801c800700a42f48bab000600aa014c00b00e22d2c2f48bab0051) (q (ReplayFast.packedGroup 3 0x4c1c6400d803a00840018005001e001c00a801f20f6008c006881911a2470200fc01b0002001c0078015002714bc18982ef018a01843e78813248e0a7c0098494801f001c00a8003001e0094002801f231600f40474025818e000a007c003001644b40018015001e055c85a400f802a003c1de4007800e00a200ac007000600c401b8025230a00548bf80112036006444a8016802b000c0128005231644142958015008641a2012c0730005003e008800e803b006400bc49f0005003e1d780352035001e001802b0072074c005800707fa005c177857303b2009400e800f004e059c0b58077002a42042e3907e804f) (ReplayFast.packedGroup 2 0x1800b0456000c00a800102ae001c00b8005019a00348639029085600240cb4005800e005c00180150002055c0028163003200440ba9008800f001c0078003002a000456c400d802a001c0a18001803600040018005000e003c00a800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39467 : (runProg 6 (evenMask 217) (s39467,get4 s39467 0) p39467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h3 h9 h11 h34 h50 h51 h53 h55 h57 h69 h74 h75 h83 h85 h89 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s39467 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,Z6729,(R u1 Z4 1)⟩,⟨Z922,Z4617,Z922,Z922⟩,⟨Z1886,Z5205,Z1886,Z1886⟩,⟨(R u113 Z2604 113),Z5788,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3760,Z7006,Z247⟩,⟨(R u32 Z1219 32),Z4843,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),Z5334,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z5996,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z383,Z4003,(R Z7421 u83 83),Z383⟩,⟨(R u96 Z1451 96),Z4971,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),Z5473,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3109,Z6320,Z3109,Z3109⟩⟩,⟨⟨Z648,Z4311,(R (R (R Z7690 u34 34) u89 89) u98 98),Z648⟩,⟨(R u32 Z1635 32),Z5071,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2378 112),Z5666,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3325,(R (R Z6535 u34 34) u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R Z6832 u89 89),(R u1 Z41 1)⟩,⟨Z989,Z4679,Z989,Z989⟩,⟨(R Z1950 u34 34),Z5248,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2671,Z5815,Z2671,Z2671⟩⟩,⟨⟨Z291,Z3813,Z7092,Z291⟩,⟨(R (R Z1280 u9 9) u57 57),Z4905,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2125,Z5357,Z2125,Z2125⟩,⟨Z2997,(R (R Z6062 u34 34) u98 98),Z2997,Z2997⟩⟩,⟨⟨(R u74 Z492 74),Z4084,(R (R Z7490 u83 83) u89 89),(R u74 Z492 74)⟩,⟨(R u85 Z1512 85),Z4995,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2286 112),Z5531,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3157 u117 117),Z6372,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z695,Z4404,(R Z7712 u89 89),Z695⟩,⟨(R u96 Z1657 96),Z5097,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2410 48),Z5696,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3384,(R (R Z6560 u34 34) u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z157,Z3654,(R Z6864 u118 118),Z157⟩,⟨(R Z1037 u83 83),Z4713,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u55 Z1994 55),Z5268,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R (R Z2757 u50 50) u53 53),Z5853,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z315,Z3853,(R Z7126 u89 89),Z315⟩,⟨Z1362,Z4929,Z1362,Z1362⟩,⟨Z2168,Z5377,Z2168,Z2168⟩,⟨Z3038,(R Z6126 u89 89),Z3038,Z3038⟩⟩,⟨⟨(R u74 Z511 74),Z4187,(R (R Z7528 u34 34) u98 98),(R u74 Z511 74)⟩,⟨(R u96 Z1549 96),Z5019,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2330,Z5562,Z2330,Z2330⟩,⟨Z3207,(R Z6420 u83 83),Z3207,Z3207⟩⟩,⟨⟨(R u11 Z742 11),Z4492,(R (R Z7747 u34 34) u98 98),(R u11 Z742 11)⟩,⟨Z1798,Z5143,Z1798,Z1798⟩,⟨(R u48 Z2465 48),Z5721,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3436,Z6604,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z185,Z3699,Z6957,Z185⟩,⟨(R u85 Z1124 85),Z4760,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2030,Z5298,Z2030,Z2030⟩,⟨(R (R Z2888 u118 118) u119 119),Z5872,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z346,Z3871,Z7149,Z346⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z4945,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z2217,Z5403,Z2217,Z2217⟩,⟨Z3075,Z6158,Z3075,Z3075⟩⟩,⟨⟨(R Z616 u75 75),Z4239,(R (R (R Z7594 u34 34) u83 83) u98 98),(R Z616 u75 75)⟩,⟨(R u96 Z1599 96),Z5053,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2346,Z5603,Z2346,Z2346⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6497 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4567,Z7774,(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1841 u34 34),Z5186,(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨(R u112 Z2484 112),Z5752,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3465,Z6670,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3553,(R (R Z6738 u34 34) u98 98),(R u1 Z14 1)⟩,⟨Z927,Z4631,Z927,Z927⟩,⟨(R Z1896 u53 53),Z5217,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨Z2645,Z5794,Z2645,Z2645⟩⟩,⟨⟨Z260,Z3764,Z7016,Z260⟩,⟨(R u96 Z1235 96),Z4862,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),Z5340,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2982,(R Z6012 u118 118),Z2982,Z2982⟩⟩,⟨⟨Z400,Z4035,(R Z7442 u89 89),Z400⟩,⟨(R u96 Z1458 96),Z4975,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),Z5501,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6340,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z660,Z4335,(R (R (R Z7695 u34 34) u89 89) u98 98),Z660⟩,⟨(R u96 Z1645 96),Z5075,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2388 112),Z5671,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3331,(R (R Z6539 u34 34) u98 98),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3617,(R (R Z6840 u34 34) u98 98),(R u74 (R u65 Z66 65) 74)⟩,⟨Z993,Z4692,Z993,Z993⟩,⟨(R Z1972 u98 98),Z5255,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2675,Z5825,Z2675,Z2675⟩⟩,⟨⟨(R Z295 u69 69),Z3821,(R (R (R Z7097 u34 34) u83 83) u98 98),(R Z295 u69 69)⟩,⟨Z1316,Z4911,Z1316,Z1316⟩,⟨Z2134,Z5362,Z2134,Z2134⟩,⟨Z3006,Z6074,Z3006,Z3006⟩⟩,⟨⟨(R u74 Z499 74),Z4100,(R Z7499 u83 83),(R u74 Z499 74)⟩,⟨(R u32 Z1521 32),Z5000,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2308,Z5542,Z2308,Z2308⟩,⟨Z3167,Z6392,Z3167,Z3167⟩⟩,⟨⟨(R u74 Z704 74),Z4419,(R (R Z7733 u34 34) u98 98),(R u74 Z704 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5122,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2430 112),Z5702,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3392,(R (R Z6568 u34 34) u98 98),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z161,Z3663,(R Z6890 u89 89),Z161⟩,⟨Z1041,Z4719,Z1041,Z1041⟩,⟨Z2007,Z5272,Z2007,Z2007⟩,⟨(R u55 Z2797 55),Z5858,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R Z322 u3 3),Z3858,(R (R Z7130 u34 34) u98 98),(R Z322 u3 3)⟩,⟨(R u11 Z1372 11),Z4933,(R u11 Z1372 11),(R u11 Z1372 11)⟩,⟨(R u74 Z2181 74),Z5381,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3044,(R (R Z6131 u34 34) u98 98),Z3044,Z3044⟩⟩,⟨⟨(R u11 Z531 11),Z4199,Z7532,(R u11 Z531 11)⟩,⟨(R u96 Z1559 96),Z5029,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2334,Z5573,Z2334,Z2334⟩,⟨(R u55 Z3222 55),(R (R Z6430 u83 83) u118 118),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z765,Z4507,(R (R Z7752 u34 34) u98 98),Z765⟩,⟨Z1809,Z5147,Z1809,Z1809⟩,⟨(R u112 Z2472 112),Z5733,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3445,Z6620,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z189,Z3706,(R (R (R Z6982 u34 34) u89 89) u98 98),Z189⟩,⟨Z1138,Z4773,Z1138,Z1138⟩,⟨(R u48 Z2039 48),Z5305,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2921 113),(R Z5934 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z350 u69 69),Z3875,Z7155,(R Z350 u69 69)⟩,⟨(R u32 Z1420 32),Z4949,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2227,Z5409,Z2227,Z2227⟩,⟨Z3081,Z6168,Z3081,Z3081⟩⟩,⟨⟨Z622,Z4251,(R Z7598 u83 83),Z622⟩,⟨(R u96 Z1603 96),Z5058,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2350 48),Z5621,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6502 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4583,(R Z7790 u118 118),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1853,Z5192,Z1853,Z1853⟩,⟨(R u113 Z2506 113),Z5764,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3491,(R Z6684 u118 118),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,Z6746,(R u65 Z23 65)⟩,⟨(R Z933 u81 81),Z4647,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5225,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2650 u50 50) u51 51),Z5805,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z265,Z3771,(R (R Z7072 u34 34) u98 98),Z265⟩,⟨(R u96 Z1242 96),Z4879,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5346,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2989,Z6030,Z2989,Z2989⟩⟩,⟨⟨Z405,Z4059,(R (R Z7447 u34 34) u98 98),Z405⟩,⟨Z1479,Z4979,Z1479,Z1479⟩,⟨(R u112 Z2269 112),Z5506,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3141,(R Z6350 u83 83),Z3141,Z3141⟩⟩,⟨⟨(R Z669 u69 69),Z4355,(R Z7699 u89 89),(R Z669 u69 69)⟩,⟨(R u96 Z1649 96),Z5080,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2402 48),Z5681,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3339,(R (R Z6543 u34 34) u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R (R Z6845 u34 34) u98 98),(R u65 Z118 65)⟩,⟨Z1014,Z4699,Z1014,Z1014⟩,⟨(R (R Z1976 u98 98) u118 118),Z5260,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2679,Z5833,Z2679,Z2679⟩⟩,⟨⟨Z299,Z3827,(R Z7105 u83 83),Z299⟩,⟨(R u74 Z1347 74),Z4921,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2142,Z5367,Z2142,Z2142⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6082 u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z503 74),Z4119,(R (R Z7517 u89 89) u118 118),(R u74 Z503 74)⟩,⟨(R u32 Z1531 32),Z5006,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2315,Z5546,Z2315,Z2315⟩,⟨Z3181,(R (R Z6408 u83 83) u89 89),Z3181,Z3181⟩⟩,⟨⟨(R u74 Z715 74),Z4455,(R (R Z7738 u34 34) u98 98),(R u74 Z715 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5132,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2434 112),Z5706,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3397,Z6580,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z173,Z3670,Z6899,Z173⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4731,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2018,Z5280,Z2018,Z2018⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z5862,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z332,Z3862,(R (R Z7135 u34 34) u98 98),Z332⟩,⟨(R u11 Z1377 11),Z4937,(R u11 Z1377 11),(R u11 Z1377 11)⟩,⟨(R u11 Z2193 11),Z5389,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3048,Z6137,Z3048,Z3048⟩⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z4212,Z7566,(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u32 Z1573 32),Z5033,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2338,Z5582,Z2338,Z2338⟩,⟨Z3234,(R Z6442 u83 83),Z3234,Z3234⟩⟩,⟨⟨(R Z773 u75 75),Z4531,(R (R Z7758 u34 34) u98 98),(R Z773 u75 75)⟩,⟨Z1813,Z5156,Z1813,Z1813⟩,⟨(R u112 Z2476 112),Z5742,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3451,(R Z6636 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z193,Z3715,(R (R Z6993 u34 34) u98 98),Z193⟩,⟨(R u55 Z1167 55),Z4779,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u48 Z2047 48),Z5309,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2933 113),Z5954,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z359,Z3879,(R Z7166 u118 118),Z359⟩,⟨(R u32 Z1430 32),Z4956,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2237 u75 75),Z5417,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3094,(R Z6300 u83 83),Z3094,Z3094⟩⟩,⟨⟨Z633,Z4280,(R Z7610 u83 83),Z633⟩,⟨(R u96 Z1607 96),Z5063,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),Z5649,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3317,(R Z6512 u89 89),Z3317,Z3317⟩⟩,⟨⟨Z894,Z4599,Z7806,Z894⟩,⟨(R Z1865 u98 98),Z5196,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2513 113),Z5775,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3498,Z6708,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3566,(R Z6817 u83 83),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z958 u51 51),Z4667,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1927,Z5236,Z1927,Z1927⟩,⟨Z2665,Z5811,Z2665,Z2665⟩⟩,⟨⟨Z287,Z3794,(R Z7084 u89 89),Z287⟩,⟨Z1255,Z4900,Z1255,Z1255⟩,⟨Z2115,Z5353,Z2115,Z2115⟩,⟨Z2993,Z6046,Z2993,Z2993⟩⟩,⟨⟨(R u74 Z486 74),Z4072,(R (R Z7452 u34 34) u98 98),(R u74 Z486 74)⟩,⟨(R u85 Z1500 85),Z4991,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2279 112),Z5513,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3152 u117 117),(R (R Z6362 u34 34) u98 98),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z680,Z4383,(R Z7704 u89 89),Z680⟩,⟨(R u96 Z1653 96),Z5086,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2406 48),Z5692,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3357,(R (R Z6548 u34 34) u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z152,Z3649,Z6860,Z152⟩,⟨Z1030,Z4708,Z1030,Z1030⟩,⟨(R u55 Z1989 55),Z5264,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2750,Z5837,Z2750,Z2750⟩⟩,⟨⟨Z308,Z3831,(R Z7120 u89 89),Z308⟩,⟨Z1351,Z4925,Z1351,Z1351⟩,⟨(R (R Z2161 u10 10) u34 34),Z5373,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,⟨Z3031,Z6096,Z3031,Z3031⟩⟩,⟨⟨(R u74 Z507 74),Z4167,(R (R Z7523 u34 34) u98 98),(R u74 Z507 74)⟩,⟨(R u32 Z1535 32),Z5015,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2326,Z5554,Z2326,Z2326⟩,⟨Z3191,(R (R (R Z6412 u34 34) u83 83) u98 98),Z3191,Z3191⟩⟩,⟨⟨(R u11 Z736 11),Z4483,(R (R Z7742 u34 34) u98 98),(R u11 Z736 11)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5138,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2457 48),Z5712,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3428,Z6596,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z177,Z3680,Z6939,Z177⟩,⟨Z1114,Z4745,Z1114,Z1114⟩,⟨(R Z2026 u119 119),Z5288,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u55 Z2843 55),Z5868,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z336,Z3867,Z7139,Z336⟩,⟨(R (R Z1408 u83 83) u89 89),Z4941,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u11 Z2205 11),Z5394,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3052,Z6144,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z605 74),Z4227,(R (R (R Z7589 u34 34) u83 83) u98 98),(R u74 Z605 74)⟩,⟨(R u32 Z1578 32),Z5042,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2342,Z5586,Z2342,Z2342⟩,⟨Z3260,(R (R (R Z6493 u34 34) u89 89) u98 98),Z3260,Z3260⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4539,(R (R Z7767 u34 34) u98 98),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1818,Z5179,Z1818,Z1818⟩,⟨(R u112 Z2480 112),Z5746,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3456,Z6652,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3737,(R (R Z6999 u34 34) u98 98),(R u1 Z205 1)⟩,⟨(R u32 Z1210 32),Z4793,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2058 112),Z5327,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,(R Z5978 u83 83),Z2958,Z2958⟩⟩,⟨⟨Z377,Z3886,(R (R Z7401 u34 34) u98 98),Z377⟩,⟨(R u96 Z1444 96),Z4967,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2241 u75 75),Z5463,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3103,(R (R Z6312 u34 34) u98 98),Z3103,Z3103⟩⟩,⟨⟨(R Z643 u9 9),Z4296,(R Z7631 u83 83),(R Z643 u9 9)⟩,⟨(R u32 Z1628 32),Z5067,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2364 48),Z5658,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3321,(R Z6528 u89 89),Z3321,Z3321⟩⟩,⟨⟨(R Z907 u50 50),Z4607,Z7821,(R Z907 u50 50)⟩,⟨Z1869,Z5200,Z1869,Z1869⟩,⟨(R u113 Z2552 113),Z5780,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3505,(R (R Z6721 u34 34) u98 98),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3530,Z6734,(R u1 Z6 1)⟩,⟨Z923,Z4619,Z923,Z923⟩,⟨(R Z1892 u53 53),Z5211,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨(R u113 Z2615 113),Z5789,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z249,Z3761,Z7007,Z249⟩,⟨(R u32 Z1221 32),Z4846,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2070 112),Z5336,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z5998,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z385,Z4011,(R Z7422 u83 83),Z385⟩,⟨(R u96 Z1452 96),Z4972,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),Z5476,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3115,Z6324,Z3115,Z3115⟩⟩,⟨⟨Z650,Z4312,(R (R (R Z7691 u34 34) u89 89) u98 98),Z650⟩,⟨(R u32 Z1642 32),Z5072,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2385 112),Z5667,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3326,(R (R Z6536 u34 34) u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R Z6837 u89 89),(R u65 Z62 65)⟩,⟨Z990,Z4683,Z990,Z990⟩,⟨Z1954,Z5249,Z1954,Z1954⟩,⟨Z2672,Z5816,Z2672,Z2672⟩⟩,⟨⟨Z292,Z3817,Z7093,Z292⟩,⟨Z1307,Z4907,Z1307,Z1307⟩,⟨Z2130,Z5358,Z2130,Z2130⟩,⟨Z2998,(R (R Z6064 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨(R u74 Z495 74),Z4087,(R (R (R Z7491 u34 34) u83 83) u98 98),(R u74 Z495 74)⟩,⟨(R Z1515 u89 89),Z4996,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2287 112),Z5537,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3158,Z6378,Z3158,Z3158⟩⟩,⟨⟨(R Z697 u10 10),Z4407,(R Z7716 u89 89),(R Z697 u10 10)⟩,⟨(R u96 Z1658 96),Z5101,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2411 48),Z5697,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3385,(R (R Z6562 u34 34) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z158,Z3656,Z6866,Z158⟩,⟨(R Z1038 u83 83),Z4715,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R u55 Z1996 55),Z5269,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R (R Z2759 u50 50) u53 53),Z5855,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z316,Z3854,(R Z7127 u89 89),Z316⟩,⟨(R u11 Z1363 11),Z4930,(R u11 Z1363 11),(R u11 Z1363 11)⟩,⟨(R u74 Z2169 74),Z5378,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3041,(R Z6128 u89 89),Z3041,Z3041⟩⟩,⟨⟨(R u11 Z518 11),Z4191,(R (R Z7529 u34 34) u98 98),(R u11 Z518 11)⟩,⟨(R u96 Z1556 96),Z5020,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2331,Z5563,Z2331,Z2331⟩,⟨(R Z3208 u118 118),(R Z6424 u83 83),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u11 Z743 11),Z4496,(R (R Z7748 u34 34) u98 98),(R u11 Z743 11)⟩,⟨Z1799,Z5144,Z1799,Z1799⟩,⟨(R u48 Z2466 48),Z5723,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3437,Z6606,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z186,Z3701,(R (R (R Z6961 u34 34) u83 83) u98 98),Z186⟩,⟨(R u85 Z1126 85),Z4763,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2032 48),Z5302,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z5914 u34 34) u98 98),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R Z347 u69 69),Z3872,Z7150,(R Z347 u69 69)⟩,⟨Z1413,Z4946,Z1413,Z1413⟩,⟨Z2218,Z5404,Z2218,Z2218⟩,⟨Z3077,Z6160,Z3077,Z3077⟩⟩,⟨⟨Z618,Z4243,(R (R (R Z7595 u34 34) u83 83) u98 98),Z618⟩,⟨(R u96 Z1600 96),Z5055,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2347,Z5610,Z2347,Z2347⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6498 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4572,Z7776,(R u112 (R u96 Z819 96) 112)⟩,⟨Z1843,Z5188,Z1843,Z1843⟩,⟨(R u112 Z2485 112),Z5757,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3467,Z6672,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3555,Z6740,(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R Z930 u81 81),Z4632,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1897 u53 53),Z5221,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2646,Z5798,Z2646,Z2646⟩⟩,⟨⟨Z261,Z3765,Z7025,Z261⟩,⟨(R u96 Z1236 96),Z4865,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),Z5342,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2984,Z6020,Z2984,Z2984⟩⟩,⟨⟨Z401,Z4043,(R (R Z7444 u34 34) u98 98),Z401⟩,⟨Z1466,Z4976,Z1466,Z1466⟩,⟨(R u48 Z2259 48),Z5502,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6342,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4339,(R (R (R Z7696 u34 34) u89 89) u98 98),(R Z665 u69 69)⟩,⟨(R u96 Z1646 96),Z5076,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2389 112),Z5674,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3333,(R (R Z6540 u34 34) u98 98),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R (R Z6841 u34 34) u98 98),(R u65 Z67 65)⟩,⟨Z995,Z4693,Z995,Z995⟩,⟨(R (R Z1973 u98 98) u118 118),Z5257,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2676,Z5827,Z2676,Z2676⟩⟩,⟨⟨(R Z296 u69 69),Z3822,(R Z7099 u83 83),(R Z296 u69 69)⟩,⟨(R Z1328 u10 10),Z4913,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2135,Z5363,Z2135,Z2135⟩,⟨Z3009,Z6076,Z3009,Z3009⟩⟩,⟨⟨(R u74 Z500 74),Z4107,(R Z7500 u83 83),(R u74 Z500 74)⟩,⟨(R u32 Z1522 32),Z5001,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2312,Z5543,Z2312,Z2312⟩,⟨Z3175,Z6394,Z3175,Z3175⟩⟩,⟨⟨Z705,Z4423,(R (R Z7734 u34 34) u98 98),Z705⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5127,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2431 112),Z5703,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3393,Z6570,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3665,(R (R Z6891 u34 34) u98 98),(R Z164 u3 3)⟩,⟨(R u85 Z1070 85),Z4720,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2010,Z5274,Z2010,Z2010⟩,⟨(R u55 Z2807 55),Z5859,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R Z323 u3 3),Z3859,(R (R Z7131 u34 34) u98 98),(R Z323 u3 3)⟩,⟨(R u11 Z1374 11),Z4934,(R u11 Z1374 11),(R u11 Z1374 11)⟩,⟨(R Z2183 u98 98),Z5384,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3045,(R (R Z6132 u34 34) u98 98),Z3045,Z3045⟩⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z4203,Z7538,(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R u96 Z1560 96),Z5030,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2335,Z5574,Z2335,Z2335⟩,⟨(R u55 Z3225 55),(R (R Z6432 u83 83) u118 118),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z766,Z4511,(R (R Z7753 u34 34) u98 98),Z766⟩,⟨Z1810,Z5151,Z1810,Z1810⟩,⟨(R u112 Z2473 112),Z5738,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3446,Z6624,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z190,Z3708,(R Z6983 u89 89),Z190⟩,⟨(R Z1147 u118 118),Z4775,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2041 48),Z5306,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2924 113),Z5942,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3876,Z7156,(R Z352 u69 69)⟩,⟨(R u32 Z1424 32),Z4950,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2229,Z5413,Z2229,Z2229⟩,⟨Z3087,Z6294,Z3087,Z3087⟩⟩,⟨⟨Z626,Z4259,(R Z7603 u83 83),Z626⟩,⟨(R u96 Z1604 96),Z5060,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2351 48),Z5624,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6504 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4587,Z7796,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1854,Z5193,Z1854,Z1854⟩,⟨(R u113 Z2508 113),Z5765,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3493,(R Z6686 u118 118),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3561,(R (R Z6783 u34 34) u98 98),(R u65 Z25 65)⟩,⟨(R Z934 u81 81),Z4651,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5226,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2651 u50 50) u51 51),Z5806,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z267,Z3773,Z7075,Z267⟩,⟨(R u96 Z1244 96),Z4880,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5347,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2990,Z6032,Z2990,Z2990⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4060,(R (R (R Z7448 u34 34) u98 98) u118 118),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1485,Z4981,Z1485,Z1485⟩,⟨(R u112 Z2273 112),Z5507,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3144,(R Z6358 u89 89),Z3144,Z3144⟩⟩,⟨⟨(R Z670 u69 69),Z4363,(R (R Z7700 u89 89) u118 118),(R Z670 u69 69)⟩,⟨(R u96 Z1650 96),Z5082,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2403 48),Z5683,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3341,(R (R Z6544 u34 34) u98 98),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R (R Z6846 u34 34) u98 98),(R u65 Z127 65)⟩,⟨Z1015,Z4703,Z1015,Z1015⟩,⟨Z1977,Z5261,Z1977,Z1977⟩,⟨Z2680,Z5834,Z2680,Z2680⟩⟩,⟨⟨Z300,Z3828,(R Z7106 u83 83),Z300⟩,⟨Z1348,Z4922,Z1348,Z1348⟩,⟨(R Z2157 u34 34),Z5368,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6084 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4123,(R Z7520 u89 89),(R u74 Z504 74)⟩,⟨(R u32 Z1532 32),Z5007,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2316,Z5547,Z2316,Z2316⟩,⟨Z3182,(R (R (R Z6409 u34 34) u83 83) u98 98),Z3182,Z3182⟩⟩,⟨⟨Z721,Z4459,(R (R Z7739 u34 34) u98 98),Z721⟩,⟨Z1765,Z5133,Z1765,Z1765⟩,⟨(R u112 Z2435 112),Z5707,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3399,(R Z6582 u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z174,Z3672,(R Z6933 u83 83),Z174⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4732,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2021,Z5281,Z2021,Z2021⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z5863,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z333,Z3863,(R (R Z7136 u34 34) u98 98),Z333⟩,⟨(R u11 Z1379 11),Z4938,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨(R u11 Z2202 11),Z5390,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3049,Z6138,Z3049,Z3049⟩⟩,⟨⟨Z565,Z4215,(R (R (R (R Z7578 u34 34) u83 83) u89 89) u98 98),Z565⟩,⟨(R u32 Z1575 32),Z5034,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2339,Z5583,Z2339,Z2339⟩,⟨Z3256,(R Z6444 u83 83),Z3256,Z3256⟩⟩,⟨⟨Z774,Z4532,(R (R (R Z7761 u34 34) u98 98) u118 118),Z774⟩,⟨Z1814,Z5160,Z1814,Z1814⟩,⟨(R u112 Z2477 112),Z5743,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3452,Z6644,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3716,(R (R Z6994 u34 34) u98 98),(R u1 Z195 1)⟩,⟨(R u85 Z1177 85),Z4780,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2048 48),Z5312,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2936 113),Z5956,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z360,Z3880,Z7170,Z360⟩,⟨(R u32 Z1431 32),Z4958,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2238 u75 75),Z5453,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3099,(R Z6308 u89 89),Z3099,Z3099⟩⟩,⟨⟨Z634,Z4283,(R Z7611 u83 83),Z634⟩,⟨(R u96 Z1608 96),Z5064,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),Z5652,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3318,(R (R Z6516 u89 89) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z897,Z4601,(R Z7811 u118 118),Z897⟩,⟨(R Z1866 u98 98),Z5197,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2518 113),Z5776,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3500,Z6710,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3589,(R (R (R Z6829 u34 34) u89 89) u98 98),Z35⟩,⟨(R (R Z959 u3 3) u51 51),Z4671,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1932,Z5237,Z1932,Z1932⟩,⟨Z2668,Z5812,Z2668,Z2668⟩⟩,⟨⟨Z288,Z3800,(R (R Z7085 u34 34) u98 98),Z288⟩,⟨(R Z1275 u9 9),Z4901,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2116,Z5354,Z2116,Z2116⟩,⟨Z2994,Z6048,Z2994,Z2994⟩⟩,⟨⟨(R u74 Z488 74),Z4076,Z7468,(R u74 Z488 74)⟩,⟨(R u85 Z1501 85),Z4992,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2280 112),Z5524,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3153 u117 117),(R (R Z6363 u34 34) u98 98),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z692 u10 10),Z4384,(R Z7705 u89 89),(R Z692 u10 10)⟩,⟨(R u96 Z1654 96),Z5087,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2407 48),Z5693,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3361,(R (R (R Z6550 u34 34) u98 98) u118 118),Z3361,Z3361⟩⟩⟩,⟨⟨⟨Z153,Z3651,Z6861,Z153⟩,⟨Z1031,Z4709,Z1031,Z1031⟩,⟨Z1990,Z5265,Z1990,Z1990⟩,⟨Z2754,Z5848,Z2754,Z2754⟩⟩,⟨⟨Z309,Z3842,(R Z7121 u89 89),Z309⟩,⟨(R u74 Z1353 74),Z4926,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2162 u10 10) u34 34),Z5374,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3032,Z6100,Z3032,Z3032⟩⟩,⟨⟨(R u74 Z508 74),Z4172,(R (R Z7524 u34 34) u98 98),(R u74 Z508 74)⟩,⟨(R u96 Z1546 96),Z5016,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2327,Z5557,Z2327,Z2327⟩,⟨Z3194,(R Z6414 u83 83),Z3194,Z3194⟩⟩,⟨⟨(R u11 Z737 11),Z4487,(R (R (R Z7743 u34 34) u98 98) u118 118),(R u11 Z737 11)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5139,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2461 48),Z5713,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3430,Z6598,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z179,Z3683,(R Z6946 u83 83),Z179⟩,⟨(R Z1116 u21 21),Z4751,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z2027 u119 119),Z5289,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u55 Z2844 55),Z5869,(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨Z343,Z3868,(R Z7140 u118 118),Z343⟩,⟨(R (R Z1409 u75 75) u89 89),Z4942,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u11 Z2208 11),Z5396,(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3054,Z6148,Z3054,Z3054⟩⟩,⟨⟨(R u74 Z606 74),Z4231,(R (R (R Z7590 u34 34) u83 83) u98 98),(R u74 Z606 74)⟩,⟨(R u32 Z1579 32),Z5044,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2343,Z5588,Z2343,Z2343⟩,⟨(R Z3261 u119 119),(R (R (R Z6494 u34 34) u89 89) u98 98),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4547,(R (R Z7768 u34 34) u98 98),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1828,Z5183,Z1828,Z1828⟩,⟨(R u112 Z2481 112),Z5747,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3458,(R Z6656 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3756,(R (R Z7000 u34 34) u98 98),(R u1 Z207 1)⟩,⟨(R u32 Z1215 32),Z4822,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),Z5328,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,(R Z5986 u89 89),Z2959,Z2959⟩⟩,⟨⟨Z378,Z3975,Z7409,Z378⟩,⟨(R u96 Z1445 96),Z4968,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,Z5466,Z2242,Z2242⟩,⟨Z3104,Z6314,Z3104,Z3104⟩⟩,⟨⟨(R Z644 u9 9),Z4299,(R Z7632 u83 83),(R Z644 u9 9)⟩,⟨(R u32 Z1629 32),Z5068,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2375 112),Z5659,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3322,(R Z6532 u89 89),Z3322,Z3322⟩⟩,⟨⟨(R Z908 u50 50),Z4611,(R Z7835 u118 118),(R Z908 u50 50)⟩,⟨(R Z1870 u98 98),Z5201,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2557 113),Z5784,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,Z6722,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3531,(R Z6735 u83 83),(R u1 Z7 1)⟩,⟨Z924,Z4620,Z924,Z924⟩,⟨Z1893,Z5212,Z1893,Z1893⟩,⟨(R (R Z2626 u83 83) u119 119),Z5792,(R (R Z2626 u83 83) u119 119),(R (R Z2626 u83 83) u119 119)⟩⟩,⟨⟨Z256,Z3762,Z7010,Z256⟩,⟨(R u96 Z1229 96),Z4848,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),Z5337,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2976,Z6004,Z2976,Z2976⟩⟩,⟨⟨Z391,Z4019,(R (R (R Z7434 u34 34) u89 89) u98 98),Z391⟩,⟨(R u96 Z1456 96),Z4973,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),Z5480,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3121,Z6328,Z3121,Z3121⟩⟩,⟨⟨Z651,Z4315,(R (R (R (R Z7692 u34 34) u89 89) u98 98) u118 118),Z651⟩,⟨(R u96 Z1643 96),Z5073,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2386 112),Z5668,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3327,(R (R Z6537 u34 34) u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3615,(R Z6838 u89 89),(R u74 (R u65 Z63 65) 74)⟩,⟨Z991,Z4687,Z991,Z991⟩,⟨Z1959,Z5252,Z1959,Z1959⟩,⟨Z2673,Z5819,Z2673,Z2673⟩⟩,⟨⟨Z293,Z3818,Z7094,Z293⟩,⟨Z1309,Z4909,Z1309,Z1309⟩,⟨Z2131,Z5359,Z2131,Z2131⟩,⟨Z2999,Z6066,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z497 74),Z4092,(R Z7492 u83 83),(R u74 Z497 74)⟩,⟨Z1519,Z4997,Z1519,Z1519⟩,⟨Z2295,Z5540,Z2295,Z2295⟩,⟨Z3163,Z6380,Z3163,Z3163⟩⟩,⟨⟨(R u74 Z702 74),Z4411,(R Z7721 u89 89),(R u74 Z702 74)⟩,⟨Z1659,Z5103,Z1659,Z1659⟩,⟨(R u112 Z2428 112),Z5698,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3386,(R (R Z6564 u34 34) u98 98),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z159,Z3658,Z6872,Z159⟩,⟨(R Z1039 u83 83),Z4716,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1999,Z5270,Z1999,Z1999⟩,⟨(R u55 Z2795 55),Z5856,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z320,Z3855,(R (R Z7128 u34 34) u98 98),Z320⟩,⟨(R u11 Z1368 11),Z4931,(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨(R u74 Z2172 74),Z5379,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3042,(R (R Z6129 u34 34) u98 98),Z3042,Z3042⟩⟩,⟨⟨(R u11 Z519 11),Z4192,(R (R Z7530 u34 34) u98 98),(R u11 Z519 11)⟩,⟨(R u96 Z1557 96),Z5021,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2332,Z5564,Z2332,Z2332⟩,⟨(R Z3210 u118 118),(R Z6426 u83 83),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z748,Z4499,(R (R (R Z7749 u34 34) u98 98) u118 118),Z748⟩,⟨Z1800,Z5145,Z1800,Z1800⟩,⟨(R u48 Z2467 48),Z5724,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3439,Z6608,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z187,Z3703,(R Z6963 u83 83),Z187⟩,⟨(R u85 Z1127 85),Z4769,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2035 48),Z5303,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2891 u119 119),Z5918,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R Z348 u69 69),Z3873,Z7151,(R Z348 u69 69)⟩,⟨(R u32 Z1414 32),Z4947,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2223,Z5405,Z2223,Z2223⟩,⟨Z3078,Z6164,Z3078,Z3078⟩⟩,⟨⟨Z620,Z4245,(R (R (R Z7596 u34 34) u83 83) u98 98),Z620⟩,⟨(R u96 Z1601 96),Z5056,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2348,Z5611,Z2348,Z2348⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6499 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4575,Z7779,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1850,Z5189,Z1850,Z1850⟩,⟨(R u112 Z2487 112),Z5759,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3488,(R Z6680 u118 118),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3557,Z6741,(R u65 Z19 65)⟩,⟨(R Z931 u81 81),Z4635,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1899,Z5223,Z1899,Z1899⟩,⟨Z2647,Z5801,Z2647,Z2647⟩⟩,⟨⟨Z262,Z3767,(R Z7069 u83 83),Z262⟩,⟨(R u96 Z1238 96),Z4874,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,Z5344,Z2083,Z2083⟩,⟨Z2985,Z6024,Z2985,Z2985⟩⟩,⟨⟨Z403,Z4047,(R (R Z7445 u34 34) u98 98),Z403⟩,⟨Z1472,Z4977,Z1472,Z1472⟩,⟨(R u48 Z2260 48),Z5503,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3134,Z6344,Z3134,Z3134⟩⟩,⟨⟨(R Z666 u69 69),Z4351,(R Z7697 u89 89),(R Z666 u69 69)⟩,⟨(R u96 Z1647 96),Z5077,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2390 112),Z5677,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3335,(R (R Z6541 u34 34) u98 98),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3619,(R (R Z6842 u34 34) u98 98),(R u74 (R u65 Z69 65) 74)⟩,⟨Z999,Z4695,Z999,Z999⟩,⟨(R Z1974 u118 118),Z5258,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2677,Z5828,Z2677,Z2677⟩⟩,⟨⟨(R Z297 u69 69),Z3823,(R Z7101 u83 83),(R Z297 u69 69)⟩,⟨(R Z1330 u10 10),Z4915,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2136,Z5365,Z2136,Z2136⟩,⟨Z3018,Z6078,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z501 74),Z4111,(R (R (R Z7512 u34 34) u89 89) u98 98),(R u74 Z501 74)⟩,⟨(R u32 Z1523 32),Z5002,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2313,Z5544,Z2313,Z2313⟩,⟨Z3176,Z6396,Z3176,Z3176⟩⟩,⟨⟨Z706,Z4448,(R (R Z7735 u34 34) u98 98),Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5128,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2432 112),Z5704,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3394,Z6572,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3666,Z6892,(R Z165 u3 3)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4723,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2014,Z5275,Z2014,Z2014⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z5860,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z326 u3 3),Z3860,(R (R (R Z7132 u34 34) u98 98) u118 118),(R Z326 u3 3)⟩,⟨Z1375,Z4935,Z1375,Z1375⟩,⟨Z2189,Z5386,Z2189,Z2189⟩,⟨Z3046,Z6134,Z3046,Z3046⟩⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z4207,Z7544,(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u96 Z1561 96),Z5031,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2336,Z5576,Z2336,Z2336⟩,⟨(R u55 Z3226 55),(R Z6438 u83 83),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R Z771 u75 75),Z4512,(R (R (R Z7754 u34 34) u98 98) u118 118),(R Z771 u75 75)⟩,⟨Z1811,Z5152,Z1811,Z1811⟩,⟨(R u112 Z2474 112),Z5739,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3447,Z6628,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z191,Z3710,(R Z6985 u89 89),Z191⟩,⟨Z1148,Z4776,Z1148,Z1148⟩,⟨(R u48 Z2044 48),Z5307,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2927 113),Z5946,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z353,Z3877,Z7160,Z353⟩,⟨(R u32 Z1425 32),Z4951,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2232,Z5414,Z2232,Z2232⟩,⟨Z3088,Z6296,Z3088,Z3088⟩⟩,⟨⟨Z627,Z4268,(R Z7605 u83 83),Z627⟩,⟨(R u96 Z1605 96),Z5061,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2352 48),Z5643,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6508 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4589,Z7797,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,Z5194,Z1863,Z1863⟩,⟨(R u113 Z2509 113),Z5767,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,(R Z6688 u118 118),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R (R Z6796 u34 34) u98 98),(R u65 Z27 65)⟩,⟨Z941,Z4659,Z941,Z941⟩,⟨(R (R Z1923 u69 69) u117 117),Z5227,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2652 u50 50) u51 51),Z5807,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z268,Z3774,Z7079,Z268⟩,⟨(R u96 Z1245 96),Z4882,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5349,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2991,Z6042,Z2991,Z2991⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4067,(R (R Z7450 u34 34) u98 98),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1489,Z4983,Z1489,Z1489⟩,⟨(R u112 Z2274 112),Z5508,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3147,(R Z6359 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z671,Z4367,(R Z7702 u89 89),Z671⟩,⟨(R u96 Z1651 96),Z5083,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2404 48),Z5684,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3351,(R (R Z6546 u34 34) u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u83 83),Z3645,(R (R Z6847 u34 34) u98 98),(R (R Z139 u75 75) u83 83)⟩,⟨Z1028,Z4704,Z1028,Z1028⟩,⟨Z1981,Z5262,Z1981,Z1981⟩,⟨Z2748,Z5835,Z2748,Z2748⟩⟩,⟨⟨Z303,Z3829,(R (R (R Z7118 u34 34) u89 89) u98 98),Z303⟩,⟨(R u74 Z1349 74),Z4923,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2158 u10 10) u34 34),Z5369,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6092,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z505 74),Z4124,(R Z7521 u89 89),(R u74 Z505 74)⟩,⟨(R u32 Z1533 32),Z5013,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2317,Z5548,Z2317,Z2317⟩,⟨Z3184,(R (R (R Z6410 u34 34) u83 83) u98 98),Z3184,Z3184⟩⟩,⟨⟨Z724,Z4463,(R (R Z7740 u34 34) u98 98),Z724⟩,⟨Z1770,Z5134,Z1770,Z1770⟩,⟨(R u112 Z2436 112),Z5710,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3424,(R Z6584 u118 118),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z175,Z3675,(R Z6935 u89 89),Z175⟩,⟨Z1095,Z4739,Z1095,Z1095⟩,⟨(R Z2024 u119 119),Z5283,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2840,Z5864,Z2840,Z2840⟩⟩,⟨⟨Z334,Z3864,Z7137,Z334⟩,⟨(R u11 Z1380 11),Z4939,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨Z2203,Z5391,Z2203,Z2203⟩,⟨Z3050,Z6139,Z3050,Z3050⟩⟩,⟨⟨(R u11 Z573 11),Z4219,(R (R Z7580 u83 83) u89 89),(R u11 Z573 11)⟩,⟨(R u32 Z1576 32),Z5035,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2340,Z5584,Z2340,Z2340⟩,⟨(R Z3258 u119 119),(R Z6446 u83 83),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z775 u75 75),Z4535,(R (R (R Z7762 u34 34) u98 98) u118 118),(R Z775 u75 75)⟩,⟨Z1815,Z5161,Z1815,Z1815⟩,⟨(R u112 Z2478 112),Z5744,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3454,Z6646,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3719,(R (R Z6995 u34 34) u98 98),(R u1 Z199 1)⟩,⟨(R u85 Z1188 85),Z4782,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2050 48),Z5317,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2942 u89 89),Z5960,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z366,Z3881,(R Z7398 u83 83),Z366⟩,⟨(R u32 Z1432 32),Z4960,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2239 u75 75),Z5454,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3100,(R (R Z6310 u34 34) u98 98),Z3100,Z3100⟩⟩,⟨⟨(R Z639 u9 9),Z4291,(R Z7616 u83 83),(R Z639 u9 9)⟩,⟨Z1624,Z5065,Z1624,Z1624⟩,⟨(R u48 Z2362 48),Z5653,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3319,(R Z6524 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R Z905 u50 50),Z4604,(R Z7818 u118 118),(R Z905 u50 50)⟩,⟨(R Z1867 u98 98),Z5198,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z5778,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3501,Z6712,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3591,(R Z6830 u89 89),(R u1 Z36 1)⟩,⟨(R (R Z960 u3 3) u51 51),Z4675,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1934,Z5242,Z1934,Z1934⟩,⟨Z2669,Z5813,Z2669,Z2669⟩⟩,⟨⟨Z289,Z3810,Z7087,Z289⟩,⟨(R (R Z1278 u9 9) u57 57),Z4903,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2121,Z5355,Z2121,Z2121⟩,⟨Z2995,(R Z6050 u83 83),Z2995,Z2995⟩⟩,⟨⟨(R u74 Z489 74),Z4079,Z7471,(R u74 Z489 74)⟩,⟨(R u85 Z1506 85),Z4993,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2281 112),Z5526,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3155 u117 117),(R (R Z6364 u34 34) u98 98),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z693 u10 10),Z4391,(R Z7706 u89 89),(R Z693 u10 10)⟩,⟨(R u96 Z1655 96),Z5091,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2408 48),Z5694,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3375,(R (R (R Z6552 u34 34) u98 98) u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z154,Z3652,Z6862,Z154⟩,⟨Z1035,Z4711,Z1035,Z1035⟩,⟨Z1992,Z5266,Z1992,Z1992⟩,⟨(R (R Z2755 u50 50) u53 53),Z5849,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z310,Z3847,(R Z7122 u89 89),Z310⟩,⟨(R Z1355 u89 89),Z4927,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2165,Z5375,Z2165,Z2165⟩,⟨Z3035,(R Z6118 u83 83),Z3035,Z3035⟩⟩,⟨⟨(R u74 Z509 74),Z4175,(R (R Z7525 u34 34) u98 98),(R u74 Z509 74)⟩,⟨(R u96 Z1547 96),Z5017,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2328,Z5558,Z2328,Z2328⟩,⟨(R Z3205 u118 118),(R Z6416 u83 83),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z739,Z4489,(R (R Z7745 u34 34) u98 98),Z739⟩,⟨Z1796,Z5141,Z1796,Z1796⟩,⟨(R u48 Z2462 48),Z5714,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3433,Z6600,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z183,Z3694,(R (R Z6949 u34 34) u98 98),Z183⟩,⟨Z1121,Z4756,Z1121,Z1121⟩,⟨(R Z2028 u119 119),Z5291,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2866,Z5870,Z2866,Z2866⟩⟩,⟨⟨Z344,Z3869,Z7145,Z344⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z4943,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R u11 Z2209 11),Z5397,(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3056,(R Z6150 u118 118),Z3056,Z3056⟩⟩,⟨⟨(R u74 Z607 74),Z4235,(R (R (R Z7591 u34 34) u83 83) u98 98),(R u74 Z607 74)⟩,⟨(R u32 Z1581 32),Z5046,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2344,Z5595,Z2344,Z2344⟩,⟨(R Z3262 u119 119),(R (R (R Z6495 u34 34) u89 89) u98 98),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4551,Z7769,(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1839 u34 34),Z5184,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2482 112),Z5748,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3460,Z6664,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3758,Z7001,(R u1 Z212 1)⟩,⟨(R u32 Z1216 32),Z4839,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2064 112),Z5330,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,(R (R Z5990 u34 34) u98 98),Z2962,Z2962⟩⟩,⟨⟨Z379,Z3983,(R (R (R Z7413 u34 34) u83 83) u98 98),Z379⟩,⟨(R u96 Z1446 96),Z4969,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),Z5467,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3105,Z6316,Z3105,Z3105⟩⟩,⟨⟨Z645,Z4303,(R (R (R Z7688 u34 34) u89 89) u98 98),Z645⟩,⟨(R u32 Z1632 32),Z5069,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2376 112),Z5661,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3323,(R (R Z6533 u34 34) u98 98),Z3323,Z3323⟩⟩,⟨⟨Z920,Z4613,Z920,Z920⟩,⟨Z1871,Z5202,Z1871,Z1871⟩,⟨(R (R Z2574 u98 98) u118 118),Z5785,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3510,Z6723,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3533,(R Z6737 u89 89),(R u1 Z13 1)⟩,⟨Z925,Z4627,Z925,Z925⟩,⟨(R Z1894 u53 53),Z5213,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2628,Z5793,Z2628,Z2628⟩⟩,⟨⟨Z258,Z3763,Z7013,Z258⟩,⟨(R u96 Z1232 96),Z4854,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),Z5339,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2978,Z6008,Z2978,Z2978⟩⟩,⟨⟨Z392,Z4031,(R Z7438 u89 89),Z392⟩,⟨(R u96 Z1457 96),Z4974,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),Z5499,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z6332 u118 118),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z654,Z4323,(R (R (R Z7694 u34 34) u89 89) u98 98),Z654⟩,⟨(R u96 Z1644 96),Z5074,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2387 112),Z5669,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3328,(R (R Z6538 u34 34) u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R (R Z6839 u34 34) u98 98),(R u65 Z64 65)⟩,⟨Z992,Z4691,Z992,Z992⟩,⟨(R (R Z1971 u98 98) u118 118),Z5253,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2674,Z5824,Z2674,Z2674⟩⟩,⟨⟨(R Z294 u69 69),Z3820,(R (R Z7096 u83 83) u89 89),(R Z294 u69 69)⟩,⟨Z1311,Z4910,Z1311,Z1311⟩,⟨Z2133,Z5360,Z2133,Z2133⟩,⟨Z3005,Z6070,Z3005,Z3005⟩⟩,⟨⟨(R u74 Z498 74),Z4095,(R Z7493 u83 83),(R u74 Z498 74)⟩,⟨(R u32 Z1520 32),Z4999,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2303,Z5541,Z2303,Z2303⟩,⟨Z3166,(R Z6384 u118 118),Z3166,Z3166⟩⟩,⟨⟨(R u74 Z703 74),Z4415,(R Z7732 u89 89),(R u74 Z703 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5107,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2429 112),Z5700,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3388,(R (R Z6566 u34 34) u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z160,Z3660,(R Z6888 u83 83),Z160⟩,⟨(R Z1040 u83 83),Z4717,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z2004,Z5271,Z2004,Z2004⟩,⟨(R u55 Z2796 55),Z5857,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R Z321 u3 3),Z3856,(R (R Z7129 u34 34) u98 98),(R Z321 u3 3)⟩,⟨Z1371,Z4932,Z1371,Z1371⟩,⟨(R u74 Z2178 74),Z5380,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3043,(R (R Z6130 u34 34) u98 98),Z3043,Z3043⟩⟩,⟨⟨(R u11 Z522 11),Z4195,Z7531,(R u11 Z522 11)⟩,⟨(R u96 Z1558 96),Z5028,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2333,Z5565,Z2333,Z2333⟩,⟨Z3211,(R Z6428 u83 83),Z3211,Z3211⟩⟩,⟨⟨Z764,Z4503,(R (R Z7751 u34 34) u98 98),Z764⟩,⟨Z1808,Z5146,Z1808,Z1808⟩,⟨(R u48 Z2471 48),Z5727,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3443,(R Z6612 u118 118),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z188,Z3704,(R Z6969 u83 83),Z188⟩,⟨(R u85 Z1129 85),Z4772,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2038 48),Z5304,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2892 u118 118),Z5930,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z349 u69 69),Z3874,Z7152,(R Z349 u69 69)⟩,⟨(R u32 Z1419 32),Z4948,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2226,Z5408,Z2226,Z2226⟩,⟨Z3080,Z6166,Z3080,Z3080⟩⟩,⟨⟨Z621,Z4247,(R Z7597 u83 83),Z621⟩,⟨(R u96 Z1602 96),Z5057,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2349 48),Z5612,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6500 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4579,Z7780,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1852,Z5191,Z1852,Z1852⟩,⟨(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z5760,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3489,(R Z6682 u118 118),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,Z6742,(R u65 Z21 65)⟩,⟨(R Z932 u81 81),Z4643,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1919 u69 69),Z5224,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2648,Z5803,Z2648,Z2648⟩⟩,⟨⟨Z263,Z3769,(R Z7071 u89 89),Z263⟩,⟨(R u96 Z1241 96),Z4875,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,Z5345,Z2084,Z2084⟩,⟨Z2988,Z6026,Z2988,Z2988⟩⟩,⟨⟨Z404,Z4056,(R (R Z7446 u34 34) u98 98),Z404⟩,⟨Z1473,Z4978,Z1473,Z1473⟩,⟨(R u48 Z2261 48),Z5505,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3135,Z6348,Z3135,Z3135⟩⟩,⟨⟨(R Z668 u69 69),Z4352,(R Z7698 u89 89),(R Z668 u69 69)⟩,⟨(R u96 Z1648 96),Z5078,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2401,Z5679,Z2401,Z2401⟩,⟨Z3337,(R (R Z6542 u34 34) u98 98),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R (R (R Z6843 u34 34) u98 98) u118 118),(R u65 Z115 65)⟩,⟨Z1005,Z4696,Z1005,Z1005⟩,⟨(R (R Z1975 u98 98) u118 118),Z5259,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨Z2678,Z5832,Z2678,Z2678⟩⟩,⟨⟨(R Z298 u69 69),Z3824,(R Z7104 u83 83),(R Z298 u69 69)⟩,⟨(R Z1333 u10 10),Z4916,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2139,Z5366,Z2139,Z2139⟩,⟨(R (R Z3020 u51 51) u57 57),Z6080,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z502 74),Z4115,(R Z7514 u89 89),(R u74 Z502 74)⟩,⟨(R u32 Z1530 32),Z5004,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2314,Z5545,Z2314,Z2314⟩,⟨Z3180,(R (R Z6406 u83 83) u89 89),Z3180,Z3180⟩⟩,⟨⟨(R u74 Z714 74),Z4452,(R (R (R Z7736 u34 34) u98 98) u118 118),(R u74 Z714 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5129,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2433 112),Z5705,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3395,Z6576,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z172,Z3668,Z6893,Z172⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4727,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2016,Z5277,Z2016,Z2016⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z5861,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z331,Z3861,(R (R Z7134 u34 34) u98 98),Z331⟩,⟨(R u11 Z1376 11),Z4936,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨Z2191,Z5388,Z2191,Z2191⟩,⟨Z3047,Z6136,Z3047,Z3047⟩⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z4211,Z7545,(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨Z1572,Z5032,Z1572,Z1572⟩,⟨Z2337,Z5581,Z2337,Z2337⟩,⟨(R u55 Z3228 55),(R Z6440 u83 83),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R Z772 u75 75),Z4523,(R (R Z7757 u34 34) u98 98),(R Z772 u75 75)⟩,⟨Z1812,Z5154,Z1812,Z1812⟩,⟨(R u112 Z2475 112),Z5741,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3449,Z6632,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z192,Z3712,(R (R Z6992 u34 34) u98 98),Z192⟩,⟨(R u55 Z1158 55),Z4778,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u48 Z2045 48),Z5308,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2930 113),Z5950,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z354,Z3878,Z7161,Z354⟩,⟨(R u32 Z1426 32),Z4952,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2236,Z5416,Z2236,Z2236⟩,⟨Z3092,(R Z6298 u83 83),Z3092,Z3092⟩⟩,⟨⟨Z628,Z4275,(R Z7609 u83 83),Z628⟩,⟨(R u96 Z1606 96),Z5062,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),Z5648,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6510 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z883,Z4595,Z7800,Z883⟩,⟨Z1864,Z5195,Z1864,Z1864⟩,⟨(R u113 Z2512 113),Z5771,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3496,Z6704,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3564,(R (R (R Z6808 u34 34) u83 83) u98 98),(R u65 Z32 65)⟩,⟨(R Z957 u3 3),Z4663,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨Z1924,Z5231,Z1924,Z1924⟩,⟨Z2664,Z5809,Z2664,Z2664⟩⟩,⟨⟨Z270,Z3793,(R Z7082 u83 83),Z270⟩,⟨(R u96 Z1247 96),Z4898,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,Z5351,Z2110,Z2110⟩,⟨Z2992,Z6044,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),Z4068,(R (R Z7451 u34 34) u98 98),(R u65 Z450 65)⟩,⟨(R Z1490 u21 21),Z4985,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2275 112),Z5511,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3150,(R Z6360 u89 89),Z3150,Z3150⟩⟩,⟨⟨Z679,Z4375,(R Z7703 u89 89),Z679⟩,⟨(R u96 Z1652 96),Z5085,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2405 48),Z5685,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3352,(R (R Z6547 u34 34) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3647,Z6848,Z141⟩,⟨Z1029,Z4707,Z1029,Z1029⟩,⟨Z1988,Z5263,Z1988,Z1988⟩,⟨Z2749,Z5836,Z2749,Z2749⟩⟩,⟨⟨Z304,Z3830,(R Z7119 u89 89),Z304⟩,⟨(R u74 Z1350 74),Z4924,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2159 u10 10),Z5370,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3028,Z6094,Z3028,Z3028⟩⟩,⟨⟨(R u74 Z506 74),Z4148,(R (R Z7522 u34 34) u98 98),(R u74 Z506 74)⟩,⟨(R u32 Z1534 32),Z5014,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2318,Z5551,Z2318,Z2318⟩,⟨Z3190,(R (R (R Z6411 u34 34) u83 83) u98 98),Z3190,Z3190⟩⟩,⟨⟨(R u11 Z735 11),Z4475,(R (R Z7741 u34 34) u98 98),(R u11 Z735 11)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5137,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2437 112),Z5711,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3427,Z6592,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z176,Z3677,(R (R Z6936 u34 34) u98 98),Z176⟩,⟨Z1113,Z4742,Z1113,Z1113⟩,⟨Z2025,Z5284,Z2025,Z2025⟩,⟨(R u55 Z2841 55),Z5865,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z335,Z3866,Z7138,Z335⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z4940,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R u11 Z2204 11),Z5393,(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨Z3051,Z6140,Z3051,Z3051⟩⟩,⟨⟨(R Z591 u10 10),Z4223,(R (R (R Z7588 u34 34) u83 83) u98 98),(R Z591 u10 10)⟩,⟨(R u32 Z1577 32),Z5036,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2341,Z5585,Z2341,Z2341⟩,⟨(R Z3259 u119 119),(R Z6448 u83 83),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z777,Z4536,(R (R Z7766 u34 34) u98 98),Z777⟩,⟨Z1817,Z5164,Z1817,Z1817⟩,⟨(R u112 Z2479 112),Z5745,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3455,Z6648,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3733,(R (R (R Z6996 u34 34) u98 98) u118 118),(R u1 Z201 1)⟩,⟨(R (R Z1199 u83 83) u119 119),Z4787,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z2053,Z5319,Z2053,Z2053⟩,⟨Z2946,Z5970,Z2946,Z2946⟩⟩,⟨⟨Z372,Z3885,(R Z7400 u89 89),Z372⟩,⟨(R u96 Z1440 96),Z4966,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2240 u75 75),Z5459,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3101,(R (R Z6311 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨(R Z640 u9 9),Z4292,(R Z7630 u83 83),(R Z640 u9 9)⟩,⟨(R u32 Z1627 32),Z5066,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2363 48),Z5657,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3320,(R Z6526 u89 89),Z3320,Z3320⟩⟩,⟨⟨(R Z906 u50 50),Z4605,Z7820,(R Z906 u50 50)⟩,⟨(R Z1868 u98 98),Z5199,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2550 113),Z5779,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3503,Z6713,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3595,(R Z6831 u89 89),(R u1 Z38 1)⟩,⟨(R (R Z962 u3 3) u51 51),Z4676,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1946 u34 34),Z5247,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2670,Z5814,Z2670,Z2670⟩⟩,⟨⟨Z290,Z3811,Z7089,Z290⟩,⟨(R (R Z1279 u9 9) u57 57),Z4904,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2122,Z5356,Z2122,Z2122⟩,⟨Z2996,(R Z6058 u89 89),Z2996,Z2996⟩⟩,⟨⟨(R u74 Z491 74),Z4083,Z7472,(R u74 Z491 74)⟩,⟨(R u85 Z1507 85),Z4994,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2285 112),Z5529,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3156 u117 117),Z6370,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z694 u10 10),Z4399,(R Z7710 u89 89),(R Z694 u10 10)⟩,⟨(R u96 Z1656 96),Z5092,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2409 48),Z5695,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3378,(R (R Z6558 u34 34) u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z156,Z3653,Z6863,Z156⟩,⟨(R Z1036 u83 83),Z4712,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u55 Z1993 55),Z5267,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R (R Z2756 u50 50) u53 53),Z5852,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z314,Z3852,(R (R Z7123 u89 89) u118 118),Z314⟩,⟨Z1360,Z4928,Z1360,Z1360⟩,⟨(R u74 Z2166 74),Z5376,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3037,(R Z6120 u83 83),Z3037,Z3037⟩⟩,⟨⟨(R u74 Z510 74),Z4179,(R (R (R Z7526 u34 34) u98 98) u118 118),(R u74 Z510 74)⟩,⟨(R u96 Z1548 96),Z5018,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2329,Z5560,Z2329,Z2329⟩,⟨(R Z3206 u118 118),(R Z6418 u83 83),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u11 Z741 11),Z4491,(R (R Z7746 u34 34) u98 98),(R u11 Z741 11)⟩,⟨Z1797,Z5142,Z1797,Z1797⟩,⟨(R u48 Z2463 48),Z5720,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3434,Z6602,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z184,Z3697,Z6951,Z184⟩,⟨(R u85 Z1122 85),Z4757,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2029 u119 119),Z5293,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R (R Z2887 u118 118) u119 119),Z5871,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z345,Z3870,Z7146,Z345⟩,⟨(R (R Z1411 u75 75) u83 83),Z4944,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2210,Z5399,Z2210,Z2210⟩,⟨Z3074,(R Z6152 u118 118),Z3074,Z3074⟩⟩,⟨⟨Z611,Z4236,(R (R (R (R Z7592 u34 34) u83 83) u98 98) u118 118),Z611⟩,⟨(R u32 Z1582 32),Z5047,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2345,Z5597,Z2345,Z2345⟩,⟨Z3264,(R (R (R Z6496 u34 34) u89 89) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4559,Z7770,(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1840 u34 34),Z5185,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2483 112),Z5749,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3462,Z6668,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3759,Z7003,(R Z218 u21 21)⟩,⟨(R u32 Z1218 32),Z4840,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),Z5332,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,(R (R Z5992 u34 34) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z380,Z3995,(R Z7416 u83 83),Z380⟩,⟨(R u96 Z1450 96),Z4970,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),Z5470,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3108,Z6318,Z3108,Z3108⟩⟩,⟨⟨Z647,Z4304,(R (R (R Z7689 u34 34) u89 89) u98 98),Z647⟩,⟨(R u32 Z1633 32),Z5070,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2377 112),Z5665,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3324,(R (R Z6534 u34 34) u98 98),Z3324,Z3324⟩⟩,⟨⟨Z921,Z4615,Z921,Z921⟩,⟨Z1873,Z5203,Z1873,Z1873⟩,⟨(R u113 Z2603 113),Z5787,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3512,Z6724,Z3512,Z3512⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39467 ok39467)
