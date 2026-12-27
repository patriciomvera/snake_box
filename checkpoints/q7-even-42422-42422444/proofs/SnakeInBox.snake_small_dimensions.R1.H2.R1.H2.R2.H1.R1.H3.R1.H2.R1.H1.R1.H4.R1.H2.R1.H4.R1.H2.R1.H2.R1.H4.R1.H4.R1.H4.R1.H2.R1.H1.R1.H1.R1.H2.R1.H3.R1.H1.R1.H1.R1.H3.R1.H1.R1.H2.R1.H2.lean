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
private def s38007 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424565) (lf 5682236762817187397644) (lf 90117)) (node (lf 1026919682631049348) (lf 1116992771199623222) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12175202411205714526218) (lf 8043681221830785957916) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1908841) (lf 9298077857433082495048) (lf 1908841) (lf 1908841))) (node (node (lf 5033385995) (lf 3178861) (lf 909805195020877838) (lf 5033385995)) (node (lf 7583703087) (lf 1135039055815114787) (lf 7583703087) (lf 7583703087)) (node (lf 8855378520966094717072) (lf 9298077834343338311710) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905641320629) (lf 9298276037806919712880) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 6493974569610265067656) (lf 900799095143686160) (lf 108862657576996) (lf 6493974569610265067656)) (node (lf 33539064487963) (lf 7822131139562495524888) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901657) (lf 9150512894450206359592) (lf 8120901657) (lf 8120901657)) (node (lf 1702429936701104186) (lf 909815645750247450) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 981871590655615122) (lf 900827138461597726) (lf 137454523727976) (lf 981871590655615122)) (node (lf 2105535) (lf 9371846792941266337816) (lf 2105535) (lf 2105535)) (node (lf 14832738461) (lf 7822320306140008218676) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 1157540566511796298) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 7748371178268217606156) (lf 2483134469)) (node (lf 57727112224777) (lf 1080973869248479299) (lf 57727112224777) (lf 57727112224777)) (node (lf 990906280989769868) (lf 6420223629252828135454) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136905372803241) (lf 9372081006510169096264) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 112710479093893) (lf 3178869) (lf 891790798793261070) (lf 112710479093893)) (node (lf 32439284441139) (lf 5829873768000938803216) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 9298275992726942973982) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 1157552656710696968) (lf 2023543) (lf 2023543))) (node (node (lf 12147957893) (lf 878288798956634136) (lf 9224317882944665042980) (lf 12147957893)) (node (lf 4094074925) (lf 7895963151853741735960) (lf 4094074925) (lf 4094074925)) (node (lf 52232909840411) (lf 9371783753541599313964) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727732019261) (lf 1157552658589745188) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121506572230797) (lf 783718697226534947) (lf 945866979670638666) (lf 121506572230797)) (node (lf 1630403) (lf 9372062965723380514840) (lf 1630403) (lf 1630403)) (node (lf 14967070879) (lf 8043618185729653817398) (lf 14967070879) (lf 14967070879)) (node (lf 3408145) (lf 135250735710316) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40133315338245) (lf 3490125) (lf 9396125708) (lf 40133315338245)) (node (lf 128104447385737) (lf 981897981551394894) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858267791) (lf 7379481342685233922078) (lf 114912858267791) (lf 114912858267791)) (node (lf 1639378441399271468) (lf 9372081008709192351820) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 43433863536651) (lf 3195259) (lf 7748371185964799000602) (lf 43433863536651)) (node (lf 1098981675520925860) (lf 7896026197850478526480) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401671) (lf 8043591156435308150824) (lf 5973401671) (lf 5973401671)) (node (lf 135805995245751) (lf 945844441829752844) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 152835740385304) (lf 1116976278525206552) (lf 108858899480626) (lf 152835740385304)) (node (lf 1564735) (lf 7822203197156533583896) (lf 1564735) (lf 1564735)) (node (lf 138003676356811) (lf 8043618181331607306286) (lf 138003676356811) (lf 138003676356811)) (node (lf 8523833463) (lf 141303753916466) (lf 8523833463) (lf 8523833463))) (node (node (lf 999887088878043278) (lf 1080958476085461027) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 8486466157489772093634) (lf 6346436651858344083484) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1827033) (lf 8855419040162426601526) (lf 1827033) (lf 1827033)) (node (lf 3244315) (lf 7748272096877392019464) (lf 3244315) (lf 3244315)))) (node (node (node (lf 110512261111941) (lf 3318163) (lf 84671925010446) (lf 110512261111941)) (node (lf 11611185293) (lf 1117010363385823299) (lf 11611185293) (lf 11611185293)) (node (lf 7583965261) (lf 7896044219945569435678) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011328954544) (lf 9298239993616737894484) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 927837190414786694) (lf 3539327) (lf 134150754304026) (lf 927837190414786694)) (node (lf 3825639449) (lf 6198808653873847435288) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 8855274917277769089064) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955257345633878072) (lf 1157536164438687758) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50031738724379) (lf 1134992876326117404) (lf 135253218738246) (lf 50031738724379)) (node (lf 12819292319) (lf 7896026202248525037592) (lf 12819292319) (lf 12819292319)) (node (lf 8389369947) (lf 8855364992568851546158) (lf 8389369947) (lf 8389369947)) (node (lf 2105599) (lf 2105452) (lf 2105599) (lf 2105599))) (node (node (lf 10773132750418941878306) (lf 1135002771930857507) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 128107668906183) (lf 8043591149838238384156) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990885) (lf 9298086856935755857978) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 1107960283043086344) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548875) (lf 3359035) (lf 7305550241306580729868) (lf 548875)) (node (lf 12282306695) (lf 1144014369366499382) (lf 12282306695) (lf 12282306695)) (node (lf 981897982156300482) (lf 8855355975473992138780) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66527500509225) (lf 9298086864632337252424) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42332338626565) (lf 3162479) (lf 1107963581577969678) (lf 42332338626565)) (node (lf 3288670225) (lf 1144046255204073539) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157712302146) (lf 8855364983772758523934) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139104933028021) (lf 2105377) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252833928) (lf 954842291477438480) (lf 11006738468) (lf 7674638256168252833928)) (node (lf 94905178124558541550665754) (lf 9150296712871999160344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384921) (lf 8855401018067335692328) (lf 14564384921) (lf 14564384921)) (node (lf 139105067229371) (lf 1157552657918656538) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1286173) (lf 954849988058832926) (lf 135256305746036) (lf 1286173)) (node (lf 2105533) (lf 7896134288639582126104) (lf 2105533) (lf 2105533)) (node (lf 6376087631) (lf 8855355988668131672116) (lf 6376087631) (lf 6376087631)) (node (lf 3383707) (lf 1157560357721391178) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 3408201) (lf 9224110704167666089996) (lf 1155205)) (node (lf 89464347826477860678565896) (lf 927853678659469347) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 120960239378572) (lf 7379454321087469649950) (lf 120960239378572) (lf 120960239378572)) (node (lf 9150666052579048063144) (lf 9298086866831360507980) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 918820095555379332) (lf 3252619) (lf 909805197302775822) (lf 918820095555379332)) (node (lf 1482805) (lf 6346391609265000529936) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230546) (lf 6641611585233067819048) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69826975031351) (lf 1125988426656464904) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295670941) (lf 878297595049787416) (lf 1125990074984267812) (lf 14295670941)) (node (lf 8389107757) (lf 9297915701458217795608) (lf 8389107757) (lf 8389107757)) (node (lf 67626072629275) (lf 7600977387255553949740) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658288700) (lf 409633) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939724) (lf 1080956277062393896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 47834058006599) (lf 6641539521041959993372) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587343) (lf 8043681236124437119030) (lf 17114587343) (lf 17114587343)) (node (lf 3162391) (lf 1157560360539963508) (lf 3162391) (lf 3162391)))) (node (node (node (lf 40134926016521) (lf 3227987) (lf 7453376395475658784780) (lf 40134926016521)) (node (lf 1425580) (lf 1135020364117164099) (lf 1425580) (lf 1425580)) (node (lf 122609439662223) (lf 6862999530218191224862) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523472943) (lf 9150548944137946316878) (lf 8523472943) (lf 8523472943))) (node (node (lf 9961593105863934074890) (lf 3309947) (lf 891797393312727066) (lf 9961593105863934074890)) (node (lf 7986405427) (lf 7600977371862391160848) (lf 7986405427) (lf 7986405427)) (node (lf 5839151175) (lf 7600878305864728363048) (lf 5839151175) (lf 5839151175)) (node (lf 9372063017957968363734) (lf 1157559254048997388) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1253401) (lf 878288799225069596) (lf 1107996566926999602) (lf 1253401)) (node (lf 8523341883) (lf 9150368770466037219352) (lf 8523341883) (lf 8523341883)) (node (lf 120410684874907) (lf 7600959373956556062766) (lf 120410684874907) (lf 120410684874907)) (node (lf 8523800671) (lf 17248600134) (lf 8523800671) (lf 8523800671))) (node (node (lf 1318945) (lf 1144008871808172067) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 6862945485923151052828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1810649) (lf 9372062982216054931510) (lf 1810649) (lf 1810649)) (node (lf 3375389) (lf 90169080578056) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110512261243017) (lf 3473761) (lf 693632415188598798) (lf 110512261243017)) (node (lf 1433647) (lf 1144031961552699459) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 9297996769550045495326) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 9298140915524447191126) (lf 16443662547) (lf 16443662547))) (node (node (lf 9346855575561) (lf 711647908310794256) (lf 8560181047596826542106) (lf 9346855575561)) (node (lf 8120639513) (lf 7600761203478323494936) (lf 8120639513) (lf 8120639513)) (node (lf 1108007568621101254) (lf 7822320299542938452008) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 136905641238745) (lf 141296774512654) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10404368998033204142090) (lf 878294296917508126) (lf 13556875338) (lf 10404368998033204142090)) (node (lf 17114325151) (lf 9371765728147973521432) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 9371900848231422787630) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 17248993398) (lf 3162371) (lf 3162371))) (node (node (lf 99517413531813) (lf 819754092724666420) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906121) (lf 8043600157037493141532) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990851) (lf 8855401027962940342330) (lf 1990851) (lf 1990851)) (node (lf 3391789) (lf 115457848393736) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 639588120148426764) (lf 1597573)) (node (lf 15503646895) (lf 963872580610580538) (lf 15503646895) (lf 15503646895)) (node (lf 1679437) (lf 9150566931048665137180) (lf 1679437) (lf 1679437)) (node (lf 1621361843598065704) (lf 9150548940839411433544) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 42334217805837) (lf 3285391) (lf 115458251046926) (lf 42334217805837)) (node (lf 11879702697) (lf 1144050653250650179) (lf 11879702697) (lf 11879702697)) (node (lf 133605361377491) (lf 8043744273325080887326) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664330421) (lf 1157502079175065608) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10537345171) (lf 1080943082922598416) (lf 7748524313849688014884) (lf 10537345171)) (node (lf 16845889723) (lf 6420223625954293252120) (lf 16845889723) (lf 16845889723)) (node (lf 16711885001) (lf 9150566937645734903848) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663513306) (lf 1157562553523453978) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 10478164982626875817996) (lf 981891931754414110) (lf 9002920943954426413126) (lf 10478164982626875817996)) (node (lf 1450145) (lf 9298086838244058185752) (lf 1450145) (lf 1450145)) (node (lf 8523604055) (lf 9150566944242804670516) (lf 8523604055) (lf 8523604055)) (node (lf 3178765) (lf 1157560358258262098) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122439) (lf 3162443) (lf 76973062111244) (lf 1122439)) (node (lf 15637749925) (lf 1080976068271767619) (lf 15637749925) (lf 15637749925)) (node (lf 5302214727) (lf 7895963155152276619294) (lf 5302214727) (lf 5302214727)) (node (lf 9150666052578913616040) (lf 9298122895628379537484) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1171471) (lf 3375481) (lf 9002956941965119864846) (lf 1171471)) (node (lf 11363716799950966136882) (lf 7526983229984559317008) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1531287651155116117) (lf 7895990182247599030312) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 1684415537855774774) (lf 1157509776025010188) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 954862087519273106) (lf 900827138058944536) (lf 15570108466) (lf 954862087519273106)) (node (lf 12685107357) (lf 7600833261072361553944) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439179) (lf 9371927868729675431980) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245757) (lf 141300532297778) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6375596059) (lf 810742494416699427) (lf 6375596059) (lf 6375596059)) (node (lf 118211393167559) (lf 7526983236581629083676) (lf 118211393167559) (lf 118211393167559)) (node (lf 761945) (lf 9371864823832450269238) (lf 761945) (lf 761945)) (node (lf 3293463) (lf 5239505895649074839560) (lf 3293463) (lf 3293463)))) (node (node (node (lf 84122371432583) (lf 3391829) (lf 7748542315054057996300) (lf 84122371432583)) (node (lf 59927477723173) (lf 963886874261880899) (lf 59927477723173) (lf 59927477723173)) (node (lf 999913480378728590) (lf 6863008537417445982238) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 201219084238894) (lf 9150566958536455831630) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 113809185431687) (lf 3416479) (lf 1098962979258777626) (lf 113809185431687)) (node (lf 16577454263) (lf 8043708236831480463376) (lf 16577454263) (lf 16577454263)) (node (lf 103367511432038939215151174) (lf 8855256902879259574312) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372063017957162926262) (lf 1157509776159227918) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12416393353) (lf 819740897712562204) (lf 1108013059601662002) (lf 12416393353)) (node (lf 4228243487) (lf 7379508360984463310872) (lf 4228243487) (lf 4228243487)) (node (lf 8191345281055680184474) (lf 8855337970971087274030) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445881521099733975230) (lf 17248632906) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 270353) (lf 900827139535339566) (lf 270353) (lf 270353)) (node (lf 57729259986953) (lf 8043537106642709839900) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777873) (lf 8043681238323460374586) (lf 1777873) (lf 1777873)) (node (lf 3490077) (lf 9076536749378697986056) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7379454317793297612932) (lf 3162467) (lf 7453223274187839537166) (lf 7379454317793297612932)) (node (lf 11879702671) (lf 1080983770423492698) (lf 11879702671) (lf 11879702671)) (node (lf 16174948559) (lf 7822320294045380313118) (lf 16174948559) (lf 16174948559)) (node (lf 1126035163149394130) (lf 9372026971011221946454) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 44533509398537) (lf 783705503086960656) (lf 9224263834251578359834) (lf 44533509398537)) (node (lf 16711622839) (lf 6346391613663047041048) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 9298059825442386935848) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302006923448) (lf 1157560353694859278) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120407194837147) (lf 810734797835231262) (lf 127557442535506) (lf 120407194837147)) (node (lf 499769) (lf 8043618169236979400728) (lf 499769) (lf 499769)) (node (lf 14832853205) (lf 9150666020136072118318) (lf 14832853205) (lf 14832853205)) (node (lf 3252619) (lf 1157540566243360838) (lf 3252619) (lf 3252619))) (node (node (lf 125906229469349) (lf 1135006070465789987) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044953874296258696) (lf 7822257242551085383708) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16443547813) (lf 9150566947541339553850) (lf 16443547813) (lf 16443547813)) (node (lf 3359023) (lf 135249057988616) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 106662426886276) (lf 3547567) (lf 7748326142271943819276) (lf 106662426886276)) (node (lf 126455515512966) (lf 1135009369000796218) (lf 126455515512966) (lf 126455515512966)) (node (lf 12249124504285802504204) (lf 9372026939125384740892) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 136904835899593) (lf 9150666034429723279432) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95118293082253) (lf 3441009) (lf 135249460641806) (lf 95118293082253)) (node (lf 11879686289) (lf 5829855753602429288464) (lf 11879686289) (lf 11879686289)) (node (lf 8929206034056162730178) (lf 9298140884738121613342) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040563618382004) (lf 9127862280) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14295474323) (lf 1134986279256350736) (lf 9002920925262728740900) (lf 14295474323)) (node (lf 4094124085) (lf 7379454317788934766616) (lf 4094124085) (lf 4094124085)) (node (lf 51133398278219) (lf 9372080988917983051816) (lf 51133398278219) (lf 51133398278219)) (node (lf 1144052310303523002) (lf 17248321572) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10537361549) (lf 1116979577060089886) (lf 9224317901636362715206) (lf 10537361549)) (node (lf 1597507) (lf 9150548914451132366872) (lf 1597507) (lf 1597507)) (node (lf 8523603999) (lf 9372026952319524274228) (lf 8523603999) (lf 8523603999)) (node (lf 3244303) (lf 1157560359734657128) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1630343) (lf 3293515) (lf 108861046964236) (lf 1630343)) (node (lf 15637881001) (lf 1144026468625399884) (lf 15637881001) (lf 15637881001)) (node (lf 5302181903) (lf 7379472335485979164702) (lf 5302181903) (lf 5302181903)) (node (lf 68726792233005) (lf 9298239989218691383372) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43432789811215) (lf 3473785) (lf 9224470993237368012814) (lf 43432789811215)) (node (lf 16443187381) (lf 8855148803294062952464) (lf 16443187381) (lf 16443187381)) (node (lf 16443416787) (lf 7379508369780556333096) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672183) (lf 10805673996) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3691241497) (lf 954846689523949592) (lf 16778215474) (lf 3691241497)) (node (lf 16980091061) (lf 6862972505321892069400) (lf 16980091061) (lf 16980091061)) (node (lf 121510733373595) (lf 9372080991117006307372) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513900345000124) (lf 127554154201138) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6375858207) (lf 927836086473162787) (lf 6375858207) (lf 6375858207)) (node (lf 118210990497927) (lf 8855148809891132719132) (lf 118210990497927) (lf 118210990497927)) (node (lf 1056857) (lf 9298086854736732602422) (lf 1056857) (lf 1056857)) (node (lf 3473689) (lf 6051171642093026263048) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110511187370119) (lf 3359063) (lf 9224317869750525509644) (lf 110511187370119)) (node (lf 90673421238059478307602444) (lf 981902372551442499) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465229) (lf 9371765731446508404766) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279994892218925104) (lf 9298239990318203011150) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 113810124955783) (lf 3539325) (lf 111061009776666) (lf 113810124955783)) (node (lf 3825655849) (lf 9298239956233342550032) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631495) (lf 7600896320263237877800) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445950943320) (lf 17248141326) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1269787) (lf 981870486713819164) (lf 115462009143366) (lf 1269787)) (node (lf 12819325103) (lf 7379517368183718068248) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956382669815962) (lf 9298077843139431333934) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056895) (lf 17248698450) (lf 1056895) (lf 1056895))) (node (node (lf 1319057) (lf 1080959575597105187) (lf 1319057) (lf 1319057)) (node (lf 99135754527527676485877768) (lf 6862963500321660567580) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1712289) (lf 8855355991966666555450) (lf 1712289) (lf 1712289)) (node (lf 3195173) (lf 945830694041829384) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1812045835) (lf 3309923) (lf 9076536752677232869390) (lf 1812045835)) (node (lf 12819226767) (lf 1144034165206794330) (lf 12819226767) (lf 12819226767)) (node (lf 14027432081) (lf 9298059819944828796958) (lf 14027432081) (lf 14027432081)) (node (lf 66528305913909) (lf 9150666044325327929434) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 79724190736521) (lf 819734300642795536) (lf 9224470999834437779482) (lf 79724190736521)) (node (lf 12416524441) (lf 6862900447727854010392) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 9371864816135868874792) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979451) (lf 10805788698) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 102815008776339) (lf 837756396606275614) (lf 137453047332946) (lf 102815008776339)) (node (lf 1564861) (lf 8043681219631762702360) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 9372080992216517935150) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 1107994370789785670) (lf 3318163) (lf 3318163))) (node (node (lf 810742502202318980) (lf 954863182198366262) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 50033081294923) (lf 9150422815860589019164) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908967) (lf 9298239979323086733370) (lf 1908967) (lf 1908967)) (node (lf 3277107) (lf 891787500258377736) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 6051171644292049518604) (lf 286725)) (node (lf 12282355881) (lf 1135007169977434147) (lf 12282355881) (lf 12282355881)) (node (lf 12175256454401242972170) (lf 9150485866255372320796) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 66528037642313) (lf 9371864833728054919240) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1155085) (lf 3244397) (lf 1044913185855258638) (lf 1155085)) (node (lf 3288703017) (lf 1135039055815114819) (lf 3288703017) (lf 3288703017)) (node (lf 1728595) (lf 9371864810638310735902) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 9372063014101892137072) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7674566190327676371080) (lf 918813493921603600) (lf 111061680865316) (lf 7674566190327676371080)) (node (lf 67624059232307) (lf 7895918115857467949080) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564384981) (lf 9298086847040151207976) (lf 14564384981) (lf 14564384981)) (node (lf 1702428837122097210) (lf 1157536165243994138) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 981886983952629915) (lf 918821190502998046) (lf 16375513196) (lf 981886983952629915)) (node (lf 1548473) (lf 7600977376260437671960) (lf 1548473) (lf 1548473)) (node (lf 16980353181) (lf 7896107282434980642868) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 1157552661139882058) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 8560027917512914272268) (lf 9463472261)) (node (lf 10920724719606218129416) (lf 1117002666804314179) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 114362968260748) (lf 6641584558137745408030) (lf 114362968260748) (lf 114362968260748)) (node (lf 132506789159081) (lf 7822347340931912024140) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112711552835717) (lf 3309941) (lf 9224263827654508593166) (lf 112711552835717)) (node (lf 1378131176279400482) (lf 6862891436130552741904) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1744981) (lf 9372080983420424912926) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 141296371859464) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14295441541) (lf 878294296514854936) (lf 9076843009546522525732) (lf 14295441541)) (node (lf 4094074909) (lf 8043537104443686584344) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694859) (lf 7822320301741961707564) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 1157560355171254308) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12684861581) (lf 900812289283219496) (lf 9002956974950468698186) (lf 12684861581)) (node (lf 1663171) (lf 9372080980121890029592) (lf 1663171) (lf 1663171)) (node (lf 14967038159) (lf 9297996782744185028662) (lf 14967038159) (lf 14967038159)) (node (lf 3440913) (lf 141303753916524) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40133852209157) (lf 3359055) (lf 134149814779916) (lf 40133852209157)) (node (lf 8560118009301034107016) (lf 1080977167783411747) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 122609439695047) (lf 7527055295275178770462) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523751503) (lf 8855392031758801862734) (lf 8523751503) (lf 8523751503))) (node (node (lf 43433863667727) (lf 3219847) (lf 9076536759274302636058) (lf 43433863667727)) (node (lf 1499191) (lf 9371765723749927010320) (lf 1499191) (lf 1499191)) (node (lf 65427317907539) (lf 9150395800859894513704) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204310323415) (lf 1157540562351046668) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 152837887868952) (lf 1134990677303123992) (lf 1098987168514752562) (lf 152837887868952)) (node (lf 4228341815) (lf 7895990173451506008088) (lf 4228341815) (lf 4228341815)) (node (lf 122610245001371) (lf 9297996778346138517550) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827243728991) (lf 141304022384690) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 999903581619609754) (lf 1080958476085649452) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 7896134315035445444742) (lf 6420223628153316507676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1827025) (lf 9298140897932261146678) (lf 1827025) (lf 1827025)) (node (lf 3277083) (lf 639585921125171208) (lf 3277083) (lf 3277083)))) (node (node (node (lf 92919001391241) (lf 3375457) (lf 7305604285601620901902) (lf 92919001391241)) (node (lf 12684992653) (lf 1135024762163740707) (lf 12684992653) (lf 12684992653)) (node (lf 5436448785) (lf 8043618172535514284062) (lf 5436448785) (lf 5436448785)) (node (lf 1153054011328954544) (lf 9372026969911710318676) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 927837191354318991) (lf 684626310546522128) (lf 135250265948186) (lf 927837191354318991)) (node (lf 8120639541) (lf 6420169582758764707864) (lf 8120639541) (lf 8120639541)) (node (lf 999917878962176198) (lf 9150422822457658785832) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 136905775554793) (lf 1157540562485264398) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 50031738740763) (lf 1134992876326379548) (lf 137452242026566) (lf 50031738740763)) (node (lf 17114325175) (lf 8043600154838469885976) (lf 17114325175) (lf 17114325175)) (node (lf 6241869853) (lf 9150512897748741242926) (lf 6241869853) (lf 6241869853)) (node (lf 2105597) (lf 16375881844) (lf 2105597) (lf 2105597))) (node (node (lf 10773096719422698307588) (lf 1135002771931029550) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 119310502125705) (lf 6863008536317934354460) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876163) (lf 9371873833230728282170) (lf 1876163) (lf 1876163)) (node (lf 3424553) (lf 1125974681821003784) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1161964990027087876) (lf 3350935) (lf 7453124193896525578252) (lf 1161964990027087876)) (node (lf 15503646889) (lf 1144021519950659638) (lf 15503646889) (lf 15503646889)) (node (lf 113263389532354) (lf 9371864809538799108124) (lf 113263389532354) (lf 113263389532354)) (node (lf 1621361844068098120) (lf 9371873840927309676616) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 24740957921293) (lf 3211631) (lf 1125977980355887118) (lf 24740957921293)) (node (lf 7583703081) (lf 1144046259834699888) (lf 7583703081) (lf 7583703081)) (node (lf 1522266157846519874) (lf 9150512888952648220702) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905641074869) (lf 141302814277665) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1269907) (lf 963849490866135056) (lf 134151425392676) (lf 1269907)) (node (lf 12685107355) (lf 9297870665461944008728) (lf 12685107355) (lf 12685107355)) (node (lf 14564368585) (lf 9150548923247225389096) (lf 14564368585) (lf 14564368585)) (node (lf 139105067032763) (lf 141297579819034) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 33537051025421) (lf 963857187447529502) (lf 137455329034356) (lf 33537051025421)) (node (lf 1515697) (lf 8043708241229526974488) (lf 1515697) (lf 1515697)) (node (lf 8523604059) (lf 9371864822732938641460) (lf 8523604059) (lf 8523604059)) (node (lf 3178761) (lf 1157552661676752978) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3424585) (lf 9395650572) (lf 11074117765)) (node (lf 11879653541) (lf 963882476215304259) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 7527028273677414498334) (lf 1695823) (lf 1695823)) (node (lf 8855486620552901755048) (lf 8855392030659290234956) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 918828891648401540) (lf 3277175) (lf 9002920913168100835342) (lf 918828891648401540)) (node (lf 64325255864371) (lf 6715326490739862650896) (lf 64325255864371) (lf 64325255864371)) (node (lf 1531274456747122770) (lf 6715398561528040243240) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1684415537923154006) (lf 725157614727577612) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14295670917) (lf 810731499300347928) (lf 13288128562) (lf 14295670917)) (node (lf 8389107741) (lf 9371702677753190219800) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357961290) (lf 9371864818334892130348) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672121417788) (lf 1318962) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1302559) (lf 1116985074618228776) (lf 1302559) (lf 1302559)) (node (lf 1468216364308684866) (lf 6715326497336932417564) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 14966972575) (lf 8855337975369133785142) (lf 14966972575) (lf 14966972575)) (node (lf 3211543) (lf 1157562559563251828) (lf 3211543) (lf 3211543)))) (node (node (node (lf 40134926082057) (lf 3277139) (lf 8560181039900245147660) (lf 40134926082057)) (node (lf 1523884) (lf 1135020368882270286) (lf 1523884) (lf 1523884)) (node (lf 999913480378728646) (lf 7379508364282998194206) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 201219084517454) (lf 9298122896727891165262) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 9961593105864873598986) (lf 3342715) (lf 945840589646479386) (lf 9961593105864873598986)) (node (lf 7986470967) (lf 9298077826646756917264) (lf 7986470967) (lf 7986470967)) (node (lf 7986667603) (lf 7822239234749645635624) (lf 7986667603) (lf 7986667603)) (node (lf 9372063017957968363702) (lf 1107974028415385612) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3825410057) (lf 774704900767768604) (lf 1126010965704917042) (lf 3825410057)) (node (lf 4228309039) (lf 9297942723055982067736) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855771) (lf 7822320302841473335342) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711704186634616894) (lf 13556596769) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270367) (lf 1144008871808360492) (lf 270367) (lf 270367)) (node (lf 1646665) (lf 7379454319987958022172) (lf 1646665) (lf 1646665)) (node (lf 1810641) (lf 9372080996614564446262) (lf 1810641) (lf 1810641)) (node (lf 3391773) (lf 7748371176069194350600) (lf 3391773) (lf 3391773)))) (node (node (node (lf 6198790635083801870468) (lf 3490145) (lf 9002704740385986658318) (lf 6198790635083801870468)) (node (lf 4228243471) (lf 1144031966183538774) (lf 4228243471) (lf 4228243471)) (node (lf 101553901283135817486237712) (lf 9371783745845017919518) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16846348531) (lf 9371927891819419615318) (lf 16846348531) (lf 16846348531))) (node (node (lf 26939175854089) (lf 711647910458277904) (lf 891797395863027738) (lf 26939175854089)) (node (lf 12416639157) (lf 7895909108658213191704) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 7896107275837910876200) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302812360920) (lf 1098966829294845966) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10404369013426501148682) (lf 774706001822973982) (lf 134153975529546) (lf 10404369013426501148682)) (node (lf 9371806279240076607646) (lf 7379535382582227583000) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369933) (lf 8855401021365870575662) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 16778535034) (lf 3195139) (lf 3195139))) (node (node (lf 95119098552453) (lf 1080962874132037667) (lf 95119098552453) (lf 95119098552453)) (node (lf 1044953874766045382) (lf 9371765730346996776988) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 133056343867586) (lf 9298122885732774887482) (lf 133056343867586) (lf 133056343867586)) (node (lf 3440941) (lf 127552476479496) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 6051225687487578062860) (lf 1204359)) (node (lf 15503581319) (lf 981891933633462330) (lf 15503581319) (lf 15503581319)) (node (lf 59928820162635) (lf 9298140883638609985564) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108608430249) (lf 9371909869724328706120) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81000834017446539126980612) (lf 3309935) (lf 127552879132686) (lf 81000834017446539126980612)) (node (lf 11879702673) (lf 1144052852273938467) (lf 11879702673) (lf 11879702673)) (node (lf 120410953375891) (lf 9371909846634584522782) (lf 120410953375891) (lf 120410953375891)) (node (lf 134705544077493) (lf 1157503178686709768) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12147957907) (lf 1080943082922860560) (lf 9076689887159191650340) (lf 12147957907)) (node (lf 16845856923) (lf 6641584554839210524696) (lf 16845856923) (lf 16845856923)) (node (lf 14564270233) (lf 9298239969427482083368) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663513274) (lf 141298250432548) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 10478164998020239958042) (lf 1080950779503992862) (lf 9224281872839343685702) (lf 10478164998020239958042)) (node (lf 2105521) (lf 9371873814539030609944) (lf 2105521) (lf 2105521)) (node (lf 6376054815) (lf 9298140896832749518900) (lf 6376054815) (lf 6376054815)) (node (lf 3244301) (lf 1157562557281550418) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3195211) (lf 1098955282677383180) (lf 13355786375)) (node (lf 11879653513) (lf 1135019264605519907) (lf 11879653513) (lf 11879653513)) (node (lf 43435743043599) (lf 8043537107742221467678) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930637) (lf 9371909871923351961676) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 25839664226315) (lf 3408249) (lf 9076842997451894620174) (lf 25839664226315)) (node (lf 11363716799950966136868) (lf 7600770206279531741200) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14564368595) (lf 8855220874082240544808) (lf 14564368595) (lf 14564368595)) (node (lf 136905775538391) (lf 738678858970333196) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 954862087250788484) (lf 918817891968114712) (lf 884786) (lf 954862087250788484)) (node (lf 16980091067) (lf 7895981166252251250712) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139091) (lf 9150666019036560490540) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067049149) (lf 111061479538738) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 52228882915343) (lf 819749693805658147) (lf 52228882915343) (lf 52228882915343)) (node (lf 127007486189767) (lf 7822131141761518780444) (lf 127007486189767) (lf 127007486189767)) (node (lf 761937) (lf 7896134305132256542774) (lf 761937) (lf 761937)) (node (lf 3326231) (lf 76974940848136) (lf 3326231) (lf 3326231)))) (node (node (node (lf 92918464454791) (lf 3424597) (lf 8560199054298754662412) (lf 92918464454791)) (node (lf 59926403915789) (lf 1080980466318344259) (lf 59926403915789) (lf 59926403915789)) (node (lf 999913480378695822) (lf 7600878300367170224158) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 7584194665) (lf 9298140911126400680014) (lf 7584194665) (lf 7584194665))) (node (node (lf 96217938927759) (lf 3441021) (lf 1107970178647736346) (lf 96217938927759)) (node (lf 135252682408119) (lf 8855364976076177129488) (lf 135252682408119) (lf 135252682408119)) (node (lf 119311441748167) (lf 9150404808059149271080) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372058511608756486326) (lf 88520215904270) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14563877001) (lf 837755297094647836) (lf 1126027458379579442) (lf 14563877001)) (node (lf 8523341871) (lf 7600869289869380583448) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675162) (lf 9150485876150976970798) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153061709118423230) (lf 14093533217) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1319071) (lf 927837185984806947) (lf 1319071) (lf 1319071)) (node (lf 12101532535098593321030) (lf 9150341751067296202780) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 2105561) (lf 8855337977568157040698) (lf 2105561) (lf 2105561)) (node (lf 3522845) (lf 9127215112) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7379454317793767399558) (lf 3195235) (lf 7748371179367729233934) (lf 7379454317793767399558)) (node (lf 11879702671) (lf 1117012562409111619) (lf 11879702671) (lf 11879702671)) (node (lf 14027448465) (lf 7896107270340352737310) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 9298276023513268551766) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849072140) (lf 783705504496336912) (lf 909811794372542490) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 6420178589958019465240) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 9371846801737359360040) (lf 8120901719) (lf 8120901719)) (node (lf 9445854496202495295672) (lf 1125988427059118094) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102814874558611) (lf 810734798842003486) (lf 14093746258) (lf 102814874558611)) (node (lf 499761) (lf 7600959361861928157208) (lf 499761) (lf 499761)) (node (lf 14832853197) (lf 9298239972726016966702) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 1157552660871446598) (lf 3260675) (lf 3260675))) (node (node (lf 125905424130181) (lf 1144013269854871604) (lf 125905424130181) (lf 125905424130181)) (node (lf 8560262142083443769480) (lf 7896044218846057807900) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 134155989721252) (lf 9298140900131284402234) (lf 134155989721252) (lf 134155989721252)) (node (lf 3162419) (lf 137448081276936) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1089541) (lf 3162439) (lf 738667308058443788) (lf 1089541)) (node (lf 126456052383878) (lf 1144016568389754938) (lf 126456052383878) (lf 126456052383878)) (node (lf 114912724082829) (lf 9372062967922403770396) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899561) (lf 9298239987019668127816) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112710479126669) (lf 3457393) (lf 137448483930126) (lf 112710479126669)) (node (lf 16174686381) (lf 7895891089861657165840) (lf 16174686381) (lf 16174686381)) (node (lf 8043744303020015894674) (lf 9371927861033094037534) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9150688575524852891828) (lf 17248092168) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14295670931) (lf 1134986279256612880) (lf 9076707901557701165092) (lf 14295670931)) (node (lf 4094124077) (lf 7527028270378879615000) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978123) (lf 9371765739143089799212) (lf 67626206978123) (lf 67626206978123)) (node (lf 2072701) (lf 1157533966891794468) (lf 2072701) (lf 2072701))) (node (node (lf 12684861595) (lf 1134993975837745182) (lf 9076843028238220197958) (lf 12684861595)) (node (lf 581699) (lf 9371909843336049639448) (lf 581699) (lf 581699)) (node (lf 14967070935) (lf 9372062981116543303732) (lf 14967070935) (lf 14967070935)) (node (lf 3260687) (lf 1126027460996972648) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1122313) (lf 3342667) (lf 111060070252556) (lf 1122313)) (node (lf 15637749897) (lf 954876376337989699) (lf 15637749897) (lf 15637749897)) (node (lf 100948774286038799349235726) (lf 7527046288075924013086) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1639378441600868428) (lf 9372026965513663807564) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 43433863553039) (lf 3506553) (lf 9224480000436622770190) (lf 43433863553039)) (node (lf 12685058213) (lf 9297870661063897497616) (lf 12685058213) (lf 12685058213)) (node (lf 1098999269854716114) (lf 7600869298665473605672) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775308983) (lf 17248124940) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5838725145) (lf 1080947480969109528) (lf 909835981346619442) (lf 5838725145)) (node (lf 12684992669) (lf 7379481339386699038744) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139035) (lf 7379508373079091216430) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153060609606779068) (lf 141302814277682) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 86441664369572614550798350) (lf 927836086473351212) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 127008023109831) (lf 9150296715071022415900) (lf 127008023109831) (lf 127008023109831)) (node (lf 729121) (lf 9371900852629469298742) (lf 729121) (lf 729121)) (node (lf 3490073) (lf 639585917232857096) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261111943) (lf 3424599) (lf 9224479999337111142412) (lf 110512261111943)) (node (lf 11879686309) (lf 1080981565829988387) (lf 11879686309) (lf 11879686309)) (node (lf 5436465225) (lf 7379535385880762466334) (lf 5436465225) (lf 5436465225)) (node (lf 140753663492304) (lf 9372026966613175435342) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 113811198828687) (lf 3359103) (lf 115459056353306) (lf 113811198828687)) (node (lf 3825655833) (lf 9372026932528314974224) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068499) (lf 7822257249148155150376) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445950943288) (lf 891801246435426318) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 32437673631771) (lf 981891931620196380) (lf 127556637229126) (lf 32437673631771)) (node (lf 12819325087) (lf 7527091320773662916632) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 7822347324439237607470) (lf 1810525) (lf 1810525)) (node (lf 1056893) (lf 15570575464) (lf 1056893) (lf 1056893))) (node (node (lf 303139) (lf 1080959575597277230) (lf 303139) (lf 303139)) (node (lf 12101532535098593320968) (lf 7379472334386467536924) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 9445732885817342951584) (lf 7896134307331279798330) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3227941) (lf 1044909887320375304) (lf 3227941) (lf 3227941)))) (node (node (node (lf 5033271307) (lf 3342691) (lf 9224110705267177717774) (lf 5033271307)) (node (lf 12819226767) (lf 1117024657037197347) (lf 12819226767) (lf 12819226767)) (node (lf 16174948553) (lf 7600977379558972555294) (lf 16174948553) (lf 16174948553)) (node (lf 68727329169461) (lf 9298239996915272777818) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 97316511015049) (lf 819734301515366416) (lf 9224480007033692536858) (lf 97316511015049)) (node (lf 16711622825) (lf 7379409281792660979736) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 7822347321140702724136) (lf 5973385241) (lf 5973385241)) (node (lf 68727731871803) (lf 10335821850) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120409073901723) (lf 878304192522305566) (lf 15570141288) (lf 120409073901723)) (node (lf 1564857) (lf 8855337958876459368472) (lf 1564857) (lf 1564857)) (node (lf 16980353237) (lf 7379517383576880857140) (lf 16980353237) (lf 16980353237)) (node (lf 3326211) (lf 1157560357452955718) (lf 3326211) (lf 3326211))) (node (node (lf 1026919682631073957) (lf 1080963973643681827) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 50033081278475) (lf 9297996768450533867548) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781959) (lf 9372026955618059157562) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 9002902895471056437256) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 548869) (lf 3473719) (lf 639588116256112652) (lf 548869)) (node (lf 11745435783) (lf 1135007169977540662) (lf 11745435783) (lf 11745435783)) (node (lf 12175256455500754599946) (lf 9371846795140289593372) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642281) (lf 8855365006862502707272) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 15944059559947) (lf 3309933) (lf 78072573739022) (lf 15944059559947)) (node (lf 3288702993) (lf 1135039060579942512) (lf 3288702993) (lf 3288702993)) (node (lf 50033618231379) (lf 7896134291938117009438) (lf 50033618231379) (lf 50033618231379)) (node (lf 134706483601589) (lf 9372081028500401651824) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7674638256168252850316) (lf 927820693310300176) (lf 115459727441956) (lf 7674638256168252850316)) (node (lf 67624193450035) (lf 8043492068447412797464) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384969) (lf 7896161319033439420456) (lf 14564384969) (lf 14564384969)) (node (lf 1702429936633724986) (lf 945844442769276954) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 981886983818403986) (lf 927828389891694622) (lf 16509747308) (lf 981886983818403986)) (node (lf 1548465) (lf 9371864807339775852568) (lf 1548465) (lf 1548465)) (node (lf 1826911) (lf 8043681235024925491252) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 141300801044554) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122437) (lf 3342663) (lf 738667311950757900) (lf 1122437)) (node (lf 10920940896786848227364) (lf 1135017065582231619) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 990906280989769868) (lf 6715371534432717832222) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136904835670185) (lf 8855365009061525962828) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112711552966797) (lf 3162487) (lf 7748542316153569624078) (lf 112711552966797)) (node (lf 1378133375302656034) (lf 8043483056850111528976) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 64327403610195) (lf 7379472340983537303592) (lf 64327403610195) (lf 64327403610195)) (node (lf 69827109511223) (lf 1157559253780561928) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14295670937) (lf 783709901133471768) (lf 9224416962136467374116) (lf 14295670937)) (node (lf 8389107765) (lf 8855193843688383250456) (lf 8389107765) (lf 8389107765)) (node (lf 50033349713947) (lf 7896107278036934131756) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366077) (lf 1125990077601628196) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14832345229) (lf 927833887449874467) (lf 9224480056511715786868) (lf 14832345229)) (node (lf 1728707) (lf 6198817663272125448220) (lf 1728707) (lf 1728707)) (node (lf 17114587351) (lf 7822320307239519846454) (lf 17114587351) (lf 17114587351)) (node (lf 3457297) (lf 137449758998636) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541666230281) (lf 3293521) (lf 135249326424076) (lf 22541666230281)) (node (lf 12550791341) (lf 1080977167783411779) (lf 12550791341) (lf 12550791341)) (node (lf 113813078204559) (lf 7600842271570151194654) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523751471) (lf 8043744299713359953998) (lf 8523751471) (lf 8523751471))) (node (node (lf 9961448981879765196810) (lf 3244411) (lf 9224110711864247484442) (lf 9961448981879765196810)) (node (lf 3825655859) (lf 8043618164838932889616) (lf 3825655859) (lf 3825655859)) (node (lf 6376054867) (lf 9371756729744811786280) (lf 6376054867) (lf 6376054867)) (node (lf 140204310323383) (lf 1157552656979132428) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 152837888065560) (lf 1143997876692082712) (lf 945866977925742642) (lf 152837888065560)) (node (lf 4228341807) (lf 8043564126041450856472) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356763) (lf 9371783754641110941742) (lf 138003676356763) (lf 138003676356763)) (node (lf 8523833439) (lf 13288128545) (lf 8523833439) (lf 8523833439))) (node (node (lf 8191210140627843104910) (lf 1135001672419213347) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486430125394151096454) (lf 6641584557038233780252) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105567) (lf 9150666024534118629430) (lf 2105567) (lf 2105567)) (node (lf 3293467) (lf 6051225685288554807304) (lf 3293467) (lf 3293467)))) (node (node (node (lf 110511187435657) (lf 3408225) (lf 7748326143371455447054) (lf 110511187435657)) (node (lf 103915460010125) (lf 1135024762163740739) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965257) (lf 8855274911780210950174) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 9372081013107238862932) (lf 16577896691) (lf 16577896691))) (node (node (lf 927837191354310790) (lf 684626312694005776) (lf 137449289236506) (lf 927837191354310790)) (node (lf 3825541145) (lf 6862891440528599253016) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568621101266) (lf 7527172394363048755240) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905775554777) (lf 1157552657113350158) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 50031738707979) (lf 1144000075715338268) (lf 115462277578826) (lf 50031738707979)) (node (lf 12819226783) (lf 9150404799263056248856) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 9298086850338686091310) (lf 6241820749) (lf 6241820749)) (node (lf 2105593) (lf 17248977012) (lf 2105593) (lf 2105593))) (node (node (lf 10773132748219717271556) (lf 1144009971319988270) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128106595147913) (lf 7379517370382741323804) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990887) (lf 8043735281518988918842) (lf 1990887) (lf 1990887)) (node (lf 3457321) (lf 108860778528776) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 7748272099076415275020) (lf 1106053)) (node (lf 15503532167) (lf 918836583665786938) (lf 15503532167) (lf 15503532167)) (node (lf 119860459299010) (lf 8855401011470265925660) (lf 119860459299010) (lf 119860459299010)) (node (lf 1621361844068098088) (lf 9150539933640156676168) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 42333143965709) (lf 3244399) (lf 108861181181966) (lf 42333143965709)) (node (lf 7583703057) (lf 1135043453861691459) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 9371873817837565493278) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461525) (lf 17247862817) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1728659) (lf 963849490866397200) (lf 135250937036836) (lf 1728659)) (node (lf 16845873339) (lf 9371657641756916432920) (lf 16845873339) (lf 16845873339)) (node (lf 16711885013) (lf 9371909852132142661672) (lf 16711885013) (lf 16711885013)) (node (lf 140204578857147) (lf 1157559254988521498) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 51129237069837) (lf 963857187447791646) (lf 137455463252086) (lf 51129237069837)) (node (lf 1515681) (lf 8855364980474223640600) (lf 1515681) (lf 1515681)) (node (lf 6376087583) (lf 9298086853637220974644) (lf 6376087583) (lf 6376087583)) (node (lf 3211529) (lf 141301337915474) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1351813) (lf 3457353) (lf 909804095509250060) (lf 1351813)) (node (lf 12416524453) (lf 981896874993221667) (lf 12416524453) (lf 12416524453)) (node (lf 44535523139655) (lf 7600815249972386922526) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150634525732254580904) (lf 9371900864724097204300) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918828892453707908) (lf 3309943) (lf 9076707889463073259534) (lf 918828892453707908)) (node (lf 64324987412517) (lf 6862900443329807499280) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262711230546) (lf 7379481348182792060968) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1684415537923153974) (lf 1157503178955145228) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 810733705035399300) (lf 878300893584719896) (lf 13556596786) (lf 810733705035399300)) (node (lf 12685107381) (lf 6420241640352802766872) (lf 12685107381) (lf 12685107381)) (node (lf 104575551798932480008470554) (lf 7896134299634698403884) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792886373586534460) (lf 1056818) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2080595983) (lf 1144006672785104936) (lf 2080595983) (lf 2080595983)) (node (lf 1468220762355195970) (lf 6862900449926877265948) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 17114587295) (lf 9150485880549023481910) (lf 17114587295) (lf 17114587295)) (node (lf 3227927) (lf 1126035157578367094) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9740061028098951421956) (lf 3293523) (lf 891789699281633292) (lf 9740061028098951421956)) (node (lf 1523886) (lf 1144027563506122819) (lf 1523886) (lf 1523886)) (node (lf 8191291231262545068174) (lf 7600869293167915466782) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 201219084517422) (lf 9371909873022863589454) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 87420906365063) (lf 3375485) (lf 1044919782925025306) (lf 87420906365063)) (node (lf 11437512784544570728498) (lf 9371864802941729341456) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 7986733143) (lf 7896026211044618059816) (lf 7986733143) (lf 7986733143)) (node (lf 9372063017957968232630) (lf 1157560353560641548) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 5972893705) (lf 783712100156727324) (lf 1108000964973576242) (lf 5972893705)) (node (lf 4228309023) (lf 9371729699350954491928) (lf 4228309023) (lf 4228309023)) (node (lf 138003407790235) (lf 7896107279136445759534) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153061709118619870) (lf 13557309514) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 270365) (lf 819750793317302307) (lf 270365) (lf 270365)) (node (lf 57729796874311) (lf 7600815248872875294748) (lf 57729796874311) (lf 57729796874311)) (node (lf 2105565) (lf 7822320309438543102010) (lf 2105565) (lf 2105565)) (node (lf 3440925) (lf 8560027915313891016712) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7379382255801213173892) (lf 3514795) (lf 9224065669270903930894) (lf 7379382255801213173892)) (node (lf 1360121175547961358) (lf 1080983764853276707) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 14027448525) (lf 7527172388865490616350) (lf 14027448525) (lf 14027448525)) (node (lf 16577880275) (lf 9150666042126304673878) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898505) (lf 756683904920084496) (lf 9002902905366661087258) (lf 44531361898505)) (node (lf 12416639145) (lf 8043483061248158040088) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 8043681228427855724584) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360888) (lf 1157559254183215118) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 87421711769747) (lf 783713199668355102) (lf 135253487173706) (lf 87421711769747)) (node (lf 516157) (lf 7600896311467144855576) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 9150548926545760272430) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 17249026170) (lf 3219847) (lf 3219847))) (node (node (lf 125905692598437) (lf 1116991671687872547) (lf 125905692598437) (lf 125905692598437)) (node (lf 972891882211819656) (lf 7379535384781250838556) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16443580645) (lf 9371909862027747311674) (lf 16443580645) (lf 16443580645)) (node (lf 3457325) (lf 9127690248) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 84671790792716) (lf 1597575)) (node (lf 100067236446342) (lf 1080966172666970147) (lf 100067236446342) (lf 100067236446342)) (node (lf 59928551710733) (lf 9371927859933582409756) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803301) (lf 8855419050058031251528) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81000834017453136196747268) (lf 3342703) (lf 9530343438) (lf 81000834017453136196747268)) (node (lf 16174686383) (lf 1144052852273938499) (lf 16174686383) (lf 16174686383)) (node (lf 133605092909203) (lf 8855419026968287068190) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040563618513108) (lf 9127075848) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295441555) (lf 1116971880478433296) (lf 7748542328248197529636) (lf 14295441555)) (node (lf 1126004373065261210) (lf 6715371531134182948888) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711884953) (lf 9372026945722454507560) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663316666) (lf 11007172644) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 85837127663781805736280076) (lf 1080950779504255006) (lf 945864780647383110) (lf 85837127663781805736280076)) (node (lf 2105505) (lf 7896161310237346398232) (lf 2105505) (lf 2105505)) (node (lf 8523604047) (lf 9371927873127721943092) (lf 8523604047) (lf 8523604047)) (node (lf 3162383) (lf 141302814310504) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1171591) (lf 3244363) (lf 1107962482066341900) (lf 1171591)) (node (lf 15637815465) (lf 1135019264605519939) (lf 15637815465) (lf 15637815465)) (node (lf 52232104534031) (lf 9150341752166807830558) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727060930605) (lf 8855419052257054507084) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43431850270731) (lf 3424633) (lf 9224416950041839468558) (lf 43431850270731)) (node (lf 12416622757) (lf 7895918111459421437968) (lf 12416622757) (lf 12416622757)) (node (lf 134705007206611) (lf 9150368779262130241576) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775538359) (lf 1157515273583230988) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 954862087519223940) (lf 927825091357073432) (lf 16375513138) (lf 954862087519223940)) (node (lf 12685058221) (lf 6641611576436974796824) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439131) (lf 9372026947921477763116) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 141300800766002) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 4228112399) (lf 918828887084204067) (lf 4228112399) (lf 4228112399)) (node (lf 113812943986823) (lf 7895918118056491204636) (lf 113812943986823) (lf 113812943986823)) (node (lf 1056861) (lf 8043708257722201391158) (lf 1056861) (lf 1056861)) (node (lf 3408153) (lf 7305541231908302716936) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110510650499207) (lf 3473749) (lf 9076707888363561631756) (lf 110510650499207)) (node (lf 11068316686594672459788) (lf 1117009263874179139) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 999912930287337614) (lf 7896026205547059920926) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584194641) (lf 9371927887421373104206) (lf 7584194641) (lf 7584194641))) (node (node (lf 113811198713999) (lf 3473789) (lf 1125984577425653786) (lf 113811198713999)) (node (lf 1515577) (lf 9150512881256066826256) (lf 1515577) (lf 1515577)) (node (lf 135804250415315) (lf 9371765736944066543656) (lf 135804250415315) (lf 135804250415315)) (node (lf 2039929) (lf 141296774037518) (lf 2039929) (lf 2039929))) (node (node (lf 14564139161) (lf 878304192388087836) (lf 1126035154961088562) (lf 14564139161)) (node (lf 8523341855) (lf 7896017195049270280216) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029609626) (lf 7600977388355065577518) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153061708849987774) (lf 14094180434) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1319069) (lf 963865983540641827) (lf 1319069) (lf 1319069)) (node (lf 12101460473106039095304) (lf 9297915703657241051164) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1777825) (lf 9150485882748046737466) (lf 1777825) (lf 1777825)) (node (lf 3359007) (lf 891787497708077064) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7379454317793767399556) (lf 3228003) (lf 8560027918612425900046) (lf 7379454317793767399556)) (node (lf 1564847) (lf 1135026961187029059) (lf 1564847) (lf 1564847)) (node (lf 14027432137) (lf 8043681222930297585694) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 9372062999808240975958) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849072136) (lf 810727101253836816) (lf 9076743924857162055706) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 6641539518842936737816) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 8855355982071061905448) (lf 5973401625) (lf 5973401625)) (node (lf 2056315) (lf 1157562552718147598) (lf 2056315) (lf 2056315))) (node (node (lf 120407060603027) (lf 819741997224189982) (lf 134154512400466) (lf 120407060603027)) (node (lf 1056829) (lf 7822320290746845429784) (lf 1056829) (lf 1056829)) (node (lf 16980353243) (lf 9372026949020989390894) (lf 16980353243) (lf 16980353243)) (node (lf 3285391) (lf 141300532609094) (lf 3285391) (lf 3285391))) (node (node (lf 125906229502117) (lf 927841584031383587) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044953874766045320) (lf 8043618171436002656284) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16577798375) (lf 9371927876426256826426) (lf 16577798375) (lf 16577798375)) (node (lf 3195187) (lf 7453376393276635529224) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 872488965) (lf 3211591) (lf 90169349013516) (lf 872488965)) (node (lf 126456052433030) (lf 927851479636181059) (lf 126456052433030) (lf 126456052433030)) (node (lf 121509793849485) (lf 9372080982320913285148) (lf 121509793849485) (lf 121509793849485)) (node (lf 128108474212521) (lf 9372026963314640552008) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112711552868493) (lf 3482023) (lf 7748524301755060109326) (lf 112711552868493)) (node (lf 11879653521) (lf 8855121781696298680336) (lf 11879653521) (lf 11879653521)) (node (lf 8929188018558074372242) (lf 9298239963929923944478) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298262528114529304756) (lf 1157533965012746248) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12147990681) (lf 1143993478645571600) (lf 9224281854147646013476) (lf 12147990681)) (node (lf 4094124061) (lf 7600815246673852039192) (lf 4094124061) (lf 4094124061)) (node (lf 51133398212635) (lf 7379535393577343860780) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732084845) (lf 909817295487451172) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14832345243) (lf 1134993975838007326) (lf 9224416980828165046342) (lf 14832345243)) (node (lf 614467) (lf 8855419023669752184856) (lf 614467) (lf 614467)) (node (lf 14967070927) (lf 9372080995515052818484) (lf 14967070927) (lf 14967070927)) (node (lf 3293455) (lf 1157562558757945448) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13745036271621) (lf 3391821) (lf 115458116829196) (lf 13745036271621)) (node (lf 101716168319113) (lf 963883575726948419) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912858300615) (lf 8043555122140730982430) (lf 114912858300615) (lf 114912858300615)) (node (lf 1639378441600868396) (lf 9298276018015710412876) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 25840603750411) (lf 3539321) (lf 90170288537626) (lf 25840603750411)) (node (lf 134702859460773) (lf 9371657637358869921808) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 7822230227550390878248) (lf 1761367) (lf 1761367)) (node (lf 140204310421719) (lf 891801246301208588) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5838921753) (lf 1080947480969371672) (lf 945864778902454322) (lf 5838921753)) (node (lf 16980091053) (lf 7527055291976643887128) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066955) (lf 7896026214343152943150) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153060609204125884) (lf 17247862834) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 122608365592731) (lf 981879282806915107) (lf 122608365592731) (lf 122608365592731)) (node (lf 118211393151111) (lf 9297870667660967264284) (lf 118211393151111) (lf 118211393151111)) (node (lf 106390194915959185433296928) (lf 8855401025763917086774) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522841) (lf 78074452492296) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92918464454789) (lf 3359067) (lf 6051225688587089690638) (lf 92918464454789)) (node (lf 11879686285) (lf 1080981565829988419) (lf 11879686285) (lf 11879686285)) (node (lf 7583965263) (lf 7527109338470707314718) (lf 7583965263) (lf 7583965263)) (node (lf 140753663492272) (lf 9372062995410194464846) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 783713206245908614) (lf 3383707) (lf 127553684439066) (lf 783713206245908614)) (node (lf 8120639543) (lf 9372080975723843518480) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 7896044225443127574568) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 1157533965415399438) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50029859676187) (lf 1080949679992365084) (lf 13288439878) (lf 50029859676187)) (node (lf 17114325179) (lf 7600878297068635340824) (lf 17114325179) (lf 17114325179)) (node (lf 6241869909) (lf 7896134300734210031662) (lf 6241869909) (lf 6241869909)) (node (lf 1056889) (lf 17248878696) (lf 1056889) (lf 1056889))) (node (node (lf 417827) (lf 1116988373152940067) (lf 417827) (lf 417827)) (node (lf 128107132035271) (lf 8043555121041219354652) (lf 128107132035271) (lf 128107132035271)) (node (lf 23757078562) (lf 8043708259921224646714) (lf 23757078562) (lf 23757078562)) (node (lf 3260709) (lf 74774038855688) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1812062219) (lf 3178857) (lf 9529868302) (lf 1812062219)) (node (lf 3288719405) (lf 1117024657037197379) (lf 3288719405) (lf 3288719405)) (node (lf 14027399313) (lf 8043699237328807100446) (lf 14027399313) (lf 14027399313)) (node (lf 1675407239156768820) (lf 9372026973210245202010) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 97316510998665) (lf 837748700024881168) (lf 11006263332) (lf 97316510998665)) (node (lf 16711622809) (lf 7526983234382605828120) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 7896134297435675148328) (lf 8120901705) (lf 8120901705)) (node (lf 69827243499579) (lf 17248239642) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 120409073868947) (lf 900806791724818462) (lf 134155988795496) (lf 120409073868947)) (node (lf 1564849) (lf 9150485864056349065240) (lf 1564849) (lf 1564849)) (node (lf 14832803997) (lf 9371765743541136310324) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 1157562556476244038) (lf 3350935) (lf 3350935))) (node (node (lf 1026915284316102788) (lf 1080963973643788342) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12175256455500821782594) (lf 9371783744745506291740) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 2023655) (lf 9372080998813587701818) (lf 2023655) (lf 2023655)) (node (lf 3326259) (lf 8560199052099731406856) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 286731) (lf 3506487) (lf 78074720927756) (lf 286731)) (node (lf 15503581353) (lf 1144014369366392867) (lf 15503581353) (lf 15503581353)) (node (lf 120410416455883) (lf 8043699236229295472668) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129453998121) (lf 9150512912042392404040) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 15944059559941) (lf 3342701) (lf 1098956382189010958) (lf 15944059559941)) (node (lf 7583703085) (lf 1144046255204073507) (lf 7583703085) (lf 7583703085)) (node (lf 1522263958689046594) (lf 8043708244528061857822) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139104933028053) (lf 9372081032898448162936) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252850312) (lf 927820693310562320) (lf 127554355527716) (lf 7674638256168252850312)) (node (lf 67623924949019) (lf 8855148807692109463576) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885015) (lf 8043744278822639026216) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140443) (lf 1157540563290570778) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 981886983952621714) (lf 927828389891956766) (lf 16778215532) (lf 981886983952621714)) (node (lf 1548449) (lf 7822347312344609701912) (lf 1548449) (lf 1548449)) (node (lf 6376087639) (lf 8855337974269622157364) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 1157559258209747018) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3375433) (lf 9076536751577721241612) (lf 11074084997)) (node (lf 10920940896786848227336) (lf 1144024264971190339) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 120960038027404) (lf 6862945487022662680606) (lf 120960038027404) (lf 120960038027404)) (node (lf 9150666052579048063176) (lf 9150512914241415659596) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 774704907479523460) (lf 3211639) (lf 8560199055398266290190) (lf 774704907479523460)) (node (lf 1378133375436873762) (lf 6198817656675055681552) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 64327672045651) (lf 7600833269868454576168) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440148023) (lf 1157560353292206088) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14295474309) (lf 783709902542848024) (lf 1107975676206350372) (lf 14295474309)) (node (lf 4094009373) (lf 9150341748868272947224) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694811) (lf 9150485875051465343020) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658419772) (lf 1157562554194542628) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14832607389) (lf 1080956277062172707) (lf 14832607389) (lf 14832607389)) (node (lf 1630279) (lf 6346391615862070296604) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 7896107283534492270646) (lf 14967038111) (lf 14967038111)) (node (lf 3490065) (lf 141304022384748) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133852274697) (lf 3195219) (lf 137448349712396) (lf 40133852274697)) (node (lf 12483674284) (lf 1135020364117164067) (lf 12483674284) (lf 12483674284)) (node (lf 122609439694991) (lf 8043564129339985739806) (lf 122609439694991) (lf 122609439694991)) (node (lf 7583948847) (lf 8855401038958056620110) (lf 7583948847) (lf 7583948847))) (node (node (lf 9961593097067841052682) (lf 3277179) (lf 10335174682) (lf 9961593097067841052682)) (node (lf 4228309043) (lf 7600959357463881646096) (lf 4228309043) (lf 4228309043)) (node (lf 65426781003847) (lf 7379517376979811090472) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310192311) (lf 141296640294924) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 152837888065566) (lf 711654505380560924) (lf 1044946171204288562) (lf 152837888065566)) (node (lf 4228341791) (lf 8855220865286147522584) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855819) (lf 7527172397661583638574) (lf 138003407855819) (lf 138003407855819)) (node (lf 8523833407) (lf 13288874054) (lf 8523833407) (lf 8523833407))) (node (node (lf 999903581619609742) (lf 1135001672419401772) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8486466154191170060422) (lf 6715371533333206204444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1826977) (lf 9372026953419035902006) (lf 1826977) (lf 1826977)) (node (lf 3326235) (lf 84671522357256) (lf 3326235) (lf 3326235)))) (node (node (node (lf 110512261177481) (lf 3440993) (lf 8559982882616152113166) (lf 110512261177481)) (node (lf 846773498580074636) (lf 1144031961552699427) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436416017) (lf 9150422816960100646942) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 8855419057754612645974) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 702640709056036880) (lf 7748524308352129875994) (lf 1187857)) (node (lf 8120639529) (lf 7379400274593406222360) (lf 8120639529) (lf 8120639529)) (node (lf 1108004270019068102) (lf 7600959370658021179432) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905775456441) (lf 88520216379406) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10404224882845128286218) (lf 756691601501478942) (lf 127556905664586) (lf 10404224882845128286218)) (node (lf 17114325167) (lf 9297978751853001097240) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 8855392014166615818286) (lf 8389369941) (lf 8389369941)) (node (lf 2105585) (lf 16510099574) (lf 2105585) (lf 2105585))) (node (node (lf 10773132750418740527108) (lf 819754091852234787) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128107132035209) (lf 7896026204447548293148) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892547) (lf 8043744288718243676218) (lf 1892547) (lf 1892547)) (node (lf 3506473) (lf 111059801817096) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 8559928838321111941132) (lf 1204357)) (node (lf 12282355847) (lf 927843783054671907) (lf 12282355847) (lf 12282355847)) (node (lf 119860593516738) (lf 8855419025868775440412) (lf 119860593516738) (lf 119860593516738)) (node (lf 1621357445551554600) (lf 8855401035659521736776) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 42334217707533) (lf 3260783) (lf 111060204470286) (lf 42334217707533)) (node (lf 11879702701) (lf 1144050653250650147) (lf 11879702701) (lf 11879702701)) (node (lf 133605361361107) (lf 8043735266125826129950) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461493) (lf 141303619682337) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161240211) (lf 981863889644314640) (lf 137449960325156) (lf 14161240211)) (node (lf 12819325083) (lf 6346436649659320827928) (lf 12819325083) (lf 12819325083)) (node (lf 14564368537) (lf 8855419032465845207080) (lf 14564368537) (lf 14564368537)) (node (lf 140204578660539) (lf 1157560354500165658) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10478020867438799962124) (lf 981871586225709086) (lf 8560199086184591867974) (lf 10478020867438799962124)) (node (lf 2105529) (lf 9150512885654113337368) (lf 2105529) (lf 2105529)) (node (lf 6376054863) (lf 8855419039062914973748) (lf 6376054863) (lf 6376054863)) (node (lf 3293449) (lf 1157559258746617938) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3490121) (lf 1044912086343630860) (lf 9597689991)) (node (lf 11342749833) (lf 1080976068271767587) (lf 11342749833) (lf 11342749833)) (node (lf 44535523139599) (lf 7822176178857304195102) (lf 44535523139599) (lf 44535523139599)) (node (lf 9150666052579047833768) (lf 8855401037858544992332) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7527046286980976582788) (lf 3342711) (lf 9224281842053018107918) (lf 7527046286980976582788)) (node (lf 11363464596172608782372) (lf 7379409277394614468624) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1531287651155091538) (lf 7600842277067709333544) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1684412239320891446) (lf 725164211797442572) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 954848893111255172) (lf 837753098071392280) (lf 14093533234) (lf 954848893111255172)) (node (lf 12685107373) (lf 7379472332187444281368) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961242) (lf 9371909854331165917228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245789) (lf 2105394) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 4228112411) (lf 783720897659125804) (lf 4228112411) (lf 4228112411)) (node (lf 1468220762757849154) (lf 7379409283991684235292) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 778329) (lf 9371846809433940754486) (lf 778329) (lf 778329)) (node (lf 3277079) (lf 1157562559697469558) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205152083120300036) (lf 3342675) (lf 9224263826554996965388) (lf 9740205152083120300036)) (node (lf 1417261) (lf 1144027568137027662) (lf 1417261) (lf 1417261)) (node (lf 936862535504150670) (lf 8043591150937750011934) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 201218144714798) (lf 8855419053356566134862) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 96216999387271) (lf 3391869) (lf 84669643505690) (lf 96216999387271)) (node (lf 16577405111) (lf 7896134284241535614992) (lf 16577405111) (lf 16577405111)) (node (lf 7986667591) (lf 8043600163634562908200) (lf 7986667591) (lf 7986667591)) (node (lf 9150697582724241866934) (lf 725164211931660302) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330573028833030774792) (lf 810733698323603484) (lf 1126015363751493682) (lf 10330573028833030774792)) (node (lf 8523341879) (lf 6715425574329711493144) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029675210) (lf 8043681231726390607918) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153061709118619838) (lf 13557047370) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 270361) (lf 819750794189783086) (lf 270361) (lf 270361)) (node (lf 57730333745223) (lf 7895963154052764991516) (lf 57730333745223) (lf 57730333745223)) (node (lf 1810593) (lf 7896107285733515526202) (lf 1810593) (lf 1810593)) (node (lf 3473693) (lf 738665112927502344) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7379454313395251101828) (lf 3539297) (lf 90169483231246) (lf 7379454313395251101828)) (node (lf 1450159) (lf 1080983764853276739) (lf 1450159) (lf 1450159)) (node (lf 14027448521) (lf 7600959365160463040542) (lf 14027448521) (lf 14027448521)) (node (lf 16846315731) (lf 9298239994716249522262) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361882121) (lf 774698303698001936) (lf 9076689881661633511450) (lf 44531361882121)) (node (lf 12416639129) (lf 6198817661073102192664) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 9150485872852442087464) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812229816) (lf 1107974028549603342) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102815008792731) (lf 783713201077731358) (lf 137452510462026) (lf 102815008792731)) (node (lf 516153) (lf 7896044216647034552344) (lf 516153) (lf 516153)) (node (lf 8389369885) (lf 9371909855430677545006) (lf 8389369885) (lf 8389369885)) (node (lf 3227907) (lf 1157536168196784198) (lf 3227907) (lf 3227907))) (node (node (lf 99517145063557) (lf 1116991671687995444) (lf 99517145063557) (lf 99517145063557)) (node (lf 1044949476249747592) (lf 7527109337371195686940) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638241445) (lf 8855419042361449857082) (lf 15638241445) (lf 15638241445)) (node (lf 3506477) (lf 134149546344456) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 7305604284502109274124) (lf 1597587)) (node (lf 126456052433064) (lf 1080966172667043898) (lf 126456052433064) (lf 126456052433064)) (node (lf 12249052440094493458444) (lf 9298239962830412316700) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132506789388457) (lf 9150566955237920948296) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 95117487743109) (lf 3408241) (lf 134149948997646) (lf 95117487743109)) (node (lf 11879686313) (lf 1144052856904466556) (lf 11879686313) (lf 11879686313)) (node (lf 133605361344659) (lf 9150566932148176764958) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040563618513076) (lf 10805641224) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12147990675) (lf 1116971880478695440) (lf 8560199067492894195748) (lf 12147990675)) (node (lf 1548349) (lf 6862945483724127797272) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 9372062974519473537064) (lf 1794139) (lf 1794139)) (node (lf 1135045111048782010) (lf 11006910500) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10478164998020239958028) (lf 1116979577059827742) (lf 9002956972751445442630) (lf 10478164998020239958028)) (node (lf 9445588753034933305504) (lf 8043744270026546003992) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6375989279) (lf 9298239976024551850036) (lf 6375989279) (lf 6375989279)) (node (lf 3211535) (lf 1157559260223012968) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355835527) (lf 3260747) (lf 1125976880844259340) (lf 13355835527)) (node (lf 12416524425) (lf 1144026463994478659) (lf 12416524425) (lf 12416524425)) (node (lf 5302214671) (lf 6862963501421172195358) (lf 5302214671) (lf 5302214671)) (node (lf 62129722466349) (lf 9150666036628746534988) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 25840603766799) (lf 3449251) (lf 9076897040647423164430) (lf 25840603766799)) (node (lf 134702591025317) (lf 8043492064049366286352) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832804051) (lf 6715425583125804515368) (lf 14832804051) (lf 14832804051)) (node (lf 140204444672215) (lf 88520081686540) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 954862087519273092) (lf 927848735823216664) (lf 16509747250) (lf 954862087519273092)) (node (lf 12685058205) (lf 6715398552731947221016) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139083) (lf 9372062976718496792620) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975676) (lf 141301337702450) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6375596047) (lf 918828887084392492) (lf 6375596047) (lf 6375596047)) (node (lf 127008023060679) (lf 8043492070646436053020) (lf 127008023060679) (lf 127008023060679)) (node (lf 729169) (lf 9150512902146787754038) (lf 729169) (lf 729169)) (node (lf 3424537) (lf 7453115184498247565320) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92919001325703) (lf 3539285) (lf 9224281840953506480140) (lf 92919001325703)) (node (lf 11068532865974057410596) (lf 1144030862041055299) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1712209) (lf 8043600158137004769310) (lf 1712209) (lf 1712209)) (node (lf 7584194609) (lf 9150666037728258162766) (lf 7584194609) (lf 7584194609))) (node (node (lf 96217938911367) (lf 3506557) (lf 108861986488346) (lf 96217938911367)) (node (lf 3825655861) (lf 9371909838938003128336) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415303) (lf 7379535391378320605224) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393833) (lf 10805690382) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 972878685320454280) (lf 963856087936163868) (lf 111063962566726) (lf 972878685320454280)) (node (lf 12819325111) (lf 6863008534118911098904) (lf 12819325111) (lf 12819325111)) (node (lf 9224362949183415074970) (lf 8855355985369596788782) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105473) (lf 14093918290) (lf 2105473) (lf 2105473))) (node (node (lf 1319065) (lf 963865983540813870) (lf 1319065) (lf 1319065)) (node (lf 12101532530700077023240) (lf 9371702679952213475356) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 2105553) (lf 8043699252721969889338) (lf 2105553) (lf 2105553)) (node (lf 3178789) (lf 909801896485994504) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006739467) (lf 3260771) (lf 738668411462385678) (lf 1006739467)) (node (lf 1433743) (lf 1144034160575987779) (lf 1433743) (lf 1433743)) (node (lf 16174948557) (lf 9150485867354883948574) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867061) (lf 9372081014206750490710) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82209907429036952849055752) (lf 810727102260609040) (lf 9076897047244492931098) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 6715326495137909162008) (lf 16711622837) (lf 16711622837)) (node (lf 5973385289) (lf 9298077839840896450600) (lf 5973385289) (lf 5973385289)) (node (lf 69827377979483) (lf 141297579343898) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120409073885339) (lf 819741998096760862) (lf 135254024044626) (lf 120409073885339)) (node (lf 96718788214909369626001440) (lf 7896107267041817853976) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853149) (lf 9372062977818008420398) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 1157559257941311558) (lf 3293443) (lf 3293443))) (node (node (lf 125905692565637) (lf 927841584031490102) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 8855274910680699322396) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 9150666026733141884986) (lf 15638257863) (lf 15638257863)) (node (lf 3227955) (lf 8560181037701221892104) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 2483101701) (lf 3227975) (lf 7453223273088327909388) (lf 2483101701)) (node (lf 1384489) (lf 1080973869248479267) (lf 1384489) (lf 1384489)) (node (lf 120960239378634) (lf 6346436652957855711262) (lf 120960239378634) (lf 120960239378634)) (node (lf 136905372803273) (lf 9372062992111659581512) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 95118293049477) (lf 3506545) (lf 8560181040999756775438) (lf 95118293049477)) (node (lf 16174686377) (lf 9297843639466133225488) (lf 16174686377) (lf 16174686377)) (node (lf 8929206032956583854226) (lf 9372026940224896368670) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040562678857908) (lf 1157540562082611208) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14295474329) (lf 711652308504789016) (lf 9076743930354720194596) (lf 14295474329)) (node (lf 8389107771) (lf 7822176175558769311768) (lf 8389107771) (lf 8389107771)) (node (lf 52232909905947) (lf 8043618180232095678508) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732019293) (lf 1157540563961659428) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 103914386186381) (lf 1144001175226966046) (lf 8560235117180634153034) (lf 103914386186381)) (node (lf 680003) (lf 9372026936926361485336) (lf 680003) (lf 680003)) (node (lf 17114587355) (lf 7379535399074901999670) (lf 17114587355) (lf 17114587355)) (node (lf 3375377) (lf 141303619682412) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541129293829) (lf 3457357) (lf 127552744914956) (lf 22541129293829)) (node (lf 128105521160357) (lf 981897974504865859) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912858300559) (lf 9371720695450234617886) (lf 114912858300559) (lf 114912858300559)) (node (lf 1639371844329504812) (lf 9372062994310682837068) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 43432789794827) (lf 3187075) (lf 7453223280784909303834) (lf 43432789794827)) (node (lf 16443154597) (lf 8043564121643404345360) (lf 16443154597) (lf 16443154597)) (node (lf 5973401683) (lf 7896017203845363302440) (lf 5973401683) (lf 5973401683)) (node (lf 140204310421687) (lf 909815644810723340) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5838921759) (lf 1116976278524944408) (lf 1044943972181000242) (lf 5838921759)) (node (lf 16980091037) (lf 7600842268271616311320) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066907) (lf 9150404811357684154414) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089087) (lf 141303619682354) (lf 2089087) (lf 2089087))) (node (node (lf 855771900802187406) (lf 981879282807103532) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 127008023044231) (lf 9371657643955939688476) (lf 127008023044231) (lf 127008023044231)) (node (lf 1827037) (lf 9371909859828724056118) (lf 1827037) (lf 1827037)) (node (lf 3195163) (lf 7453124191697502322696) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110510650499205) (lf 3440987) (lf 693632411296284686) (lf 110510650499205)) (node (lf 12684992677) (lf 1117010363385823267) (lf 12684992677) (lf 12684992677)) (node (lf 5436448841) (lf 7822257243650597011486) (lf 5436448841) (lf 5436448841)) (node (lf 140753663295664) (lf 9372081009808703979598) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 927828394321764486) (lf 3506559) (lf 10335649818) (lf 927828394321764486)) (node (lf 3825639465) (lf 5829873772398985314328) (lf 3825639465) (lf 3825639465)) (node (lf 135804653068487) (lf 8043618178033072422952) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955258445145505848) (lf 909815644944941070) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 50029725442059) (lf 1116978477548462108) (lf 134153707094086) (lf 50029725442059)) (node (lf 12819292335) (lf 7822239225953552613400) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 8043708253324154880046) (lf 6241869901) (lf 6241869901)) (node (lf 1056881) (lf 1319020) (lf 1056881) (lf 1056881))) (node (node (lf 1351717) (lf 1116988373153112110) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 9371720694350722990108) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892581) (lf 9150512904345811009594) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 1098953083654127624) (lf 3309861) (lf 3309861)))) (node (node (node (lf 5033287691) (lf 3211625) (lf 891790796242960398) (lf 5033287691)) (node (lf 3288719377) (lf 1117024662070427760) (lf 3288719377) (lf 3288719377)) (node (lf 16174948497) (lf 8855355976573503766558) (lf 16174948497) (lf 16174948497)) (node (lf 1675407238955171892) (lf 9372081016405773746266) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 114908697043081) (lf 900799095143424016) (lf 909817289648783396) (lf 114908697043081)) (node (lf 1531963) (lf 7600770210677578252312) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 8855364989270316662824) (lf 5973286937) (lf 5973286937)) (node (lf 1702429936701104218) (lf 1157533966220705818) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 837756402579759250) (lf 900806791725080606) (lf 135255500439656) (lf 837756402579759250)) (node (lf 1564833) (lf 9298059816646293913624) (lf 1564833) (lf 1564833)) (node (lf 16980353229) (lf 8043618184630142189620) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 945866983227408458) (lf 3416479) (lf 3416479))) (node (node (lf 1026919682362613892) (lf 1116992771199516707) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 99739700883462732043010058) (lf 7896107269240841109532) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892551) (lf 8855355999663247949896) (lf 1892551) (lf 1892551)) (node (lf 3391797) (lf 909801898767892488) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p38007 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ea949cb0708f64a463118662a51f006c01d801f003a074407680eb007e00f402085b524ca15b41c081ad12d22bbc57d8189025a04bc80e850b12420afc11886f31612410c1f883f5207e00e42ff85cb08de1b5c25d83c909ba41124b4c189248a13b428785130a2a142409a8c2918e631c463b85690eba4a3c61c832712d14a3e1be8379250f07a4133456d831206b42b68f2715de2bec9438af1064e49249458339161615bc0cb928d8f9e1e0c3f68254a5174074944c2010bde17c408681370a160fd42e584baa4930c9c12a87ed0f061f3c0cb856f16161d8c80e8eb924914a1e7938afb1d662bd41918ebb1d6a0cf4585875b0ade065c3e8878511ae1ca4339867b0cee2c04584850b24d318943794eb59d760a5c75c83968adb06247928aef1d6a2bc41938afb031204bc28582550fda1e0c3e781970ada2bf423a901d04620fd275ac12d1d670a5c19a81e91d6a3acc1cb4f258312491493484ed0a1e144c28a8509187231cc6388c77064e15a43ae8969832e1f2c3e6877f0f02219442984bf095516d60c481ad02b2010401e803f01d6074407380b1003a007c01d801b12d2029c0548f2505aa0dec1c1838f24c64a1c57782f305da2bd457b832324da49741228af3069648fc2da8b0b056619cc92c526d864649b2943c2d505ea0be417782fd24de309c61a8c25184609141918c21069604542da8c2f0cf20aca792c0e7031202a4053801303a202c49328f2506fa3c9c5778261048609d42fc821d250b0d5c126528188ea04dc28583ed07ea17dc92bc61d0bd53c9e92292810226144c1918c4a9e4b005c0c4815904ba098c1309257048617e49418afb0c3a3c942f5866f0cce49dc09b850b0af212ea792cf251e4e0e5a941c1d7248a174c1cb5281a48a044c08a85130a2a312c6388c7705c615a433c927f832e0acc3e68981916e20024b4c189035a0564020803d007e03ac07380b1003a007c01d801b014e02a44c0837b24c625a4939527d8cd617aa4b4c1d105f249bc61389691852091400c851308ea308405d8c2d24f30ed41f649818312039c053826104c60974054815903a202c4932927f06820dfc1c0898112422bbc57d8019048618743128209041a2c2457b82dd247e49f458549818312029c130825d248a49e42878513026a260461492770032090c2f6820d0bd549fe0c49257048617e4934892115f6006430e8625041208145848af7249e0b741a5923f16161d8c93ec57f24b21cec93dc6670bd549960ac80b103a606fc0ac926102c2499293cc189248a17042878513038204d461480a703d249dc333910ea4ef07a493ac335058149ce577927185e604b2937c31d05aa0bd417c82ef18463094936c2a1068616d4157526b8bf217aa934c1d7248a174c2878513026a30a4933c335052e0e5a932c37f016207041b285c10b4216ac9228b4501762e2a931c1d3037d49861bf80b103820d6c1b285c10b56491492fcb6d01762ce292ecc2705f22be292dc7d106ee1e1440a52598afe1cf2678cb29248e33c292bd257037e0e5c57785d32489495e0e981d715dd495601c8018a4a70ad411681fea4a304b492591f2a49f31049238af2a49b17fc10e5213a4261eaa925c50f248949261158396a48f075c2898156a48b075c0ab47978f2e230c4195243906a2122464c00102d61c0c3e288611191490600e902aa47f0cac91b523d91521e62262c3a3081d12fe26284bf0b7948ee0868018a47317ec1e443c187420f0291bc75b0ade0ddc0cb880f106f23443e54775800a00040b587c30eea20dc2025235909248ce45488c4a4630984053522f8be217aa916c5bd09a2218c42cc8dd10b1210e46e8842910322fc440522b857e0802914c8730bb916d63ff88010efe1e0440787cd06ee16d40cb47af91221eba913c0230851338e2eb8395072602740824ce18ece1d946718cd70c063382411c8611045476e8ed84048edf1dbc005521b8ece1d9490d477980161dde3bc87768efb0ebc3be8824a44b0e7c90b5223835a05ac06587bf2443230c3cb521f804e07f290ec39b086647426e2c7670eca181c3048dc4a4330e7c90c521b8c0e18247365219898e485e1d7848b242b2074909c8c3108d20d645488348ed31da4005521184c20802907d1e11e8148360e18c588fc31df43f0520b873e1222425c48b10961dd443b839f0bb946f600591bd03cd48261cf86770cea0a948fb8488a40f21844265205811e3b1a8ffd1ff0bb9480e1cf867b2403177424491ff90ee47f6448884aa3f700b410051f9873e122c15391f7909a21843fd51f591861fd28f0c5dd23c20a9a8f9c02d026947c62ef87670eca175c2e985f707da18c28f7c02d003147b643b85dca3d71fcc8f4c8bf0fad479e8f291e10bb9479615682a48f2322fc3c851c9873a47228f1c7650ec612e434a51e190ee477e44887f8a3bb100c8edc00b106a4766454876ea3af03e401780e09aef1aa46bb51d58d52474e3538e5ca39f02048e751d1a38a10128e7c5dd086221e48e6c4052397218441c51c9a38a100a8e3c037003147168d98834a38746d441951c18eca1d8426e86c8a37f0e742ee51bd8fae22fc3b451bb805e00628dcc5dd075e46de43991b5918620728d9c771236321d42ee51af89c61b228d6c8a910e946ae1cd839d1edd46a60ee82a2a34f175c2e983b107d5) (ReplayFast.packedGroup 6 0x234442852af88de0e041a083630b522bdc2ed92650a221d7458452ad8682000457c816706ae0d743df8af7161a1db416b87590f560ddc0a1881509de1644435c78510d616f2955c35925562be21bac56510820d040df803b003e00740e880ed01d600fc01e804102b206b42448c3900020dd418c8af902ce0d5c1ae83590f7e2bdc586924f0eda02ec3d5814309de164435485bd10c621943c4877f11b620f43a584170a521dd293cc841070206b401e803b003e00740e880ed01d600fc0208159091230e40df8adf03aa2bec5778921003615f42858119003249e417f92ab249e02ec57f846f0bb608242d4836aa5570d041af836715ee2c34954c75924c949e601d801f003a074407680eb007e00f40208159035a122461c81bf15f6142c4208af906b2493c05d8aff08de49e2420c1ad007a00ec00f801d03a203b4075803f008205642448c39037e2b7c4208aef02522c0494d8af1254e4aa23f7c5650c6e1fba954c03d007e2bbc56f833703aa0e5c148801f25360922953c7630eca1d9c5858b09160e159c194867509f218d4258825910a622dc3f5529b866e0a5c0f49028908306b401e803b003e00740e880ed01d600fc0208159091230e40df8af515f62bbc56f801b25360c5c19d833f03462bc4585884115fa11d4952901d07ea187410052a589da1414288850b16062c2458082e30cf2159c26648418ad618e43f7c25908321fbc4368840a5370744075803d035a122401d801f003a03b401f804102b230e40df8af525362b7c0ea8afb15de039c00d8397052e0a7c1488af1160e493c190875f01762bfc951929d0352156c2be85810b062c0457e8b0b0cf618e412c872d0fda227446a529d83aa069494e52a38b52191458652a1901a4a7e46e88daa53b11bc57a85db09da1414288850b16062c240998b0105c6043433c84cd0156157458284070aa14a6e00f80010eae1d843b18765161a2c2c58483250cee0b8c15987ff0efe203c1bb8349069e059c0a092998f7e4a5e46187aaa52b1d5c3b087630eca2c345858b0906a64a2e19282e324c319dc92441bf8076007c00e81d101da03ac01f803d008205640d68489187202c40e981bf03820d6c1b0836506d249841a085c10b8616ac63c924d0eb24994574928f25162c4405d8b1ca51f2cec05d8b72a5170df401d926f0486184c940821ca5131a943548b98a2434484292911ca4df07a4123526586320b5c1508f2586ee3c94157524d969a02ec5c94c79966e02ec5ae4c6d80720fca574cb3501762d4a571cae301762ba261cc0b103ae491427685c10b92174c28785130a2a14240e08c2918e631c463b8baf0eba0474625867905c615b426685650ace31b463c833f072e06a41a080a518720c84924c2b306ee3c963ff88d1101d13363ae84b110a21dfc43288b30b7a133436e456d852e30e419082b310021e043f58254891306b40ac803d007e03ac0e880b1003a007c2b686f509120b541bd838324c63c9457782f305da2bd457b926d062a4972810c24515e13c961c1837b05f249bc18a8c2692d3091460f44898ada06b4020803d007e03ac07681d101ce007400f803b003649944b48aef1e4a122275ac5110de1122657d801d003e00ec00d8489203a3ad41c0837d06f206240f48af1252a04bc285902b060e08c457c83f120370d5c1ac8f278072493275ac6f5031205640968137021a142c80e903d0462149c1fa8b050b86172c2a94489803a007c2448eb5065a0aec57c830720353ad67598f2689132bec0c4801d003e00ec00d8005000204b409b810d09463ad4924901b20420c1c293848924e705ac42487c191521f02924c25f25113ad675a8f27a4922bc2792c03b007a49940d680410036007c00e80e703a203b401f856d12d22bec57780eb1e4a0df41a0818924e63c9c12186010c4618945838b090ebe4a2c08d8b01251e029c3399276a51f13e42b484b110a2214c3bf878111661f343708371032d4a2e4908189025e142c054801908ea4a0601c83eca4e724840c48af5025a04dc191810d0a1602a494084750af20fd425d86250d062c2458582e3246d3c9601d803d24ca062479250299e323c541cb4f27831248c2792c03d007e2bbc073801f003648c405382971e323c5487e8397060e0cbc57c49698dea06249228f2709da17242e9850f0a2614542848f25026a30a46398c7118ee0de41be89690ad21d742da82430c0240a433984b110a21dfc43288b30b7a133436c50298e72442c33a8c788b6b07a4053456d835a056401e803f01d60744058801d003e006c2da856d06f6498c939902915de08b480e502980260bd417c82ef24de309c612902903f2406c945821aa4e7062493982f505f20bbc9378c27184a40a40fc901ca05340a4122901b042e4a2e16485fd204d40a60ff85df048a085a2b6c5b5031206b4020803d007e03ac07681d1003a007c01d801b24ca15b41bc837d07024a3c7938aef15f640a4578928b252b0c9c086811b160215a40cb87cd0f9e1e043c188530fda20fc12c929504860b043128673161213e42585295857e08c494a8afd082e18e481e852516162c142ba873ca52b11d492c8663160e18d45855029a52a07a494b9028a52b06b4793929515f54a5e188827504994a5600b8189021a04dc2859047203a08c40f683f107ea17fc2e585eb0cce)) (q (ReplayFast.packedGroup 6 0x16ac6624bc5978a2e02662c1d319820702661c3a1076a0062660c01b17ff042c0964bcf83a231e492f8ae315d20b5c9364bc386e2074c020803d007e03ac07681d10162007c01d801b24c6071c2e085c30b8a16842d385ab0b5a2f3c0b6816f17862ffc5958b2316421d643f78129163d2ffe19b839724ce0a4412346d18bfa1b22366c6cd0bca1b425e1c1d11786248c5898b2b163a2c5c00c8759017612bc588820f16292f0e5ff875917aa2f0c5c04bff83a22ffc947820317812ffe0e88bc317fe0a44574925f095e31e416985fd04121b242f4801897ff066c1cb4bc38c4a0fcc1d0803917852f3e05881d3038e16b42d385a10b8a16fc2c28371037e00f401f80ed03a200745e78bff15c22cac5918b210eb2158c3f78191163e1f243e587890efe217443285bd097e13cc2978b270dea1bf437b868b162e2ca4196873897ff007c00e80eb007a06fc1b88bcf17fe02c493181d3038e16840858184997b189493483f30de21a04654c5fb0da52ffe05881d3038e16ac2e281d1065a0e5c14b829115c62ffc615c327251a063a60fc66b0d912ffe59680bb16612f3e058926302162f3a5eac7590eba2e825e9c78710dd2f3e00d837102592f1e3438738978b1d645e04bc38c4a0fcc91c86f097832d645a884af16d50dc60e981ab037e010401f80eb01da0744058801d003e00ec00d837105aa0dec1c1838f05ea0be417782fd24c6071c2c285bf0b42169c2d585ad02162f0c5e0816f023e2f145e384af199e33343f78cca978f337466f87ef19b52f166608cbd0fde32fa5e0c03f17862f040c24bc38eb21d7468b4bc185fe06fc01e803f01d603b40e8801d003e2f0c5e08bff031e2f3c5e28bc717a613cc16586770ce62f54189873897ff007c00187cb0f9a1dfc3c0880f10020ddc5ff82af058e050415387aba3ea1eaa5ffccc5069e32da5e0cbff178a0c841228bc098071e0445a4bff864633046618cbf0ac613cc5f2c19117b716f43e588d110c92f0e0e88bdb17860c8c0c787cb0f9a1dfc3c0880f10020ddc15782c719aa0d4c6554bc3979a02ec5e14bdb995202ec65d437183a6491427685c10a1e144c28a85090382071c085834106b60d841b2836906e205c408e883f10820dac3ac875d1c3d0dae5ed855d06d6360c9328da697b736149328da8908338346c08da50eba499241fcdd50eba37346e78dd10fdf15741b5437186820dc466b8cef198e2f2c18e875d05ba122692d818e86e304d41be834106e22f946028bff18062fb4353875905ba12240f48bdb06361fb61bb8255101e1efe46887e88913090c2fc86d122190dc61be834106e2063c3e587cd0f9e1dfc3c08783101e219442987ed091207a43df8569095609546928d270eba12fa3dfc2551a45122612185f9043a1b4401c9101221a3c5c26783771c220b746d3437186f20dc418e83271b9a373c6ea8d1d0ad213340f4867305810dd62ad85770afa2c14580836b8b0e4ad20dfc1d101da03ac01f803d035a12240df80b102b20dec931836b15de0bec5848001003e0bcc57a82ed15ee1d7425781670f7e1db43d5814309e62b7c1c7838305aa0dd416586730cf219dc5808b0b0afa1cf2257c34324c90dd60e880ed01d600fc01e8041035a12240df80b102b20dec931836b15de0bec58482f315ea2bec56f838305aa00ec00d800106420c64578925d02ce105c3df8afd0eda1eac0a184f306ea2c0433c856509990dd6490850b023200641228af301762bfc23783b504720fca1b5c38305aa056400f800105ea0be417782fd174a30946118c35023e30bc33c84f905960c8418c8c1f02ce105c3df8c2b0eda15943d584cd02850b2e3ae82b30ffe1dfc40788b306ee0b2c36e41bf86ea21041c0837d06f206b401e803b003e00740e880ed01d600fc0208159091230e40df8adf03aa2bec577801b02522c042578af106d62bf43f78329107e2c2c2c181a88fdf1fbc949483f81ce0dac00d803b003e007401e804103a203b4075803f02b206b42448c39037e2b7c577884106fa0dd425780aa86d706b401e803b003e00740e880ed01d600fc0208159091230e40df801b15be2bbc420837502522c0408b8afb124202c423a801924f22bfc1da8209040a20fc17f836b0b52114a41fc00115f2059c1ae87bf161a1db43ac87ab0286164441f847508a549e605d8205249d23563218b06907f1674582855d256912be08b81ad15f624840f482430c26187400c8039040a440492780bb15fe11bc1f685051606132426785eb220a19b4886441783aa160405281a886eb00ec00f801d03a203b4075803f007a01040ac81ad091230e40df8afb10822bd4955924f01762bfc237838106fa0de456f81d515de039c00d837515e20c849488b0725464a740d4857d0b022c043f78afc86eb21041bc81ad007a00ec00f801d03a203b4075803f008205642448c39037e2b7c0ea927916024abc0d4855b0aee16042c18b0515fa2c2c1ba875b0cf64ab437d872911a623543c0878310a620fc2578525082d4abe0d6803d037e00ec00f801d03a203b4075803f008205642448c3924f22c0457d88412556493c05d8aff08de0e0456f81d5000206940528afd0aca0dd495682ff255e2c341b58759058605043d5876d0f7e05a42c592b5160614142d185daa56b13bc24292b38b7a12ac958c86510a3) (q (ReplayFast.packedGroup 6 0x2b9c6208b7c858f099416a81bd037e00f401f80eb03a2007400f803b00360dac1638aef15c202dc0da80b916222c745d28489063a0c9c58b8245161d2e96237838f07161d743af8b27164a198630f8660858f0b540e8851305ea0bbc17e82c7036a02e45d2846f198a042c6604cc588de42f41fa8bcd8bde07fa5d2ccbb1a022f945e642c7974a308c61a8c2506461d740c787cb0f9a1dfc3c0880f10020ddc16382ae988306d45f2c3230eba1222579c0bb01722bca1b5c26505f20bcc0df80e7003a007c01d801b17fe04dc11f80a9045a404a11fc50b08ea42f411f83f484cb06f40df8041007a00fc07681d1003a00ec1b58265163230a45e59245036e13b4287851519d233bc2b4875d17c909961b581bd037e00f401f80e7003a007c01d801b248e2bbc05b80b91622099458e4c2b86b20e5a132d24715de491c6158ccd04c930ae237835f162a04fc590850516570ec41f64309848a029a132c309051e09921b5c1bd037e010401e80eb03a2039c00e801f00360dac5958c4115f602dc0da8b3b15ce042c5ff8cc518560de41c0836706b20d7c66e4c2b98563acc5974cc5814e09140bf4c798b3a176a620c36b00362cac0de8c41007600f4020810b025e05fc1ac8cc516f72dec59f4c4198822cac1b581bd008200f4073801f0076006c0858c791a4a349c0bf4d818b36176a693c291003a0cb469146638ece11ec3314d2596f62cfc666c10b199a04ba691ceb91d760e5a68ec5c50b8e0e5a666c10b198b11bc2858cc199860fb263cc0a7052e07a419a902898832cac1b58cc0978f16742378bc5880e11425e1c7670cc52dee05d80b9249d2de623a8cc30b3a101c2264b6b86ce0d641af8bc4967f2bfc05b8b3e966f203c1bb4b2b837e007480a801b003e039c0df8b2a84cb3bf485e90151df20992595d23121792ca6329864e907f04fc5ae44bf95ee02dc59b426584ca0e5a1b5c1bd037e010407580ed01ce02c400e801f0076006c92285c10ba2144c28a850906d612fc41f810b165606040bf8357165200645b586cd205641141648dad1b4e1a8c6d74b6b8152101c01c844c9657042c404835902fd2ba624d849d0cde155241fd0bd01ce48c480a44bf8076491428785d303ae06f40df80e7003a007c00d84bf021604d493380a715d220fa594c3a107461132574c01d003e08ac80e483fa48a143c085813515d24a0a25fc0e7097d0dae0e880e716522cac1a0836306ba0dac2dac10b02fd0dae85e92450a121454289850f0ba217242da90151df602a420f8407107e0dac42045b58b6a4052595d2450ba6170425f810b030205fc387875296534914289850f01ce20241488367250612fc085813515d30cb40bf4809901202ec05c8c40901331bc05b8d48897f0c2414b9283217a099480a437184860d862fc821c8613029c80a41bd837e010401e803f01d603b40e880b1003a007c01d801b03a60dc40de82d506f6498c0e385850b42169c2d585ad061205bc0b6836116562c8c5908b170eb20d2437e84bf05e20bac5938b130d460c643c4c74b25420dda25fcb2b0eb22c843f78b1f162a12bc0948b1286c3074417982ed05f62f145ea8361097e14be1028018897f170c2e083a107d90d860e88ae918f212bc92f43098162074c1bd81c70b5a169c2d085bf0b0a0e3c1c181d106122b845958b2316421d642b187ef03222c7c3e487cb0f121dfc42e88650b7a12fc279852f164e1bd437b8bc716510c26058837b24c6042c93841bd86e2074c020803d007e02c400d8bc306ca0c240de8b19162202ec58e85ab08de07040b68808837b0c245e1836906ca0d841ad838106820dc40e98041007a03ac07681d10162007c00d81bd0b5607040b68171197a2e045b58b3b16b22f145bc87590dfa162c0ce8b7b0bb613b46628b7d0d4a0b743a588db0f12203445883770dba0c6c3399277165d3316286850716ea1fbc5bb4b7b88e219145bd4cbd88de20266618452837b2f0c1b4836506c20d6c1c08371037e010401e80eb03a2007c01d8c79251e493492f8759095e2ba440485c10b86169c0de8cbd25121b348714809807a0dc45e18365003e0744075835b24be0d8463c8369249a1d642578ae900824a3c184838103a602c400e801b038205b40b888090a0a144494486cd033249bc8134809a49a31e44048cc5179e1a945714bcf8d9a17f436585e90cda00641dc84e295c7066482248098c4a49a4378868b0d0217f410e86d3002a0ee424f84e286132f0c1b4836506c20d6c1c0834106e2074c0df8041007a00fc07581d1003a2b8c58c8ae116562c5c58a8b110eb20c7405d818f163a1f243e585ab08de1e243bf8809101e0ddc16e82c5164e0c2428886fd0df2176c591857516512b8e5e1836906c20d6c1c0837906820dc40e981bf008200f407581d10162007401d8bcf19ba2b8c2d58ccd03812b8e1b4836506c20d6c1c0837d06822b8a66ecae717022dac5ac8759063a063c3e487cb0f121dfc404880f06ee0b741628b7d06121bd437e86f916f22dfc34485750e713336666810b0a16006c0974ccd88de33342ed4cdb8cca1b2a666c01b021606142b8812e95c7074463c928f249a497c5718759063a063c3e5877f101e0ddc16e8cc50c4a090c28882bf24d133165c780bb16912f3e5e1836506c20d6c1b8803d01d602c400e801f179e) (ReplayFast.packedGroup 6 0x3ac07681d1003a007c01d801b058e09644988afb016e06d459d836b022e14ba1b5c29103aa2d445b5836b072e1d5c3b1876516fe4a2c5be436b86620cec1254259803600ec00f801d01da03ac01f803d008206f413282c703aa06fc12c833706d610642e985050a221654148839706ce0d7c366883d16c22e6c944856c907b0d9c1af86cd027e2da45b286a30ad9165605b8929168604fc25f811715f9106605c81b7036a07442ca84190eae1d8c3b28129107a2ba45c78b91170e20fe27c8840907b080c3b287610d9a20f45b08b9b25122caa41ec7650ec204fc5b48b2d16c912265af813f17291066148833703aa0e5c1b3835906be12245ea883f15d22e4c5b68b5d171e1a9416e8129170e13e458b8b8b0aee166c2ed847508f62e0c5c685650b7a2194433877f0f0220f445a88db083120fe19b81d505220e5c1b3835906be12245ea883f08de0d4c094868116c22e645cd8b6f172a2e5c27c9289162d1a0609f8b5f0fde2d8a244c62524d21a2c34086f10ce61a2457486a117222e4c5b68b870eb612222cac1b7016e07440588b7b0ee22d0c0948b4109de16543ab87630eca2d2c5a488418cea159c404c5bd256212c22cac46f06a62d143f7875b0eba2d2c5a4868924d10dae19b81d503a22b9c148820315ee0dac2e985050a220e5c5818b0906ce1a9c420436b84062bdc2ca8aff15d22c0c1b58b090d4e24b44048b028b2b23341018af705220cdc0ea839706820d9c1ac8b0d15f216545878b0b16121a940948b0109f2235458b8b050aee360258bc7590aba1bf4583c5bd160e1d2a585c7590c4a49a434586f10ce61a2458086a11616122618f86f90ace1222587c33703aa0a441cb8367161a080c57b8b030d521a0442048d588f62352583d29f10c51a0631292690d021bc410386d295cf07440588b7b15ce170408b8cbc95cf11bc3b88b0315ce2c243ae812916021fbc582835307024a9c94d8af095fb082400c4ae788de1d94934868b06a61a245808b0516161d6c3f7492d8ec21b34595480996121d742378353160a1fbc0948b0086a707545874259803600ec00f801d01da03ac01f803d008206f413282c7037e07440588353036a06dc05c8259101213b42e985050a22142c57e883f04060a440ea892d16c22e645ca82d70eba19e425782cb16de0c5c615492d827e2d945af875d05c619e43f784cd16c615945e38b5a907f2e24101883e90130a44496880908de2b9c5748203160d2ba62d183b115d20e942714b0783aa2c1c5b08b990eba12bc5b7833106b20e5c3b086cd17361a945954b07827e2d945838b170ec22da43668b2d8d462cae78781991d992c5e0ea839706ce0d645b48b570d461e245b18b0f8aee31e2583c2e30eba0c5c19f837716ce203c33b877f13a31ffc1594809852207541018b5d05ae2c1c4048b8f0eba12bc5b68331072e1d8c4e88b90960f0d9c1ac8b9325522db2496c92d16a62ba457ecb55027e080c5a74ae988de168c1d884e309d20fcc33685f524ad2b9e23782910eca1894934880915c21bc41f9866506ce0d7c6544259816e07445bd8b3508de096427685c90a0a14442858b4316922d043ae82e30cf21fbc2668b450aca2cf43f4c407083d05d60ba90bc84b311bc05b81b7036a0744058836b16921d741718771168604fc25f87e904b21d8c5a589d1864a498212cc1d504b2176a3f4c5770afa2d143f78b4084b313cc171875d0b3a16a45a28b4d0d461e2459c8ae3052e0a7c5968b4706420ddc40788110efe1e043f488b504b2236e32986de8f130b8c3ae87888ee311bc2d183b108a50dae237836a86a7006c01d801f003a03b4075803f007a01040de8265058e06fc0e88af506a609a414892ab04062bdc3b88b090a2220223b8c26503aa06f401e80eb03a2007c000875d05c612bc46d8af901960cc43cc83970ee21d8c3d68b0b02860c9433b84f30595236e3ae81d5095e2be41988397119b1d843b388d5161920260ea87650c4a49a41cb82430be20cec100435383a2039c5bd8353249d12263a5872911b62374466435395ea4a540ea848916120b8c1a984ed0b821724282850b254a2c0c0998b011616042c33c833f0352133494e856506eb105c57e435383aa2bd494a848916121d742378ae1160627441a983750bb50d4e171875d0b0a16742d48b05161a1a8c1a9880915c62be43c4c3190dfa1e22571c1d506620d5c1cb4ae188de2caa4e8caf503aa4a542448b090eba0b8c2378b0309e627445808679099a1fbc2ad8c79160927465848af716061a9c23781d50afa176c2d488418d9a15b2404c29f0c8a2c1a2b6cae321c51226237851106d718941fa42c783a24914923811d023e044427685c10b92174428a8509058e02dc0da836b0522210410184890ada0b5c1718dac8adb12242b688090eba384409f8dac90830cc41ac92829013499442083191b5a19e4924456d9b3e04fc6e744899af604fc6c1436b83a220246a58d4d13a234ec6a9867905c61d7426687ef0aca353c6a3840706d60664212436b95d21542163d2450a12145408f811d248e06246398c711872312c63b867903360b8c3ae856d0fde4a0c63a834102ee316c18c924884cb06f40df8041007a00fc07581d1003a099416a82c706d62c646148bcb05ea0bf40da8cb917ca33ba1b5c2d505e60be417d8b5115f6)))) (q (q (ReplayFast.packedGroup 6 0x3e5431a86331a3636c42148083013a02945618beb0fde0ba41718b69107b04946be47878ec61d846e587651b9236ec33a87671b8e1dc46d786030bae17341c787871b6210a404188d510823e7c31a8d1b013a02945618beb107a0b9c1718cd524ee35f246dc057248923562e685d70ec21d8c6e587671b8e1dc46d787871b6210a404187651b92180c5058393071e3e5431a8d1b013a028c0528ac317d620f417382e905c633545b48d7d03d2090c02b88cd82260062420c7670eca1d8c2f686950bca189a3b8c7610ece371c3b18dcb0ee236c43c3c6331ec11dc67b0878700761d843b28dc90ece371c3b18dcb1416175c2e985cd0c6a1dc468d84cd158610a41fa83ed0106028c052860117d620f46dd88410fde19dc6be811b24a921063b087651b92282c27985011b7e2da41dc883f822a00623f7c7630ec2372c195856f0ece371c234828d03a21d946e48757072a1fba41ec7630ec2372c195856f0ece371c234828d03a21d946e48757072a19d427c87ef8dc222cc45a877f0f021f2c3d18867032a03cc2de8159036602c40208c588fd30f2400c47bd81ee1e2e3d187898f021edc0a741b98ec61d846e587570b8a0e541c0856f065616f40ca83770372056490647878ec21d9c6e387631b96175c2e68f610c6a18cc68d8db10852020c04e80a515862fac0e8828d0ade0cac34087a10efe1f2c0cb47718ec21d946e485d3071e0ba43b8924516d11a06041809d15860744340477185ce0ba466a806916d11a0623480f68cc314a47c04595851a11a432c4583865615bc370872d0adb22cc297c8d1119d13362eb83950726027408444bf895a214445944af8f0e1ef2244c6fb1e2110862b78196883322fc43843c98b9a0e541c4810b03510dae8f7826686a70e7403f84008697175c2e9802307e90c8645f878a85971b2c7d142c7824e0602132c1ad18c509660878018847f1d7427985870b7906fe279875d05ba0d2c35383770dbe300c40841bd87420f220bac47507d903b65ed819681d717142294041870217140e2403f808200f401f80eb01da0744058801d003e00ec00d81bf037a099412c82d5071e0b1c11f8aef163202dc05c8b11163a2e9423782cb163e165427685c90a0a14445908b27027e1fbc58a8b2305d62c4c33c84cd0aca2c6c2038421014a07e40ba8b78859711bc491838f03aa15f428585db0b462c8409f8b15041e046400c423f858e0e0c16a81d101ce0bcc17682fb06d612fc0da81b7017208fc4988b5916e62d445be813f0eba2ddc5e0820506ea10645ba84f90cf20b2c1908325165e2dfc20b858306a510662d1838f03aa15f4281835308da176a1bac17300310d4e1c181d506ea06a211fc2fb05da0bcc16a823f06a61064257848916c22d545cc84f90cf20b2c1908b33063209145b744af8a0a2ba220cc2fb05da0bcc16a8b5316ba2e3c5c3875d09f219e425782cb16da0c841228b3086a712f409f848916ba2d3c5b284f90cf21334237875d0ab6159434087e916b508fe17d82ed05e60e3c0ea857d0a160d4c20c846f15d2176c5b08b55173216a43ae86cd173612bc352823f16dd106649b841886a7142c2be82fb05da0bcc1c781d5097a04fc5ae8b4f16ca11bc1a985db16c616a43668b690d461e245ab823f847e06641169026897f0bec17682f305aa074457a8af716121d74257925d097e2c0427c867905960c8481044bf9242106608c852e847f15f41c181d5035208fc1bac24501550dae17682c701622bcc25f8b3f06d602dc09f8b3b0ee22d0a1b5c2c715e62cfc17684bf05f60bcc1c7838305aa074457d8af516121d74257925d06d62c0427c867905960c8457884190a0a2c0c3f784cd160a15940bb8374883311bc570835316061fbc582436b95e62cfc23782ed097e0bec1c781d50afa142c2ed8ae10b522c0c58686cd0d5215b2163c38f05aa074417a82f905de0bf4163836b036e02e420c8cb9198e33bc3ae84af19ae047c67484f90cf20b2c19082451949106617e82ef05f20bd41c782d50a26047c20c846f06a619845708cbf1a163414683875d09f219e42ae88088cc304fc6678cb71996334c2ae84f90cf2133220cc2d51a0232ec6648cfb0eba13e433c84af059633641908245194d0dae17e82ef05f20bd416a8c23184a30d43ae84af023e497461784f90cf20b2c1908968858f0b1c61480b719590b1e16381d10a26047c1b580b7195604fc5708cb086d711bc1a98c35185e30cc570875d0fde30c2163c2c7016e02e465742c7984202ec616425984ca06f40df8041007a00fc07580ed03a2007400f803b003609641638aef163202dc0da81b701722c4458e836b08321d5c3b1876519e22c9c094883f163d10664918419025216542828b21027e2c5408b820f00310dae589836b0eae1d8c3b28cf125162c9a1b5cb13163211bc20c836b163e165427685c90a0a14445908b270fde0b8c33c8b23099a15943f48b1a8b2b2c7c237835315c22c8c3f78b2086d72c64285836a88331d74593846f0ebe2c9414a866086d72c6423781d50afa176c2d18b21027e2c541af836b072e0a3c0fc90bd033240721b5c33b03f2066c85e42c783a202c49229247023a047c27685c10ba214542848c29197233a46778ceb017219e43ae82e30fde339c2668ced0aca2f14672425984ca06f4020803d007e) (ReplayFast.packedGroup 6 0x23363b0878b14721d9471f82e705d20b8c67c8b851b16234446640538bae0e541c98053125123463b287611c7e174c1c782e911b62e120f7c76103de0e3c1c482c11b161d94468492d8ece1d942fc823b0c5102be3c581ef0ec228e43b18e410ece38ec1c9838904ce34ac4968acd015e302c1e4801900621e2c0f787670ec238ec3b18e4107120e4c1338d2b0c6a24b456680af181628e41e480191d8e3a8c07480351dd124b61c984210bae0e540848105005e17e411d881384ee08623c5c1ef0ec21d8c72087671c760e4c1c4878b0052099c6958635004a3a8a3c5c02900760e4c0f78761001a1d8c72087671c76175c2e683950712099c0848d2b159a18d4763808b01d2302c77481a904ee091c0b780dc88431e2c0f7892d0ec228e41c4839304ce00a400c85d7072a10840cc80a9006224a2210c7650ec238fc3b38e3b084233e43028f090b8a0e541c0803503863b940d68c828f171d943b08e3f0ece38ec2108cf90c0a3a2c14582e707120e4c0f7892d04ce020c3b18e410b8a0e541c0800f0026042c78481c3190606bc91f8c0b01320444566806b170a0114750442194161d943b08e3f0ece38ec49681ef07260e3c12180310f16380c3018e8b08ca13f41c48267004628e400c80830ec639043ab85c5072a0e0421081130236045c0368e2d1816070c07c8569065603b464181b71dc910860f78389072624b41338083071e090c01d88130eca1d8471f87671c7600c43c58e030c063e5c74584fd004628e400c87631c821d5c6c5869f064a0b8c37088b302321dfc60587cb0841282e0f78761125a0e4c1c7824300620e2413380231472225a3c5c389072607bc1338761010600ec3b28e3f0ece38ec0338069159a2e140e8828d08d203dc28082e90f1524b60f7876114721d9471f87631c821d9c71d8393071e34ac31a8f950c0618147018cf912d2090c0338061159a02bc60580ab0fd107be3b087651c7e1d8c72087671c7607bc015892d19f218145058d2b03fa18d42f78f94958746dc2ee4a0b84c207ba49bc11b003124c62f28696925b07bc01587610eca38fc3b18e41125a19dc33a8d8b1c5a07a409480ac925b07bc015808303be1d943b08e3f0ec639044968acd1262302c056856f065607a46c582e3039a49fa498c1ef00561d843b18e410ece38ec04c8d2b0c6a3e7c2f8922a925b1d843b18e410ece38ec49681e91a5618d415f8f9e925b1d846c587650ec238fc17187631c820c943b38e3b08d20a340e881ef0106077c3ab85c5072a0e0415987ff0efe1e8440780f306ee02c40da81c7190507be0ef87650ec238fc3b38e3b125a180c3028e0319f224c456681ef03a224dc0f48d8b0eca1d8471f82e30ec6390419287671c76181467c86031c060acc3ff877f0f6a282c01d8069170a14040a74a0b8c0227462eb85d307e925a62eb85d300b631b249bc1ef0ec21d9c71d87631c8234ac31a8f9f107b17c415f91fa83df1d843b28e3f0ece38ec49686031c06181467c8931159a1d8c72086770cea362c71681e903de34ac057883c9263175c1ca839300ce0422496cf5d11ab17bc3b387650bf208c431448d19c7e1d8c72086771ec9226e43885dc912f042c00c483d8252302a409c7650ec238fc3b18e410cee19d46c58e2d025204946058b85039a15bc19581970a020ba40a787ef8f9623443da45838a02160a3c4c02304cd02be0c4824f0c6a022c0578ec68f0f1d9c3b287630ec23a1c7418d370c66027471f46318c62177c3174771913a20b234fc69f0bc21a62340c02b0031133601391ba83731d9c3b287630ec21d5c6e58dc71b921dc46d7846509fa180c3f78b69039e0ba42668d1b050e18d432c88990f021edc0a781b901061d843f78b690ee236bc2eb8395072600ec0238109158506e63b087671b8e1dc46d784650eca372430187631b96133468d86350eae0a1c32c889b0f0621a440988970efe1f2c46a8f9f0cee35f43f78b6905d2073c3c384fd025206e45f544cd8ec21e1c3b38dc70eca37243b88daf0c061d8c6e58a0b0bae0e541c98389107a19dc6be84cd1b6218cc7ca878904ce046c09581290d020064054803b125300d408347898ece1d940fa81e90c611a063b087671b8e1d8c6e586331d461d946e487711b5e180c7ca87ef16d20ba427e84650eae1a0432c828b04763352340c1cf0f122262266c7610eca37243f78b6905d2073c3b88daf09fa1d9c6e38465099a248404180a5013a2fac561828d0d021e843d2877f0f061f2c4098869037124862eb85cd085120f63b087ef16d223543b38dc70ec6372c2eb85cd1f3e18cc6d884cd124210a2266c7610fde2da43b88daf0076011c2668ac28fdf1e1c3b087671b8e1d946e487711b5e180c27e87631b961d5c1c98389125220f4092811f1afa2fac19282e30dc21fbc45982670efe077c4e8483d8f0e1d843b28dc90ec620f46e5492991aa1e1c3b087671b8e1d946e487631b96346c31a8f9f107b19dc41e48d591aa17b43b287670ee2248e2fc86269243020c3b087671b8e1d946e487711b5e180c27e84650eae0ba437088b50f021fbc0e787a317d60264561828d01ed1fbe04187610ece371c3b28dc90ee236bc30184fd0ec6372c3ab85830fde18cc561809d1b61235633987870ec21d9c6e387651b921dc46d7860309fa1d8c6e585d70b9a)) (q (ReplayFast.packedGroup 6 0x1d9c74287651d061d5c2e685c50702042c0868115022604440e18e631b321a7c60c8c9f0ace19d41928e8f163a3c343e8815d0f0a39f446b85530dea1ca2597cbdb03292cb62eb85cd0f962c74595c08308512c9e2648e70964b0ba436e814f11762c8e43687ba96433dcc2188f82963f00d400c4b1d8656065a22cc7670ec2118422c8e5a9637043424e4b199d363d241e88f5c95df1e140e787bb029d21063b3876115de180c4204aef8ece1d845778e1c9623175c1ca839301a20412580c7830f4924de2e985c5072a0e3c1c09245005e071a3c3c8dd0fa91db62e985c5021a138a0f7cf610eda24dc3b187650d3e0afc0f780250076082433980530b8a0e541c9838907020154127801904ce042c02d8113010602a40e187871602072c58887670ec61d847428e6318322e7c2b584f906560ba458bc14f0fde065a588c1cb00a61d8c3b087570c662e8c73284fb05d2053c3dd87851176194c3704b018ece1d8c3b08ca30c66327a573c6b114d71fd4453c8c3114d24de3b287630bc617a434a476d80a61d9c3b187610ba6171425184b90eda0e641d085e30bce2a2c54b86331eea3e3479e8b0d09c23e8c2638a6a8edb24dc2ff84b903de009410480530eca1d8c3b0839307123d8402a824f15ce2bf400c82670216016c08d811501521a5c07c87870bda2c0436486cb097a0b0c587876d043201c412291a70e26102c7978b11073a3db477e8b15860e4782588c3810b8a0e540e187670ec23b847c18f03035a194c64f476d961e0b0c02985d70b8a019c10183c50eda093422882ff081a145c5888b13a3f23cba588c3810b8a0e540e187670ec23e2c7838ee30c0606b464f4b0f83b607747894b018bfe174c2e2838f07020b4c272821b00ce0f1a573c053041207bc49b8f6100aa17fc25c80250bae174c2e28393071219943338685161e0064133805b15ce02a427283f701f22c02587c22f0db52c360ee87650ec61d8433286c90d961a5c25e82c30552121c8fb82a296171c4c7d347738ee6002a584cf3d071e0e04169878d1f452c0622881bc95fb1d943b182bf0be21a5a57dc02500312bde1c983890152099a49bc4b9041207bc49b8afb0bc2177c3b287610ba617141c7838109c61b2457b4afb8eca1d8c1c783810d2e199457bc2d303722bd679782c91ed12b9e2e685c503de009410480190216154c2068ae71e6924de012893695e717142e984e10ec21db47098f751f1a131c7d141ef83de248c2e985d707da014c74d8f491eba0f443b68f60924717b446d476d8ece1d8c3b08e210c6638720f7c7650ec607bc2f68f2f0eda1a5c3328f6911a21e3616481b88edb014c10481ef0bda17dc3b387650c52189c1e583a1043e0e3c1c98f2f1ec23a6c0ee838907020aa415f902915e2007c01481e50fb21db43c6801900b602a4073804e80ab1d9c3b1876100aa248c7424af187260e2413380550da12ba6014826695cf17342e2838f07020064085855305a610340dc82c91f112b8600c810b0aa5282e0848ada83df08240298393071e0e241c0928303dd048609080189083182468a46db8be207fa2c1d1ef048507be2eb85d307ea0e843b287630b8a0e4c1c781ef04860afc2f885ff0d3e1a5c1e384b90cca13920f7c5d70ba60fd43b287630ec210847b086331d0e38845d18d190c0607ba104c0390b062ba442080311416014c1c9838f04121b6c15f8242841300c4420858315d22b9c50580530eca1d8c2e985c5072a0e0434f84b90db6082401a81b909c6071c57046db8bae174c1fa876108421b6c319878b1f2a2bbe3028cf295d31d943b1811f023a1a7a573c5d70ba60fd43b387650ec22e7c5d0878b170121062c180310bae174c940884095c31d8409e81391925282e3b187610bae174c2e2839507260e3c1c08a0b006e041c0e3924515ba328c5d18a3910820ee4566c13b1ced28e63b187610eca3a1c3b38e850bae174c1fa8e210c06011c7504a0b8ec61d843b28e870ece3a142eb85d307da2104498c78b1c4124a63b287630d2e04a434a49238c6e34e22c1c0310b06004c006838f12460afc9284923801a014c49180a90da1248e3b187610ece3a142eb83950726041c06780d11af2191c72f46d18ec61d843b38e850bae0e541c983890212099c56e8d39011e18dc7634583802600341c9838f07120e042c186d1025d160e009800d0b06233409640558ece1d8402a48cd87260e3c1c483810da300c49414583897219cc02987650ec2174c2e28393071e0e0415f8693024a1a14018803909c61b4416981b90b06236c12145838ba6175c1f687670eca1d843ab8631084218cc36d82dd0f1633cc602858317011e2e3018f5c8db71d942e985d707da1d8470f8ba11a2e012c74d45838c0a160a210c7670eca18c43b08e83173e345470e860903df012c75040558c6618e469a40538ece1d943b18761147210843c580af03de17b436d801900a618c431485e523e21a5c34a8055025202a236dc8cd03de19cc0578083084218043b287611c7e1d8c72087570ba617141ca8381021604340e18c830396016c605856f0656065c3e5877f11661b8436d84f30d421394719405b8eca1d8c08c81170d3d014e2eb85d300a602a4420805b250121062f687670eca1d8c4208627025224c246dc7670eca175c2e983ed124523461c7838105a5) (q (ReplayFast.packedGroup 6 0x3641b5824881e30e3c1c085fd05a503be07587670ec217141ca83810386327c0788e7d02ba1634758827d173e1d843b287671d060ba428087631d0a0cac2b781cd01d61d5c2eb83950726064c3e5877f0f6a21940a785bd007603bc505427d8ec21d9c1c085c5072a070c64f815d01d6175c2e6827c81e31d843b380eb0bae1734078880f173e09f6599827d1e19203e07887610ece0e042e283950386327c3b18e850eca3a0c2e985cd027604e473881b9101e233c731848d0aa613943608712919f0ba4280832b0ade07343ab838f070219d40c987cb16620b4a407c7610ece0e042e283950386327c09c813b0eca3a0c28080f10a2e1d8c742832b0ade073454382ff0ada398c33a81930f9a3bdc3c091f9095b214c25640f18ec21d9c545880f01e22c4400c456d8ec21d9c1c085c5072a070c64f87631d0a1d9474187570ba6173428082e9027639c424684e50aa61a8437a856d0ce612ea2b6c32b0ade1ca42b686dc901f1d843b383810b8a0e540e18c9f02b637ec3b18e85065615bc3b28e830eae174c1c483150dea151c4078e63023604546cc8b9f0cee0b8c280813b0e5239c446784e516631dfc35088b30db9203e3b187610ece3a14195856f0eca3a0c3ab867509f21ca446981238f02214c25840f18ec21d9c1c085c5072a070c64f81b1035e048c73187610eca1d9c74184f90ec63a14195856f039a03ac3ab85d7072a0e4c1c78389070200940849283015e2b6c5cf877f05d21ed44078865029e0ddc07885bc82471d843b383810b8a0e540e18c9f01d6175c2e985cd02462e7c09d8e71091a2cb613e84ba96231d843b383810b8a0e540e18c9f035a03ac5458b2d00a6102c5888adb011a00d47564b2d81d62482592c42500aa014a159c67705c60aca057c7610ece175c1c9839501d604240578ada8fff0cac3c1c56f0f0502be3e587631d0a0cac2b785cd0f06023421480ae8f0707340cb427d885207ba075c7630ec21d9c74287651d0609f46cc8677167a327c5988b9f05d214040418757071e0e0409c81b905a61a8436e88b30efe1f2c1588c19033203aa158c1cf0ade2c72075c7610eca1d9c7418b31173e0ba428087570ec63a1413e8d990cee2cf464f813903720e3c1c082d30d421b74459877f119e1ffc192802901d62a2c1c482b10032016c08c8f0d1cc6159c39486f5060e2cea244c15d091109f63b38765071e0e2413e878311aa17e45a382c092531ee43f2c89d0fc91ef6014826103f91e0e13e87bd01d6175c2e983f507d600ec2ff821b0f0619cc4944b17839e2c5a494c7610eca1d9c7418b31173e14040e78757071e0e0459286a105a51e0e3b0876704fa34543b28e8316622e7c1748501039e0e3c1c482c103be053c3dc82610f0634d43f2828304451ef601480eb166201c4210427d8ec21d9c1c7892924ee34d41c482c103be2cf464f8b31173e09f43de49298ec21d9c59e8c9f0eca3a0c5988b9f05d214040e787631d0a1d5c1c9838f070219cc15f81ef027206e416986a10cca1b7459288b300761dfc12185ed125230642b78b2c96971d943b08cda8fdb19a434a427d8ec61d843b38e8506522cf464f87651d062cc45cf82e9039e020c3ab82031aea0d4413e87ec969322dc3db4b478bda18a25a2c029112d2cf607587610ece2a2c014801902162cf25a1c02900312d064088376967b17141ca838103852cee18a8dfa8f7b04e40dc43b9871e0e24160437384c20922094c7670ec217141ca8381006e071c64f83b9167903ae3b087650ece3a0c5988b9f05d2140404187631d0a0e24075837306560ca460c8d350332105c04c805315b6118c22c803b008e011470e8d1512d2187401c88da81d71d843b287671d062cc45cf82e90a02020c3b18e850eae0e5407585b30ade159c2b58c191cc6014c0cc8129014a026c6cc8d3515b619dc14280350082327c10486e10c02116402380451c3a25a468a4459839e1ef2104c1cf116a1e043d1881101e606d41bb40eb806a03aa076ce6302523662075c7610eca1d9c7418b31173e14040e780830eae175c2e985cd0b8a0e541c081c7193e0824075813b1ce20ee422684e31cb62cfc59d848d1cfa107c02983f908b23e1477080ed00aa02e460c809915b52cee009800d16621d8c3b087671d0a1d947418e63025e19d40cc8b3a967f175c2e6841f03dd03ae3b087670b8a0e041ca81c7193e2cc45cf80eb167b04ec73840eb8ec21d9c2e28381072a071c64f87651d062cc45cf82e90a021d5c2e983b909c613a424186a101d619cc25c86dd097e398a075c5c50ec21d9c5988b9f07020e540e38c9f0772175c59e80eb09890ee63b387610bae0e541c983bd00660ee472d81071c3a2b6c02380b91d252cf63b087670b8a0e041ca81c7193e1d8c74287651d06174c271848d0a92398c33a8b3b9e1a06b477642098ec21d9c2e28381072a071c64f87631d0a1d9474185d70ba616342cb85931cfa396c73883bd09c611342468549080e398c10486751e1a06cc7764b398bde189a59aca8b00312cce3b187610ece3a143b28e830cea19dc73181251b31200e46e880296630e4c1c7838907024a0c01180830ece1d843b18e8515161d947418b310032015c02c893700a200bc68a86311082327c56d82e71d163b9414481b5035a48fc784819918312cc61ca87630ec2) (ReplayFast.packedGroup 6 0x1994090c5c50ba6048427087630ec20e3c1c0812882431d8c3b083950b8a0e04090412988420b4c6518dcb126e04a20cbc7630ec2174c2e284e301e2063e2448dca824300dc2108196822b0454091411b82160c52089c113024104560f786730ec61d843b28e87152e01541ca85c50702020c014809d014a2b7460e828d08d212b40c78019021a070c65184210cca064408a8e650d3213e40898ba305d228e401d8458822b043421086a100aa11a414687630ec21d947438757023604546ce8ba305c60c8c28082090db9064633285ed0bea17aa0c7c1ef167e01543b08763013a2b74234828d014a307401480830eca3a1c54b8013031e2e8c097836d0259063e1fb805508d207443b187610eca3a1c2e985c5126e328c0c78e5f080e39fc2b1858d02ba06443e487d311ba206442e886f0a5a08fc2418e77077a138a0c7c05508d20a343b18761031e056c6fe8647048a35e2256cb3f00aa1d843b181ef013a2b74234828d014a30740418a9702b22d1408584ad126e328c0c0818f080e397a256c10b03de01543b08763013a2b74234828d014a00a404187651d0e2a5c5d18bff025e0db617485010d261a1422c803b008a011c51c8d191c420ca630985ea832f071c651418f83a202e42cb80f30f3e1e9446e889d0faa1f3c0dd836d031d03b62eb85cd083d01661d0867302462d1401480830ec61d843ab85cd0b8a0e541c483810032016c08680a7038603b469c8bdf065607342b781970fa21e1446b87290dea0c542a9805881db0e042e283950386048c04180550ec61d841948635183a328c210866501d910863b187610ba617141c7838109ca0b4c73b813f037103b63b18761070217141ca81c300aa18d465187651d0e2a5454981ef0246020c2e685fb0d961b2416184bd095a03b4783815d035a39fc2108ee2895b1d8c3b083810b8a0e540e180550c6a328c2e68ef702ba06b473f8ed508431544203836b84ee0392076c6a1064e0734339875706d6063c3e5877f116603b430085ed0db213e45864329870217141ca81c30eca1d8c3b08b091e163cf47c686650bf61b2c36481dd058612f41948c1d19460dae0ae815b23f10ca619486730eca1d8c3ab8b091d1a3cf47c686650bf60e7c57e836b095a17b421044ad8eca1d8460d805507260e3c7ca86050c062f5c602806704850dae2b78b1d06d61cb2077c0ef00a512263b18761027a39da210cb0d09461a521e4c10b23dd0dae46b82b390da1f4213ec6650bd504ae2fb83f4825339dc09e8ba2824724840f7405780ae30545fe8163177d015e02b8c6b02ba37d2076c6531e1103ae3b187610cce1c4a057c3a1088a103a02cc7630ec234e461f8d310912348202bc16102b6326a02ac055006203ac3b0876700ae306402a802507922cd202ac0eb0b9a01542eb842880ab1d843b385d707260e54075810915b601642e9838f03de3a9402a8d15008a49145cf40598ec21d9c02b8c190ec63a143b28e830cea19dc07640558ec21d9c2eb8393072a03ac0848adb00aa1d8c74287651d0602bc6cc867703de3d9202ac05301d61d9c3b08d3500aa481202bc0eb0ec61d843b38e850eca3a0c2eb839507260e3c1c4838100b204249418adb173e015c029808d1d22011468a81ef1d9219dc6cc80af01df015476340af87260e2494340578bae03ac02b85cd084901663b187610ece3a14195856f0eca3a0c01d80af1cc603bc0918b9f0a020162091c0ef00ae1d8c3b087671d0a0cac2b781cd01d61d9474187570bae17341c98389166604946cc81930f9a1f443c087851002235c159872d03be099c59240ef80ae1d9c3b085c5072a0e040ac81c3193e057473e856d173e2ccc59f8f64815f015c3b187610ece3a14195856f0eca3a0c3ab85cd0b8a0e541c0867509f202bc0ac81c3193e057473e85550aa21bd4241872911a61e0425640af8ec21d943b38e8309f21d8c7428675065615bc0e6819302461f3202bc0ef0216015a02cc1cd05d2053c3f7819280af1d843b287671d0604a473184f90ec63a1433a80af01de0564195856f039a06245458757004a064c00c812f0f96015c02c877f1a2a210445982e70dc104a607787670ec209f473e854901d6175c2e985cd165902be077810b0ece1d8407780af1cc60e4c1c08389071e4a0c13e8e7d0a922a2c3b281290bc217940958421119e189c2c1412b8ece1d840778159015e398c09487651d060e4c1c08389071e4a0c5cf82e90a0209f473e85490a9a1d8c742832b0ade07343ab81930f961dfc45989d10c021b8436f86730d4219c2057c7610eca1d9c741839307020e241c79283173e0ba428085d7072a03ac0848adb0ec63a140e687570ba619d4057877f0f6a22cc0a786e1008e18041fa8e1c82531d843b3839307020e241c79283173e03bc13e8e7d0a922a2c2e985c50256006409484e306d639c409d8c9e919f1d843b3839307020e241c79283173e175c1ca80eb02122b6c2e985c51c3a011c0948e9f09c62c9c74e412b8ec21d9c1c9838107120e3c9418b9f0bae0e54075810915b603bc13e8e7d0a9204ac70e80471d35203e2e985c509ca138c2fd83c482571d943b185d70ba617341fa84bb025617b434b427d8a2e09f21b5c5c507020e5401a81c684fb03bc0c480eb0ece1d8454585c5072a0e4c1c48381098a042c0c081c701b6))))) (q (q (q (ReplayFast.packedGroup 6 0x19a41d2810d0972127a02cc7610ec602645d1805900ca00bc54b83950b8a0e040128019021a042c0e18ca3084217f413b821900c6037204cc05900ca00bc01d80b10ec61d843b28e87152e01543ab83950b8a0e040e782e90a02053c3dd87b710da22dc45d87a3004a0064086810b0386328c21086a10dbe180c3028e211a3212b40338add08d203d2032c7610ec6175c1c9839500ca042456e81d10eca3a1c2e9838f02ae2e8c1748501013222dc3db80ef1c42011c0a740ef8ec21d8c2eb8393072a01940848add071e174c0ab8ba314720fb42fb80590eca3a1c3ab850105d2180404c88b7116a1b7c3508037071e0e0413b82d3043902663b087630bae0e4c1ca806502122b7451c860100aa11a414681d100b202c43ab85d30b9a1e8c44c80f501e6165402380451c42346421483ed1c82026401b8af103d60db2032c0590ec61d8454b83950bae174c2e2838f070200a40778b45003204340ab81c31d362e8c65184210d42048471083ed0276019473b41218ec61d843b28e870a020ba402c80b100aa1d5c301804b0dbe346445888dd0fe204e46e582031af20a041a8826c81df00d402c409b8cd61c4a04cc7610ec6390469c808f01dd01a613b824c80cb0ec41b5405f8bf6026202cced900be0e542e9838f00b201941f281570ec61d845d187610ec6175c1c9839500be016403283e5020e2b742e28381038e328c05c8e5f07622b32032c05900ca017c3b187610eca3a1c02a83950b8a0e4c1c783811eba181468c824300ce01a456e8ba3038e328c05b80b91af2397c10183b1031d016602f83a70ec61d843b28e8700aa3884232860309fa026c1ec882d113a1ee40cb8e8b00b22e8c174814e80b31d843b180591b3a01543b28e871c42180c04d81971d16119427e805f074e0f6441588b710ce1d5c1ca85c50702049408e81c71cca307465181b70ad216f202cc09b00aa1d8c3b087651d0e388430181971d42009474580591f2e119427e805f074e0f64416889d0f72048454b82e30cf2053c732883f1745065e3b287670c6208ec74d409b8ec61d8471083950bae174c1c9838f0076041c56e804702ae2e8a032c09b0ec21d8c2eb8393072a01940838add00be174c2e2838f0702055c0e38ba31946011c0228e211a32065c1d882090272080c6e541978ec61d84566409b80ca1d8c3b087651d0e0e542e9838f02ae2e8c28082e9013504a63368128813701543b087630bae0e4c1ca8065020e2b74234828d08b21d843b185d707260e54032810715ba00b4090836c80cb077c3b187610eca3a1c02a803b013612b40cb806700ca34645d1860505ce07bc0e785011252053a0cbc09b0ada12b401d802d02421d8c3b087651d0e015456e81970c0a34640348ba305d2140422c836d81061d8c3b08a970bae17343f48429183a023472041ef85ce08a20cbc05f01360f9477281210ec61d8454b83950b8a0e040e38ca3035a0f24784409b80be026c3b187611c4201543b187610eca1e2c743409b8ece1d942fb8b38813319b48e0405f81321d843b185d700be174c1f6809b1c42235458c409b8bae1d8c3b085cd08521b4472040998132175c1ca805f024201643b18761152e174c2e6838f005200641f6810d1c42055c25d8b19026e23541dc409982421d8c3b08a9716861d8c3b08099072a17141c0819901360714651409b801e01543b187610eca3a1c71086030ece04443b6810d17460db42108129032e1784313409980be175c2e983ec80bf01543b087630eca3a1c02f86031c42175c2e9860107d5017e24484ad0ada1d843b1805f15ba074401d809910da1e9c07a81ef1e9102663b08763091214b4256803b0eca3a1c3f3823b1a320b9c113405f891212b401d812100b21d8c3b087651d0e0e542eb839300be04140338065010634645d182e7039e140404d85971cca16cc69c8099183a160c0a783230f76367443683b90fce077c11445b38ec21d8c72080550c6e3d822cbc7610ec6016454b85d30b9a48ec25d409b8ec61d843b28e870a02020c02c8a970ba6173404e809b003234e460e83270b06399408684ba8b0715a458b456d80761d8c3b087651d0e01541ca85d7072616dc2d9846908c22b74720810500ce019404e809b010634645d18d39183a0b9c1938b168a5b175c2e983eb091112b602a87630ec20a2c1468d1900ce2b720f7c7630ec2175c2e2843903dd12263b38765004a0db411d863086db1d8c3b085c507020e540e38ca302422a5c77281ad112e3c220f7c4531cbd0486018803903de175c09087670eca17143188453040a08263b187611cbe01543238d7883df1d843b18209024307bc3b187610242397a11fc86d0f4d0486009800d0ec61d8402a87650ba617143238d79119a083c01c8ba31b962f3c09041ef8bae17141da845281e70a3423480f282531d943b085f50d9104862748488822b13247c540598ec61d843b28e87152e01542eb85d303de04540908059025217b449083eb0052388400c8603021a1db47b98f8b099239da094c129125a1d8c3b08121022a01643b28e8700aa175c2e983eb126104a608a812100b21d8c3b085d70ba604a41f9820996323882094c11502420164491412180721d8c3b085d70ba604842f683eb1c4200c458c41218ec204a43b285d30b8a478c09084e30d9a03c436441298cd2) (ReplayFast.packedGroup 6 0x2c5a0cbcb190bfe17142fe85d30f021f3c108878d0d5213a40cb47cf872a046c05885e70f9217fc2e285d708a61e143db8afd0082102c3b382490f9e338c05d80c315722abc3038aa6963317fc2fc8596962f0e6c3b2876123aa0eba58ac6d70d5d1e163b38785162a18243028e04962b1d9c3b28e570c0e381a56dcadb1e112c460ee85dc95fb15242074af38bae173456ec26108512b6e0d683ee959f1f242f28acd8ec61d84463c5470e2122ae1cd83af0d5e20843f8c89111551f4644888c68f970e542e28381038d1f262ff85d30b8a17f4270811b016217943b18761072a17343e487130e220c4c2a880410fce179c2e285d7023602c4229840b0bfa17e43e88211040e091456e88cd0f9610e432187f11ef5233621c8f728fa3046c05882490fa2338c5668c85016e2b3a3e4c5fd0fce1f223f4c7e90f02190c46647c995b6093410382110ba617142fe84e10bf21f22578c7670eca1d8c3b08ddb1c8e39347248e4b19fa181437c8f9c900320047264adb8bfa1f9c2e985c50bfa13842fc8adb0422081c3e4c5970f92065c3e64add8eca1d847268e491b662a5c3528fa295b70e241c083150ba617142fe84e10bae046c05884530bce092434987b70816103c671817b0fa22b3605d80c315691f3e3b287ce8f0b1d9c3b28784957f153438848cd8fd21d943b188cd0df233643028dde895b3df42568fae952f1d9c3b18e471c9618d46964a8b83ba3cea3e8c7670ec235746b586431add1f3e3e787d1196a180c65649379a22180c67641978eca065c49b4a398c0a3e523eac7410e3a01623dbc43708723dba341c71d1eed12b62638f92832f1d943ea921b0d05046e2f287630ec217fc08d87130e220c4c28b81971dba3b54768839b03ba12b42a391cf1dc112b608d87610bca1d8c38981971daa17f477881dd0bfe3b74388851705fe3b8c26382c923f1065e01a827702361d842f287630e260c4c38883950b8a0e040cb8547095a1eda0cbc5fd071e0e04169819694170774153492387360eaa0cbc5ff0bfa1d842f2876302361c4428b8277049200d42fc85df0ece1d942eb85d3042a065c7cc8f7b1e823e440ee8923045e07a47d183f31d4e1a5c32983d11f52386c9018d86832f09dc01a82150bfe17f43b085e50ec6046c38983130e2209242e285cd0aa2174c27085f90ece1d941ca85d70726065c491822f04c20fcc08480e1080e2c645058af30c8a1fc43518e1894171d9c02986451bfd248e3b085e50ec6046c38983130b8a17e41ca8393071e0e0412181c304ee092401a83930712037407c826682370e042fe838f05a6248c13b82490bce046c01a80190bf20e4c1c7821503d627460128242924717f42fc892282370e241c0827702360932491cef51dca3bc43a0892300a924de3ea8e110c0a33aa20cc1e70bba10643eb4931804a0fd2494cee51247194c77446619246198478349238a4e148c78149218b9a17142aa810f0a9d16562ca85830ec606e42ca86f91b8523763b3876300aa39ec37c8dee91a71d9c3b180550dee3962467c1dd05fe1eea466cd030c0e3822462c39b075e193c44c881e90eb1c742ee8703246621d245ac6531ee922ce0708097812e099a44ec7630ec2392c72686f71c8919663b187610cb2160c6f686f71bd52266454888c9117149490c487b8c66014a32cc7630ec219646f3485d8e0a46cc462484183ba478241fc7670eca385473c86091a1d1f3e3b387650f9d1df63be87fc905b194c79e47ef83ba2c523bbc5dd00161ddc43c47e78fce1fbc7bd47e7899e1f9a415c7bb0d991a4e3b387610d263572400cdb30d4a39223f8c7670eca39b43528dbc8fdf132c7b847d58ece1f523f4c7810ece1d942d986f919c237dc3048dd28b671d9c3b287630b651f9e2648f908f9317142e984e90ece3df47ce8faf099e1f243eacd092436383a3c0c7650ec2015442087810c0e387a3e9c705246a122a3e8c6050c0e354a3e7cd71196618246a847cd8da23e623e5c7650ec2015473a86051a191f263298fa68f770b0c8f047b7838603923d3c4bd23711e961cd83af00162074461876a8f3f131c425478d8ece1d943c68dc51b5618146d64799909a122a3c6c7670eca33446698603198d1e2e7c48f6f0ec2174c2e284e9099e35ba3c2ccff1a02180c67347818eca1d844208d168eff2c843b6c7410ca11cae7be85d30b8a13a426782c91b65065e3b28761032d1b663b387651ac635843018d488da33cec34cc7410f191a4e72686451c8d065e0cb86930d4a1a8c69e46938ec21d940cb81b90d4e35ba342c8c311151a0e3018d0a8cb339a437c8e6a8b6f21ec2ee45b39d02344c3048e1a8b2f175c2e983ea8b2b1d8c0dc8da10dee368a2c1c6fd0df601622b6c52d1caa1be4729452d8ec61d846ee8de30dee3782256c5d70b8a17fc22544898c92191c02a442190ea46fa1f8c3f1156e030c55f43f1817202ec62343ef8ece1d846468c890c8a31121dcc0530ece1d8c71286431a5218d47144075835a032c00591d90f3101ce03a800d00e50db60e682e5029d0dae341868d0bd50d463af828b0c0e1962136c299020908262cf8754832f34fc6bb8d6c831f0e940c384a10b4e071a09bc3ef0ba20fc2098c4750ae6176a092c47d020904863b182f70d121bba077c32b0e55026609b800f026101960168bcc80c7)) (q (ReplayFast.packedGroup 6 0x1edc29187848f0301743c0459780ba12b602088cd05863cc40ee80f100d20bfc8f0405d80ba12b43b28761008219b436484bd0d960b0c1cd8763072a175c2e283810b2e026c38882ff0626145c2a381c308961a4c58e83af103a230c3fa883314163b5479a878580fe1012349c277006a03922cbc041095a017433687650ec21b2425e839b0bd2165c79d8ee503ba10e48dc45978b8a175c02e84ad0cda01042f48453074a1d943b086c9097a1b2c1c483810d262bf418a8597049a080c3f48a4f0f091a4e2e285d708a60e6c58e83af103a230c439869316223d0a349c39b075e2074461887316220e6c76a8f3500fe0ebc40e88c31066101441688d28bd301041d285eb07260e3c1c4838104ee00d4034824904320c540f6810f15f6090a02ec4ad00821d943b085d30b8a0174153c66b235d04560ee91f880bb174c2e284e30b8a175c02e8453095a1d943b086cd054e3e7408a8ee5087228e458c42a7895a1d843b280410d9217a42e285d700ba114c1cd82a7081e145c3498f931dea13245694693895a1d943b085c50bae114c36682c30736174c34981dd23c20bfc126820307d61fa2349c7a708723b52153c7610eca1b342e285d708a617342a78b1d054e0bfc2968f9309922004349482b8a46485a3e6c1dd0eca1d84415405d8082174c2e283890702017413b8035119a093417f831509c61f3421582a68f9b0e8c207817b01c90a9e161839b0f9a3e4c7a181dd09920a9a3e6c2c3073621043d3c39b0ec61d8479b84c9242e0ebc40e88c310e6177453186f714cd1e660ee80410eca1d8436582c30f31017625680410eca1d842eb85d30b8a0e4c1c783890702112c13b80350432093412480e501c20c540bc84e30d9217a400c81eb00b912b63b18761095a1e9c3e6866f118d1f363e68f6c8f4f12b41d187a7081e145c563839b15e210e476a8ee31de207743cf4af1895a2b6e1d187a7081e145c2e285d309c20e6c5788f910fce485a527c4391de91e9e2e285d715b512b63e687630ec2175c2e985c5089612b45638b1d0f4e19bc3888517149e13a45784a4f8736293a3d3c39b1f5e3d0c0ee87a715e30e3c1c08aa785a6084a256c7cd0bae1714225839b0ec61d842e984e1158e2c742568aa706261c5428b88d10426293e7a08f891de2077403f8a4e954f2b1c58e839b154e3d047c88f891de23c3c0ee807f0a4a293e5278404954f1f342eb85c508962b1c58e84ad0ec21d8c2e685510e2a0bfc2e984e10736084c1618a39098e2a5e4208f3694731d9c3b28e490d26391c101824519fa2a5c51c49298b8a17342a885d309c20e3c1c082d30fce084c7228f911f12149478744ad8ba6171427087670eca3ebc7ce84ad042639243498e470c0a080c67e480184062bc202ec05d0485084e10987650ec220023e6c5d70b8a0e241c086f5154e1f3458b8315049a09dc22985c50ba613a42cb8929164210e476c49299f321d04267892896432c84592c7411ed12c863b2876100aa39743018e0a8f9b17142e984e90bae17142258ac7163a22741cd838f07020b4c3e68b2104263d047c481dd00fe293c2028b2511a522763b08e4d0e823e24778807f11392c9632984cf1f452c862678ef0963b1edc2188ee096331d8c3b08e4b1bb61be47264b17874a175c2e28afd15b72b1c2294a4f8736471244ec39b113a0ebc28b8a4e95ab090c02e80dc954f1f9c55385d30b8a13841cd85d7159e1964126851704ee114c56a89298ec20154726843912512b3e1d185d30b8a13841cd85d705fe2b1c229840f0a2e2b3c56ac7411f223bc4569c439242d2b3e1cd87611c9a10e43e98ee2958f01041c7838105a62332553c5d30b8a138437a85cd0a9e1e2e3f3878a949f470c202478b8bae1714225889d0f6e12242188ee11f1209dc3a0878a9497099c520c0a30031233613b8035043922d61d185ea90bb0c4c12647998bba21e48f088610b061e623e7c74110b91f261e48f1a8adb0c4c04dc7630ec2026a296c52d0b0615b23cec7630ec2290452586f7149d1e361d285ea8adb1d8c3b0856c8f033dec7b98f7d116a1dfe3a0805484170774105477d8ec61d842a6866b0e210a9e3be82a68db346d43fa46d186261c521f7c67b1ce5082e15681e0832f21843ce411b899e0eba078c39b073e3dc2020c5ff01e2081c10685f90f92179c1c9838f071209241268041021e00640f58789048501062e285d7023602c422980f1040e08342f385e50ece1d943b18761072a0e241c080410f9e0c543888acf0f6e082c00c8b19032e1b643bf86d0841717142eb811b0162114c078820b040e17f43e484930d260e54058804107de084c0d68f0e8eff1dfc05b8ac70c062b4a3bfcc890c0631ba368cc8b016e2b52109c7650ec2084c8e981b884271a8c3548db6832f0e542eb8393020e008c08240f18f92046c05885e70bca1d8c3b085d70b8a17e42ff85fd08a6065c7b98f99119a3cec3c680f104d2084410986d115fa1dfc7ce83130e251dfe7b987410f021dfa368c5e70032006c0ee811b07363c2403ac07d00e903c62fc81970bfa3e6412687cf06263e7407886d08f9f17e42ff85c50bae046c0588453119a0e540208ada8f1b3cec3e4811b01621f2c08780f11e120b240d68c52832f17fc2e285d7023602c422985fd032e3dec21c8b190f091e060dc88931046) (q (ReplayFast.packedGroup 6 0xe8c20541c783a6071a0e1c1d30385197e3b3865e8cbb1d9c32e465b8ece196a24ec3a50939126e1d2849a89330e9424c43c787420f1a1e1c3a107850f161d083c4893f0e9424f44a1874a1282204c3a3081110361d1840c8e771d8c39e46f38eca1bca39cc7610ea91bc63b286f08ddf1d9437746ed8eca1bb2375c7650dd507060e981c0838b074c0e247378ec21d4a39ac7610ea11cae3b0874e8d331d843a646838ec61cea317c7630e71165e3b187368a5b1d8c39a44e180822d2a20bc33b082d12b61e5860a88ab089c227c3771022103e45b87e287570ddc2de8bd3102d0a8e0cc8184842720341bb41b986ee206440b41298216061a075c39b098e20aa051c5dd235a223204dc4550b86113a02ec0410ec61d841ca85d70b8a0e3c1c4838100ba03ac1d280a30cda06e404d8711032217ac18985470bde070c22582c10d2604a47988f771dfe3c6c76e81ad055a1edc626412981d606e43b080a30cda1d8c388854700ba01041d285eb0bae1714225838102520e5404d831303861a4c2f78b0f235612f410941b981d6028c33683a500ba01043b387630bae17141c7838903723df40c885eb1eee17bc1d58f1b00b23cc416082a3055a114c3e641b98eca028c020876101d619b4365805d02520e942eb85cd0b8a0e241c081b90bd617bc151845315fa102c20783150852124c126824b041e2902151c3a507260e241c08277006a01a41248315168a099a0dcc0a300ba235458785d70b8a112c1cd80eb025212f41d281b904272c748dc41b987120e0401a80690d2606e40bc83148147028c7a441b987260e2413b801911660922051c0eb01461d843b1866f0e22151c02e8041074a17ac2f78b0f0bae171422585170ba60e3c1c084e905a6233458e82131de23e240abc07f2439028e02e80a31efa3dec3a0805907561e2a051c38f07020b4c02e815701d60e942e285d7158e114c205839311aa0e241c08afd062a092c133878b0bda028c127824d081e0a8c10f82050032124c0dc86988547017402087670eca175c2e9862f043600c41f641b9961e0e6c2ee8871117e1f5c0dc87410426016458484390e3a3bb20dccf411e46082c7d44157871e0e0416982a300ba2354587839b0b8a175c563845301d60e542e9838109d2071c58e82131f5e3bc47c4889d00fe055c28b91d082af0e941ca85d3071e12840dc85e1027a04fc496815715fd0a8e2e285d7158e114c07585d307120e04087892109d20c5458e821305450eae2f686831ee90a9e33485ea83731d8c0dc8db90dee36d2151cfaf1f1210c429640f1805e2bea075c0410eca1d842e985c505460a9c078805d0bae171446a8b0f01d63dc41d583a3095a114c3d344ad81d612b21d5c2a301d63dec79885d30b8a138407885d708962b1c3c28edc81d7017446a8b0f01e2175c2e280eb07460eac229840f0a2e165c21c8ee30f3e3bc22cbcadb01d50eae151805d11aa2c3c078804104ee00d4466806904320b0c17f83ab0a2e483c54b84c716250eae11d87630ec2165c38840eb80ba23542e985c509c20a8c07880410ece1d943b187610bae17342258ac7163a1cac2a883130e2603ac126824b0bc2093c31386290796087c10182131e823ea4791820b07561e768da87d88e570a8c5638b1d0bae171422587630ec21c541898928854701743b387630bae17141c7838905463df43dd8f3111aa3c6c395879d08a60e8c0c88f7705823dd4156871d00b21f366cb86431b191e76151872b1dba3dc43dd8f3103ba3df402e87650ec6175c2e685c508963dbc2a785230f3a1edc2968e511ca60bfc90481911eed1cae39587ba8f3b1d9c3b0879d14f2190c53847bb85463df43b083950bae174c2e283811ef613843a0805900aa1eec1d18ac708a63b742058f750c6a1f9c0e38d2f1c9a324c67180b915ad1eee1518f7d1ef61d042e985c509c23dc43b085cd1ede153c29187e71cd50a8e151805d00821d943b085d30b8a138c36485e10f1724b446d478184ce0922395c05d00821d943b085d30b8a09dc01a82190476138c36485978bc2236a151c5d70b8a0e3c1c08ac708a60a8c16985970d333d0c7d78ef508721caa2cbc5c50bae114c2e984e1071e0e0416987e7159e2c6421c8ed50d323bc2151c5c50bae114c2e984e1071e0e0458e82a3154e3eba151c5cd0b8a153c2e984e10f15017602087650ec61d8402e82a30b2e19bc79887110e2607742a382ff23561e043dd86ca8f03017415185970ec21d8c33787110a8e3cc48d585d70b8a112c2e98f7b158e3b7427487848b2f01747be82a3074a01043b28761072a175c2e283890702165c2298edd0f0219b479886cb03ba0b0c0e387cd15fa3bfc18a8307035a25e48f047cd83ba46ac7b787b70bba478403f88790b0647323e4c2ff0bd3093c125459785461e0433685e8854701043b287610ba6171415182a7054601742cb8edd0b8a175c2298f711e62077407885d31ef613843c283a30f4f103c28b85dd10f2218442687e709151e160ee87630ec23dbc3db807f04261774161887923c2218417f88390e2a145c20242a380ba165c76e85c50bae114c7b88f3103ba03c402087650ec217347be85dd10f221dc4308891107221343fc87810f0a0e8c20785170aa6122c25e86c90d9a1f3433282c305fe3ddc151824d055a083c3e447859ede) (ReplayFast.packedGroup 6 0x1d9c6078195082a3d4208ecf6102de1c7c27e875708be21ac38e86ab00aa1bdc37a87670ba617342e2811d0376153c7b486a309ca399a0ddc16f0d56015437b8767037605dc7b486a511a237020ddcf6102de1c7435580550dee1be437a87670eca1d8c46e8f690d4637a42488bcd0d2a3d9208ec8bb0dea17342e286a10dba0ba4171811d17ae153a08ec767173a04746c7416f9ec21aac02a86f507961d9c3b287630ec21d5c2e685c50b662a0c7408a81150a13f45ef854f1cf6160c2c58661113637e40ac88810c7618f422f855f049e2f943c38c1702de32740dd86cd040609223c3c1cd064e024459741bb8eae175c2e985c503960d543bd8787037602c422884e30072203a5f2c7670ec6171402a87651d02174c7b486a309ca39ba5efc7630eca1d9c3558e81150a01045eb85eb0cd22f567b486d71ec92b660478ad893bb12f424546ab97aa0f2c301865300ba0e7402085d70b8a2f4c2288037078e12f44ee922923da229c8fe86ab1f46017c5c28f8c8d571d0435549dd84ee1d943b089dd0c8a2a3a5e9c04117a52f6e020842b17a52f5e02f805c959f2b3c3204bd58ca63e125d0c03307422e825e9c03907892f3e11781fc903f207c491456d80ba017c2e685c50a9e15b42a848018eca1d8c3b08d911b2620046ca4bcd8b9a1714246854e95f700c457d4b21843e2c825e5c03316212f1e009800f00ba0e841c4838106ea0c525e0c1dd23612efe12781e29107220c1d74ba5837a12f4454c8a909892b363378acc974706b40654ba1804a48ea5cfc82312452e6e169821a97331fec5054b95822a3cba5c9c5d30b9a123425d4b9180fa1de25c7c3a100662bea5b1c24d00822d8c3b187610b9a17141c7838907020c54169871100be15425c6c39d11352e2e8e58402970f14bc3c5480d8d2a128c4064b858a46122a5c1c6431ae52e06333866516ff2c947b64b7d880e153a5bdc7670ec235a46b386431ab51e4e03b879296f33e443a08f9296ef3e743a08f9890031be44004b758f9a18425b9c22f16dd2bbe577837696df00c410c4b6d87260e3c1218031004603e403680a9022200620b6c16d03852dae0d4833702652da62be833103512d9e126840b01b62d825b2c2950cbd2d8e01c821c96c30d940e24b5f8a16140c1e04b5d8ca62b3c31f4b5b9dae3b642ed4b598d4a18325abc66f0a96043c24f4b558dae18325a9d20709152d461fa8b4f8b8613925a6c6d923512d2e17582d2968f0d7c1694b3f87960f1a59ec7290a5e2cda59dc2c304352ce62a5810f158d2cd61648a0a84b30e9412c4b33866a0a3c1cb4b319d863b041cb4b2d9e0e3c141cb4b278536197a590c2a903fd2c662fc8b18963b131c1d64b1b88e20f1258cc23104312c5e251851724152c4e23c826c9623008c00c4b0d8a2e2b1c25e88c684131c5c389836304112bfe38c871106661cea578c3390e752b8617886ee95b7043425b849e95af145c25e8ac695a71c5c39d83790e712b3e440889a958f19bc2504aa79046231a53cc43314e3208c1d74421880220d42104a6788ee197a531c4710cbd293e20292432415290610f892894730df41c582d2925b208c1d649298ca6183a0d0c18103aa06842ed48db8cce17b42f5486d8a4a21b2469c2c91141231e21883ae9187007c3bc48bf8a2e101240cc7f1103122de8e18404902f0bfc40b48b38a0e1bba454c5170915228615691a8913b0f441d64891845e07e2426c84d0bb92236219840123860eba441d215090d21fe3fd91a890fb0bb416942b7856e08b436d487988f2041a43bc2bb04011fce3dd87f290e7088400f81e290e312f421581bc90df14941e283c7085612f4436c405248620aa434c3cb08560f12433c6670e5e1c5a3c9c0e9003a1dbc3c9809290cb0ab48d48863a3d6079a430c02103c5216e91488a70d5d214e0cc80ac909b481c2434845a3fe20aa41cd1b5075920be333922e8547042c15147aba3521eac0a2482d882a1002415c5250915207621983ae90331ac4245873f102f145c38c418f821e063a40ac57315c120460ed84188fa70e7c3e9480d873e2c32405c1cd246d20060ee920886db13ec1b640ef8eb603ba3fec76524d11b863ae86e08dbf1d7436f4195839a06520c9c1cd03251d2e3ac874a8dbb1d7436e47278eb61c9a0f1c1db03c50eb61cd83ac83cf076c0f341e583b607920f0c1db03c103de0e880f6829f073c0a747298eb61ca2396c75b0e5910061ce840088070e7420143ff873a0ffa1fec39d07f910161ce84048ff321b4417400b9016002a3f4c80b0ff91f1e40587c68f67202c3d9446b90c211aa3e2c8610f891ec643087b08f1f21843c747e7916e216a3f1c8b710a51f0e44887c28faf22a4441479391521e4a3e6c8c310fd1eee45f88a08f6f22fc43e45dd90f217722dec86f0b791e9e43485bc8f3f219c2de478b90ca16f23bdc8630b7911ae422846a86ef20541bb400b8ef6002a3b5c76b0015121e1cf848689170e7c24541bb839606ea07ac1d101e91e160ee91e4854b077415243af87360eba1a8c46506a108263b082088eab1d9475a426d83b209b2092c1d9024903ce0e880f28ea70e9458d41758a1605d23a8c02b24611d3e3b192588e9b0bcc93b473d805a494a084c1d90211040e0ec810282030764080410783b2041a082c1d9020906a60ea81a88817)))) (q (q (ReplayFast.packedGroup 6 0x1043b187610bae174c2e685c51eca2d6c38e80371eda06f45c987108833175c2e985cd0b8a10645ac8b7a88330e740ed8f651d362afc33d801f0c7210623ccc437091210ac2eb85d30b9a17143cc8b5984ee2d6a43dc64310f5028e051876c96ab00e410d4b3fa3da2cbe8ef91a8950b2a147b04111822202a2542c18f150a3d42584c18f1ea12a162f78a851eb92a2e3b087630bc21c4428b839d0c860ff441a8a8b23612a162f8818f0ece1d943b185cd0b8a194c5428f6500ba2c2c74086d71ed2017c5848f591eda153c2918e7a96170e3c1c983810712105469185f11eca1d9c3b286390e3a3db45848f690dae09846994b098ec21d8c2f0871305fe1c4428b80410eca1b24365805f097a0b0c5ca8f58950b194c2eb818f0b9a107c2f785f10ece1d942e98a851c6e33d43048dff07d63d943b387651c6e174c2e686d7157e12ec579c05f1ed12afe3b387651c6e19d47154a858ece1d943b18e3919ee181471e4849a3f23cfa3ccc0590ece1d8c5c18d6485973e2c2f68f8e831f063c1658f588efb00a40cc810b026912b62f080410ec21d9436484bd091621248fe87d70f321902165c4ad0efa0b2a3ccc39f0eca01043b085e10d960b0c36484bd0e3a1be408a8f3f0be22c3c8f6477d873e178402087610eca1b2425e87991e5d0b2e256877d059529fe02a863300b11df67b4874100b21c7454285ed1ec9182e44d8b5d11023e6432085ed0e3a3ea2256c4ad0ec21d8c2f087111ed912b653f85170596063c2f087630ec217342e2877d0aa61c4c17f8f2f0c1601740ee84ac8c170e7c7ac44ad913616dc2ee87b70fd2481c256860b1e5e17bc020884105862afc24584bd0072086c30e83c6957f3e3c3c28f1e8c17177490385b70fd2226c3db80410c16210415282c3157e3e447c58f8f0072086c329821f16a92afe3b387650ec6122c9058abf0ca601543548fa9240619e47404abf9f2e3e6490186a900b1182e0208f411e6e3cec79f80390916194c36b84bd167e182a256c0410bda2afc7a08f371e7600e42458653097a01541e386a309592afe02087650ec6210415282c305521a7c251920b1f223e2c01c821b0ca6087c5ac80548efb29fc28b818f0efa3e4c7d78f43073e07744254a7f9eda1d9402087610bc21b2c36484bd0a2e063c3b185d30b8a1c4c3be82ff09c617141c081c305860e4c1c7838914fe2afc08a8ee3119e2cb255fcef7119e3b5253fc4450d25233e0d6807d02d64a640a3465983ba3cf2165c18f1f1a0e7c32c82cb1e791df62f087630ec22afa165cfa30bc21d8c3b082cb16120bfc3a08b0a8cb3196478585e1031e3e34467839f0efa3e9c3cc8f3c8cb317840c78f8d119e01043b287630ec2196436582c314fe2cbc7d387110a2e2bca597cf8d0a4e2bce08a8f3c94ff17843b1876105fe1c4c7d383071e7919660ac85e11f1a233c3b187610ba617342e284e514fe0bfc38985530cb23e9a53fc39f05963cf23e9c7410fa50b2e2f082cb1081233e02087650ec212f426586c91f450b2e02087650ec20b0c16482ca9097132c4254787805e09620c7cacd1eda017402f818f0b073e8c3a08b08831f1e1c02e8445031e2b3402f8a7f0b8a0e040e38761165e1d0402a80590c661c7457980531e1a101c0d68c9b0b06233c6354b2f8f0e0174222818f159a017c53f85c50702071c21587670ec63c3c03e81ad165e3ea438e8059133632744ce86450bba2e760cb80ca831f063c1ca4b2f80ba017c7b48af38bda1d04542c0550ca63d7253fcee91dea3bc43a0805500b2194c38e8ee50bda3bb2525c0310031234603e9222872b15242064375885206640c0418f8bae17342f08787080e043c21484a10bc60e542e28381038e063c0c080a106ea0ef402e48cf87120e0418a4787959a178c1c4838115fa0c54020805d0496102c5798039037a178c1c98389098a092c2058493149505be035861d00d9047602e811d02de3db2306c039078d05be467878702de0f2c2eb85c517b62f4c22880370ece1d943298a7b073a010430648cf8f0e233c0b783cb00821d9c3b285d70b8a3e043298bdb17a60e7c53d8451006e18368d8922911321f34594860d04d2087c10c48cf8742216e020880f8cde17aa0cac04103291e1e1e5804100721e1c1e247ed8592216a3c3cf85073a01042eb85c50abe11440348f3d119e0872355c66b09c9157e2eb85c504ee1142247c3a124a90b8e0188027045e01c20ddc027179d06561d085ea82df04747b6805d074201042f586670cd62f5208ec7670eca1d8c3ab85d70b9a171437a86ab00aa3d840b786f90dee1c7c390871d023a065427e841f146238d45178dd90a9e15542ee817702f605648e58c0918fe16640dd82e30fda3e1a171c1cd23920ff403d845b165d06ee3b385d70b9a107c2e28e350a9e015402087650ec2123c5e686c905c638ba0cac7670eca175c2e6841f1c6d04767b0816f0e3a1aac02a86f70dea1d9c3b2811d1cf217342e2854f0eca1d9c53f80410bd619a47b2411d82de1aac02a86f70dea17342e28389070204740ac8555062a237208ec6ab00aa1d147b0816f1dfa3a2427e845f0e3e1d5c3c5811d106e1bd43558f6100aa05bc37b871f0e4206ec38e85cd0b8a153c02a80410ece1d943b187611ea23d9420a86690d2a06545e686c9181a0b8e3518f688377) (q (ReplayFast.packedGroup 6 0x3d64797811d1eca0b0415688008697017437a85cd0b8a2bcc2a740ab80ba3d442918f6900be3d6202ac05d00aa017c2c1805d00aa017c02d83a100820d2c05582a71f5102ae05586530efd0d2e38e805900ba015402f8b2485cf00b40ff40ab80ba015402f8f951f3202ac3ea8f968157017402a83a100b601041534055891202ac02a805d07423e2c7a885231f2a173437a85c50a9e01043b1838907022d1478483151e760c1c46e81dd1be618cc1ce91b1106a47b48fe851b07f9047602d80410eca1d8c332880c80ab02ac02e83a1091201545a2866080ab173437a85c50a9e3d441ce87670ec604747c6865300aa237473d8b7905fe1c747c784e105862a5a08ec05b023a02ac2e686f50b8a153c1a58f5100ba0e84244839d00821d9c3b287630eae3d84329805511ba39e473d8a6d0e821d143a387210e3a1c7c91491ed0bba1e643e691fd09f200643078bc705ce122c60786dd097a073445d88bd037a21ac0dc842b08260a2423540ab8b9a1bd42e2854f0b66100c32c8f511d8e01ec05591c88807175c2e684251ea20e7430584031d89182e2eb85cd084a3d44055860a8f330e74900460b8ece194c71a440380f610542018a2d238916ce2eb85cd084a3d443b3876307260e3c1c483810a463e2c7c68b31082a014c37b86531c7115b6202851b885627740de434b8ece1d941c9838f0696008c0158e171c2a090c3028936895b008c12c4489807201721ecc22f0f790ee636b865314f9063e6f9815b182505b603e8ba28233488406440ed910220c2055c393071e0e241c08f61082a348a02dc0ab0232187402d85d30bae08bc1fa405b823202ac1c783930c3a090c030896900b603b402e818f0bc6178402087630ec20e241c08249049600642af810f037a05b418a40ed823202ac30e805d00b625a40c785e100821d943b085d30b8a09242af8203037a1b2c272405b8156046430e85f3071e0e4c121806700c225a407685e30032016c57b41199612063c02085d70b8a017401c83c508a20464165c2770491046608c80ab049e087c11d85ef07260e3c1c4838120523a6c00f838f07120e4c1c0902903c647a40ed8b8c84a347a40f24119831e175c2e681190be2107c12880ab031e175c2e282cb00ba11445e942cb87120e4c13385e316d904667ae8f611eca02ac16581f10bae063c2e6841f03e607b42f187670eca1d8c2e28393071e0e241c0865300ba2f4c2288037077210545858d231b2e3a0433c8019015a046473043b98ece1d943b18e391c6e19dc6c442cb81560e4c1c782430062063c2f185e1071201745e982510abe099c5a28b6284a3063c02e8bd30abe0922055c7670eca3d841dc8653015618c47ae40ab9ec20ee405586370ca601745428b091eba17b41f28f191eca3a6c00f81db073a16dc3f081e7055a3cba055c18f1ea20b2c02c83b90c8a3d84329865701560174542818f0bc201043b287630ec21d5c2eb85c5073a0f640768e291ab233dc71e8a3308a20ec406d82e70d9238c464086a309e616440e583551e461b7c45888bd253e06e43a582510c150f66165818f0eca1d8c2eb85cd07b2107c71e43d98ece1d9431882cb031e1d8c2eb85cd07b2107c70043d99ec20ee43298a851e42076c745839d059601643228655015601741d3818f0eae13f41ec877123622a2c41a8f9d07fa1d1428d87a687b31d8c2eb85cd0b8a0f6420f8e291ab233dc22880d500922b2a1dcc2cb015601741d3818f0bc201043b387650ec61d842eb85cd1d02396468982e707721a8436483b11c3616cc27e86df11721dc4244841f1c71122622f83d287731d8c3b382cb015639643b28e8100b2017454283b90bda3da43518e6f234e16cc7ae43b98ec61d943b38e8100b217cc7b486310d460ec4737416d82da1c42076c18f01d90b2e055805d1ec22a142f087670eca2c2416585f30c620ee402a84891ed23c643a081db107e3db2244c0410ece1d943b085d30b9a1b2402f83b10976395c72186751ec90ee62eb818f0b9a107c2f080410eca1d8c3b085d30c66014c32284ad0d92017c1d884bb1aaa0ee45148e271c46091433a871309123eaa256c6330bae063c2e6841f00a62c947b6839d0bc21d8c3b087110a2e0ff441a8b0f23610b2e58485d7031e173420f8f610bda1e64329863300a60b2c5458b7685973d843cc86530bda18d431985d7031e173420f80530ce601742f087630ec2017c2b682cb0e223e7437b84ac8f331e6458480ab150a3c640ed883f8ec21d8c2f087110a2e1c4c1ce91b1106a0c4c20280811df91e6602a80ab00ba2dfc2f68f5d0b9a063c2e2805f0a9e178402087610eca1b2402a87990dee3db23ccc7671c9e0ec441f44898bc201043b287610e821bdc37c8fa90d921b2c02f84bd058621247c74419810210120b6c18f0bc21d8c3b085cd0b8a124c490855102fa1c4a055c18f0ece1d8c2eb85cd083e02ac02984890c8638e2055c4190bae063c2e6841f161210dc215805d1ec22a142f185d30b8a0e4c1c78389070210545ad8d23006e2f4c1a583f5003203e405580df02da2bda244cf610bae063c2e6841f10f62c2421b84890ece355c2eb85cd0ba617145ac44198bae063c2e6841f161201747b08a850ece1d942f6863107ca1e6443d8437091210ac1c9838f07120e0481485d7031e173420f84190bc2) (ReplayFast.packedGroup 6 0x40dc3a8802b0ca6041c0fc824122a5200e0e686350ebe0c5c1c281db03ba020c08288ef051a3c9212ac7bf070a25844e28a4704aa216c04580d512311efe3df86370c6627123dfc7bf1381195e3298a8684270c34199832d066224c412f86a10426195c31b87bf8c722a023c1c4e11261195e1868333065a0cc4498825f042609dc1594213862e0de40ee89b9138226c44a589b3089e1d7c16b81cd13920d3c16688030cae084a159c317070a0de40ee885b04aa27ec521895d13d62a0422782d7150e0d3c166880705661e0a12ac31706f2076c3af82870c6a09544b089f1148e280c3df81cd05ae113c59b834f1525216e041885b0c6a28cc4b08a47011611b4082891890b7020c5218a2f10b611b4082891095971b2c36985070de525464a8808b11f12a3e2d4873894bf27fc52f86a9151d29ee4fd8a870d4a29ea55fc5092489274629189d0952f17e446d4a8b8a8e2b1a197c24d065e0922542c26f05360922227c5a90e6d066e185819b02fd088e0ed804505ca113c1114a7f84762dba516ca2d098929b63a086b0945b00e4205872100bb141402e49dd886e10124e8c4052486122a094c313025125a6186824a927729b454386fd142924de022893a926307740ed90fc91bb17fc01c88dc924309241ab82ed112d237610c82ed049a0d5c458c8b1049923562d381c6917316ac0e34797886e10143cb80ca910b0d6c0e346fb800e1804329865d142a2a0431f86fb17162212458c249112f0a5c197805290f708c42fc862c90b7257404589c090930774842822d0bbe17c42f7821b210e420c32e82cf05e2194c84486d714f520fe116873d0bbe0862406d2850429200612d82488ffb00d43b347d583b2075c0188027045e01aa3e5c1d903a61d9a3ccc1ad01d223a23bfc1dd1e551d9e13b80dc8ecb173c2ec84288ec720f425d4761899248923abc1d903a6075c5c48a9b01722c0a3a3c29517851c862ff83c48da3169c0e046c1828e0ebc330c7b310491966281860f8b460152305c35b0b4205ec0e145db8a52101204bc299012d175e1ce91d08ba70a4c12445cd8d762b822e2c5070de116ee281848d09c916ce2d885b90b761be41a48b3c85f70bec3fe45958b4a0d8c36387348b070cf434143298c3a0ca22afc0290259146e28a86f289c317bc8fd44c38bde07ea1fec54708190fbe124835904950e5e2b98579093d0e4e05680a90532041a1c7c5c9034a12dc1c4c135025e0bd492242aba4424a5c0658871028d068611c82cf043501060208b32826301040d0405d808204c202dc04115c5015602085da80a70e5c020c05300aa2b347ac80550082016c02983a30bd619ac7b4805d05550e065ae9229049e1a14124826916510aae02a804100b6014c1d185eb0cce3d9202ecf2f07260bfc1fe838f094e12943b180550ec21c5428b805d00a6093401c8269049607741cf83ef0082016c1d185eb0eca1d5c2e2838123da48a48ef91fd0d0a122c1c484bd098607140de84e108560c6415592030cf2193c3288ca10caa195c1a481cb0755138602a866700821d943b091a905861aa4353821b0e9a366a1c7c3ef0b8a0e041c743fd8ec601543b0839305fe1c5428b81dd073e48021c7c069038a3ba41f78f0b00aa010402d8053074617ac335838f07020ff416984cb09c10e4e029805507460ff426581dd073e0e4c8f644e1835a0b2462a43ef80aa014c3b187610a9a1b421c9c7650ec6477c8fe82a5090e19e41f7438980ba014c0208445006e2e92091c2ff0499016628b84c480ab014c02e83a307120e0401c8055049a0c5444b80550712017401c8041049208641c981eb15d1015602e803900a60e8c02c80190052048c02e803900a60e8c02c801900b601043b387650ec2175c2e985cd0852102c02a86cd078e080c314893080ab01541c7802d0072016c02087670eca0e4c36083b10436189c4e8412380ba00e402c812300a601541d180190ce2014c2eb85cd07260e241c0802d0052099c214824b072a0c52091c05d0072014c1d18059003200a40918b8100a909960c78c9880b3016413284831eda17342e2838f07120e0408583150aa60b4c57a859484cb016424182770f963d8402a8f6d0b9a17141c483810cca138438e8f3f1dda042c18a8f0d0aa6149c183826489c30164241839f04ee1f2c7b08f6d00a617342e283890702042c18a85530496103412784110c821f5c5e087631daa3bdc0d685271931016613b87cb1ec2015402c86650cda3e3c0858f6d0e3a3cdc0ee80530ec617342e28393071e0e241c08315165a154c1258307081a13846348417092f05745fd405980b204347c840599eda1d0402c871d1eb201547b6838f07120e043348497021e3cfc16983150592165227ccd431a8a1bdc6a044e18e3a1d8c50c887489131fa4152434b8dae0d2a235c59906aa2c1a1fec05b0082174c2e283fd0d5617aa1a5c65314f5014e0298f6d00ba0e84244805b0082174c2e2838f07020d2a212d2290f9a24a2201cbb502722baa1fec05b10b50d2e2f5866f0cd6139416981bd091201042af821c832b301c63e815b1bad064e087854b030104765d38c3d02c230da055c3130495017e46b82b30325015602e805b0329014e7b085d70b9a015420f80530e82235402f8f1880a729fc029405f8156015446a805d071e0e241a58f6900be))) (q (ReplayFast.packedGroup 6 0x1c0ee8003082a100441887911102024c320871b0b0a03a484186fb211516160618a2903ba3f6c37d8fe281db001c0ee834b2296105420080ed0c7d0fce514893104b61974130825f0186077481790370ca60d2e4e4893b05af15d43414281813607748418a2f0ca6290a061c9310efe030c1378275048a088c02981f3065a080c448425580560832111c931045a0954106c2b503f1030e514893103ba030c1c5822d04920984111800d006a00e40188101041a40bc841828105ea0bbc0ff85df042d0a060ee8fdb126208b409b81be841b0e2c0808931056e08b451481dd0cba083410b82f105de0b3c16b83410ca604dc1409030841b08344984341922224dc4d342d783ba3f747f0834b1fbd0a060ee81cd037e09fe3299084844724c441f80c2841b177c39e41cd9222269c0248a1e837f03a447188ff009623b2061c249145224c43bf825f04b60984029834106ae0c441ad830f06ba3c9c376820d042a085c01a80310bfa040432e82d70186073422985bf0b82168c34181a9248a0fcc0df41cd8186085c2fe821500623c9c2e585c30ba211bc34181a9248a13a40dfc1cd03a209fc3af828d04461e6405b897512ce266c4a3898b0c0a0cac0df422383a227844d0894d124a0cac111427f93b202dc4c9420d8efe24c412f825b00a60d5c188835b061e0d743768261145208bc0f681e903d60a042f285e70bfa083400c865d04fe0b5c3b3810908e61a4a16bc1dd210642144da908884ff1974793877f00a60d04058810101860b5c2df85c30b0a17042d1859d0d0606a41f981cd04fe02dc4e6813f13a909fe4b6899312fa262c278827e85af3c9c05880c30136114c2e585d108da11bc34181a9081a1a5c2a98493039a491416e82d70f32239c05b86578cee266a140c931045e1dfc12f825b00a60d5c793835d06b6098451488cd02020a042e885c11786114c32b80c38186261449488e8818723e447880c3120923e605b892913a5195e0ee9083210a271432b42818efe24c412f825b00a60d5c130822f03d607a418792450501239e4b8892b0272279a3ccc99713fe04e449f42dd83ba3f7c81990870f32434216bc9cd12da04e44924281843a004c0998b69025909fe13f81d108d20a043228a9285030b5c140832b064a253a16bc56f0ac22562140c75f07560a043228a0685030b5c16e89ec839b244447888f911ce23fc48c891512160a040e6832b0c0606fa376c93104be28a452781ed03d21bb410e80150bd6296c37886650de5296e498826104be172428a850d03520262376c5e50bfa1bc437685c90a1a1a0c34e4a4f926228a410a8217001a177c2fe81ff057e1bb2514c9310efe17bc11885f9145218a43df8a4711ea092450ac25b142923d6137824511e9291e125824d04be096c519c27500a528be83f8431210128a63bf8931150a17bc47a825f142a093413a80530f7e2d9423d887a8f7f17e411885ef05ee0bc43df81fe942b097c2fc82310bde091458c8217001a0d5c0ff82eb00a523d611885ef0492092c3f584c304ea0bac47a442384c2108a501c4710cb527c64de873684fb17c413e44238492092c1f7842292c315fc4b049eb8526035408249c9942a2a1c37c8a80938b27144ec864914852716322864313a527062df8428937b0d9c1ae824c93730d7c94249b58ca629ea4d9c367151d26c638a89818e32199c39d49618b06109c341495d8b5225461b187349297102c26283c5037a01762cd805c925302ec05c896c884700ac13087bd050e108c10048f5865a014a477c523149d216e5c387288e430034125824903fa0804159832d0e41108e196842290070c4c0c2472186b2108e14880528567080417981fc850f098401587bd05e608020f9c93104be07cc12a887684af00e43904213804e08bc40141f39262216c2ef821b03e217bc1c2865d04be108c466831703ba092c19882b3020207cc8428fdd206203a447788f504ae24420f9c93110b6097c21185df119a0e1410d81f104960cc41598101061a0ccc18585e303e600642f7865d0be2084c215838306f2077414382af098a15cc21485c30ba211d439b85530de61c842498929210e10e48a149298bbe178436789310bde0774494894b226124a60ee9155206a1c74494494b8dae297a494c9c512c2022c48c4891805a07e242dc931001a097c197824b065a206e10281f8900f206c3db8928900707f419a81fe8fd708c42fc81fd0f7f003410d4783807206f223fc25f0495109e199824a84ab00b449842139262097c1c281dd0426298c32f865d137211dc23f85ef14520954482808f206218e43c18339148d084e109832e884706ec11783378bbe086a157c4270b96108a143c7bf145e26d431a8a3284ab097c3a8802b066e0802109c2691262097c18b838503ba092c198832d042609dc8428255056640c42708fdd020203a447a88ef04af076c0ee828704ae1fac4c0895105ae0aba270c02711210ace3a8802b015a07e423c822f020d0956498800703ba27044ae864f1126065c06480e701161d448184213861a0ccc19683311262097c1c1837904261cac3df825513f62704543827705661aa453d8a5b09c2171212ac93104be0ccc3df830d06f21cac1968331070a077412a8635137226d44d8894b1366272423682d7069e09dc40188070dee26f42ce8bc4900f) (q (ReplayFast.packedGroup 6 0xfc08c4937878e11bc0de4931835a0502495c6fb0a4e49ca494c40d08da1312492c39d086e476a48cc3a315f9245613c827100a504ae2e085c3037a04ac1e1491183ce23fe3e482a48cb311b433783970cde2b1c32c849e918b008c8dd486184f203e4029884982a201aa41fc379062226f44d845b5a36222645944007800e173c2e38849090615442a781d503a60c4c2da408584a62182003c007010a10ac42485170ec102161d18911112223fc0428039079221244888891010a231447f85ff00720e8c24185d5071a074c0ea85cf0722075c28b810b02fe006417f8025122a026425184bb2416213c3f48a0b0586086c1218191107e2cd47654915810a07540e9817f05fe23142ea838d070e176415482c1054a1fec903848b097a0f1c1fa8191107e132c7654911800e101c4714085810a01dc03e8eae810b3aac03c8ece800f001c0ec81d3006a037a003c085000e3d6a485c26902452416012806c81830aa405fc2ff0549001e2ea85c70bb2173c5ad8f5f018202142ec83911786001c00491b1113207640e98653165202fc05a8ab887d707640eb802307d601b241fc077107d021604288490a2e3d9c265848b240e001c00485dc91d3132c08a483f9da63bbc24185d50b8e0e340ec81d506fe139416984cb059220fa042c3a3032217d404285eb0bde173c1c388490906175425d838d03aa075c3ab40858a2e21242e785c7090619ac2a98085090617542e781d903aa12ec1c3838d03ae1d443abc2c10131021604288f91d7201dc2ea85c70bb2173c5ad4085890617542e381d303aa1a4c46288ff09c61d5c264848b109e1fa447481d903a607540eb80848eaf23fc75584830baa171c0ec81d303ae1324271848b0eae213c3f4890509d604e405a8c84920b074c0ea88e991d2282a47fcebd00ee3b6a474c2ff0b6903060ec81d3017a03040598ab2918b3adc03b8ed2810b100c04284ea9093212475c8f5500f223a446248f983b2074c478c037088a037a41fcac1010a2f9a1f5c0330baa07642ec81d707d620fc0394849909223142ea85c70bb2173c5ad8f5500fa23a62a48ef89093231413b8848918b23140ec81d303aa23a47bf8edf00ee01f475f8f010ea2043c78e817f05fe3ccc01481d903aa075c053824f11e20aa45ff48f1800223b2471c1d903aa238a476c863054923a646281d903aa01ec03f8eab11c6239e2ec85cf083d238e01480a8918b171c0e985d9118a112c34948c5806e1f2a448c0350f95223633685ea90ef1c74567484983b2074c0ea80dd01c6003420380a8907f0e341c88031048520c61958728903f17b4371862c900b128c04c479985de086a3b3c47313d50bce17982eb04351cae12f88768df7149c24546ed87ca00cc1e244eb956a04e454d44e789d6170427346c788c615943cf465785d21b7223fc5ad038d0fce1ce91568697142c28183c6866f16fc2e5845085c70d8c2d286c70e710b76222840a85ab198c58d8bc284ff17f493e42258576014a0f9c5070dd5073623e8106837f167422940ed833205fa061c47716c9024e10d835f05d60102001c9310efe077451480c3012609bc13b81f30496291c130865d04460404001803905aa073407682fd044a09fc07481be81db24c4049826f04ee07cc3bf80c3148e092c1308223000600e4514865d02020b5407681cd826e073216ac0930006083c01c893104de09dc0f9877f0186291c1258261044628a432e8269000e07747dd8fdb1fba3f543298439118a27ec327813f05032e7444940039262030c3bf8a4700061cf213fd02f0ca640c2112c27f210506fe47689150c0a44c2076c931012609bc13b81f30efe030c523824b04c2088c134800703ba06fc329908520623f748a080e908720f4407680c8837f024c13782771262030c125826103e61dfc5238223020209a4514800703ba40bc8418fdb227e03a40df843901920f2c076d23d103d000e049826f04ee24c40618003049609840f9877f148e088c0808a2904be0e8c13a81dd0bbe17842f881f51092086c16782f105de0d0410483c90e56498c16e822501da06b44cb865712e10896049826f04ee24c4061824b04c207cc3bf8a4704460404514865d04be077414042238062009c17182f505de0cdc0ff41f784c2092a001c00303ba44ca001c1f3012609dc13a826f018628a4498877f044a00e42ff821b08fe014c16782ef0446093c13082d50bc217c40fb834104121cac1f982e300060d2c21585c30b820fd412b42e380d60494171434b812609bc3bf82751262030c0f9847f00a609dc11285ff0072086c11182d50bc20b3c2f8834104121cac1f983a103ee00641278003021a10ac12b81bd0a0a13921a0c5970e7616fc2ba87390e310b56498809304de1dfc13a80c308fe0b3639e805285170fd41e3428186960d047f14225812609dc06189310efe077404d863f0502291c350809303e628a4137865d1486269414580c3141e076c0ee82d5059e27d41a182cd100a1f94329822483e7024c13a826f12621dfc116820303e6014a140c0c30496024c13b81dd0c7e026c514826f0cba290c4988261050118fe5178437087244ea2c2c3690b5a0712140c2810ca6001c0ee902f228e454489f8415099e2232076d0cf0ca64332049c0c30499000e514865d0186077407680030ca6451a001c0c31452) (ReplayFast.packedGroup 6 0xe1c2e7839106ee2cdc5a0823f16460654297840f1ba206e466f804506da37940ad873b0de6063c300861f0ade03bc1148def03be11a431a80f71a3e020c13341b9823a0994103812103b22b1407a814b037211a46f7426583a6318c0ea8355069a015c1a28da0840f075408e8bf503a6318c1c385cf06460cac6bf86b9031d06e60eb8b7103aa2fd40ec8ac503a6318c2ea81c906ee2cdc29781951ba20bec0ad8de50ad213ec0d883aa832b2c8c27f834682b719cc343818f0ade1ca2090c1d9158a0a241468cdf029637ba08ec0f503b2074c0e481d504ca06540ad831d156e04742d785b90b6213ec27a84ff0a02323c6488c75192e04840f78057040e0c040dc8289051a30cc3098c94860317540e982e505c230cc627868b05f5081e2ea838d03a6238446c874b0d421bbc33986870d2107be2e3837f0d6e1ce2090c1d303aa0d0c1a48c57068a015a08ec1d3032a056c0ec8ab7063a09940e481d5024230cc022828905ca081c02b87a7192a1d7c23483010686315c1a28c970c0a11641728289008a074c0ea83870722020c045811d029e099c3dc81df0fca07ba180c2e50601081e13282e503b2074c0ad8ab7063a07243ac8349060104860e9819502b6076455b826501ea07240ea83870b9e0c64103836f05b60ba41708c57192e313c0a58c9508d20d1402b81210d421aec64885910e96237c435844b0d731a2439d412183a607540ad834500ae076455b8469063a17540e4812115c2112c64c87150ce63eb439488d70e9221aa1a2c5c706fe1ae439c4207832a056c0e98207068a0d0c623820318ad19de2e3837f0e7225d439b4207832a056c0ec81d3156e17641c88207051a197c64a4207832a056c18c81d903a62adc18e826501ea17540e481b9168223645a4834718ea081c6278677192e0bec339868908961a463948c988cef06540ad81d3040e313c13281d9156e072418c831d16822d241a38c750c2632540dc885711b20e1c2e786770e7619cc3488c8f0ad212c2103c1c9032a056c18c831d16822d241328207029d19de0ca831d02b603d40e981d50896326407787290cee18d43398c4f0e9a0472309c5d90722188c5e14347808e053a18cc1d30ebe1d7464a814b192d081e0ca81d302b609940ec8ab7008e31d401d82a9132203d42ea85d90b9e081c6478f6b07ea187430985eb11b619bc25d420783aa075c402419583aa0e1c2e781d7032a304c39d82070d121a1c04c4301808a0a2457742078b9e0e1c0ea819518261a0c39d866703a62edc1a3895b04ca17641c88c110e462f0c607872d0e6a0c641808be10d1e17ac1038bd10c0a3ce2103c20704991cd60ea81d9154a0a3428082e90eba19cc2e381c906fe06e445e87888e5b07540ca8c130b9e0e1c393c9810d051c8e0ea85cf070e1a0c39d866712b61c64142c5c706fe064439c419583a607545db834703b22a9413285d9063e065460882e90a021cb43918601050a1c6c38a850105d21d6c2e381c906fe06e445e87268e471c6c17485010e5a1c543ad81d503b22a942e381c90bb20e441bf8bc3181e0a340dc88bd0e461c9e39a86de8e47236438d871501ea1c8c39386d71f4225d633587168e4707541c885d91786303c45e81d9154a11a4280875b03a62edc0e48723036216f2391c5010b8e0dfc39187898cae1cd635087388e5b07540e980f50b8e17641c8837f1f4a1cb439a805712ea18045e1878892eb074c0ea8bb70b321d6c0ec8aa503921e9c607828d08d206e41d588bd0e461b823d3c5d90722197a396c75b03aa076455281c90bb21a8439686010dbe22f40dc8285850a0a345ee8b27181d1cb607a8fa503aa17641c887a6832b1c6c0ea826501ea17641c8872d0e2a3e940ca87a797863e6c3c4c653181d065607a8fa503aa076455281d3176e1e9c60786330c6a06545ee82411d52011c0228c010c4a2f42120c1d90bb2173c0eb897504821894913806a848307641c3839103ae01cc03682410f1125d601781ad1de51e9e0ea81d9154a075c0a5861f17a201cc0228ea88e5b1c6c2ea85c7071a0dfc39687350dde199c38b472d83a607545db82650d7204e45f440f58b8e0dfc37a873701e918860ec81d3155a0a3463244f983a60754633815d17f1125e0e981d5092d11560e981d503ae2b940ae8af88897056c2b78c9884cb074c0ea81d7160a056c576414b8bb20e443108bc281eb173c1c386f50d06074c0ea805704ca25d45fa8df30ade0cac631859906aa075c5b881d9158a1d642e381c90bb20e4432f8def0c8a0a34234864309f2377422a844b08a202c439687a707562c040a580f48e5b13d427f8de70762374222ac5cf070e1bd4341826512ea17641c8865f1bde190c0ec8ac503a6318c0ea8bf51be615bc195835503ae2dc43ac81c912fa19cc22a8cdf040604e46d04455851a011417281b908aa2364329872c92fb173c1c386f50d0609944ba8ddd0bb2074c6318df30b8e25f413b845292fb11144be871d035a3b9a4bec1ad1dd509960e981d50dfa1be4132497583a6075437b8497892e31a24b8c0130a8e0ff424c857912db0d2c02a4967851e099a4acc39f1fd1253e1cf9170851724dc14541cf839e072c26481428f831f040b4494d8aee06a24a3c2f70d161bca14cc299021124fe03e800a90db0204436493b80fe10dc20289251066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a2c6c5170819162e8f685dd23fa208c2c1c3af085622a22b1c54707fa196426245598ae201522abc03307ca0f1a297d2970289147e292808123b9146e0868b428a030c4c38c44fd8102417a27dd1e923be244205fc0bf049513e612584f587de0c52235c5e108d6103225fc26312d112be18385270229125e20e805488ff0174262446b883a2bfa233cb5f0975116692292470a120f0222ac12d249604d2225c4110819103e0ee8b3e87e707743f6438f873e21321bbc08110dd058627d816086df076c8f3436d86be071a1aac1dd127d088e1178222869f0744363434d945a0b821a4c029071d0d1e0ed88c2868b09d4406432791ba3c9a192c26f10010c8e1cd811a81e717d407940ef8bea03ba18fc56f10610c7601a8812863300a442943018b3616ea0d0c5f503410bee2f787ea85d302042ed42e58bde21ea0c5c35d03150b862ff8782857b17dc37642b186d211fa142c5ff0c1909961cd83f28483144417d423f85fa146a114c5070b99089e2bf8582840f145c25e84a083df086c10e822d045628ca0e4c3a10bfe17aa0dcc5f1057a07ea0d8c5590b7e155a0d7c4cf0759065627e86030dbd063e19987090c5d063684f8431214d062e387859f0e6d05860a784b110a21ed20afc5fd0bd5052e38b87150cd62a3a090c42b0bad04760ec81d3190e2b4405b8d5e81eb19b426e84a081e717b4371862681df17b4371862881071a143264057802604ba01ec1d303aa060c77c81d303aa03cc01e816302c2075c56f85c706fe015c04187390d861b145da813d1755020e02b81d501e600f40b181d302c21e9c5dc80f5070e173c4d88fa50ca617e47cd405781060754079803d02c607640e9816115421e9c5dc8469051a1d7c4a481d715be03d42ea838d070e173c077873b177a158418f811d00ae1c541a48fa50ca63e6c09084f509fe14045da8baf17761bbc30c86b30bd504860e981d703aa2b7c2ea81c90ef60eac94f82db05d21d2c5d58bbb0d422b8208ec5cf070e1cec33b40ef81060754079803d02c607640e9816115421e9c5dc8469051a1d7c0eb8adf01ea072433980ef177a158418f872911ae21ac27d84f50a022ecc5da8bbb0d1607bc5d4805705c216ca077c1d501e600f40b181d302c225241c385cf0d06199c077868f0bd503be079803d02c605840ea81d31292075c1b58098810703cc01e816303aa074c0b0894903ae171c1c385cf06fe161c2c58bb500ae1ce439b86bd0d8617ac38b873b0d1a1a3c04c403d83b2074c2ec8391023a2ab401e84690cbe319201ec0f308aa020c27c85010392074c0ea811d175a158c09080ef00ae162c2de82e902be076455689790efe00f2077c0f308aa020c27c850105d204840e981d5023a2eb40af856303b22ab44bc877f039203bc2de803d829600f43bb414b895e053a077c0f3010613e40e981d5023a2eb42b184550b0e147c630850103a625ec2e383870b9e0dfc39c87370d421b0c35e87170bd61cec339868d0cae12fc62f40838242074c08e80f303aa052c04180ef0b0e162c63081ef00ad04860e9811d12f607541c385d90b9e0e443af87590eb6319402b8c6917860a1439d408383a604740ea8bad01e611542ea838d09f613d427f8c5f18c2316c0f7805702421884041818b0de21bcc4a386bb0d0e31246288497064a0b841a7880a8317048431081d30296076455686010c4a309c02282e501ee1e8c20782268107074c0ec8aad03aa2eb42ec85cf010602342148c5c824317641c881208297074c0ec8aad0bb20e44234846718ca316c090c61f178503be07981d303aa04745d6856303b22ab422a81c90bb20e44435878b0b7a235c41b8851095e03bc6328bc30296187c6138c5b05ca0d1a077c0f303a6075408e8bad0ac6115407a83870bb2173c09086730e76125c077863318ba2cac158412183a607545d683870b9e20c4634873b0d0e12c462f411d823a173c1c3872703b20754079815d15461e9c5fb8469051a074c08e80570eb206bc2c6845501ea072424b87150ac23e9431a86330ca62f645f78f9b024213e41748501075621ac39288bb0dc104860ec81d5154609047548047008a2fb43128bc8823b0754079815d0bb20e4408e865f17ed0476079815d0b8e07541bf87390e6e1a84335812109f2062c08e86c30d8a2fcc09f8be2831703cc22a850105d207640ea815d154611a43af858d03920e1c2e7886b11761b74339815b8e761c5a090c1d502ba11541a2813917c504760ea8955070e173c2b0855d17f62fc41b5873a81e704742ec839102b6075c08e8b71024237c428082e9032a284c0ea8bf503b22b140e98c63071a07241c385cf07220a3423481b9031e1a0c39d8667031a03cc1918327031635fc68f84590d1e00ec0228cdf03d249ac121418d83a606bc63140f3836211a414683ab06ee063411f81ad01e506e60d8832b0ade11a4146850105d206bc1d54121832a04740eb8b7103aa2fd40ec8ac503a6318c07a85d5071a07241c385cf040e048417282db05c2337c6d08d7f02960d146f7805708d216640dc873b0dde0bec0c786a11ba215bc27f846a8373075c5b881d517ea074c63181c90ce61a2c3448de5031e15a427d885a832b04742ec83910ebe056e32f8dee8243047413282070242075c5b881d517ea076456281d318c603d42ea838d0392) (ReplayFast.packedGroup 6 0x14861b1844e8a3b101c12b805d05c10fee1648a6c87f30f8426b83c687b7094c3c943738b6625b214dc2dd088a095c23f82e084d70bc4379420b86b6070a044c29b0cb9016e044805b09f6016c085826b218d03fe264839b0eee177441192070fe60fec245408980b603fc896405b8416130402d820b03ba0e6c1ed85b7085a02042d7810d0bde082c0ee839b22e20224218903d0b6a09a41b943418bc22bfa08dc1ad20dd016e08d820b220a043c85e80ff220607741cd85dd0f6e065c8e5805a84d714942188760841707741cd820b068209aa105c4c907f207741cd85dd1046207410543f981fe0fe2105c10b10f5046e105811b098114660869170898304348b944b1821643721e7c525070310c4912420b8992082c0ee8aa70d81082e08d80ff0fb60f3c26480ff0236232c2ef80130416065c3d8838100fa06b40a382c3043a09a421c80ca88271324415411b882610b408d83db03be21bc10581972396016c200c10d2121016e04085df0026003c21981ad0802031c065841101ce09a4124824d065e087410c829704ce0bb402d80a8885b042c08690da882713241ed811b154e082e15685df00261f7c3fd820b0f090fe608590d887b703fc216826b83ba03fc437880b211d073e542865c82370f6c258839b03ba48a48da91b1113220d40e7810d02163d4c7ab90db10de42442198157103a0d4c32985b504d6192c174811b0a3a14842608413160d073e0ee839b0992073c8f691b124521d7c3ad91fd0fae46d431d848b07f21fca258c0ff079e10b60869164879f03fc7a783db03ba073a1e6c14702c6282a0e7c4c9073616dc8f69229071e1ecc8fe91b5039e122c1d687f30b1215741e783cd10110f6e0ee80ff021a230c47084c9073647b491485dd071e47f48da848b075a1fcc28c83fb09ee10b41a384b107b61dc63b8885491c345ac2f691669197042c87947db821a46821c0c86f215103fe086858b225e162c07f903d070201dc4379090870303fc2c5903d03ba0e043ed80898216436c2f7917122e621bc04490908703162c4659104811306b41cd84390bba0e040cb8089018d1f6e0ee87da91bf01f480c48dda2ea17c48824071829201c246cc5ab0385232e08688ca91af40fc2f690429197076c2c580ff073640f401088d70ef2232a46bc0ff0b1640f403c810b21b5232e0ed86c0918745d42f6917080e30f2c03848bd80ee417245dc10b218d1d3e2f885e10a9a02ac189840d04be1d3a454c1dd0a4e0c1c43a412580d60494038487b90de41823dbc86f20dd082e8d482ff0586092c10d824f043e082a360c39b0bb91af691080c689f70434897422582d61f143fd420d8a8e131208bc4cf05921b0207fc10d01fe09841f7886f022d03fe2c5910501fe45d41cd85df002617cc89784fb055a103c00f82c30d7a3fa208bc00f04c21cd4192820d015a045c0d181f9045a014a106c20d044a1382308c7b70c21200617f88408fb31a143ec47db87361dda36fc54d098903fe08685f101fe162c88240ff821a21bc43d80030bda162c1d386df08721f6c07f91730736200243dc10d0bda21e62c5917090df004c418486b87362e4242dd1830bda45ea42bc4770cb5214e00185dc909b000c4054845843a0bb410c480b873610e4405423d873624fa106c23d04191fb621c87ec8b171324001839b0b150b6e167821c829f4a5c0a1814705b6053a412c825109e160a418c7cb0bbe09dc466831d124201a2403c7e10fd224423edcfe922e21f6c8b944fb800644bc15691ed09f6226a3edc3d10442201c491411185922b9a07fc40d08161674229800f01fe044441846df821a1f6c00186df212120c6009800f01fe11bc0364813860e0dba406c7e9119505be009800f02dd16c6264839b0b61202e56187f2900b13242929224900310441c0474f8e9e1c5a3f5c0130fd51fce26483ae8fdb132444147eb81f2475c06f87e586ca070a1a0c4c9108908261a08208875b13241d647db87360e7c84e47b980a634742ea84e28f6b12f4170462180720af411d8b6f043608a431047a7879612f414247258bbe0cd439247a3833204ba3c4c49700aa10f420547838bc62f2a3bfc5cb0af20e4a3bdc4c50816166c2b985528ebb110c24b40ad814e21e4056474b833215523a4c2f5157d1cd60ea81d9014d1cb63c787de8bd347a417f85e903cd1ca611a80528e4f172c229472580260bcc1604335866a0cb4125472388f2107a387c71d0e051c260f386410fae1f6a378c79d124506960d280ac8ddb00e45a146e18052068c13180a68dbf13242c546dd86fa0e2c11a8b9a87cf008c11d80ff07ce01ba363c41f07251b161ab8052892f106c24b46bd8476086a35dc3df00d91ae61bc838507060b4c121821a8d2317842ef86908d671b5c1f9469189a60d2c24e460f898a24a4307468b80a60b3c345468d8062086a345c23704351a262d081c0895b00c4256468786ca071a33bc10d005212dc0d281348caf075c0ea812c8c430ec431086568cb30a4c08346578762298c318464d89a60f84142462f83ca2cbc3ee462586ce1cda310c2950c61187e3f087e90b7918663f9867e8c1b1f7c3fd85bd8b7a07922edc5e10bbe1b3c36585090b4a138a2e6d213028916f610f8b3b235116ee2d984ba8b7314dc20645b38ae215e420645b18b5e213c41545af8102)) (q (ReplayFast.packedGroup 6 0xf6a2eec0030bb903fe00180fe927f000c49f4b81800646f2435c00310d508f6001823c8dbb000c36e451f8006147a2b4c0030ad116c600185b090ef000c43b493b800624ea3bbc0030eed249600189248b6b000c2da45d78006175a212c00308490e3e001838e8147000c0514b5d80062d723e7c0030f9d108600184208ed7000c3b5476980061da23b7c0030edd16de00185b696ff000c8f6489b8006226a5bdc00323612de600192288ef3000c3bc400b8006002a03ac00300e91e9600187a490eb000c43a41578006055a5bbc0032391232e00188ca8caf0b0432b479380061e4a5b8c5c70bb217dc2294b6d874646ea2b6d2072396004c2b64b698b4613925b1c51700c52d7e10d829104392d6e2cb82d7096a1a0a032c23100c92d6614e81088d3b07a40f6869c967f140c2bd8054967b2cf48cc852921cd2cf6292852321e11b6e36d873a967722c45b74b3785b60b4a599c261048d2cc62ff828e896b12d45804b2f85de49120d2c73500aa125c0d246c585d61b12596c39f0ef12c263b6874116112c9609681330afa06a2591c5f70bd505ae03e816a96332c6458dcb1b0a4a149c8b74b1ba2f214a48b24b19a1ca436c29190d8961f2c3c86290c10a4642fa587d1210a52149c88a496d92da114a57cc5b315f12c2e2388b6496131c143e8888e83632c240d84ac589962b140a344e789ce139428283c49613154c2b9840a91b3037446c80e0960f00d410a4b0384c207e2580c669093d1bae8d487f5236a06ba1c9c5110dd50346054847301a20e4a57ec5e5081a127c250857915f3140c3074af78ae2140c2cd805495eb0f7458d86268a03140436f4af3857e1b6a4bec199015903ce2fa80f287b701fc4be41db83b60f6a345c5fd0d1522a61cf88a8837700c40dd4aef873a16da2eec39d0bb925c64b88a8a8dbb0e6c3bc45af8bf21b722b4c39d0b5d05862b48160901f0e8c4074aed874649f2147c031051d1ba62fb86e88d7700cc35d42238716088a1a4c10d069109ee2fe827a951f17b4547472b805a1caa575c3a5101d261601b898490ab17ec42a43f98bee0fe21f3c03107cd155e2fb855690c3008c4304ae395c6150c4374ae985ea0b02573c1ab030d2b9628b818695c721bc29c878895bf0e8c00c480588662012568c03500322b3e2f3887c957f0e848e3487d919a0c7403482db06ae21f23e5c29f05a90b6e2fe803504ee1f2c16d8abe884700ac2114acd87ca18b223dc47b164d05a628b81688e5317e418e80350f9609ec11c8728906300d441849ff8bda1882049c5ef012518862fc862083bb07744ff49a18072268254bc3a3152d1a362fc823b0d19225e01a85f9112d2b1e01a8b42958b4a5c423848a958749142e481a89583009c0ff4abf863a09dc13d88b0901b20343814ab987462c7a3dbc0370f6d2a9601c91ee912f1f2c13b8069063a09241888239112d084e38685ea8377084c3ea822f0376096c5524ab59ef2444c049919a94d729ac3574ab38a061b3a13dc2d104f60872553c5a50c492a961a28052954718b454dc29f0cbd2a4e08590e88fa7131c3e940938bf2024a547c6650dc61a524c9d1df0fa2264c1524a87843e08524c9c9930e05057e332815e9367233418e89b910f923a616488e8870313242918380879f131c1e740eb886203aa280c50110b91c664d98718950b1d0437f4a8180fe01dc81644198a4a106253dc29d020d297e2d2869894b71994371852092f714944bd4a4f8fc22efc125436986d21ce2166c72b0599290e2e385d509ca0a2a155c1ad055504862ee9207024128ce11881fc824320ac2928081024123fe15688fe82d706b40b548ff83ba0d1c8de87fb11fd14862fd8520942707745094121897a04840de492580fe2492517c5fb002e49f2516c5a50e6d28a65df8246943f15340944a1393f616da507c2ad081d281e1838b3493eb043408590f48ee701f40d689f50ee51ba61f086e90c4d27fe2938307119701f40d688cb0ee527ee3f487e1002616f2360c6c10d9103ce37180f30c5a0a7c53149f58f5e051a4f6c527060e23424f5d1ed0fe229b20d3c335034e16cc04c428f8faa0a3a4f3c6650dc61a6a23fc8f9088a11fc16e49e18dc61b224ecc3dd0cbd2756187824693a70c2c1318246939b005c46d428f84262dcc11781bb043607fc147835f05e6014a4e4c4950bd5024e58c823103fe024c0fe49c585e60102290c6cf0d9214840de49b58e2e1c444d3c35d0e7126962bf84288847108c130873493431f2c13b832686a710dc1a9499b835a0a024cbc5b30931264e38d82a90d3926461b3844e8eaf075c2e7838703aa0e342ea84bb0ead262e2ef86210be5094610f8250889311242208054930b137c22481bc92e3004c2ef81bd126e178422189709303169c06f4225844a282a4bec4370bad25ee427883b105612f40de842b083125d62a6840c8d1709bc34548498026003c11b884892b7075c1c381d5071a1d5a280c9b30a9a14024aac07920151a2e13a868a9293194c84f4947867a1c4a490c5df00261eda488c86f0a8214dc3c4428185022ca2470c2b103051886310855691971f0c0b5487b8856032a437c4c50eba103242ac4d707c60f1a405c6d709960fca3edd27324150a6e47c829a8f6f111447c894a8ebf132c1c7475b898a147420543738bbe004c1b946c18d9e) (q (ReplayFast.packedGroup 6 0xc1c7b540b7811e00a475c4091800e3d5404388911dae024477c807311cd02460ac8087035a239c7af80b1003600140038f5503b2074c0ea83870b9e075c086812f09723d8c39d80b71d2e00fc0488abb0a8e1c747b540b7800e3d540eb81d50036043409784b9011e3ae439a824f000a2e3c7b180871ebe001c7aa84110b8e176443b8f6b0a8e114c262408f8b9e17645958086800f173c2ec80871656001c045c8e7010d001e75c839f03a607541d18007007a0bfc04780b71d2e008c07b818103e2022c00c40f79d7202dc74b8023011e3b5c003803d05fe0e8c0ec81d303aa0e1c2e781d7002601b40358613022a2c1455b8bb7192a11a414680f70f4220dc5a287ff1df2326403e873b0ce63cac11287db058a058208ac08f1dae06b45c140b7811e001c1cf85d50b8e074c2ec8091021604c2048ced7007a0bfc0ec81d31df207c40d6803f156d023e003803d05fe120c2ea85c703a6075c47c8f4709c613245cb8c91027204547954007800e022c00d8735010e0e8c1278f5f09060e7c20885c703b207543a88f15003e3a5c40a87570cce2f1c5ae8f5a8117006c1d181d903aa004c3a88f15003e292c74b4007800e0e7c3bb4087810e238c75c4087810e163408e808712ea3be40458ed7035a074c047839f131e151c7aa408f811e008400e8f150faa3a5a047c08b1dae047404389751df2102c21580908117021c08e88f9081610341fe8f470856145c3b08f54810f0474047808b11223b5c12788e31d722e442e381d903a6176477c81ad08062ac43c98e97010e00f463e82451746310c7aa80b7021a2e3c22640879e563be404588911dae2e440ec81ad03a6100c55888e31d7207545d8808706aa20ec12787931d2e3d3403d85c70b9e145c2a883ff021a10cc5c78f4688073d344718eb9082a3d7a045c8e31d72022c08e88910156290c76b408f8216023a048c8cb121601d2047c1d303aa064c596408b880607640e981d5011e2ec40458ab0811f07640e981d50122023c550440383b2074c0ea8c3b174e023455443eb835a1d044cf438d899e1e921a0c1ad0f821dba08ecf6b06823d341f58b8d0b8e07640e985d90ffa3b5c08e826908a210dc1c68f470806043c7aa85230ec1100e0ec81d30ffa3b5c1348bab0a2e24ec57d8e96871b07640e987fd1dae10dc03f81d50bfe00e40de84bd13a23d5408784dd175605fc7b3851705fe2c2208ec3411e9a07640e987fd1dae01fc7b583eb171a2e4479585c7071a173c1bf811d0bfe00e479382c305a6100c596854f1eaa00f429182ff0ada2e62201c07f021e13745d58019037a145c00d842b171504760ec81d30ffa3b5c1a08f4d00fe3dac1f58b8d1722171c0ea85d9089a3d1c219811d1eaa043c5d58517080a20ec005801b0152292c5d68eb8823b171c2e784830a46153c08e43419e560fac1c681d903a607541c3839106fe075c20685490a2e001c7aa839f068209a412682ff02fa195c3dc8f4709922e6c08a801b080613ac05480871d71195e12682ff00723c9c56f82c300362e4c505434188160fac7b5840d0a92145c2158f5506820dfc2e38737073e0e8c2ea838d0072195c1e487570ec60b4c2728f6709961d046df465788160fac795840d0a92145c2158f55068217fc01c839f07460b0c164821b1ece1d8c3ab82310cad1d8e0c886579ebe16d47ad43419eaa10ac1a043eb8b8e07640e983870b9e0dfc18a803d0a2e1554205824d085609a47958ef91ed60c1c46887fd1dad0f0600d923a86831d847a34301804201dc1278b8080e7043c2a48baa8087010c2fb8073078e004c00683a1060219bc32b430180860e842fb88db00e60f1c0098b9480e70e8402185f711b61d8c448807307822e92039c043074217dc46d87630bde01cc180895a83e33be44658ed680e7171c02183a10bee236c3b185cf06fe1ce41a0404384ae22442e385d908a20dfc1c681f105a60b0c4488bc500e63b5c14284bd07d6010c3b98ef880873a5c01f8043148706b477c404383b2074c0eb8aaf00862a621f5c6a1179501ce0f881d9070e0e440eb80730faa0fac101878083e317fc12b80391122171c1c681d90bb20e440eb821b08a22f240f88905048507c62ff80390faa07c23b1c5d50b8e49f45de41f1871a0e4412185d503aa17642e781d7148607b421483fd03e21d8c04c4a43874249f45758a4297970e7c7aa84dd1ecd2f261c681d903aa0e443a883eb04850f062fd85c70bb213741e083c708a2004c5454bc783b2075c036832900d52f16189854d00792efe156862e977b2bac2724bbb80521cd2416c07b10592ee61cd8f46976b10dc20c4b9b873e2e6a05bc0b7017631ea5d9d1fd16fd2ebe8da8b7897372e6c245487f8ef221fa519c5ef14652eb600e8e968caf0e341c385eb11b617bc32b483990721fd25d5c1d303aa06025d4c785003e2e4a5d2c5ef0ead2e8e77c85251e992e7600e87789737002c4274b958baa173c25d81d503ae04bc016875697271de43fd4b91873a3d325c6c5c703a607542e78017074a153c0c04b8b880a20d43b74b89962a2e1e3f88b7e87e3074c0ea810b030104760ec81d307e204725c1c10b1df12cb62e381d303aa173c0c0817f0626153a001c003165927ae00189ea8243000c090475f80061d7a577c00315dd212e001884a8ee7000c3b943db8006) (ReplayFast.packedGroup 6 0x1e4a4ecc0271661173e00b85ce8e170d5c5a5428f804e0a3a374c5ed0dd10cce199870a930b19b44ec496d8ae625b23dcc10f0f711cd628587348b5b17e453f43698b5a0da242ac5fb130907560198854805f00bc0ea451f873a147a166c32505991b3e36785a50d9529ee23e806714f5125e271849696ef0e7c5d94b758026003c08590dd012642f25b8c24305da3c9a5b5c46d08a6167e26b80548adf167c02a431f9ff2194c7fb42c18582115202fc31f0ade017a0e2c5a106b605ec0e249a78b4a269a2cfc7170b3e1c4a2a0c54109892da64de873896bb15cc2cd805490970e7c4254b4d8b3a14dc21e805490c70ab412987850042218a496c92d158922de21888b7118d2cfe16882cf00a51d263a4849c8f0f00943c34619855a18643c242ab80fa0aaa4cbc5fb074619b426e85eb06521b0459d8531132d2cee26e8443087a17ec02a846f0a1a0f1c0098910965b11dc5934b2b8cda1282591c2bf23e52c761e88b9f15892c1601780f911b12bf61c18263106d1f9601c85ff0431029e0cc80a681c3037c3f280e090c30e94430831310ba00640c380d711ab0d9446a4af98b8217245be4af7855a226c3dd867c8e171c2c16b4af3804a3f9c7f483fd1fe5138e2e185d109c52b8e03d8b7680e70e7c0394ac58736214a516c8230bb902de2f080b686bb1b3c365835d14592afe19680390bfe406c5af8abe8abf06642af4abf85e6014a55dc54700c52ade2ef85e50d3529c6429843914e12ace2b4883a9563135c1424aaf878e2da41e240db8b56036c3434aa98b4e2212552c54909351e863d0840a9543016c00c48f5a47a2dea455c47311e915f62be84ba9107131c45583af110619e45a64a99962a051c457c7b3115d084610d81ff043208440fe427b806a09ea11fc23f0bb5291e1d08aa494870aec02946eb85921baa50ac5fd045a0b3c10b49dd80fe27724f3c2c9158927862d08b608d7b01dc07486bd0ed52766007800d0bf613744e2c4a1093a25c60de89370b3a15c41a580548e6f11cc3b388f506ce1cda226c32d089925b62ce846d00a9256e28886ee8c5b17dc31689d90c51252e37185ed0cca17d436083b101e51a5e371866513ce15ec34b493b87422c8a495c50d156524562fa89e08db30c8c36c8b34922319b424f849d0a62135402a490b80fa06b4264892a91f316ac48c48f581aa1962473c6d716ea2de2345c52916ed084610782110d15238e2ff8b548d2300b457942918bc60a42159c29d02010a46125824904020acc1488690917b1cf4458c72b0cad1bc61e886f110e51cb6396804e820b0a740824891961618c20c2c181110a0612437c02903320a8c55f8885030121865ab854b0626049c0c247198bc221741898718906f092c124830f06161f6a160c38507160b0240ac431173e1772401c54d10051ffe88882ad232d1e8600687a08f7317842a487b909411f6e13780528fab14d456d40b7816e12823e0cb6b025d1d263a4812e8f7317842a48551093d1e860cc80d08f27151c24f47898646133c41087f107f5073614981cc8e6f1cdc39c8765897e0e1e01883868ec71744283828508a5165e2ce8450884f109c2cb475d92ce21723adc31100a51d4e33484b90ea5198e14f86230cc51d5e27b880888770ea421d4427867a109a39ac57908ea0152048c47901211c8635b88b28d8b160405081a88d230cb41ac80528d170d7c00346618dbe1534189814a8caf0c94029830f03b1184e1cd8baf1639183e2398b588bb301e445e411182222cd2237c51108de01522eac3d12255174e2ce812a8b9f016c2f545c784ba09bc12340838ca6020c5bc458d846608dc029406f87ca00cc03745638a46175a003c007138915660038b3e8aa3001c57c451d800e183a275c00715f9125e0038af6889b001c3624449800e2cea201c00712d90ffe0038ae2859b001c1664093800e024a1f8c0070a390e46003875a870f001c345437f800e11221b9c00706e50d3600389108653001c4b84327800e21ba162c0070ac50a36003849684db001c3ae41f1800e1e220f7c00703dd07660038a4683af001c48a41d5800e218202ec00700b9074e0038a14834b001c47a4161800e22c2098c0070e410476003834c822b001c4a540f7800e0c9a020c00700810156003805480a7001c02940bb80fe002a05bc0070bbe06f42ce8937093a1a442ac4091813a0a62047c10504da174a045c66f0931021e129887280e72ebc3f9406d89ba0b82035c661028d010e02380c6807b00a40d24007807a001c0ec81d500861d4478a801f1d2e3d7c00d800503ae00c4036806b0796087c11d84251eb501660858b8e80871d94043403d807a010c77c403d80fa022a003c0870bb2173c20f803d085601640034043800e145c1f8403d8b9e17640438429011e3d343bb8f5f0746074c2ec8391073e2ee47aa88f900e63b5c77c81ad130e197c4ca86531eb62dc45dd8f5f03a617641c8865f132a194c7ad8bb9000e145c01e85c706fe09144b78645133e00e410c87370e1a0ca4021408f810e17642e783f7083d001e003808b91223b5a003c08f1d72022c05b8735000e3d540398ef9035a021c2e381d903a60e1c2e7837f0122263c47584070a8e261c7b58683017626744b7824512f21be439b899e8123022c0038f5500e63be4058809103e20bfc01e85471e56)))) (q (q (ReplayFast.packedGroup 6 0x6b45c1828082e705cc896414f80b644ac5c1810b218e076c0ef812120fa06b403e814f085619cc1cf805b225601d40658021003e1e6c8158fd323fa0824292912d08860782104c673091612f42ab85f283c3145c2938327227217240ea846b107e1ce20a7c8bb029e016c8958b55225a004c2ef81bd097a21b20a7c12120fa016c8958b55225a01fc00985df037a12f40ed8f2d1e5210bc21a81e1094e12943cf810b1692431c292882b035a2e6c423801f029d07861cf867300b644ac00985df037a12f4243884f024241f402d912b16aa44b403f85df00260f140ed81df0016007c7e983e50be5076e87e81db1175048627d805b22562484896839d0bbe004c09088ba83b720c483e807d0bde016c89580f704d2266c215843716aa44b20b9c39d00b61d94895416f8ada17720a9c39f0bbe04820a1c1ad0ba903561cf8120805f04340a181690bde00bc161801306c2016c88088e30c3a1784164910d0bbe186c36581a116be0d9c02986cf0c4a0fe42f68621248a03545ba805b0bde440412b85ed0bbe004c007837722061c944b48b4d087a0dcc20b840c828700bc16181690d1a035401782c9058605a402d814310b6054c8ae414381aa0e7c01782c9058605a402d85e10bbe004c0a181531fca45840d0821b06c22d7c43e81650c3609d484680770d961b3c0299039097e18920a9c2ad073e17842ef801302a63fc4471836116be21f40d0861b04ea3ef436586cf00a6189425f896906023eca0a9c2ad02a5059600f88fe82a7007c403884f073e17842ef801311c60d845af887d043e186c30e823904ea079412b83c700a61f7c3ee84bd11aa0d1c8ef848b054a145c0b282ff04960cec19e81830e2e438c22786ca82870b0c0b485ed00b617842ef801322be3fbc8c488e306c22d7c43e83f90342186c30e861704ea425c92286cb04ae014c2278737085612fc4b488d7067a1af407481db02722a743198a9e81ab00bc16482c302d217b42f7805b0bc2177c009915922ea44148bb82ad0c42238c1b08fe90c361874134801f0d96095c4fd873f08562254328402f82d217b402d85df0026003c0a1802f22b245cc8ba88a10fea03547f4801f10ca093c129903d0492092c43e826f04d2424405682ab02e6436a06ac5ed00b618848ac402f821600ba037c26f015900be0a1816903c200bc1cf806f01aa09a410440d58bda18842ef80131fde3f1c7de8997114101be017839f0bbe004c490851900de3f1c0908fe680df09e42f085df0026003c15e83e50aae035425e816f00de05240a981510c36080c1bf8aaf03ae1b2c227830d0e661c5c28b85cd091514661cf820990020932063c01301f22c141ad80dc805f17b402d801322ba435c8af8fe511421fd43fd9221252e1f1401780212072031c84680f902de1b840a481510282075c0d580dc818f000402d81ad126205240b780e7018e031421582690492093404e82ff081605ac2929156805f016c156839f10ca18bc1278253043e092481c802f211a01f443f402f805e03e437041e1873e050c0b485ed00b6007c0f090d722be0ab4432887f049e01f41248277211907860a18169003e0e7c2f685df10fa03dc134820903c2283c8704209873e17b4507909683c3004c03e81e0828705a42f685ef00b617840099101220a0e7c28c8fc9021642f43d7910316aa2484221842b20de07040d686bd01ee09d480e826904de22ac03a86e1028600fc02982ff060e2aac0d08209221d1ebe2f7839f00b644043b2c5df0026048228cc5ed0bde016c310910083c30aac3b54169896220c4849807d0026177c02d915b0eca44c428c82ff049a09a4125800f035a04348b880cb0f2a1e6c91091e90f5e1f0c4198bb522ce09d45aa843d0886001c1b981e10282052404c8417031205a420641e1849e0b0c15088e3043e07b40f091068ecb10ac21b811522cd146628c805b22b6177c009839f0eca459c085812121b91d9602d915b0eca2e0e13480f68ecb016c8ad89212126042c86e807d16aa10ac1cf8b8d22fe2e0c3b24b8d80b6456c2ef8013021643748988b350592265e15587f48ecb016c8ad80f71242424c5aa842b220e265c2589171129e09a403a88d1003e00842938feb207e1d948c04b838bde2e0c8494b8b967e07ba5c1c1ad11eb23d4065499ba0fa44c44cd9132890b45c4848899b22e5050e87e800112422d54215906f0286042c85e81ad054a032c0b3c1970ff5050e000801312422d54215906f087a110c1b985df0552042c08690bd0382441446881ad0a4e032c887879b0f5e1f0c8ef816714160624161809911c63c9c5af814905f209d40a18053090a0c3462f4b7d821642f25aac5df00260f142ef8013037a131402e840a9303004c0de898101c1105e09980990216105a5a5c4c50d26182c0344aa38bde17dc313caa30c4d2cc61c5838304ce13e23a4c74902692be6298805487530ea427883d494e308c45aa486f8442007c0f2480b821621ba1a0c07d068109c61cf880a805f09c401748618a9621823cbc39b14e11a2e040868a8ec714443b146bd803a1af22eac07f0f2d10ee2ea8fd28657163c21d41dd873e0772079c5ed01e5017e195805e95430e6c5ce42cd805a0b322afc10b0abd25b657c896c94ff178c55040a78052029a48ac66512291a5e2f686968e6f16a439b47938cde) (q (ReplayFast.packedGroup 6 0x19e61cf82350dbe436c04491750d1e14cc36b91710bee1edc23390910c2f06b436889890cf219d44b98af1133908d61cf808922ea14cc34785a3087a0eec1de84450762100c02a85070a12135c8bb86a50c4e185c083c02f1546262c08386ab0c61041e1cf8fe9212245d411a81070e3203a481e872f80522b7a38cc9090cf219d447b8af11235185e551839f1446250430b8631131608d47f48107008e245a30bc6170d572d943f246a5873e45cc50183b922e11a3e2df85c90d1e19bc355468f8a6614dc3478711073e1c5c4d385fb0fba0bfc17185c9069a02248b99175207a1314186912f077a218c0f791048d1f14dc2bf840c8a671a3c29985848d1f1614337868f01122bfc1cd839d0b0a151c8ab468f873e0e6c8ac868f005e0994352880e8d1f0e741cd8363858a455a044c08904ca1a3c38c84dd0b4a1ce4347836306ce3c9a38cc61d01131a3c2d2808912ea1b7c2a6883307761cbc3db83130e32219c5b54833811215342a88b570b0b0e7c1cd915881132aec39785ed0bbe1a3c339839f073645cc46191590f6e0b8c2c2865301120d342e885090cb624f44fe8139132902261cf86730e5e230c8b9839b22b2194c2ef87b721221a3c2c290db11ba17b481e8253035a2654044896a8e5f1a3c1cc86670bd61a9636185a516d11a3e3528abb04ca00e4397868f073200bc5a1472f8d4a1a3c1cc810d168609941cc83bf24f51c6e4b3824c8d1f0e7439786a504ca13748b68667097a018c246868f0e260bfc38d869f225a1b541648a6b16691c6e132870b8e162afa347c6a50e5e0e748b4826500c6124c246854b0732211c8b382af20761cc44a686530bfe1c6c1ce839904ca211c8b386670dea0e7c41785eb22061a3c129863d110e1f844398af302691cbe55d86a5873e0e6c8ac872f09ae141c28285d107320e7c423865b22e645dc8b886531512288453e86a50c1227f44d4839f0732211c8b891730ca6080c5c189da8e5f199c419861d07e21c44397851c908f17dc46d48338c3a102c5a6840c905746348c5909b0dae06b44cc46af8816103421e87648c231d0489c43eba1c2462c1f590968a6719bc1c9c53315b501161ce916b079645b41ee847d22ce0e4c36b8b150d5e245c45280450c2120761ce82c92259201e3a0891c90031ec44568a6c8fbb13744d347db941a23f404689528f9b0e6c3e5c30722551abe0a288af0d5d1f0e1cf839d22ca02bc047890e8f5f0b2489547a785ba15cc057479f958a10e45cf45d590ba066c3ed449d8bfe12742ea84a08e4b17dc49b8725078d1e762fe80f509ba175424e44eb8a9213aa3cdc53909891afe0d184f488b31afc4a8412f826a116409746238c461f2a3ccc4c50ecb14f457c473796ba1312204c0550852166c20447338e66008400e8fc88e67407400f8fb288b30bd422c472587c20152115c22b045a014a367c22905e2256c1e346bd91ce1e9c5c4464f898e207230ec39f073a4592285c5b30a16015230dc08100fe400207dc0fb11b1175601c89708b9b2b6c02a45958f3a22722b6c39d00fe1de228cc02f0bc6129e0138a4a825b04cc096834b0af912960178018882f00bc20b44878436087413a858c88d700bc5c7444f897a1d4a224c2a90c5d111e2ca895d037910d601b8258885f131c412441789ba02da200c02315bd0f16014897c86ef11e45ae4373813a2c4a1b0c33d12cd010617a8040860301f41a3417386fa05ca071c2490122038a153c58d16dd0a762f882a684f31b5c5c386ac846f10c41914209888e01520edcb4b00d210ac17f86d88283086c10e821f04d205020b9c29d11b1059636881c10b5606f20b0c2f90f31054e0a9914f0a5245120a9c5250a4e452a05dc0bb15dd05062da88690849049632981ad1329048636b84cb059229ac46940c592f60c1c244408390b2134202dc4cb0592051a017c12100b603144188083021a10b40178b8322e601f40d681250501016e062805b03b50496215843716aa4592062c10b024a05040a9839f018a2e0c2da90de82a704940628831010610ac21b8b5521b104960928141805e0482092c0c5024a2d542158831010601f41cf81ad01ee09a447a4125818a0e7c41880830bbe004c0a9916916f22e0c3e680130b6a0aac21582c3078a086c1e58a4081cf01f40d6887a818b016c41880830242042c86b80130bbe0e7c03e820922be031410d80e7045a08dc88081651fc9039e0b0827504de00bc300805b22be014c073822f0be5039e02d824303b245741868172818b016c1cf810b21ae20c4041816104d201f40d68853032e000c07380c5007e3f92073c203058609bc009800f032e1ec40738141029204920b0c5df0026086410e884513720582104c39f1062020c02d85df002617c488088530b6e065c08590d7035a01f449f834700423f9481c80e7043a21144dc844881cf09a41378275018a039c370884900a50786342864e83b704348ac41739152458a0a7c10b21ad020e090802f0242020c0a7908e8107020c84a41698042401a041c653073a2dec44c87d700b642342f085df002603dc134864f010610ac39f83c50796109410f821b0586210417f824b049e18f438d86f90e26426a0a7c05b211a2d54215909501ee09a42da839f0801048627d88bb029e44d42f681692266048483e805b225601f40b98b550856) (ReplayFast.packedGroup 6 0x102c07b839f008a1374021844509ae137c026828d01be0154304917904d2264446a839f088a4244215840d07fe145c2ba90db035a23444ce86f9133d0136021839f01be011426f84dd22e617ec10f8009000a40f408e87b701ee023c215909104d2080c46a80e11fd203a447588fb019204e43ca83210099038610f839f047608bc8b8910516521f6404240df8086011426f843d02390116021804501be0e6c8b0843d073e182452f917709b2134c357806108ee11e4132803701c1099687190990da206b4119c987133e0536321899481bf1824021839f073601148b08a5f22ee1364269918d00aa1d94357806112c21e9c36890e3213206b44c7899d0dee267a022c609073e0e6c022916301be45e2022c045053e010c083ca6314ce102a022c0430c120e7c52f8045029a45cc3a08a890ca617fc01c9171053607b427285c90ba2141428385030dd2189c0838a9083db16fc2e185c10b36168c1938408829b011406fc4d300861abc1f88043029a092c12680610c12134c357896109b20a341cc80af0a3a24a426285510da20eec1de83b1040605c400c84b503d61d3459880de82e300bc4e4414d8086018430484d30d5e258426c828d0732082c0a4810506f20dec1be835709ea099c0f681eb03d2053428e8929098a15441dd83b11392037a0a6c491092617ac1df8018820b134c35784d900c2082c0a48609062a0e0c19a8104829302bc1bb88f0820b0b4c030860909a61abc4b084d90bfe04741f8843d076214742a880df005e12540e440df8c12297c25a839711660fac2f086270c2e119c36b82c92261018626986af09b2043c2a480af0a3a16040c240458c12297c1cd84bd0e82011417f8111225501161cd824d04061ebc504404384ca0e7430e84dd22da010c01b8045076e207431183b10c1245bc52f8741149a2824544864704062792022c045073a187413284dd22da010c26c84d30c1245bc8b4823314be11041bf87410ab22a6c2bc8a89152a18cc51b4045873a187413284dd22da18248b79169020a010c10f839f073601142ad85cb00c2297c54d8741128a289c52b8a8909fe194c32a83d300cf20a442884aa80c3087c30e8043020a01141ce826509ba18241cc84bd076e0ec406f8fe700ce018421a89812375037e132839d22da00dc40e85cb22de00ec1a48b5901be06ac4008146808b0e7413284dd22da00dc26c84d30c120e6400284bd06fe0154119847d07be3f9c40e804500c6155489680df079205c48818449013105162998988820b052430e8609073a12f4132916f09ba45b440e8a6d115e0512021c61d043e0e7425e804304ca45a481d84d309ba45b4082814905f2491440e81450f5247a4042822f2205041602182b3020a187413284d909a60acc02a839d09ba45b4021903b055e423c304916f095a0ef41d8881d0c061d0c0a689051fcd05362ad839d1e963d3c1cf80e911ca240c480814d08be1e2c25b885109562422301c39d0c3a099426e916d008640ec8479169043e001425e86b1115a22943c791e9010a440c1178231045a3f9c8b386150b8a03a448989170c06013a256c2b3073a187413284dd22da010c81d908f0c1245bc8b48a5f153619d43a08a8901d2194c7f382bd22cd0ace1ce861d04ca13748b680432076423c10f84ad1fce0acc33cc0e90ceb0e748b6860922de297c40344ad873a18248b7916904ca12f41ef823308e6207435d802714da440c45282d5a3d20212119c25704c904be4a180471449010e30e839d0736010c26e91568087010c097861d073a09948b4908f006617fc256823b04661b4486c916705aa0492097c39d1fcd010e014826500720e74847861d04ca45b409784d304b21b4486c81ad12fe00ec00484bd04ae20742158977028e2cbc3d6891f247a010a097c61d0cea099426c84d3007618241ce84bd076e0ec48b683f5103a172c02284b9021a00a4031874b025d19d61ce839b22ae00ec30e84d309b219d41ee834900a919d61ce860922de18748b684d909a600ec52f8741144e095c11c8451248a11cc4a28047123918565e18747053e1f92304c08903e61872302c60514fa288c30389aa8c0b18144d186031351181630486051441167e1ce916d022244b21c9c717134e1c42044c66f07260222299c9990cea26721c2c2f71165022629984d909ba19bc0f98089073a0a54246838505c61ce4383837b0e4245ac8b6912d059218521c2c0890cde14cc26c84dd052a12342a5851703e612f41c2859e8c2f29544f7867b1519167e337871305fe0e7486c916d0622167c2ff8039108a207413b88cf211d167e1ce916b0cde1c4c385859e8c2b2804502867513f1167e1ce916d225a0b4c1648467940a27e433d89e8870b0224337853309ba07cc1ce8af10e760de41c2838305a6119c49d916b22da44b42f782c922060ab44f44467811214cc26e84d30dde07cc32e83b9873a459c8b5916d077245a20f9c53301121a3c0f9866f09b213742a3829595fe269c569423589be167a0f9c68f0a660e7c0449175046a1b7c86d81f322ee17ec57687b708ce1b4484881ad0c2e26644c386b7133e190c324899512de0a5430a865c83e70e7c299917301121a8433c86a50f6e0b742fb917103e6194c42b8a7c8d4b19e4350839f046a1b7c86d868f0a66424436881ad1332141c1a68b4f0811))) (q (ReplayFast.packedGroup 6 0xe7c8ac810d00ae0e6c8ae839f22b2101c236804915162cac250849b22c64584334857922be14b402a871d0a1a299454686a70d46281422c8a9481c317ec3368b3b0d8102463a0809114d21a9c504405d835a051202bc40700ae012422182850e6a017202bc05708860e7c2038411170603cc4a780e122e503ce1cf8443009211148488b830072015c37a840708da155c3928959083a15fc81e810301d21f0c479891b0c4a1bdc48e40838106209a070c6f50856180459486531406222453789db1102189431d86f7151102465488a610d522802030ca9113be191453e4057888a110c203804900c2015c04885ff007219343b1834b2302126c24c810f0cda19a487281c110550246194866f0391015e030839f22f2015c5c185c901221cfc222839f212210ac3288893032e03840b690da81c310ac0048445073e4244048873f0ca2224c0cb80cb0356101c0ac8313085a061a048c40701220c4c0704091888a110c203846d0092038419886c50122330c1424091873e436c84880130e4a02444a740e18e2a0cfc4d84091873e130432d88850249015e03080e10122143402b40e1880e17fc1cf9179088a0e640708803005e084c47040e1873e111484890db035a038202bc04900c217fc04885110a2a0f1c00680568123044402484070bfe0e7c8bc8c1f01e645dc0708091020904460d580e0820b255c4b286a312bd03ce53b8a59073e29cc60f86a322ed0386222839f21220184215804900120a145c183e1129e0a048b9409182ba04a486d406792de275c09f89ce80c3110c1cf840708da012402a857f0af201748bc80610bca17ec4da406184da0e7c0248407088611b402a85810af2017481e8445212245e42bf855b07320184158806721b6060c0c2870d005e17aa033c39d073e06b44c7898d1312161c277852b09561f8c42f4061873e45cc38887150bc2199c17f912f22ea218c88280f7007227640d2828a80bb043424d404987320e7c304804900ce038408283bb0886101c222855100ba45e484d84dd09a6463402a86110afe16041648171096a06148c590e5038206b40a28ae112ed01760488067073e038408283bb0886101c22283b1009201843a0811122ee135c11a805d0afe044c37b871d14de45d432980f322e1044e4e38a8314ea191437e89e3048a2862088c39909ba134c84c80550afe16040b884b5030a462487181c10e3a06b44ce410580ce0124304839f020a1d048bc84d90239041607080670c120e7c0829177046a1e6c3bd410589a61cda070c06708da02be23a825680cf01243ac873f01220184304839f07363d148b191590e821d148b084db0cda135402e806708ae11b423a80e1044e02bc38e871f020a457c2468a8f22b6194c510875714a503864e180e11375041637b829b14dd02be14f8a8280cf0e6c1cf915916ba173202ec477165a2d7402a89bf0afe1bdc4e34049809218242d289f0809301844e58049165a2a22024c60900c2272c1138a9501220e7c1cd804922c6456438e915f00c6182403089cb044e2a54048839b0092458c38f871d073e456402189ad080e01742468a4d144e295c22e860709ee0f4c3b884a880930fc430480611396089c54a8043135a0e7c1cd80af14ee0dcc2b0891d08d213141d88a270aa201243038a5707ae13dc03340918c12461c1cf839b22ba45cc26e91850e82297c03089cb165a2a2402189ad012200ec0828a2700ba0ec426241058736181c1a88465113e1fe41eb409180c20e7c1cd915d0c1245cc26e8a5f230e46143a089cb008626b426c84d3051a41047f68091123a03a4024909508fe289a030c39f049e0444125824906b201848b984dd020a4612030c39f0222093c12480c3022618240f6862512c2010c1cc8253025e01848bc91050e8245dc2fd827d22ea1c745418653053e45c41d885ef0c550186088824f0492030c0f6860912c2092c26980610416052409890e5213606b44ca8635133904c608884d3049e092c0f680610416052426e860912c2092431280c3025e1d04871909904ca06b4203898f0dee2672097ca950c6a2a22089c609022207b412782490c4a092c08984dd09a60a340309047208a405410587410292267c0d69006822704440f6824f04920e7c021903d083610740f88b650a0a141c302863122e104461cd839f22b2044c2a490d70c12458c3e6812f022244aa097c6090226093c125805d0b360e6c1cf91590a9245740218b5d051a11dc81c8253220213d41cd8383065a06e4261915b0de61812089c39b22ba18248b1824f00861314125892912c2154412485a305fe44ac088828d00aa40e43b382532202044c007802f03f9044e1cd839f22b20e641cb8b010bc2457c0fd8131243e1c7408983ed1fca04bc48d411187360e7c8ac860922c612f426a91610e82044214fca950c86292214dc6f70c8628fa119c653209504e631989c281c31824321864713962a9c4d740df9436282415089f2809b00ac56f4045821e13aa021c0df085601141cd839f009a456426a866d09b618248b18043073217f416d88b502e242343dc90d70da206b43e680e108e224a44f889950a2e267c32288d081c301542d9891081bf0e6c0268045073e456426a84db008618244f88b4b0816131448c908d0da21d9486b81ad08ee08ca026c043008a135c26f804d051a) (q (ReplayFast.packedGroup 6 0x1f4406480cb23521ac43568a850512118c16f859309e615ac1d54057808e0e7c8978047073e17fc848804922f200dc205844313e200e410d8043078e03dc20685170856018402b8b0911a245dc86d86cd0a7211ba02bc21b008609d401b840d0816011c1cf82ff060e092c86d80070a72037c23787410d9a45da024c037081600e4023839f006e25d486d8443085607cc03080090b721c942424047809201742218037009210f402380af0a160a12023c037081600dc023853100920e5429e82dd07fa0e7c1cd843d0eca13b426980e10d32015c17f812316ce030c1f183e108de144c0e6865b016e260c4cf898d1312266447587590b22040a05bc037039602dc3ac8599020a28ac5288a5d08c202e2082c5990eb200dc1cf839b027624cc49c894111ca040e3518111069d030e0248047087a1d94269828481730e7c2b292b280af00dc1fe80470a7a0124298843d0eca134c070839505ba0a1434c84d300c20e641d983b507c211bc28980670cb617ac33481c10172015c4eb813b124d02e64cf898d12f226640c786a3028a462202bc057016f040c534405780ae063c12280b7230e1d048c24057942204ec4974049806e1034205839b020a4574024824b066602da024c037072a0e6c205840d21ae015c8b185170856018402487cd106223448464049873600dc205840d018645741ca90d700ae458c082853d0a2e10ac03089f1009212343e68b0922c224548ad865313b6091450b4049818619a445a8037072a0e6c205840d0a62435c02b91630a2e10ac030804922560c1c4c988d1111e423405c86e50eda4582082c47116162c9c12440c3806e102c0828b0b01860922082c057084e030c08940b7806e02dc08286350c7228c2082c0370209044e01b839b22c645748af871d016e041651a8637150503ce18382a48187015c2138037072a01841cd916321ae45748af871d13c609143e58a18817310fc10440b7806e271c09c89b680c302dc16d8b830736018401b839f22b20e5486b840d04d209340c5840b0b3a0714846845308e206b44cf8645132902de13480f700c209a401b840d049a062c17f8517081610ac1cf839b22b2458402b91630e821c1446086850c9600dc51b839b066645743198a94815f134c357406184d20e741cd915700c2010c3f24061873a0e6c8ab82690fca0e741cf91650736455c142912d00c2020e086849c80c3198c1ce839b22ae09a479382c3007217fc422821f073e4594002866d0cde19a48b6844722d6256c03086d722ce08c45df910280cf00bc05b405d806e102a02bc03707f9011e2068037808e015c2368037066e107a02bc39d008e015c1cd82e122ad015e02e846d00ad0176023839d073e4594086839b22ae0abc26984dd09b200dc847841f16ba15fc2bc83490cee2b6c25a880b00660e142f2916b21b2059402e4057808e0e741cd80af22ad00de02380370c3901262f28ab7020a1a5201bc047073a0e641cd9157006e146c1574047808e015c024811f041a2464041824d065e0c541ab80670092015c0238083023e2464106824d065e0c541ab80b9147a261c09f89f68173015c08f820d1232011c126832f062a26f41248b2d0c92191c5444083808e015c041824c808f09dc02340838c161312023c057023e0e6c079891921ae020c846814d098a2784092804900ae020c0a680f30736423408f8919008e05d426289e1023a435c106916322560c1c28b847507da144c2e082690012057409e8a0b044a1fdc31280c3036602e49198b09149a044c381404780ae047c023853d0989011e041814d00ae047c48c8b61008e0a3409740478262015c08f891916c2020c0a680f3073642347f28515029205740238a1d017225fa0aec91f017224d20a6c4790cb104c602b811f12322d84079839b211a020c09886590092015c08f80f30736423448c8b61041a458c86b8009023a06b44cc84c52256145c183822505861a9c4f886cd22c10526079839b00ae423408f8919024a435a097c05701e60e6c84680831fca047c48c812f21ad04c6041839b01e63f9402b811f1232435c23c841b025f40e40748125835a23aa079c04900ae0b82041c03b00ae012408f820d12320e6c079814d21ae458c0a484570b8611dc312915d024a28f450e84f1010504961ce8125026213c41d4882710862164097414d80660f0a0a4c0570092047c10689190736435c8b1915d01861e641ce839b0b8213b43128083024a116c1ea882710862164098812f865604bc05881ad0e822d844cf413194d2190c52e412f873e0e6c2c784d0824b289c3218a2081070e7c1cd8a4d147a287452287450e82195404183d481e7015c08f839b08ea04bc8ae8057023e11d4097839b01e61d941f481250ca6456a097c3e30f310496061847500ae047c48c839907360494262876513c20f8c4ca90d7035a4232092c475123213142b9853d08521fac462411f80ae01241cf839b05c24562089c11d023e044c483411f8eb20e7c1cd81d1023e291451d84690ace13bc916411f8172053208ec90d147a02e44c641138c86244a088c7e709a1041619c868281e7131402bc0f30b5616a402b840700920e6c1cf9159021a2cac8b0810515161d048b1410587360e7c8ac810d093629dc534899f020a25940c0815d21ad041608f810382762512079c39b00ae) (ReplayFast.packedGroup 6 0xccc2ff85e721ae0cd457d8fc6846f08dc4fa433587a22052199c27d21b90c9e03f83268657439407590da84fb039413e85f521c5090603182410ea509f686c80e50bee09f2193c43100c2175c4118b0c86432abc2d185d108a10c5e831906d01d64192182c07f02250c0e422928505a50c06516864e85f31f240dc42df805e1e0a13dc2c90191090625e8517116d05ce164813082df2d4c562411f94f22b12089c01f025d04162ca887281cb43640898483023e0b7c58c90e504820e8401c80e5000205bc08240e5a17a00e486380e100fe01ec830901504f6215418e88cd04ee070c10f817305860394582862f16e20ab44a590e085bf047c08990d905b6418403f82df109a435a171c021025d0b7e33583a100720724017812f020b041485e411f8226047c87190d900c2208c327887d20c10b7603f826a823f42f486b81130906436487182dd1632439408f800100fe0b7c83040e184d603845cd42df84ee0c7410f82a085bb2684830807f218e437c16e90dd036e22644d09061086e2e0c59442dd80720e8446d822721c23f1c167c2ad003e060c30642b38a460f6a08fc56300c210ac903811f05c10a860c5814505fe47a45144227847616b431083e5057a17b4585862a8227044c86d4157855a055a089d0d9022642f415090d7085a19b41d2822700fe01ec8308ac720290a86216808c853f04ec3fd429d88661e5c2eb84bd0a2e2caa14dc7a515ae09aa113d0df158a208c8e58183044e3f1a146c10d0119044e86d811321c5055e0a4815d23be1f842de411382ae044c86c806110460a3411b90d6851b4374872813d114e437c01c81410e820b0c10686b1089e4382144c2c30261055e871811321b22bac41885f30512418486b8b6302ad0a2657588310cde00e403390dd21be431c83082c902820f6c09882e3102d044e08990d921c609f609290d68227436c08990e284a308ec5664113822642f4872827d0c4243847e3801f218e0ab4081825102890a0600f8fc684fb19a40444113a1c642f408990e10292477c46990c68227044c86d42798862158a088c111027909b63f0815c84d7101441a816484cb10c403942418702435a113c3a50862231c41684bd202a1284462851702ae4182112c0611046113c463410580420412002c0050d79084e0028300841b001413c4141800a050205dc0050175082e00286b28413001457b4203800a204a0fec00510e907ce00288e683e300141a041ed800a2ea20e8c0051195073600289ea839700143b941c5800a24fa0e0c0050fdd06e60028b80836f00145e041b5800a0d520d9c00510ed069600285b4831f0014212418d800a0fca051c0050145062e00287ce830700141a34175800a1daa0b8c0050ed10596002876e82bb00142db4149800a2dfa0a2c005113504fe0028b7a827b00145bc413b800a1de2005c005001501d60028074827300144084131800a2102097c0050eed04965628823046d047e25e8b84823b00141b741138bda2baa088d1b5118d04165a19014820700143f288e304d20b0c05189eb01c310ac3da40df800a284a025c01f055a0b2426788d30dd618bc3fa804b0a5d0326002840e81870e9405cc10d15f502de2f686690f1902461d2829c811f00e40168092811b19b43ce40898bda24ea030c00510a5017620689291349015e4388b9a808f063421c8437231d010e2d48698806f148c29490ca801319b424f8551165500160238005006e00bc1cc888d00120e740238005021e43648968013006e02248b783070736455c030916d0e822cd42cf87f5097a1a14170842b0ed900de1ce8009073617fc8ab4005873a00241cd91570bfe00141ce80090736455c023803700ba02248b7808d0086137426c91690fca238c8b6869904ea0b4c3a08383146e2d6c02b408d873a0024896805d011245bc1cd9157008e0b84142849d085619b4334916d011a0b0c4718f2704822644048408d800a093c030824b05fe1db450587e9112902261ce80090736455c023808900ce2baa02ec39d00120e6c01c915680af18e454a400580ae0e74004805d22060e6c8ab85ff0072011c002912d011a010c26e87e511c609d416182d310ca0e0c17982f122d618245ad84b90d3d023602b839d00120174881839b22ae011c002849d0ea619b48b5916d103a219202ec39d00120e6c8ab80390732015c340839d00120e6c8ab85ff0072011c1cc805d051e08bc5b984cd0446105c5a388e280bb0e74004903b064a0e6c8ab85ff008e3f9c02e804309ba0c7484781010cf101761ce80091fce40ec192839b22ae17fc01c804700c20b840338937093a0424336866910fa45b4847881d01d223ec47986cf04062c2c31683b880af043402340498d9209ac36940478c3a002600480470b09002601b82dd00920e7c02380371ea63d5c848917908161034215843d0886145c4f880f704de015c1618203225e01748bb8b3f059e0db418b8335001202dc17f86f904960cf419d8263146a258c047903d011a246a05bc39f2122018401b88d121b620dc1858afd0676023c3ed903c8013145c1cf80471eae3d4c0308037001228dc32889ad133e27cc449888f035a06d40db82df032e1f4486d80c90dfe14e414484630ad6015427683aa80bb018401b80090e821db45848a37135a224c44a888f060a0c0c0cb87e90fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x154269849a81430724007800d0bfe072c1f680a107e603dc08a80db087a10142a4839508120602202c00f001a17fc08a843d08860e5c334801b01ee09a42158075130a055c87b40a18bfe2614007800d0036101407b811504d210ac21e844300ea0e5c87d86690a920e548d2818505f2028403b905a880b17fc007800d080a045421e8443072e19a42038549072a0614204c581014210a2203c00d0036055c87c4397893a134c357839700a9101616485ff001a006c03e817517060aaa1f6c1c90396261403383ed07e6006c0978077005241521f9c01b02e6040c0ae82ff043e293a1f6c067003604bc03b802920ad072e4c2800f00ce19bc162849d097a13640e5833916ae152c09381848397006c0e582c922d90a7e03e8307053d0f6e2a480628727256c314436b8656431a106c0f70856083214fc29f16690ca68b68a0722dd0726086848e81eb151c33783a10bfe00e40e48417005e0ca43c9839306d603d21b4d03b0042440a178c93705e20a2a033c28d00cd0b7e1d082df0bd5019e0868b8f00cd0b9e252842280cf019c1d0810d07b6043403383a105ce1bb41c242e7821a0e8437683ed021a0b9c337806706d20fa416481ad093a12f40a387b302b90fb61b282e687d7443c00f8ff287d33f1c00e901487c72c840644303a1fa007c7e942e797420b9a10dc30304350b9e1738067021a0e841edc0391f7a00741ed416982d241ba1ebcfbd003e41ba1c2d2411fa50da67f8801d20890d7e7f9801d208d0c0e01983a113b200bc588421b806608bc11185ff16e62d1c10d42e785ce043452342e780ce0b9c87e8483003e13ec1c242e780ce0c0c01c82e7221d0c0e1d0801f004200e417390471fe6043458842e780360fdc12c8339035a0c1c29482c7886e1dd2095c32f0f01024601c85ff043a0864161821f0009019e14680670256024405d907d0bfe0e8441780bb058e020c25e90990416425a163c0bb212502460488066841b09a403a409182ba0fdc1b28368810719bc0414067851a02ec163907d0bfe0c0c048820d217242ec01c82c90416001406484bd043e0aa403382e6841b426416490970e820832181c303213642642ff866900720fdc0ae87e9027a229c59a83070672043c1af89c4860700e42ff830320f60f260ab90b8860700e42ff83d7007217fc1e4830304390f7e08683db9686401a1ebd07902ae42da1e4c269027a028c453842b05c20d7e25e83fa858f02ec09582c706be420a1dbc51913b10d7e85a90b300720e8416481c10792419a178c5c108a10b4e38e84150c750a4635383b70cf904ae047812a83e300e414885f7046208641af85ef0b5e0b4c178862c825718040f8812a87ab12f40e541f18c020fdc1b281f0828300e40a043b982160ee21e9c10b0f450f0e2fb8af4877f17043b143bd8b36174a068c00d01a106ee28c81ba844f17e411343bb80f6186a076c10b01d90ed62468496852317e4538401180220a42199c10d0e910b7615681450bd20472163c12b058e02ec84142c7858e13748c084bd007217fc19983b5086e0b72199d18106660ed42b6860d055a45f21dac3b521650cce1da9122858f00e42ff83f705c224dc22885c1051610ac1fb82c7066606748c042c7821e2e3a0cec081033904ae1fb812b03e307c419942518bee0942109c21300c10676294826a825702340ce82c6811b043c046864d007217dc09542c7821e023424e84bd20fa426484d82c907790676087808d0c9a00e42fb83bf0257178433483bb15ea09441d2810f0032067426c853f025616ac163849a877f043c04680390b5e193424e84d9033a0f741df8257077610ac16ec0630a2e0b721dfc3dd04ae11c407b863104ea235411c819b00a50e76294839c877b073484c419d821e015429a819c87771bbc570823911c50ed616481cc833b06740c2437f8b861b1a1b4c569046d0d9608583b482df131c0b7425386d21c4a077c37f08f603ba0dcc2f91fdd06ae03f80772075064e0cc854b1672064c55482a282e3481c020c029054603b40b8851706ca482c02084a30f4505c63be8b17054502560d58ae480bf05c43c8800b110e1054129864103720254156805e87730c4c42e82a301da151434343b78f7605121dac86116710ece0178a2e876310c420c43ab8fd2057214dc43105350ea60408112873f208c44e439d956627721cdc4310bad0e660d68116870b2e3c7e9437f8bea207a1bbc86b158907c6040812e831306240f8437390762ed21b7c4150a3d0db61d0884686cf020403e8954814b25d440180a501550d862a6831310ba02ac1b0866106ce1c521acc077025d0d5603c807d20050d46562834fa40e208c2638582868345d40c89176867b213483e42f982761fec15682f90f090cde010903885ab0b540a2432b80fa04ba18bc4430a81062e08682c481eb1e4c545866f0a8e03d426c818a852b008481e418b852a15ec38b87dd0e2103ae11b833901ca436419e818b062e03ac1a343178bfa0cac87d418ba1b208dc19c80e5066e0d048788b3d03160f6c17f8069062d0cf619c90da866f17f42ff90ee846f0cdc07290d9067a09942fe85dd104608da19ed0d9067203941a78aef02921fa41a090c90bfa43bc16484cb166a0bfc19e434f8bfe439a1a3c5fd21c50d062ff80e4867b17948fe88188673043419bd0d901ca) (ReplayFast.packedGroup 6 0x443c07a819d067103d6121834f012a043c07a829f20dd03d604a810f04860d3c21883f7074a05d407a88c51f9209dc4e9872906510d3e121834188620832194c335220d0a5e034830f04ee09241c58297166e2c1a121d103012a090c135832905b6090a135c10f0a920022121c243068243fc88e911b04d61e221a0c095074e0c84194d0bd06ee41ba16ac2d5025d0c86087854912320e5449484530b7e23e41ba4243812a440c01a806904ee21f4124832f008a17e418a837b06fa0d141ad824304ce03e607c87fc863b12fc178c387049a0c4415342df877203aa16ac3550bb2404a163c40d098a24a44e08452857b41ec0519078812b43f404a9105057a440c21884c910da2df215ec2bd221e00bc00b827f221a076c085906f058e42f215ed105057a0e0488142bda20a0af488682db20de10e43b0852716f90af626482bc812b0254882884d20dd025616d8094823301dc08c411b8b3a1c9c2a9409582360b5488691030862025216ad11f024a445204ac761022e1b640b182ff012a03aa135c431087241c204ac761012a045a08dc26b05560b5426488250f66443485e805b03b6046a16ad11f2182076c83982c788720e62135d10504d6443488782bd87f60d3c45642ab814a0d82150c527060e1f4a14fc07f053909f6183816a841b43f488787892219049e24f84a1024e12cc10640cb95ce032a135d105098e4432106c3b509d2169c0c041758cda09ac10387a4819b029c06680ec82330074074811902e9051e49183d11f91040e1e8879e81ab2d14803405780fe015c13540bd836e040c0f8801f0bee00e40ab829f07ee0354030827d0ada00e41d08b45041a02f484d90070a46051a106d185041a425214fc89706da02ec84b4103836e0fdc0198ff10bee0a7c01c81f107ee00cc1d081571fde17b493d8ff30a46018408191cb043e277415082771f790a7e01c81f107ee00cc1d08733168a0a04292884a851b020400141b787ee00cc1468733134207c40db80390bfe0fdc06a806102ba03ac903856d0fc2424c43980b3049e12f40558b85213506de1fb803313423ef41468fb3036e20d421b882d1fd90a3601c81f10bfe0fdc1d080d504af2d1407542538dce014a0f9c04307420d020f8c3f7006607cc0f84251813e23540bf421b8616091a106c6a1017907ce02183a11fd244142ff8039060a424418e821f22e62d1416a903c83e303ac01980431fd20ea488241cb821603aa0e4c07f00f640120acc31310ba02ac4b3819b0e62094a090c10b026615f45ff403388d617fc01989d900b20392019c033225a11ac01981590086072c0f8916b055a048458c916f060e03cc3fb92330e1e45a2090c03322d611ac0e483a104fe45b4113812122cd07c62ff83a124f645bc1839169044e459c14481408397276488141c98066010c8b24033934200ca048c043225d00ce1db809100862c6c019804322f242448978307035a0b1c0e84091812200ce01981ca8123010c88280910066010c1d09091017600841d981c88123010c0488557057a00cc2fb83e506410726588903c812300cc0e480430122072c89740918396010c8bb909122e245d42ff8091059204f413482aa839300cc0e481cb8bfe03520e4c6670bfe04fc41a82df008642448b9903d037b10541a94147882a2b8a09dc02b242103d680e807b220502f62ff89b280872684021406d821a47ba033c9ff04a1010e033804301ea01b407b839103e209a421580a1811e028c8bf81a52309023e8c081a5230d01b64c2866d09ba17ec0218039012601b414284170a4224dc4ec83bf07e9020e0b0924480cf019c8478083011e010a041c08300ce0a348b6408381061a84021821b016612f405040b3807217fc17882e08143010c03380a121b2043c52340a1a25a06b435082c9028e4a5c3fa8328810702840338083097a02cc1b290d8816706b4896916722d60b2454c40a180860e842ff882e811b10f41ee825680870724006800f130a010c046806721020b148458403211102360e480a10086003c00680b3008a0232059c00f058a261405985ff001a0fb405790d281674354057c5ff001a006c10681148143072400d804300c20e8409d800f001a2d0c540408d8a920e541c889290886072a021c1c9008602342ff898520f2003c0339071058a41ec006817305fe0c1c82e80f7022a152406d8186811b023402181c9014217fc4c2800d0036055c85b80630ea60fc405740a1859202840e680c9026212f415683070bfe003c00683c7037a271449b84430cd2142c552906a8143003c162800d003617fc08a843d08860e5c33483c8811b010c0e48067130a42b404683f3215d02362ff8067130a2bac2ff90ad0592003c006801b0262055c17f90ab00522e3c12585ed0d721c6a021c1c90142003c0f98985001a006c14f80430bfe03dc08a8269085610f42218075072e430c0469123034a449a021c2c9039a04bc25e8741058a17fc081828505c224dc53d842b0886010c051850b017a02cc24d8abd0a921a2214fc2c50bfe03dc08a8269085610f42218075072e43140469125034a44a20f9c067130a446c164800f00360f5488e829f039a040c19c84bd043e12741428669011a0f2c88c81f3222d0f56007801b0cde0d9424e83d50671100e2ff83ed81ee0454134842b0145072e0c285810806)) (q (ReplayFast.packedGroup 6 0xcc1818039011219ac0d0809f01d62174055831304ea09bc2ea80530562251a044c05b00660224075831310ba00e42ff80af05c224dc06d85970251022603e80330606022204fc07d0113002c1b9912c80bf016c01980390742027c059808901d62174055831300be094400c409f8742027c2f9827e813f016c044809f01d502be02188d5030e0ef427384e50ba2165a04fc03301662174055826f062600e41d080190bfe1ae446a8267013e05fa044c03306060caa02dd07d00722b7c15580af218d000e0018089220200bc00b8013008617fc882906f04fe03dc8868269021642f40d680f900b6440c3d68115247a039a07cc52502850226001810d0112005c017827f22c2456408590d702ba0b24265884b0f661fa41e640df803e3f92044c017005e09fc00985ff017a49ec0448033024a055c8b540cba2e206948b940898bfe004c08a842b002e00bc13f80f704ea0c5c134927b0112019c0e38a1f016e032c15681db04f64262065d17d034a460a044c02f002e17fc93d801301960f5c04440cb8bfe004c08a842b002e00bc13f80f704ea0c5c134927b021603e400f816501960ab406f4165803e01d207ccff11fde3f1c0b6816711a5032e87081c7143d000e001910120de03e401983a1007203e45a1873302e621741898269030601fc0b2923d124a10dc28b80ca83070d6480f41738e660b5207cc0f900722b7c01485ff022a10ac07b826905560464057901281f300e456f8b8f055602bc7e240b7a1ba069486f408780ee237a042c5f9016d0096136886e800703e40018025074200e45c78b43200e02141558adf015e4052042c733017640ea02fc0ab10ba0db43ae80b311aa066a012c025211a3f9481c83b90426435a012c031004a2b7c846915922ae40e45a184bf0bce0ee411b8525035a279c17891608007008407c805f010a17fc01c8b8f010e03dc08a82ab15be09a421581732122418403c800305f2224c84b8a97212a2ca484941738bfe00e408a842b01ee09a405781191f8d02260ab9096810f00e42ff908f1fce01dc0c182cf0fbe45ac1b69169010e459a042c021211a455c03b83a315f63f940c182f90fbe457c54b915b044202148ae405f804201ec02f80bd0cd605cc17c81b70112425a0b9c0210175017e07c807b00421bd48ac817300be45720b9c02106de4572095c2a90c3d04161b282c5046d03e607c804306c503e607c83f706ca08dc0108043211a010c0e2883b037a457207cc04301f200c40829009024f04ac05d410587ee010c0c98237010203ee0898fe481f3010c81c83a5168503760109046812f0b6c04a810d012e0372078c0212055037604a810d01e202541d28b1f008600d44d985e500d22d0c3c3812702f6037204bc095074a00d41b2827700d209241978b1f0622025a002d177000a45c204ac9a10129031e0f89164812b04148978105069e09dc04a806904920cbc42e83110452031c0bc824f01f1031e06380fb04cd025e04b88d88257008400f8fb4820b0b6c0829161012a09dc42e82db0b1608dc03091cb076245b2082c06905fe04140b9912a820b025413b806906220bfc42e832f05b600d407a8351046e04142c68215058604c4095912c820b225c26382770492093c03482ff006a087408283cf1fcd08767f5801f043908a601a8277012a09241978acf163e025c42e80690622236210ec341226103ee01a827301f5086635888a70279072e329863c82f3007c7f4412b879e44da092c01f1fcd02760cc80290abe058422a40959342025404e812b227a451416d8125229904ae04a812b22f20c1c0e59179060e05743f48b3522ed04ae04e817881f30bfc01a8340813b02548bc912f04320c1c1a78277025600d4124809d049e03e481e4219812a10b409541cb8bfa0a244664095934202520bec611226d025604a817d0396455c291884b05b645820e5c12b00c2481c08584c91632122a0bec095025645bc8b1843103962c6c3b04179839604aa09cc24f027102560958035012a09dc126824905fe093c04e858b207244ac07cc0210681027613b832f0492093401a825d013a0c541bd89b9068a0d6c07c8370813b09dc124824d02f205f43fe809d0819025604a9100825704ac078c03504ee2b3c58f8b430652087410c80f1137209dc01a88d90c1e2d641148692839b132c0e6434f812a4442095cad1005204aa1a0c145026247a41618a8703c5037613b86930ffa11cc06e41c383861a4a194c277006a17e4034832f062a0dec1be834506b62b52193c3d112590a7e03c8aa083c3078409e429d872618aa06ec03501ba183c0848a39160d0a6e01884008453170c0e1406780ce155c54b82290d190a5e0f8911484d72cfc26b86cc848709a42158118841b0e9c19041db82da065c03041758a520e6a095c277052e04aa0a3c4cf07f503d604a810d012a03d40a390fd02ea440c0ed832720dd051e07a8095021a051c88180010682076c14e906e83b7006c1d28b1e828f043487e910f00360e9456f81db20de08341358009217a145c1839109087207f48858191220e01844118031028d083621c820c83b7006c55c419d8bfa173a07ac09501ea0d941d290fd217a05d4881843101020e3414d910d005e09fa0bac365217a0e942a382c5098a00bc215827f221a076c1cc906e81eb025412183f70862) (q (ReplayFast.packedGroup 6 0x1f47de8059060e00fc8489007054200a484c8a7f02bd016602c805b85ba425a02cd09b152e015e849909507a208840c7403f823a425a01ed091085e426201dd06500f24032004c0ff2155000e0049101001243f4004800300760164887403b80ae00e41d08b45001241bc01e80090006010c58785ff01ca0a5c01d8039220625ec3e3827c807b015c01c83a1168a002401c805720de17fc08a8443085603dc134803b000600f45b085ff0072045407b88ab04ea010c3709105062a42f40ee81ad060e00fc55640578012015c01d8059806600e42ff8043171e03dc08a810b04d210ac83790bd13da441202bc03b001200e42ff805903e2148c399805720dd016601d800900061ccc02c818320e1016602c805b0bfe00e408a842b01ee09a483b82bd034a022483a405b80b640942ff8039022a10ac07b8269034a028c8118089204d01667e785ff0072045421580f704d206940518fcd01123f4201ec0431f963ee44f68fc480770024001910e801700a41e98ae90ef9002601d912b0076423403a80c300ea002401d803d00de049c005801f0ada01641ce82a9055a0ce43be84b922bd002e03a803b001200f4037812701be01fc2b6800b00b220ec15689dd16c63fea01ec075001200ec00191931fea00f40868029011a0ce40cc808f0122027e33484b9066502460cc803b00523fd400f801702720f12047c2a9055a1df425c9190811b007c03e830703a207b428b8063232101d6037803b00124564159915680df000c01d916280bf1afc05640598ff61f7c07981e7054a03ac12782ff0b8e0f1201ecff5209201dc0894009807a002402c803b074602e406f8669005212e403183210666145c0c490d680b300f41d1803b000601bc02f8003007600f4004806f00b1019e16481cc80b300a406f83a321ae4564085819900b2019c154855f0efa115417e82ef094601d43af916080eb176c0af406fa2c60c1c03087c522b2149c0b54025830223e40c2401787160b02004c003007600f48b18025002e01d4037810d07460c8487690eb0e3a146c15685f904f643bc33680090a2e14f44f8808d05fe093412585c7041e09d413182530d950236406878480eb043414d406f80fa03ea00bc0250bf2000c01d803d22c6005c037823b0d1a16b414d83e704de00bc32f88b50c521ad4338406f8076053c01d80df074601bc8cb90e70ffe465438e8b430052066402c824f0e121044068840a80df00ec06f806f055a435c014819900ce0162037c0df21da00a40cc805900ce0aa42af877d0a1e16ea033c24f11da079c17f87df02e2093202cc06f0491005e183801705121a3200bc30700fa005a012c003007600f402c83a3004a017e0188b4521ad00968af82ad004a456a02cd163060e04748af4025804a3f9201ec03b066e0d6481c403b807641f402c80330076010c047803d00ce016602c808d044e00ec01c83030bfe03dc08a82690856017c03a90c6811b00f402c8227007602342ff8039022a10ac07b826907da022408c9034811b00e42ff83ed01123f8202cc03b00860164019808d011f45141828fd8811b00ec01e805900cf00ec159912c80b300e42ff913101ee0454134842b034a44ca01ec003227200ee001803d007600cc02c8067008607c48524067a13600e42ff80670bda02343718a5b211e0f5c1e184bd046a2e1434b812b109d023605e908e80cf00e42ff83a1212e423c1eb82ad0a46031407580d500f6038202cc1b7211d00ee033803b213601640468089213102362ff803907d9019e02c82271f79016601c85ff212603dc08a82690856069484a403d807a010c06380590066000c04680390742019a046c0390bfe3f9c7f980bd00fe10dc29183f911de274404184a3097a038452d801b0e663fbc1e982ad018a039202cc03d006600e41d0805900cf007c097807d04ae06aa02cc1b71fcd00f6001803d044e019c021822702f200e42ff91791fd204545c1842b00b240f402f90db00fa06d416788950eda07ca02cc22700b1019e01e800300b2019c2ff8039022a10ac07b8269014602247f89045003e017c0ee90e2811317fc01c8115088603dc1378275011a0fe40d0808300aa069c02940678bfe00e408a842b01ee09a41f5904700be01d4872405f81ee09bc13a85ff0072045457e83ff00a60f841df8239112101662ff8039022a10ac07b8269004201dc08c8ff307da0e847f88191037100f6001805f007a17fc01c8115085603dc1348043019500f6001805900ce17fc01c8115088610f421580f704d20284820838703aa098c01e406780ee0b8a02cc5ff0072045421580f704d2069402c85ff0072045421580f704d2023c4f6806680b317fc01c8115085603dc1348021011e077402c80b680b717fc01c805a80bf017c04480f704d217fc01c81150856017c08c811300fa00e41d09041168a437a044c0f704d217fc01c8115085604640d2811300fa019e2ff8039022a10ac07b899104de09a4050903f21ba0ffc57e83bf04d5017e7f685ff0072045421580f704d206947f5405b81ee090c08a40179fca07b48af4003800644ac02d800320fa005c0198303017644b200bc0f704ea09a42ff802f002e49ec00981150856017c0339133034a44c202fc3031fa6046481584bf069a172439d866106d5016e001912b000641f4048805f00b6) (ReplayFast.packedGroup 6 0x8bc0c783d11f7d03861178ac081bf0f4486e40dd88460102045c4290115036e39e806e81ab20c445e40d1a09e010c82c4027845e14640dd802703fe013c1758277160d027e130825480df0c9404f404b8746012c037803c813f0764186875a807b0b14017803c811710340df840a804b06642a4802480bb06640148787013d00f61fe85470cde2bac494805d0e2e00f404587110d86269a065c07f09f9031e2f08422818b10548ae40c39fee007482540c18cba026c24040a380860c82031c4b9107a1a4403180a30cd21a7419d82d6817f0aa40fa80be817b44e489981fd226902be0578b2481770aec0fa84f881730d9c1dd90d8816f1314206892915ba16fc22940898112092205ac92b024102ce00e8fee815f2b0c22a40a3821a12e45914015821a005204ec07f00f6403a02bc3f70356015a001c05b0006401a04bc2b51485023680490a120c60234851408787061f040d482f5026900ee043803a812b0c3c2af815100a5023e03d8aa0811b10543454089849a096c1878052810b17fc0a0407980862aba037c02b05cd01b61d2806c80b300a41e9404f84460002020c097000100fe04a8000807b15e421440218b7e0dfa00fc1ad1192074200bcac5099e0e7a004c5c30851000e03c90608003000c00080f4800f133c41c8b348003000400b907c8003005c0048007000605a40188059003e423c84880212136000413c4021a122007c847816905be10c40b4888b007e426200fc1690536013c017810d20c24244264801f2136149c18386fb11d2213c84c87e90bfa1e1445a8665212d007e0b4829b021a4244264804f20c2008484c803d05921ecc3f483cd02dd005e0048007002e03c400f83a50062146a00fc017003e44ba010c5fd053600bc576401f802e002400f912d0002000c0108279227100860018009002e001c078801f225a00fc1809136803f162c0014017800e030c00b8009000e000c00f884d052a00048b284330736108428b8b1908220a8c023831906160c3c2f38245054d007e00180070012005c00f8021007f17f418e4021808200848bb84cf023d0086264811e803f0a541328368802f0024003801700620e8c1e04017800e000c004801f002e008414d802f0746057c01f829b0b1645d4101842c807f162c8bc4017800e000c0308823009e005a010c02101ba0a540279015060e242a00fc3a30012006c0038031000600fc53f827f027a46d400bc43900de0ebc264839922ed002600f80030012005c042908f04ca4242042c04f000d005e8309091002e162c84740758bfa2cfc018848680b701f403b90148013002400fc0c3000d0026004912f00120cf40014009803e0024097807f22c9002600f8003025e01f407580090355007e003801f009f0e8c023c10b15f500fe0278074803f000c097807d00dd005e1468060800f001c1eb80070606001c00f801b000200fc00183a7008e043c399819303320fac04f80171fde0f14156832104c63fb47f3800b0e3a10cc251867f0c32228c17f91cb117e0a8a023c003000e00fc0bc8733001310e43f687610fe6128c28b88210efa0a8c8ef80c0800f001c83e80bb000e00fc0018009074e0c848964009909a44ba003c047000e0024001822501fe424202bc07b200d011e0048047007e001c1ed908e809f199c0424047800e00240018047211e0e8c0c88056808f001c001908f011a424200ac111040e0e6a003c009000e022400140078176000c0038015008321348b240158012000c1d1812f0082162c00a819122ee45e409e88a7028d005603088230f1e00548b840418b163fa2003c003001200fc0478006802b08841e8804f016a248a003c0ab10ba04bc03b804710ba09d42fc88db002a02ac00389cd0082027482840418bf2273442e80ab049e0c4c333806102ba481c3f081e3043e03bc0208158808f09a412783a70122016c8cf804700e502467fe8439034a3ffa047c0090cce000c01f808585560674280405b8de221cc11083d1016a1cb2004c05b0176023c0018439055a0024042803f06ca04740648145027a0bfc1a191e9236a079c0f28923075e093c141831b05b23d2c7a7916f22d2091c5a0871d04d2300c1488209032a0782047c08522d50026001808f010a0b7400490b0811f0b740018085017621348d14085807e000c106808500b502361a89098810b0b748ba884d000501d61b08975083a1b7c2a684bf062620fc39d814a807f00fc181803f218e0cac01f907c8097004c162403f80960f5c025801f000600fc07580750e663f9c1a481ad0866045c7f8866d0e66007c00082411fde047417f830707360fac28b84bf02b500fe025801f007e004c0018075058a0a041f583070f2e047425e87531fdd01d6025801f000621347f4404b8096418403a804b0006016c042805780ae3ef203ac04b000601d4001804b0b164242025c03f0026000c19580eb00de04140378013009602263a984bd0f2d012e87082ad1f8e012c3cb90e3068e047406484bd0cda2cac09182c30a7a18943694075a12216c4847403f800600fc03a80eb024a1ccc044805902f1022640283d680eb006c56f83d7021a10e40398178807f000c01f80eb025e418403b83a300de146c80a406f909a436a02cc3a50a3500fe097803f00fa0204847403f874604bc03c807d07be000c1d1812f00f2)))) (q (q (ReplayFast.packedGroup 6 0x1b5425186670d3501660038005090600fc03580670053016c8b04007800a120c01f807300e2016c042806b0126001c7f580291fdd001e03582c9000a13240428b770916145c003917d110610ac08590dd082613148b34007800a01ac2648b7709160b2401483d10216001c02c816321c1024e00284c9010a45fc1938ff080e30014241803f00d600bc0384073800a120c01f806b005e01cc038c28f01c208bc2fe82a900e2162c132916c80e7001403984c900c2481c2458589071e157441183ad09ee116c33980a50126227404c4093800a01ac2648061240e122c0a491df0f6202148bf809305920f32052c0050906016c01f40999d2a3a644044093810a12c2047c65706160762042c0050906004c0078093007d01ae03580050906004c007803f012644c203cc005090600bc01f85ff011e26e4166406b800a120c01f806b00b63f4c89b913300c2132c411889d225617fc042807905860bb410c806f02f90016086800480e3004c00784cf0dd601c40774079805e004c0078210800b00fc002805b8bfa016a002c00522b200fc035917700f2133c1938fe880f300fc009800f012645c2002c03f000a17fc02d4005a2ee00bc01f8013001e024c03c912f22ea0b241f1800480f300bc01f89d9002617fc007809300f217241a582b701f2029401782bf01321a6c34f833f0cce1a0a052d2470a120a12047c02f002603fa035c02f07b2009a02dc02f00261cac1928b8a8097097c10d401f864a006c118810701d617e4118862903a61efc0ec40038162006c211801f0086012c16385170846009c058800302ba1f1c09783e9070a09f41af401f8036007c07b82750599007e058801b0846007c004c2c70236102c0d885730011007e06d801b805e20c400f801b009601bc02d8a4721ae01f4047812e80b7177c846808300720bca00dc01f106202ec00d908d0086020a00dc01f00b602ec2f88519106200bc035804321ae44ac00d815c80d7007c017806b148e435a035c01f00b600bc0358a47225501ae2f8802f148e45648b188a922bd016e0178a4722b9007e28c883100d6016c05280a900b6012c05d8831014a01ac2f8815d0a3202541d385ef005e006c7e380df0f3d006e0da801b15be029c13080b706be014428b871d060e007a053c81b0491029683080812129016e0358519106217c40ae87e900b6025405280a70153040c7f640a782063fa47f78ff311523f1a04ac3a708761e7c83e405b80c20574418806f045a025402d90c7047a41f202dc7e91062016c052c0bf0105016e3f486dd00b602fc0158b02812b0e9c047c06f003608b41c188310be200bc15a81f904c202dc592853702aa12ec043406b8bde21e42f791310be245f4418909321ba45ec01785e1009646041838797040e07f202ed16d1fe2023c8224059835e133c03540518166410a011c02303f500a6267820a804b1efc31440238552002a010c1051495002e1d582a48003000400581990052008c02c855f00420ee442e84bf0626075c15180ed057214ec06984bb0152174420f40218052042c568802500460164000800b033200a4085877f00420172012c0230abe0164000800b0332042c082810f16222bf4028830f004a033425d82b901f900962df85710309008e00581990052042c01f8ad1064a098401180ac80030664085802500020a8c0c084c506b622e202ac2a5225500060128543000205ec343824c8003009402a824904c2000202ac0ed061e0bfc085819b0a2e00940528245014e0c64149814d00a6025415c82a902ba122405e402582160294397800b033200a45b687a100aa25b401280ed01c6033c184402581ae182c126400b833200a4085825900161524012805583020364262400b8052096401a8029074a042c0798001001612cc25b81990042015413080a708f20c62005c11100160002088c19904c21d4406383190faa1c8a066c5c90b8201762a7818480a30664014810b054603b42d0854f0b9215c42b98059015201441c4400b8efa016417a83a5168a01740059275065a0332011c10b014e0144011410f820a2312011c023003204161d2810481fb014c07e825d014d04162f185e7051e00fa07fc72b03dd020e00080ff021e041401c80ff000217c401785df010600b409640838072058404192471561043e07f80010bde04148488061104642348498fbd07a20eb2082c32500ea097c27040ff80021464078d09101e200040178a4681e30004846909901e23ef207dc5d10dde0b92078c5ef01e101e61458b5100f103e62e28755050903d611682f303f503c6078861281e7129c00040e7808642347de808120c20c94030808f200e09841e240e58a320a3a040c0e7213603cc072800100c6425c0408529060e07f2040c08101ce05d484540f381e603d484b40f38002039c84d907d0e3a19cc09f923302ba1fa40168307038203cc0fe870105860aa428b873f0e82019407c824f040207e42ef85e1045a2b2c84c40f9889606ca072c0e7210242bc07a90970e3a05240a2800123be220401680f3055203940fc8065049e072c85340f580c60002078c3d12125018e073806281df0b243d540eb84960bec22681fa81cf010c84680e701de424c07583351f7903be00085f90bde2baa075c001005a04341d28a4a81cf062c84740e5800208c48538001043e) (q (ReplayFast.packedGroup 5 0x34011800710621464010801301720984015805e800f0034001801b04c200ac3de813b00220aa401d8007040a2ccc17f800b0196436403e90808037003400180b9006a2b3c00d4023801a000c037837b045a00843de8027017200d4165827711b20a642e1847303850086116800d000620c404f80b8801b000c0068365062602ac03481f7004207d40d580828043036c006c325001a17e4118802104be008c0298275042e0b4434880230bde08c42fc829d08f603ec59340238bde00943df847b05c9008600685ef00920b32006c325000601141658021001a00e40188023018e02b40cf804900a608ac14381f90bbe0aa417b82eb04960d7417f804d02ba01fc3f480f1054a039c842404d82ba1fa4025c2a50c7e44ec7eb8b1d228d012613a89d4804700840188039008a0b2c0018023211e01dc8298fb702064122011c031007201ec03f809d1f620cd48044021808a0b2c00180490bbe108c41b824b004208b417f802280930114165800300920e0c07a81ef0bc60b0c1258b4505fe04c40104049906e011606a82610006015c0d5908e80432a040e49080800b0014010403f800a02ba01ec005010d00ee0028b1e805f0014592401f800a115200dc00523dd00660028132800f001400c4003800e006c0208325020e000c00f8025011d000e01780410036037401383250076000c01e887d008a00fa01ec03d020e04040518063084e425c0a2888100924284804894921461c7431e8ad90c750126030804920d23f0c14f9010809302048304003808202c405180028077010400d88bd005e010400d80dd004e000c01f803b00c100fe0028041004e0c941d180588077427401d900d15423f02017c0470081006e0028041148e010400d87b90a3217bc0179159001345c40818fe8800f0014241803f009600242f788310a3205743f48007009a00ac13081f7014e0bfc15480bf00aa02548984007800a120c01f80090bde012c00385df0036023c28c88310be2178416385430a7227c404585d109c612ec02480f1005a0ad409a8177049a09a405084392256458c0339160804b08b42fc80248013120c01f88bd000a120c01f83250746006c06e80270012016601a8b1f059609dc0f583451696236421f81088013120c01f801b01ba012c06d8008809700142418a47007d011e0028a46805f20c4848402980960222009c1d90081003e0828046800f1d3c00d400580f201ac014800f005e001c0028483010a00fc0ef8013014a2ad41648059233a132c2578a9280b30014241803f005e036a014c007000a120c01f8029000e001402c916300d600bc265827104f606343af915f0552) (ReplayFast.packedGroup 4 0x22f402040198bfa01040238065005a0c942f0802104be2cfc11f80b50031008602081f9045a20da00dc04100160044016800700360e0c116873d009e00bc2ef808305de085c134812f00c20fa40cb843702d9006e0058041005a006c2ef872b01c200fa00dc04101ca0104005802d003e00fc198801280170104016800b002b2b3c01d400b8082004415a806f064a0aec0298275008e001c001800b00520052005c041056a0aa400982ff0015005631f85d7006e054c86a401180820c940088097008200b4010803100220b342f0802b0bde177c1d2803b00860c940018027002a01bc1c1822d007a1b6c01781f909660bbc10b8245003615ba00ac041004200c400882cd0bde17c40038014805712dc56d85770665009e0208011059a17bc2f880210062001c1b280158086178400a813f025e1f5c061805106be40e48ae865305a500460108041005a00c41bc837b04ea0044012c029007d0046020837b04ea00a413a8249008207a4020837b04ea01bc01683a50076001c1268357042e179400a8010804700b4014824903ea00fa010c06d0081006e1578101026e0302008c043002210dc046400d855e003400d831f018a03a4564401b84664132008c13f106a010c2418421018a405c17480d0801b0abc71280c52071001e0208003064a))) (q (ReplayFast.packedGroup 3 0x18416180c91046452489d863f06450026020802d056a0c9415d8053001201042fc800b146500260208001005a005419282bb056a014c13a82a9049a000c004400b84ea01040f4821706ae004a004c15d0fd20bfc80d804a800b0004020802d064a000c0028261008e28cc00a80ad0346002c15482b500a609d412382ff00990006020802d064a002400282610002005405681a300160ad403784f88017010413081f907de08aa004c041005a0054020802d003600242f882b711610026020801b117a0044005801b00320104023800f00ca020c02083250202000c0e7809b00c2208c21b800d0012193c02e40198032) (q (ReplayFast.packedGroup 2 0xc50a8217049a0b0c17f81311fae451c8a480172275002e020800f059a09d401680090e56002c0028024801f002c0048005008200b41928013003e0cc4029827500450036097801d2092402c0819052801706ec020400980020104016832500060aa415a82bb00a6005413a8009006200cc1178075042a) (ReplayFast.packedGroup 1 0x1040058009005a001400a804f00ca00040038003008e003c134800d1fea02447df400f8082011c005873d0bbe00b40028009002a013c11680650002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38007 : (runProg 6 (evenMask 217) (s38007,get4 s38007 0) p38007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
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
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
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
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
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
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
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
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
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
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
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
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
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
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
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
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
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
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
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
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s38007 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,Z6886,(R u1 Z4 1)⟩,⟨(R Z934 u81 81),Z4503,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1894 u53 53),Z5152,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2628,Z5759,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z212 1),Z3810,(R Z7120 u89 89),(R u1 Z212 1)⟩,⟨(R u32 Z1210 32),Z4713,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2079,Z5283,Z2079,Z2079⟩,⟨Z2976,Z5869,Z2976,Z2976⟩⟩,⟨⟨Z400,Z4011,(R (R Z7522 u34 34) u98 98),Z400⟩,⟨Z1472,Z4930,Z1472,Z1472⟩,⟨(R u48 Z2261 48),Z5394,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3127 u53 53) u57 57),Z6318,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4216,(R (R Z7758 u34 34) u98 98),(R Z666 u69 69)⟩,⟨(R u96 Z1647 96),Z5020,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2389 112),Z5610,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3333,Z6604,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,Z6952,(R u1 Z41 1)⟩,⟨Z1005,Z4575,Z1005,Z1005⟩,⟨(R Z1972 u98 98),Z5194,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2672,Z5788,Z2672,Z2672⟩⟩,⟨⟨Z291,Z3842,(R Z7140 u118 118),Z291⟩,⟨Z1255,Z4751,Z1255,Z1255⟩,⟨Z2135,Z5310,Z2135,Z2135⟩,⟨Z2999,Z6008,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z499 74),Z4056,Z7551,(R u74 Z499 74)⟩,⟨(R u32 Z1530 32),Z4946,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2310,Z5463,Z2310,Z2310⟩,⟨Z3167,Z6380,Z3167,Z3167⟩⟩,⟨⟨Z706,Z4257,(R Z7798 u118 118),Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5055,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2431 112),Z5658,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3393,(R Z6682 u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z154,Z3677,(R (R (R Z6996 u34 34) u98 98) u118 118),Z154⟩,⟨Z1031,Z4632,Z1031,Z1031⟩,⟨Z2010,Z5225,Z2010,Z2010⟩,⟨(R (R Z2759 u50 50) u53 53),Z5816,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z316,Z3867,Z7404,Z316⟩,⟨(R Z1355 u89 89),Z4843,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u11 Z2198 11),Z5347,(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨Z3041,Z6074,Z3041,Z3041⟩⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z4111,(R (R Z7700 u89 89) u118 118),(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨Z1572,Z4972,Z1572,Z1572⟩,⟨Z2335,Z5537,Z2335,Z2335⟩,⟨(R u55 Z3222 55),(R Z6528 u89 89),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R Z772 u75 75),Z4353,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1812,Z5073,Z1812,Z1812⟩,⟨(R u112 Z2473 112),Z5698,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3445,Z6741,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z183,Z3756,(R (R Z7072 u34 34) u98 98),Z183⟩,⟨(R u85 Z1127 85),Z4683,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2044 48),Z5262,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2891 u119 119),Z5848,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R Z349 u69 69),Z3886,(R (R Z7450 u34 34) u98 98),(R Z349 u69 69)⟩,⟨(R u32 Z1425 32),Z4905,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2236,Z5369,Z2236,Z2236⟩,⟨Z3078,Z6140,Z3078,Z3078⟩⟩,⟨⟨Z628,Z4181,(R (R Z7739 u34 34) u98 98),Z628⟩,⟨(R u96 Z1604 96),Z4996,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2351 48),Z5562,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z6552 u34 34) u98 98) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z905 u50 50),Z4413,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1852,Z5122,Z1852,Z1852⟩,⟨(R u113 Z2508 113),Z5730,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,(R Z6837 u89 89),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,Z6892,(R u1 Z14 1)⟩,⟨(R u83 Z970 83),Z4511,(R u83 Z970 83),(R u83 Z970 83)⟩,⟨(R Z1919 u69 69),Z5161,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2648,Z5766,Z2648,Z2648⟩⟩,⟨⟨Z260,Z3818,(R Z7126 u89 89),Z260⟩,⟨(R u32 Z1218 32),Z4719,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5288,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2985,(R (R Z5914 u34 34) u98 98),Z2985,Z2985⟩⟩,⟨⟨Z405,Z4023,(R (R (R Z7526 u34 34) u98 98) u118 118),Z405⟩,⟨Z1489,Z4934,Z1489,Z1489⟩,⟨(R u112 Z2275 112),Z5404,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3138,Z6328,Z3138,Z3138⟩⟩,⟨⟨Z671,Z4227,(R (R Z7766 u34 34) u98 98),Z671⟩,⟨(R u96 Z1651 96),Z5030,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2403 48),Z5621,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3341,Z6624,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3653,Z6958,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1015,Z4589,Z1015,Z1015⟩,⟨(R (R Z1976 u98 98) u118 118),Z5198,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2676,Z5794,Z2676,Z2676⟩⟩,⟨⟨(R Z295 u69 69),Z3854,(R Z7147 u118 118),(R Z295 u69 69)⟩,⟨Z1307,Z4769,Z1307,Z1307⟩,⟨(R Z2157 u34 34),Z5327,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3018,Z6026,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z504 74),Z4068,(R Z7560 u118 118),(R u74 Z504 74)⟩,⟨(R u32 Z1534 32),Z4950,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2315,Z5473,Z2315,Z2315⟩,⟨Z3181,(R (R (R Z6493 u34 34) u89 89) u98 98),Z3181,Z3181⟩⟩,⟨⟨Z721,Z4299,Z721,Z721⟩,⟨Z1770,Z5060,Z1770,Z1770⟩,⟨(R u112 Z2435 112),Z5667,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3422,Z6704,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z160,Z3701,Z7001,Z160⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4643,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2021,Z5236,Z2021,Z2021⟩,⟨(R u55 Z2807 55),Z5825,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R Z323 u3 3),Z3871,(R Z7435 u89 89),(R Z323 u3 3)⟩,⟨(R u11 Z1376 11),Z4868,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨(R u11 Z2204 11),Z5355,(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨Z3046,Z6092,Z3046,Z3046⟩⟩,⟨⟨Z565,Z4124,(R Z7710 u89 89),Z565⟩,⟨(R u32 Z1576 32),Z4976,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2339,Z5543,Z2339,Z2339⟩,⟨(R u55 Z3228 55),(R (R Z6536 u34 34) u98 98),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z777,Z4365,Z777,Z777⟩,⟨Z1817,Z5077,Z1817,Z1817⟩,⟨(R u112 Z2477 112),Z5706,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3451,(R (R Z6796 u34 34) u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z187,Z3761,(R Z7077 u118 118),Z187⟩,⟨Z1148,Z4691,Z1148,Z1148⟩,⟨(R u48 Z2050 48),Z5266,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2927 113),Z5855,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z354,Z3981,Z7455,Z354⟩,⟨(R u32 Z1432 32),Z4913,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2240 u75 75),Z5375,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3092,(R Z6152 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R Z640 u9 9),Z4192,(R (R (R Z7743 u34 34) u98 98) u118 118),(R Z640 u9 9)⟩,⟨(R u96 Z1608 96),Z5001,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),Z5571,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3317,(R (R Z6564 u34 34) u98 98),Z3317,Z3317⟩⟩,⟨⟨Z920,Z4423,Z920,Z920⟩,⟨Z1864,Z5133,Z1864,Z1864⟩,⟨(R u113 Z2518 113),Z5739,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3528,(R (R Z6841 u34 34) u98 98),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R Z6896 u118 118),(R u65 Z23 65)⟩,⟨(R u83 Z980 83),Z4531,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1924,Z5184,Z1924,Z1924⟩,⟨(R (R Z2652 u50 50) u51 51),Z5776,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z267,Z3823,(R (R Z7130 u34 34) u98 98),Z267⟩,⟨(R u96 Z1232 96),Z4727,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2121,Z5298,Z2121,Z2121⟩,⟨Z2991,Z5956,Z2991,Z2991⟩⟩,⟨⟨(R u74 Z486 74),Z4033,Z7532,(R u74 Z486 74)⟩,⟨(R u85 Z1507 85),Z4938,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2285 112),Z5409,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3152 u117 117),Z6348,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z693 u10 10),Z4236,Z7773,(R Z693 u10 10)⟩,⟨(R u96 Z1655 96),Z5034,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2407 48),Z5644,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3372,Z6648,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3661,(R (R Z6987 u89 89) u118 118),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u83 Z1019 83),Z4607,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u55 Z1989 55),Z5202,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2680,Z5805,Z2680,Z2680⟩⟩,⟨⟨Z300,Z3858,Z7155,Z300⟩,⟨(R Z1330 u10 10),Z4775,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2162 u10 10) u34 34),Z5334,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6044,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z508 74),Z4084,(R (R (R Z7691 u34 34) u89 89) u98 98),(R u74 Z508 74)⟩,⟨(R u96 Z1548 96),Z4958,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2326,Z5502,Z2326,Z2326⟩,⟨Z3191,(R Z6500 u89 89),Z3191,Z3191⟩⟩,⟨⟨(R u11 Z737 11),Z4317,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨Z1796,Z5064,Z1796,Z1796⟩,⟨(R u48 Z2461 48),Z5679,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3428,Z6713,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z172,Z3708,Z7009,Z172⟩,⟨Z1113,Z4651,Z1113,Z1113⟩,⟨(R Z2027 u119 119),Z5247,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z5829,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z333,Z3875,(R Z7441 u89 89),Z333⟩,⟨(R u83 Z1404 83),Z4878,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2210,Z5359,Z2210,Z2210⟩,⟨Z3050,Z6112,Z3050,Z3050⟩⟩,⟨⟨(R u74 Z605 74),Z4141,(R Z7721 u89 89),(R u74 Z605 74)⟩,⟨(R u32 Z1580 32),Z4981,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2343,Z5547,Z2343,Z2343⟩,⟨Z3260,(R (R Z6540 u34 34) u98 98),Z3260,Z3260⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4384,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1828,Z5083,Z1828,Z1828⟩,⟨(R u112 Z2481 112),Z5712,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3456,Z6804,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z191,Z3765,Z7087,Z191⟩,⟨(R u85 Z1177 85),Z4696,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2064 112),Z5270,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2942 u89 89),Z5859,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z372,Z3993,Z7460,Z372⟩,⟨(R u96 Z1446 96),Z4922,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2247 48),Z5380,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3103,Z6164,Z3103,Z3103⟩⟩,⟨⟨Z648,Z4201,(R (R Z7748 u34 34) u98 98),Z648⟩,⟨(R u32 Z1632 32),Z5007,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2375 112),Z5581,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3322,Z6576,Z3322,Z3322⟩⟩,⟨⟨Z924,Z4461,Z924,Z924⟩,⟨(R Z1868 u98 98),Z5141,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2557 113),Z5744,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3536,(R (R Z6846 u34 34) u98 98),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3620,Z6939,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u83 (R Z985 u81 81) 83),Z4547,(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨(R Z1950 u34 34),Z5189,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2668,Z5783,Z2668,Z2668⟩⟩,⟨⟨Z287,Z3828,(R (R Z7135 u34 34) u98 98),Z287⟩,⟨(R u96 Z1241 96),Z4734,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2130,Z5305,Z2130,Z2130⟩,⟨Z2995,(R (R Z5991 u34 34) u98 98),Z2995,Z2995⟩⟩,⟨⟨(R u74 Z492 74),Z4041,Z7543,(R u74 Z492 74)⟩,⟨(R u32 Z1520 32),Z4942,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2300,Z5417,Z2300,Z2300⟩,⟨(R Z3157 u117 117),(R (R Z6364 u34 34) u98 98),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u74 Z702 74),Z4243,Z7781,(R u74 Z702 74)⟩,⟨Z1659,Z5044,Z1659,Z1659⟩,⟨(R u48 Z2411 48),Z5649,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3385,Z6668,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3668,(R (R Z6992 u34 34) u98 98),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u83 Z1024 83),Z4620,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R u55 Z1996 55),Z5212,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2754,Z5812,Z2754,Z2754⟩⟩,⟨⟨Z309,Z3862,Z7171,Z309⟩,⟨(R u74 Z1349 74),Z4780,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2172 74),Z5342,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3032,(R (R Z6062 u34 34) u98 98),Z3032,Z3032⟩⟩,⟨⟨(R u11 Z518 11),Z4095,(R (R (R Z7696 u34 34) u89 89) u98 98),(R u11 Z518 11)⟩,⟨(R u96 Z1558 96),Z4968,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2330,Z5508,Z2330,Z2330⟩,⟨Z3207,(R Z6510 u89 89),Z3207,Z3207⟩⟩,⟨⟨(R u11 Z743 11),Z4337,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨Z1800,Z5069,Z1800,Z1800⟩,⟨(R u48 Z2466 48),Z5685,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3436,Z6734,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z176,Z3716,Z7021,Z176⟩,⟨Z1121,Z4675,Z1121,Z1121⟩,⟨(R u48 Z2032 48),Z5257,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2866,Z5833,Z2866,Z2866⟩⟩,⟨⟨Z344,Z3879,(R (R Z7445 u34 34) u98 98),Z344⟩,⟨(R u32 Z1418 32),Z4899,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2226,Z5365,Z2226,Z2226⟩,⟨Z3073,(R (R Z6132 u34 34) u98 98),Z3073,Z3073⟩⟩,⟨⟨Z618,Z4169,(R (R Z7734 u34 34) u98 98),Z618⟩,⟨(R u96 Z1600 96),Z4992,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2347,Z5557,Z2347,Z2347⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6544 u34 34) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4405,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1843,Z5091,Z1843,Z1843⟩,⟨(R u112 Z2485 112),Z5721,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3489,(R Z6832 u89 89),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3773,Z7093,(R u1 Z199 1)⟩,⟨(R u85 Z1188 85),Z4708,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2071 112),Z5275,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2962,Z5863,Z2962,Z2962⟩⟩,⟨⟨Z380,Z4001,Z7487,Z380⟩,⟨(R u96 Z1456 96),Z4926,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),Z5389,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3109,(R (R Z6310 u34 34) u98 98),Z3109,Z3109⟩⟩,⟨⟨Z656,Z4211,(R (R Z7753 u34 34) u98 98),Z656⟩,⟨(R u96 Z1643 96),Z5016,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2385 112),Z5586,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3326,Z6594,Z3326,Z3326⟩⟩,⟨⟨(R Z930 u81 81),Z4487,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1873,Z5145,Z1873,Z1873⟩,⟨(R u113 (R u83 Z2605 83) 113),Z5748,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3559,(R Z6851 u118 118),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,Z6887,(R u1 Z6 1)⟩,⟨(R u83 Z967 83),Z4505,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R Z1896 u53 53),Z5154,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨Z2645,Z5760,Z2645,Z2645⟩⟩,⟨⟨Z247,Z3813,(R Z7122 u89 89),Z247⟩,⟨(R u32 Z1212 32),Z4715,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2083,Z5284,Z2083,Z2083⟩,⟨Z2978,Z5870,Z2978,Z2978⟩⟩,⟨⟨Z401,Z4015,(R (R Z7523 u34 34) u98 98),Z401⟩,⟨Z1473,Z4931,Z1473,Z1473⟩,⟨(R u112 Z2269 112),Z5395,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6320,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4219,(R (R (R Z7760 u34 34) u98 98) u118 118),(R Z668 u69 69)⟩,⟨(R u96 Z1648 96),Z5021,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2390 112),Z5611,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3335,Z6608,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,Z6953,(R u65 Z62 65)⟩,⟨(R Z1010 u19 19),Z4579,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5195,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2673,Z5789,Z2673,Z2673⟩⟩,⟨⟨Z292,Z3848,Z7144,Z292⟩,⟨(R (R Z1278 u9 9) u57 57),Z4757,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2136,Z5312,Z2136,Z2136⟩,⟨Z3005,(R Z6012 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u74 Z500 74),Z4060,Z7555,(R u74 Z500 74)⟩,⟨(R u32 Z1531 32),Z4947,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2312,Z5466,Z2312,Z2312⟩,⟨Z3175,Z6396,Z3175,Z3175⟩⟩,⟨⟨(R u74 Z714 74),Z4275,Z7800,(R u74 Z714 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5056,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2432 112),Z5661,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3394,(R Z6684 u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z156,Z3680,(R (R Z6998 u34 34) u98 98),Z156⟩,⟨Z1041,Z4633,Z1041,Z1041⟩,⟨Z2014,Z5226,Z2014,Z2014⟩,⟨(R u55 Z2795 55),Z5819,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z320,Z3868,Z7409,Z320⟩,⟨Z1360,Z4848,Z1360,Z1360⟩,⟨Z2201,Z5349,Z2201,Z2201⟩,⟨Z3042,Z6076,Z3042,Z3042⟩⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z4115,(R Z7702 u89 89),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u32 Z1573 32),Z4973,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2336,Z5540,Z2336,Z2336⟩,⟨Z3223,(R Z6532 u89 89),Z3223,Z3223⟩⟩,⟨⟨(R Z773 u75 75),Z4355,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1813,Z5074,Z1813,Z1813⟩,⟨(R u112 Z2474 112),Z5700,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3446,(R Z6743 u118 118),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z184,Z3758,Z7073,Z184⟩,⟨(R u85 Z1129 85),Z4685,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2045 48),Z5263,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2892 u118 118),Z5849,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z350 u69 69),Z3973,(R (R Z7451 u34 34) u98 98),(R Z350 u69 69)⟩,⟨(R u32 Z1426 32),Z4907,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2237 u75 75),Z5370,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3080,Z6144,Z3080,Z3080⟩⟩,⟨⟨Z634,Z4183,(R (R Z7740 u34 34) u98 98),Z634⟩,⟨(R u96 Z1605 96),Z4997,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2352 48),Z5563,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6558 u34 34) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z906 u50 50),Z4415,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1853,Z5127,Z1853,Z1853⟩,⟨(R u113 Z2509 113),Z5731,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3510,(R Z6838 u89 89),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3613,Z6893,(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u83 Z971 83),Z4512,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5164,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2649 u50 50) u51 51),Z5767,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z261,Z3820,(R Z7127 u89 89),Z261⟩,⟨(R u32 Z1219 32),Z4720,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5289,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2988,Z5930,Z2988,Z2988⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4025,(R (R Z7528 u34 34) u98 98),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1500 85),Z4935,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2279 112),Z5405,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3141,(R Z6332 u118 118),Z3141,Z3141⟩⟩,⟨⟨Z679,Z4229,(R (R Z7767 u34 34) u98 98),Z679⟩,⟨(R u96 Z1652 96),Z5031,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2404 48),Z5624,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3351,Z6632,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3654,(R (R (R Z6982 u34 34) u89 89) u98 98),(R u65 Z67 65)⟩,⟨(R u83 Z1016 83),Z4599,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1977,Z5199,Z1977,Z1977⟩,⟨Z2677,Z5798,Z2677,Z2677⟩⟩,⟨⟨(R Z296 u69 69),Z3855,Z7149,(R Z296 u69 69)⟩,⟨Z1311,Z4772,Z1311,Z1311⟩,⟨(R (R Z2158 u10 10) u34 34),Z5328,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6030,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z505 74),Z4069,(R (R (R Z7688 u34 34) u89 89) u98 98),(R u74 Z505 74)⟩,⟨(R u32 Z1535 32),Z4951,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2316,Z5480,Z2316,Z2316⟩,⟨Z3182,(R (R (R Z6494 u34 34) u89 89) u98 98),Z3182,Z3182⟩⟩,⟨⟨Z724,Z4303,Z724,Z724⟩,⟨(R (R Z1788 u3 3) u51 51),Z5061,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2436 112),Z5668,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3424,Z6708,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z161,Z3703,Z7003,Z161⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4644,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2024 u119 119),Z5237,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z5826,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z326 u3 3),Z3872,(R Z7437 u89 89),(R Z326 u3 3)⟩,⟨(R u11 Z1379 11),Z4874,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨(R u11 Z2205 11),Z5356,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3047,Z6094,Z3047,Z3047⟩⟩,⟨⟨(R u11 Z573 11),Z4129,(R Z7711 u89 89),(R u11 Z573 11)⟩,⟨(R u32 Z1577 32),Z4977,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2340,Z5544,Z2340,Z2340⟩,⟨Z3234,(R (R Z6537 u34 34) u98 98),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4367,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1818,Z5078,Z1818,Z1818⟩,⟨(R u112 Z2478 112),Z5707,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3452,Z6799,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z188,Z3762,Z7079,Z188⟩,⟨(R u55 Z1168 55),Z4692,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z2053,Z5267,Z2053,Z2053⟩,⟨(R u113 Z2930 113),Z5856,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z359,Z3983,(R Z7456 u118 118),Z359⟩,⟨(R u96 Z1440 96),Z4915,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2241 u75 75),Z5376,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3099,Z6158,Z3099,Z3099⟩⟩,⟨⟨(R Z644 u9 9),Z4195,(R (R Z7745 u34 34) u98 98),(R Z644 u9 9)⟩,⟨Z1624,Z5002,Z1624,Z1624⟩,⟨(R u48 Z2362 48),Z5573,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3319,(R (R Z6566 u34 34) u98 98),Z3319,Z3319⟩⟩,⟨⟨Z921,Z4453,Z921,Z921⟩,⟨(R Z1865 u98 98),Z5137,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z5741,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3530,(R (R Z6842 u34 34) u98 98),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,Z6932,(R u65 Z25 65)⟩,⟨(R u83 Z981 83),Z4536,(R u83 Z981 83),(R u83 Z981 83)⟩,⟨Z1927,Z5185,Z1927,Z1927⟩,⟨Z2664,Z5778,Z2664,Z2664⟩⟩,⟨⟨Z270,Z3824,(R (R Z7131 u34 34) u98 98),Z270⟩,⟨(R u96 Z1235 96),Z4729,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2122,Z5302,Z2122,Z2122⟩,⟨Z2992,Z5960,Z2992,Z2992⟩⟩,⟨⟨(R u74 Z488 74),Z4035,Z7537,(R u74 Z488 74)⟩,⟨(R u85 Z1512 85),Z4939,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2286 112),Z5413,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3153 u117 117),(R Z6360 u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z694 u10 10),Z4237,Z7775,(R Z694 u10 10)⟩,⟨(R u96 Z1656 96),Z5035,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2408 48),Z5645,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3375,Z6652,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3663,(R Z6989 u89 89),(R u65 Z118 65)⟩,⟨(R u83 Z1021 83),Z4613,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1990,Z5203,Z1990,Z1990⟩,⟨Z2748,Z5806,Z2748,Z2748⟩⟩,⟨⟨Z303,Z3859,Z7161,Z303⟩,⟨(R Z1333 u10 10),Z4776,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2166 74),Z5336,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3028,Z6046,Z3028,Z3028⟩⟩,⟨⟨(R u74 Z509 74),Z4087,(R (R (R (R Z7692 u34 34) u89 89) u98 98) u118 118),(R u74 Z509 74)⟩,⟨(R u96 Z1549 96),Z4960,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2327,Z5503,Z2327,Z2327⟩,⟨Z3194,(R Z6502 u89 89),Z3194,Z3194⟩⟩,⟨⟨Z739,Z4321,Z739,Z739⟩,⟨Z1797,Z5066,Z1797,Z1797⟩,⟨(R u48 Z2462 48),Z5681,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3430,(R (R Z6721 u34 34) u98 98),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z173,Z3710,Z7010,Z173⟩,⟨Z1114,Z4659,Z1114,Z1114⟩,⟨(R Z2028 u119 119),Z5250,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u55 Z2841 55),Z5830,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z334,Z3876,(R Z7442 u89 89),Z334⟩,⟨(R (R Z1409 u75 75) u89 89),Z4879,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2217,Z5360,Z2217,Z2217⟩,⟨Z3051,(R Z6126 u89 89),Z3051,Z3051⟩⟩,⟨⟨(R u74 Z606 74),Z4147,(R Z7722 u89 89),(R u74 Z606 74)⟩,⟨(R u32 Z1581 32),Z4983,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2344,Z5548,Z2344,Z2344⟩,⟨(R Z3261 u119 119),(R (R Z6541 u34 34) u98 98),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4389,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1839 u34 34),Z5085,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2482 112),Z5713,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3458,(R (R (R Z6829 u34 34) u89 89) u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z192,Z3767,Z7088,Z192⟩,⟨(R u83 Z1180 83),Z4699,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u112 Z2065 112),Z5271,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2946,Z5860,Z2946,Z2946⟩⟩,⟨⟨Z377,Z3995,(R Z7463 u118 118),Z377⟩,⟨(R u96 Z1450 96),Z4923,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),Z5381,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3104,Z6166,Z3104,Z3104⟩⟩,⟨⟨Z650,Z4203,(R (R (R Z7749 u34 34) u98 98) u118 118),Z650⟩,⟨(R u32 Z1633 32),Z5013,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2376 112),Z5582,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3323,Z6580,Z3323,Z3323⟩⟩,⟨⟨Z925,Z4467,Z925,Z925⟩,⟨Z1869,Z5142,Z1869,Z1869⟩,⟨(R (R Z2574 u98 98) u118 118),Z5745,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3553,(R (R Z6847 u34 34) u98 98),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3642,(R Z6948 u89 89),Z35⟩,⟨(R u83 (R Z986 u81 81) 83),Z4551,(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨Z1954,Z5191,Z1954,Z1954⟩,⟨Z2669,Z5784,Z2669,Z2669⟩⟩,⟨⟨Z288,Z3829,(R (R Z7136 u34 34) u98 98),Z288⟩,⟨(R u96 Z1242 96),Z4745,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2131,Z5306,Z2131,Z2131⟩,⟨Z2996,(R (R Z5992 u34 34) u98 98),Z2996,Z2996⟩⟩,⟨⟨(R u74 Z495 74),Z4043,Z7544,(R u74 Z495 74)⟩,⟨(R u32 Z1521 32),Z4943,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2303,Z5453,Z2303,Z2303⟩,⟨Z3158,Z6368,Z3158,Z3158⟩⟩,⟨⟨(R u74 Z703 74),Z4245,Z7785,(R u74 Z703 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5046,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2428 112),Z5651,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3386,Z6670,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z141,Z3670,(R (R Z6993 u34 34) u98 98),Z141⟩,⟨(R u83 Z1025 83),Z4623,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1999,Z5213,Z1999,Z1999⟩,⟨(R (R Z2755 u50 50) u53 53),Z5813,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z310,Z3863,Z7172,Z310⟩,⟨(R u74 Z1350 74),Z4782,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2183 u98 98),Z5344,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3035,(R (R Z6064 u34 34) u98 98),Z3035,Z3035⟩⟩,⟨⟨(R u11 Z519 11),Z4105,(R Z7697 u89 89),(R u11 Z519 11)⟩,⟨(R u96 Z1559 96),Z4969,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2331,Z5511,Z2331,Z2331⟩,⟨(R Z3208 u118 118),(R Z6512 u89 89),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z748,Z4339,Z748,Z748⟩,⟨Z1808,Z5070,Z1808,Z1808⟩,⟨(R u48 Z2467 48),Z5692,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3437,(R Z6737 u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z177,Z3719,Z7036,Z177⟩,⟨(R u85 Z1122 85),Z4677,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2035 48),Z5258,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2887 u118 118) u119 119),Z5834,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z346,Z3880,(R (R Z7446 u34 34) u98 98),Z346⟩,⟨(R u32 Z1419 32),Z4900,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2227,Z5366,Z2227,Z2227⟩,⟨Z3074,Z6134,Z3074,Z3074⟩⟩,⟨⟨Z621,Z4172,(R (R Z7735 u34 34) u98 98),Z621⟩,⟨(R u96 Z1601 96),Z4993,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2348,Z5559,Z2348,Z2348⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6546 u34 34) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4407,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1844 u34 34),Z5092,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u112 Z2487 112),Z5726,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3491,(R Z6833 u89 89),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3774,Z7094,(R u1 Z201 1)⟩,⟨(R u83 Z1191 83),Z4709,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u112 Z2073 112),Z5277,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2965,Z5864,Z2965,Z2965⟩⟩,⟨⟨Z385,Z4003,Z7488,Z385⟩,⟨(R u96 Z1457 96),Z4927,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),Z5390,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3115,(R (R Z6311 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨Z660,Z4212,(R (R (R Z7754 u34 34) u98 98) u118 118),Z660⟩,⟨(R u96 Z1644 96),Z5017,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2386 112),Z5588,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3327,Z6596,Z3327,Z3327⟩⟩,⟨⟨(R Z931 u81 81),Z4497,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1886,Z5146,Z1886,Z1886⟩,⟨(R u113 Z2615 113),Z5749,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3560,Z6853,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3577,(R Z6890 u89 89),(R u1 Z7 1)⟩,⟨(R u83 Z968 83),Z4507,(R u83 Z968 83),(R u83 Z968 83)⟩,⟨(R Z1897 u53 53),Z5156,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2646,Z5764,Z2646,Z2646⟩⟩,⟨⟨Z249,Z3816,(R (R Z7123 u89 89) u118 118),Z249⟩,⟨(R u32 Z1215 32),Z4716,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2084,Z5286,Z2084,Z2084⟩,⟨Z2982,Z5871,Z2982,Z2982⟩⟩,⟨⟨Z403,Z4017,(R (R Z7524 u34 34) u98 98),Z403⟩,⟨Z1479,Z4932,Z1479,Z1479⟩,⟨(R u112 Z2273 112),Z5397,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6322,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4221,(R (R (R Z7761 u34 34) u98 98) u118 118),(R Z669 u69 69)⟩,⟨(R u96 Z1649 96),Z5028,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2401,Z5612,Z2401,Z2401⟩,⟨Z3337,(R Z6612 u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3651,(R Z6954 u118 118),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1011 u19 19),Z4583,(R Z1011 u19 19),(R Z1011 u19 19)⟩,⟨(R Z1974 u118 118),Z5196,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2674,Z5792,Z2674,Z2674⟩⟩,⟨⟨Z293,Z3850,Z7145,Z293⟩,⟨(R (R Z1279 u9 9) u57 57),Z4763,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2139,Z5317,Z2139,Z2139⟩,⟨Z3006,Z6020,Z3006,Z3006⟩⟩,⟨⟨(R u74 Z501 74),Z4065,Z7556,(R u74 Z501 74)⟩,⟨(R u32 Z1532 32),Z4948,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2313,Z5467,Z2313,Z2313⟩,⟨Z3176,Z6398,Z3176,Z3176⟩⟩,⟨⟨(R u74 Z715 74),Z4281,Z7852,(R u74 Z715 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5057,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2433 112),Z5665,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3395,(R Z6686 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z158,Z3694,(R (R Z6999 u34 34) u98 98),Z158⟩,⟨(R u85 Z1070 85),Z4635,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2016,Z5227,Z2016,Z2016⟩,⟨(R u55 Z2796 55),Z5823,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R Z321 u3 3),Z3869,Z7410,(R Z321 u3 3)⟩,⟨(R u11 Z1363 11),Z4854,(R u11 Z1363 11),(R u11 Z1363 11)⟩,⟨(R u11 Z2202 11),Z5351,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3043,Z6080,Z3043,Z3043⟩⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z4119,(R Z7705 u89 89),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u32 Z1574 32),Z4974,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2337,Z5541,Z2337,Z2337⟩,⟨(R u55 Z3225 55),(R (R Z6533 u34 34) u98 98),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z774,Z4361,Z774,Z774⟩,⟨Z1814,Z5075,Z1814,Z1814⟩,⟨(R u112 Z2475 112),Z5702,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3447,Z6779,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z185,Z3759,Z7075,Z185⟩,⟨Z1138,Z4687,Z1138,Z1138⟩,⟨(R u48 Z2047 48),Z5264,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2921 113),Z5852,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3975,(R (R Z7452 u34 34) u98 98),(R Z352 u69 69)⟩,⟨(R u32 Z1430 32),Z4910,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2238 u75 75),Z5373,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3081,Z6148,Z3081,Z3081⟩⟩,⟨⟨Z638,Z4187,(R (R Z7741 u34 34) u98 98),Z638⟩,⟨(R u96 Z1606 96),Z4999,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),Z5564,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6560 u34 34) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z907 u50 50),Z4419,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1854,Z5128,Z1854,Z1854⟩,⟨(R u113 Z2512 113),Z5733,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3512,(R (R Z6839 u34 34) u98 98),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z6894,(R u65 Z19 65)⟩,⟨(R u83 Z972 83),Z4519,(R u83 Z972 83),(R u83 Z972 83)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5179,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2650 u50 50) u51 51),Z5771,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z262,Z3821,(R (R Z7128 u34 34) u98 98),Z262⟩,⟨(R u32 Z1221 32),Z4723,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,Z5291,Z2110,Z2110⟩,⟨Z2989,(R Z5934 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4027,(R (R Z7529 u34 34) u98 98),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 Z1501 85),Z4936,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2280 112),Z5407,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3144,Z6340,Z3144,Z3144⟩⟩,⟨⟨Z680,Z4231,(R (R Z7768 u34 34) u98 98),Z680⟩,⟨(R u96 Z1653 96),Z5032,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2405 48),Z5630,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3352,(R Z6636 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3656,(R Z6984 u89 89),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u83 Z1017 83),Z4601,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1978,Z5200,Z1978,Z1978⟩,⟨Z2678,Z5801,Z2678,Z2678⟩⟩,⟨⟨(R Z298 u69 69),Z3856,Z7150,(R Z298 u69 69)⟩,⟨Z1316,Z4773,Z1316,Z1316⟩,⟨(R Z2159 u10 10),Z5330,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6032,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4072,(R (R (R Z7689 u34 34) u89 89) u98 98),(R u74 Z506 74)⟩,⟨(R u96 Z1546 96),Z4952,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2317,Z5482,Z2317,Z2317⟩,⟨Z3184,(R (R (R Z6495 u34 34) u89 89) u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u11 Z735 11),Z4311,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5062,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2437 112),Z5669,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3425,Z6710,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3704,(R Z7004 u118 118),(R Z162 u3 3)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4647,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2025,Z5239,Z2025,Z2025⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z5827,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z331,Z3873,(R Z7438 u89 89),Z331⟩,⟨(R Z1382 u19 19),Z4875,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨(R u11 Z2208 11),Z5357,(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3048,Z6096,Z3048,Z3048⟩⟩,⟨⟨(R u11 Z574 11),Z4133,(R Z7716 u89 89),(R u11 Z574 11)⟩,⟨(R u32 Z1578 32),Z4978,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2341,Z5545,Z2341,Z2341⟩,⟨(R Z3258 u119 119),(R (R Z6538 u34 34) u98 98),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4373,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1824,Z5080,Z1824,Z1824⟩,⟨(R u112 Z2479 112),Z5710,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3454,Z6800,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z189,Z3763,Z7081,Z189⟩,⟨(R (R Z1169 u19 19) u21 21),Z4693,(R (R Z1169 u19 19) u21 21),(R (R Z1169 u19 19) u21 21)⟩,⟨(R u112 Z2058 112),Z5268,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2933 113),Z5857,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z360,Z3985,Z7458,Z360⟩,⟨(R u96 Z1444 96),Z4916,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2242,Z5377,Z2242,Z2242⟩,⟨Z3100,Z6160,Z3100,Z3100⟩⟩,⟨⟨Z645,Z4197,(R (R Z7746 u34 34) u98 98),Z645⟩,⟨(R u32 Z1627 32),Z5004,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2363 48),Z5574,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3320,(R (R Z6568 u34 34) u98 98),Z3320,Z3320⟩⟩,⟨⟨Z922,Z4457,Z922,Z922⟩,⟨(R Z1866 u98 98),Z5138,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2550 113),Z5742,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3531,(R (R (R Z6843 u34 34) u98 98) u118 118),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R (R Z6936 u34 34) u98 98),(R u65 Z27 65)⟩,⟨(R u83 (R Z983 u81 81) 83),Z4537,(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨Z1934,Z5186,Z1934,Z1934⟩,⟨Z2665,Z5779,Z2665,Z2665⟩⟩,⟨⟨Z272,Z3825,(R (R (R Z7132 u34 34) u98 98) u118 118),Z272⟩,⟨(R u96 Z1236 96),Z4731,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2125,Z5303,Z2125,Z2125⟩,⟨Z2993,(R (R Z5989 u34 34) u98 98),Z2993,Z2993⟩⟩,⟨⟨(R u74 Z489 74),Z4037,Z7539,(R u74 Z489 74)⟩,⟨(R Z1515 u89 89),Z4940,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2287 112),Z5414,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3155 u117 117),(R (R Z6362 u34 34) u98 98),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z695,Z4239,(R Z7777 u118 118),Z695⟩,⟨(R u96 Z1657 96),Z5036,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2409 48),Z5646,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3382,(R Z6656 u118 118),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3665,(R Z6990 u89 89),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u83 Z1022 83),Z4615,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1992,Z5205,Z1992,Z1992⟩,⟨Z2749,Z5807,Z2749,Z2749⟩⟩,⟨⟨Z304,Z3860,Z7162,Z304⟩,⟨(R u74 Z1347 74),Z4778,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2168,Z5337,Z2168,Z2168⟩,⟨Z3029,Z6048,Z3029,Z3029⟩⟩,⟨⟨(R u74 Z510 74),Z4091,(R (R (R Z7694 u34 34) u89 89) u98 98),(R u74 Z510 74)⟩,⟨(R u96 Z1556 96),Z4966,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2328,Z5505,Z2328,Z2328⟩,⟨(R Z3205 u118 118),(R Z6504 u89 89),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u11 Z741 11),Z4333,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1798,Z5067,Z1798,Z1798⟩,⟨(R u48 Z2463 48),Z5682,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3433,Z6722,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z174,Z3712,Z7014,Z174⟩,⟨(R Z1116 u21 21),Z4663,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z2029 u119 119),Z5252,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u55 Z2843 55),Z5831,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z336,Z3877,(R Z7443 u89 89),Z336⟩,⟨Z1413,Z4880,Z1413,Z1413⟩,⟨Z2218,Z5362,Z2218,Z2218⟩,⟨Z3052,(R Z6128 u89 89),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z607 74),Z4148,(R Z7732 u89 89),(R u74 Z607 74)⟩,⟨(R u32 Z1582 32),Z4985,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2345,Z5551,Z2345,Z2345⟩,⟨(R Z3262 u119 119),(R (R Z6542 u34 34) u98 98),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4397,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1840 u34 34),Z5086,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2483 112),Z5714,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3460,(R Z6830 u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z193,Z3769,Z7089,Z193⟩,⟨(R u85 (R u83 Z1185 83) 85),Z4703,(R u85 (R u83 Z1185 83) 85),(R u85 (R u83 Z1185 83) 85)⟩,⟨(R u112 Z2067 112),Z5272,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2958,Z5861,Z2958,Z2958⟩⟩,⟨⟨Z378,Z3997,Z7472,Z378⟩,⟨(R u96 Z1451 96),Z4924,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),Z5386,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3105,Z6168,Z3105,Z3105⟩⟩,⟨⟨Z651,Z4205,(R (R Z7751 u34 34) u98 98),Z651⟩,⟨(R u32 Z1635 32),Z5014,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2377 112),Z5583,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3324,(R Z6584 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z927,Z4481,Z927,Z927⟩,⟨(R Z1870 u98 98),Z5143,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2603 113),Z5746,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3555,Z6848,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3644,(R (R Z6949 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R u83 (R Z988 u81 81) 83),Z4559,(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1959,Z5192,Z1959,Z1959⟩,⟨Z2670,Z5785,Z2670,Z2670⟩⟩,⟨⟨Z289,Z3830,Z7138,Z289⟩,⟨(R u96 Z1244 96),Z4747,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2133,Z5308,Z2133,Z2133⟩,⟨Z2997,Z5996,Z2997,Z2997⟩⟩,⟨⟨(R u74 Z497 74),Z4047,Z7545,(R u74 Z497 74)⟩,⟨(R u32 Z1522 32),Z4944,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2304,Z5454,Z2304,Z2304⟩,⟨Z3163,Z6370,Z3163,Z3163⟩⟩,⟨⟨(R u74 Z704 74),Z4247,Z7786,(R u74 Z704 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5047,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2429 112),Z5652,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3388,Z6672,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z152,Z3672,(R (R Z6994 u34 34) u98 98),Z152⟩,⟨Z1029,Z4627,Z1029,Z1029⟩,⟨Z2004,Z5217,Z2004,Z2004⟩,⟨(R (R Z2756 u50 50) u53 53),Z5814,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z314,Z3864,(R (R Z7401 u34 34) u98 98),Z314⟩,⟨Z1351,Z4783,Z1351,Z1351⟩,⟨Z2189,Z5345,Z2189,Z2189⟩,⟨Z3037,Z6066,Z3037,Z3037⟩⟩,⟨⟨(R u11 Z522 11),Z4107,(R Z7698 u89 89),(R u11 Z522 11)⟩,⟨(R u96 Z1560 96),Z4970,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2332,Z5526,Z2332,Z2332⟩,⟨(R Z3210 u118 118),(R (R Z6516 u89 89) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z766,Z4349,Z766,Z766⟩,⟨Z1809,Z5071,Z1809,Z1809⟩,⟨(R u48 Z2471 48),Z5694,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3439,(R (R Z6738 u34 34) u98 98),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z179,Z3733,Z7068,Z179⟩,⟨(R u85 Z1124 85),Z4679,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2038 48),Z5259,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2888 u118 118) u119 119),Z5836,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨(R Z347 u69 69),Z3881,(R (R Z7447 u34 34) u98 98),(R Z347 u69 69)⟩,⟨(R u32 Z1420 32),Z4903,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2229,Z5367,Z2229,Z2229⟩,⟨Z3075,Z6136,Z3075,Z3075⟩⟩,⟨⟨Z622,Z4173,(R (R (R Z7736 u34 34) u98 98) u118 118),Z622⟩,⟨(R u96 Z1602 96),Z4994,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2349 48),Z5560,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6548 u34 34) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4409,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1850,Z5097,Z1850,Z1850⟩,⟨(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z5727,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3493,(R (R Z6834 u89 89) u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3793,(R (R (R Z7118 u34 34) u89 89) u98 98),(R u1 Z205 1)⟩,⟨(R u32 Z1203 32),Z4711,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2074 112),Z5280,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z5865,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z391,Z4007,(R (R (R Z7512 u34 34) u89 89) u98 98),Z391⟩,⟨(R u96 Z1458 96),Z4928,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),Z5391,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3121,(R (R Z6312 u34 34) u98 98),Z3121,Z3121⟩⟩,⟨⟨Z663,Z4213,(R (R Z7756 u34 34) u98 98),Z663⟩,⟨(R u96 Z1645 96),Z5018,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2387 112),Z5597,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3328,Z6600,Z3328,Z3328⟩⟩,⟨⟨(R Z932 u81 81),Z4499,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1892 u53 53),Z5147,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨(R u113 (R u83 Z2616 83) 113),Z5752,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3561,Z6857,Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3578,(R (R Z6891 u34 34) u98 98),(R u1 Z13 1)⟩,⟨(R u83 Z969 83),Z4509,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1899,Z5160,Z1899,Z1899⟩,⟨Z2647,Z5765,Z2647,Z2647⟩⟩,⟨⟨Z258,Z3817,(R Z7125 u89 89),Z258⟩,⟨(R u32 Z1216 32),Z4717,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5287,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2984,Z5872,Z2984,Z2984⟩⟩,⟨⟨Z404,Z4019,(R (R Z7525 u34 34) u98 98),Z404⟩,⟨Z1485,Z4933,Z1485,Z1485⟩,⟨(R u112 Z2274 112),Z5403,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3134,Z6324,Z3134,Z3134⟩⟩,⟨⟨(R Z670 u69 69),Z4223,(R (R (R Z7762 u34 34) u98 98) u118 118),(R Z670 u69 69)⟩,⟨(R u96 Z1650 96),Z5029,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2402 48),Z5613,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3339,Z6620,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3652,Z6957,(R u65 Z64 65)⟩,⟨(R Z1014 u19 19),Z4587,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5197,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨Z2675,Z5793,Z2675,Z2675⟩⟩,⟨⟨(R Z294 u69 69),Z3852,Z7146,(R Z294 u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4768,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2142,Z5319,Z2142,Z2142⟩,⟨Z3009,Z6024,Z3009,Z3009⟩⟩,⟨⟨(R u74 Z503 74),Z4067,(R Z7559 u118 118),(R u74 Z503 74)⟩,⟨(R u32 Z1533 32),Z4949,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2314,Z5470,Z2314,Z2314⟩,⟨Z3180,Z6400,Z3180,Z3180⟩⟩,⟨⟨(R u74 Z716 74),Z4297,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1765,Z5058,Z1765,Z1765⟩,⟨(R u112 Z2434 112),Z5666,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3397,(R Z6688 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z159,Z3699,(R (R Z7000 u34 34) u98 98),Z159⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4641,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2018,Z5230,Z2018,Z2018⟩,⟨(R u55 Z2797 55),Z5824,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R Z322 u3 3),Z3870,(R (R (R Z7434 u34 34) u89 89) u98 98),(R Z322 u3 3)⟩,⟨(R u11 Z1372 11),Z4860,(R u11 Z1372 11),(R u11 Z1372 11)⟩,⟨Z2203,Z5353,Z2203,Z2203⟩,⟨Z3044,(R Z6084 u118 118),Z3044,Z3044⟩⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z4121,(R Z7706 u89 89),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u32 Z1575 32),Z4975,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2338,Z5542,Z2338,Z2338⟩,⟨(R u55 Z3226 55),(R (R Z6534 u34 34) u98 98),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R Z775 u75 75),Z4363,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1815,Z5076,Z1815,Z1815⟩,⟨(R u112 Z2476 112),Z5704,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3449,(R (R Z6783 u34 34) u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z186,Z3760,Z7076,Z186⟩,⟨(R Z1147 u118 118),Z4689,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2048 48),Z5265,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2924 113),Z5853,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z353,Z3977,Z7454,Z353⟩,⟨(R u32 Z1431 32),Z4911,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2239 u75 75),Z5374,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3087,(R Z6150 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R Z639 u9 9),Z4189,(R (R Z7742 u34 34) u98 98),(R Z639 u9 9)⟩,⟨(R u96 Z1607 96),Z5000,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),Z5568,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6562 u34 34) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z908 u50 50),Z4421,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1863,Z5132,Z1863,Z1863⟩,⟨(R u113 Z2513 113),Z5738,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3514,(R (R Z6840 u34 34) u98 98),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z6895,(R u65 Z21 65)⟩,⟨(R u83 Z979 83),Z4521,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5183,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2651 u50 50) u51 51),Z5775,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z263,Z3822,(R (R Z7129 u34 34) u98 98),Z263⟩,⟨(R u96 Z1229 96),Z4725,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2115,Z5293,Z2115,Z2115⟩,⟨Z2990,Z5942,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z450 65),Z4031,(R (R Z7530 u34 34) u98 98),(R u65 Z450 65)⟩,⟨(R u85 Z1506 85),Z4937,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2281 112),Z5408,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3147,Z6344,Z3147,Z3147⟩⟩,⟨⟨(R Z692 u10 10),Z4235,Z7770,(R Z692 u10 10)⟩,⟨(R u96 Z1654 96),Z5033,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2406 48),Z5643,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3357,Z6644,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3658,(R Z6986 u89 89),(R u65 Z115 65)⟩,⟨(R u83 Z1018 83),Z4605,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1981,Z5201,Z1981,Z1981⟩,⟨Z2679,Z5803,Z2679,Z2679⟩⟩,⟨⟨Z299,Z3857,Z7151,Z299⟩,⟨(R Z1328 u10 10),Z4774,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R (R Z2161 u10 10) u34 34),Z5332,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6042,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z507 74),Z4079,(R (R (R Z7690 u34 34) u89 89) u98 98),(R u74 Z507 74)⟩,⟨(R u96 Z1547 96),Z4956,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2318,Z5498,Z2318,Z2318⟩,⟨Z3190,(R (R (R Z6496 u34 34) u89 89) u98 98),Z3190,Z3190⟩⟩,⟨⟨(R u11 Z736 11),Z4315,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5063,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2457 48),Z5671,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3427,Z6712,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3706,Z7008,(R Z164 u3 3)⟩,⟨Z1095,Z4648,Z1095,Z1095⟩,⟨(R Z2026 u119 119),Z5242,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z5828,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z332,Z3874,(R (R Z7439 u89 89) u118 118),Z332⟩,⟨(R u83 Z1395 83),Z4877,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u11 Z2209 11),Z5358,(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3049,Z6110,Z3049,Z3049⟩⟩,⟨⟨(R Z591 u10 10),Z4137,(R Z7717 u89 89),(R Z591 u10 10)⟩,⟨(R u32 Z1579 32),Z4979,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2342,Z5546,Z2342,Z2342⟩,⟨(R Z3259 u119 119),(R (R Z6539 u34 34) u98 98),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4375,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1826,Z5082,Z1826,Z1826⟩,⟨(R u112 Z2480 112),Z5711,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3455,(R Z6801 u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z190,Z3764,(R (R Z7085 u34 34) u98 98),Z190⟩,⟨(R u85 (R u83 Z1175 83) 85),Z4695,(R u85 (R u83 Z1175 83) 85),(R u85 (R u83 Z1175 83) 85)⟩,⟨(R u112 Z2061 112),Z5269,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2936 113),Z5858,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z366,Z3989,Z7459,Z366⟩,⟨(R u96 Z1445 96),Z4921,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),Z5379,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3101,Z6162,Z3101,Z3101⟩⟩,⟨⟨Z647,Z4199,(R (R Z7747 u34 34) u98 98),Z647⟩,⟨(R u32 Z1628 32),Z5006,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2364 48),Z5576,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3321,Z6572,Z3321,Z3321⟩⟩,⟨⟨Z923,Z4459,Z923,Z923⟩,⟨(R Z1867 u98 98),Z5139,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2552 113),Z5743,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3533,(R (R Z6845 u34 34) u98 98),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,Z6937,(R u65 Z32 65)⟩,⟨(R u83 (R Z984 u81 81) 83),Z4539,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R Z1946 u34 34),Z5188,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2667,Z5780,Z2667,Z2667⟩⟩,⟨⟨Z285,Z3827,(R (R Z7134 u34 34) u98 98),Z285⟩,⟨(R u96 Z1238 96),Z4732,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2128,Z5304,Z2128,Z2128⟩,⟨Z2994,(R (R Z5990 u34 34) u98 98),Z2994,Z2994⟩⟩,⟨⟨(R u74 Z491 74),Z4039,Z7540,(R u74 Z491 74)⟩,⟨Z1519,Z4941,Z1519,Z1519⟩,⟨Z2295,Z5416,Z2295,Z2295⟩,⟨(R Z3156 u117 117),(R (R Z6363 u34 34) u98 98),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z697 u10 10),Z4241,Z7779,(R Z697 u10 10)⟩,⟨(R u96 Z1658 96),Z5042,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2410 48),Z5648,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3384,Z6664,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3666,(R Z6991 u89 89),(R u65 Z127 65)⟩,⟨(R u83 Z1023 83),Z4619,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R u55 Z1993 55),Z5211,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2750,Z5811,Z2750,Z2750⟩⟩,⟨⟨Z308,Z3861,Z7170,Z308⟩,⟨Z1348,Z4779,Z1348,Z1348⟩,⟨(R u74 Z2169 74),Z5340,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3031,(R Z6058 u89 89),Z3031,Z3031⟩⟩,⟨⟨(R u74 Z511 74),Z4092,(R (R (R Z7695 u34 34) u89 89) u98 98),(R u74 Z511 74)⟩,⟨(R u96 Z1557 96),Z4967,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2329,Z5507,Z2329,Z2329⟩,⟨(R Z3206 u118 118),(R Z6508 u89 89),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u11 Z742 11),Z4335,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨Z1799,Z5068,Z1799,Z1799⟩,⟨(R u48 Z2465 48),Z5684,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3434,Z6723,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z175,Z3715,Z7015,Z175⟩,⟨(R Z1117 u21 21),Z4671,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z2030,Z5253,Z2030,Z2030⟩,⟨(R u55 Z2844 55),Z5832,(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨Z343,Z3878,(R (R Z7444 u34 34) u98 98),Z343⟩,⟨(R u32 Z1414 32),Z4893,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2223,Z5363,Z2223,Z2223⟩,⟨Z3054,(R (R Z6130 u34 34) u98 98),Z3054,Z3054⟩⟩,⟨⟨(R Z616 u75 75),Z4167,(R (R Z7733 u34 34) u98 98),(R Z616 u75 75)⟩,⟨(R u96 Z1599 96),Z4991,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2346,Z5555,Z2346,Z2346⟩,⟨Z3264,(R (R Z6543 u34 34) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4399,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1841 u34 34),Z5087,(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨(R u112 Z2484 112),Z5720,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3488,(R Z6831 u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3771,(R Z7090 u118 118),(R u1 Z195 1)⟩,⟨(R u85 (R u83 Z1186 83) 85),Z4707,(R u85 (R u83 Z1186 83) 85),(R u85 (R u83 Z1186 83) 85)⟩,⟨(R u112 Z2070 112),Z5274,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2959,Z5862,Z2959,Z2959⟩⟩,⟨⟨Z379,Z3999,Z7486,Z379⟩,⟨(R u96 Z1452 96),Z4925,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2253 48),Z5388,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3108,(R Z6308 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z654,Z4207,(R (R Z7752 u34 34) u98 98),Z654⟩,⟨(R u32 Z1642 32),Z5015,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2378 112),Z5585,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3325,Z6592,Z3325,Z3325⟩⟩,⟨⟨Z928,Z4483,Z928,Z928⟩,⟨Z1871,Z5144,Z1871,Z1871⟩,⟨(R u113 Z2604 113),Z5747,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3557,Z6850,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3645,Z6951,(R u1 Z38 1)⟩,⟨Z989,Z4573,Z989,Z989⟩,⟨(R (R Z1971 u98 98) u118 118),Z5193,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2671,Z5787,Z2671,Z2671⟩⟩,⟨⟨Z290,Z3831,Z7139,Z290⟩,⟨(R u96 Z1245 96),Z4749,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2134,Z5309,Z2134,Z2134⟩,⟨Z2998,Z6004,Z2998,Z2998⟩⟩,⟨⟨(R u74 Z498 74),Z4055,Z7550,(R u74 Z498 74)⟩,⟨(R u32 Z1523 32),Z4945,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2308,Z5459,Z2308,Z2308⟩,⟨Z3166,Z6376,Z3166,Z3166⟩⟩,⟨⟨Z705,Z4251,Z7797,Z705⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5053,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2430 112),Z5653,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3392,(R Z6680 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z153,Z3675,(R (R Z6995 u34 34) u98 98),Z153⟩,⟨Z1030,Z4631,Z1030,Z1030⟩,⟨Z2007,Z5221,Z2007,Z2007⟩,⟨(R (R Z2757 u50 50) u53 53),Z5815,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z315,Z3866,Z7403,Z315⟩,⟨(R u74 Z1353 74),Z4821,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u11 Z2193 11),Z5346,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3038,Z6070,Z3038,Z3038⟩⟩,⟨⟨(R u11 Z531 11),Z4109,(R Z7699 u89 89),(R u11 Z531 11)⟩,⟨(R u96 Z1561 96),Z4971,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2334,Z5529,Z2334,Z2334⟩,⟨Z3211,(R Z6524 u89 89),Z3211,Z3211⟩⟩,⟨⟨(R Z771 u75 75),Z4351,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1811,Z5072,Z1811,Z1811⟩,⟨(R u112 Z2472 112),Z5697,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3443,Z6740,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z180,Z3737,(R Z7071 u89 89),Z180⟩,⟨(R u85 Z1126 85),Z4681,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2041 48),Z5261,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2890 u118 118) u119 119),Z5837,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R Z348 u69 69),Z3885,(R (R (R Z7448 u34 34) u98 98) u118 118),(R Z348 u69 69)⟩,⟨(R u32 Z1424 32),Z4904,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2232,Z5368,Z2232,Z2232⟩,⟨Z3077,Z6138,Z3077,Z3077⟩⟩,⟨⟨Z627,Z4179,(R (R Z7738 u34 34) u98 98),Z627⟩,⟨(R u96 Z1603 96),Z4995,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2350 48),Z5561,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z6550 u34 34) u98 98) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z883,Z4411,Z883,Z883⟩,⟨Z1851,Z5101,Z1851,Z1851⟩,⟨(R u113 Z2506 113),Z5729,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,(R Z6836 u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3794,(R Z7119 u89 89),(R u1 Z207 1)⟩,⟨(R u32 Z1209 32),Z4712,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2076 112),Z5281,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z5868,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z392,Z4009,(R Z7514 u89 89),Z392⟩,⟨Z1466,Z4929,Z1466,Z1466⟩,⟨(R u48 Z2260 48),Z5393,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3126 u53 53) u57 57),Z6316,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4215,(R (R Z7757 u34 34) u98 98),(R Z665 u69 69)⟩,⟨(R u96 Z1646 96),Z5019,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2388 112),Z5603,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3331,Z6602,Z3331,Z3331⟩⟩,⟨⟨(R Z933 u81 81),Z4501,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1893,Z5151,Z1893,Z1893⟩,⟨(R u113 (R u83 Z2617 83) 113),Z5757,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3564,(R Z6858 u118 118),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38007 ok38007)
