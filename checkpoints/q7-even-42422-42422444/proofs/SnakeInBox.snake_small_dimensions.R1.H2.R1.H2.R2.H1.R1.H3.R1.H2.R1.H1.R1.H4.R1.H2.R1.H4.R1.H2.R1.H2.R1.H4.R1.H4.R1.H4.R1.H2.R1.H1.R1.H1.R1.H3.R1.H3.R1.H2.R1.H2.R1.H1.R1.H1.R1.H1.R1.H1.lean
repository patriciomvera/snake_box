import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s34964 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 918823944785068062) (lf 891820483057057830) (lf 1138821)) (node (lf 7583703085) (lf 8043744273325080887326) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 1157509776025010188) (lf 7583965263) (lf 7583965263)) (node (lf 136905641205973) (lf 1107994367903711240) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3154370575) (lf 900819991971561526) (lf 9224480030123436720196) (lf 3154370575)) (node (lf 16711622839) (lf 7896107278036934131756) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 1071945232335880218) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615733) (lf 9224317869750525509644) (lf 8389615733) (lf 8389615733))) (node (node (lf 972878685320454292) (lf 1135043456478969976) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819292319) (lf 963870381587415094) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 1157536168062566468) (lf 8389369885) (lf 8389369885)) (node (lf 3391797) (lf 945837291111481364) (lf 3391797) (lf 3391797))) (node (node (lf 3691323431) (lf 9150296715071022415900) (lf 3691323431) (lf 3691323431)) (node (lf 57729259986953) (lf 1135043453861691470) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621449416) (lf 1044913185854963720) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 774708755769425936) (lf 7748524308352129875994) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 4899086345) (lf 918826693899681832) (lf 1044946171204288550) (lf 4899086345)) (node (lf 3624304691) (lf 8043618178033072422952) (lf 3624304691) (lf 3624304691)) (node (lf 5772050515) (lf 725164211931660302) (lf 5772050515) (lf 5772050515)) (node (lf 69826975031351) (lf 639588115450806284) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 82209907429036952849072140) (lf 981886984287633466) (lf 9076870052035007725642) (lf 82209907429036952849072140)) (node (lf 8254873651) (lf 8855401020266358947884) (lf 8254873651) (lf 8254873651)) (node (lf 8120901705) (lf 141300398063652) (lf 8120901705) (lf 8120901705)) (node (lf 69826975227999) (lf 882783596853886990) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 981886983952621706) (lf 711647914417700880) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 2105535) (lf 963872583295090746) (lf 2105535) (lf 2105535)) (node (lf 122610177982622) (lf 1157562556476244038) (lf 122610177982622) (lf 122610177982622)) (node (lf 3457359) (lf 891794094777843732) (lf 3457359) (lf 3457359))) (node (node (lf 15570698409) (lf 7822257242551085383708) (lf 15570698409) (lf 15570698409)) (node (lf 1044953874766045380) (lf 9298276025712291807322) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 8322121772) (lf 84665750994952) (lf 8322121772) (lf 8322121772)) (node (lf 734173610880778264) (lf 111055640772644) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 42334217707533) (lf 954857689941966892) (lf 1126030756914511910) (lf 42334217707533)) (node (lf 103366442524820) (lf 8855401018067335692328) (lf 103366442524820) (lf 103366442524820)) (node (lf 102762974726248130400632852) (lf 1157559254183215118) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445145505848) (lf 7748326142271943819276) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46732801187861) (lf 112161125417036) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107771) (lf 837765193437495342) (lf 8389107771) (lf 8389107771)) (node (lf 51133398212635) (lf 107756703236129) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 1125977980355788814) (lf 3449251) (lf 3449251))) (node (node (lf 52228882915343) (lf 1134986279391297552) (lf 52228882915343) (lf 52228882915343)) (node (lf 1613893) (lf 1135017065582280776) (lf 1613893) (lf 1613893)) (node (lf 1777825) (lf 1126027460996972648) (lf 1777825) (lf 1777825)) (node (lf 3514795) (lf 9224470996535902896148) (lf 3514795) (lf 3514795))) (node (node (lf 368653) (lf 6862945487022662680606) (lf 368653) (lf 368653)) (node (lf 44535388921925) (lf 141296639508488) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211025) (lf 130849265975304) (lf 7584211025) (lf 7584211025)) (node (lf 1080953530968047640) (lf 1044942872669356068) (lf 1080953530968047640) (lf 1080953530968047640)))) (node (node (node (lf 95118293049477) (lf 1116988376039227438) (lf 1071967769371164722) (lf 95118293049477)) (node (lf 16577454263) (lf 8855220876281263800364) (lf 16577454263) (lf 16577454263)) (node (lf 1761367) (lf 1157552657516003348) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 945832893064986636) (lf 2056315) (lf 2056315))) (node (node (lf 14429905049) (lf 981901277938794580) (lf 14429905049) (lf 14429905049)) (node (lf 16980091037) (lf 1116988373556199470) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855771) (lf 134148203528225) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522841) (lf 8781559984283183562766) (lf 3522841) (lf 3522841))) (node (node (lf 1318945) (lf 7822320290746845429784) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 8855419052257054507084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 882782497342062600) (lf 16443547845) (lf 16443547845)) (node (lf 3416479) (lf 1044919782924927002) (lf 3416479) (lf 3416479))) (node (node (lf 91277957943850287122137102) (lf 7379535385880762466334) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114362968211596) (lf 141300532297736) (lf 114362968211596) (lf 114362968211596)) (node (lf 16846315731) (lf 111055640870920) (lf 16846315731) (lf 16846315731)) (node (lf 954852741669879836) (lf 1126015363751493668) (lf 954852741669879836) (lf 954852741669879836))))) (node (node (node (node (lf 106663500660868) (lf 981874339568369694) (lf 1071964470836232230) (lf 106663500660868)) (node (lf 11879702701) (lf 981871588641816606) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 882794047046451212) (lf 5436416017) (lf 5436416017)) (node (lf 139104664330421) (lf 1098989367538040840) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 783713206245908618) (lf 963870386754863158) (lf 9224281872839343685702) (lf 783713206245908618)) (node (lf 12416524441) (lf 8043699245025388494892) (lf 12416524441) (lf 12416524441)) (node (lf 14967038151) (lf 1125988427864424474) (lf 14967038151) (lf 14967038151)) (node (lf 8389566557) (lf 9076897039547911536652) (lf 8389566557) (lf 8389566557))) (node (node (lf 50031738724379) (lf 6346364587667236257808) (lf 50031738724379) (lf 50031738724379)) (node (lf 516153) (lf 1080963974583681078) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 1157555959272161348) (lf 8523604059) (lf 8523604059)) (node (lf 3391803) (lf 1125981278890655764) (lf 3391803) (lf 3391803))) (node (node (lf 26940786663461) (lf 7379454319987958022172) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614661) (lf 9298239993616737894484) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117024664621220008) (lf 693635708220506120) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 837759150552727568) (lf 9224263834251578359834) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 40133852274697) (lf 981877088682983464) (lf 1126010965704917030) (lf 40133852274697)) (node (lf 31339638579237) (lf 837761898123837480) (lf 31339638579237) (lf 31339638579237)) (node (lf 133605361361107) (lf 141296773922830) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775308983) (lf 9076437672385918910476) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 114908697059469) (lf 1135009371618508858) (lf 9076870068527682142312) (lf 114908697059469)) (node (lf 138001394393243) (lf 9150566939844758159404) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384969) (lf 141300800765988) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634616894) (lf 1071934784022020110) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85835946946058649289785356) (lf 7527046280379342618640) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105533) (lf 981886981804605498) (lf 2105533) (lf 2105533)) (node (lf 778273) (lf 1157555959674814538) (lf 778273) (lf 778273)) (node (lf 3359063) (lf 1098959680723894292) (lf 3359063) (lf 3359063))) (node (node (lf 3959808045) (lf 9297996768450533867548) (lf 3959808045) (lf 3959808045)) (node (lf 5235114059) (lf 1117024657439916144) (lf 5235114059) (lf 5235114059)) (node (lf 62129856700463) (lf 945840589646282760) (lf 62129856700463) (lf 62129856700463)) (node (lf 783715955561054232) (lf 134148203528228) (lf 783715955561054232) (lf 783715955561054232)))) (node (node (node (lf 41784394874893) (lf 1116987276527599660) (lf 909834881834975282) (lf 41784394874893)) (node (lf 134153036538004) (lf 9298140890235679752232) (lf 134153036538004) (lf 134153036538004)) (node (lf 119311307530389) (lf 81366276644884) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775554745) (lf 882782497342259212) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 117108257235077) (lf 1080976071694614604) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094009373) (lf 837765196658720814) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694811) (lf 141300532297766) (lf 67626072694811) (lf 67626072694811)) (node (lf 3383707) (lf 1098956382189010958) (lf 3383707) (lf 3383707))) (node (node (lf 10551960982613844549658) (lf 8043483061248158040088) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 5637734469) (lf 8855419050058031251528) (lf 5637734469) (lf 5637734469)) (node (lf 1925349) (lf 1126030759531855982) (lf 1925349) (lf 1925349)) (node (lf 3457393) (lf 891797393312612378) (lf 3457393) (lf 3457393))) (node (node (lf 11812577420) (lf 8043555122140730982430) (lf 11812577420) (lf 11812577420)) (node (lf 42336231399437) (lf 141297176444936) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507191877809) (lf 3355754504) (lf 132507191877809) (lf 132507191877809)) (node (lf 734173611149213724) (lf 909835981346619428) (lf 734173611149213724) (lf 734173611149213724)))) (node (node (node (lf 6346382602072256233604) (lf 837768497676632116) (lf 1126015363751493682) (lf 6346382602072256233604)) (node (lf 3825655849) (lf 8855247897879028072492) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151174) (lf 1157562553120800788) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827243499579) (lf 1107962482066243596) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14362787992) (lf 116559172321364) (lf 14362787992) (lf 14362787992)) (node (lf 4228341791) (lf 7822338320538517733428) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967331868826) (lf 141304022384678) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3473693) (lf 9076870019049658892302) (lf 3473693) (lf 3473693))) (node (node (lf 270353) (lf 1134990677437808664) (lf 270353) (lf 270353)) (node (lf 47834058006599) (lf 1080976069211586636) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 1044912086343319560) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539325) (lf 1125984577425555482) (lf 3539325) (lf 3539325))) (node (node (lf 130854635831471) (lf 7896044219945569435678) (lf 130854635831471) (lf 130854635831471)) (node (lf 52232104534087) (lf 127550328414216) (lf 52232104534087) (lf 52232104534087)) (node (lf 68727597867061) (lf 134148203626504) (lf 68727597867061) (lf 68727597867061)) (node (lf 1080953531236483100) (lf 1108016358136594468) (lf 1080953531236483100) (lf 1080953531236483100))))) (node (node (node (node (lf 107762072780933) (lf 89620801896478) (lf 909835981346619430) (lf 107762072780933)) (node (lf 11879686313) (lf 7822194198753371848744) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 1157540562351046668) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618382004) (lf 1099005860212703240) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 95668115988618) (lf 1135007172595253302) (lf 8781695123058330501190) (lf 95668115988618)) (node (lf 1531963) (lf 918828890439909420) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 8657354788) (lf 1777753) (lf 1777753)) (node (lf 140754468946164) (lf 693632410356760590) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 102815008792731) (lf 6862891436130552741904) (lf 102815008792731) (lf 102815008792731)) (node (lf 499769) (lf 8043681238323460374586) (lf 499769) (lf 499769)) (node (lf 6376054815) (lf 1157536168196784198) (lf 6376054815) (lf 6376054815)) (node (lf 3473729) (lf 909808493555662868) (lf 3473729) (lf 3473729))) (node (node (lf 57727649128487) (lf 8043555121041219354652) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906183) (lf 9298140915524447191126) (lf 128107668906183) (lf 128107668906183)) (node (lf 137454927306954) (lf 945837291111350280) (lf 137454927306954) (lf 137454927306954)) (node (lf 954852740864573456) (lf 9076743924857162055706) (lf 954852740864573456) (lf 954852740864573456)))) (node (node (node (lf 10403029131) (lf 92369916510248) (lf 1108000964973576230) (lf 10403029131)) (node (lf 64324987412517) (lf 8043681228427855724584) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970954113218) (lf 1157533965415399438) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136356019486902) (lf 666609714020384780) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 936836693155233932) (lf 109962102161480) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1126004373065261210) (lf 9298239971626505338924) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885013) (lf 141303216980004) (lf 16711885013) (lf 16711885013)) (node (lf 1056895) (lf 882783596853903374) (lf 1056895) (lf 1056895))) (node (node (lf 86322065875085) (lf 7379481334988652527632) (lf 86322065875085) (lf 86322065875085)) (node (lf 1450145) (lf 9298276008120105762874) (lf 1450145) (lf 1450145)) (node (lf 663585) (lf 1157552661676752978) (lf 663585) (lf 663585)) (node (lf 3391835) (lf 9002902902068126203924) (lf 3391835) (lf 3391835))) (node (node (lf 475182) (lf 8043735265026314502172) (lf 475182) (lf 475182)) (node (lf 120410282221707) (lf 88521021857818) (lf 120410282221707) (lf 120410282221707)) (node (lf 132507192090799) (lf 1125984577425457160) (lf 132507192090799) (lf 132507192090799)) (node (lf 837759151089598488) (lf 111055640870948) (lf 837759151089598488) (lf 837759151089598488)))) (node (node (node (lf 112710479093899) (lf 819750800632234030) (lf 909835981346619442) (lf 112710479093899)) (node (lf 65424767508531) (lf 1080956278002286632) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704738771141) (lf 141297176592404) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641238745) (lf 1044912086343516172) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 117110136348821) (lf 116559171977294) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685107373) (lf 1080959575597367342) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 141301337702438) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457297) (lf 9076680867865308987406) (lf 3457297) (lf 3457297))) (node (node (lf 12819095707) (lf 6346436649659320827928) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 1117002667207360584) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 1126035157578367094) (lf 1990891) (lf 1990891)) (node (lf 3408249) (lf 1071941381091786778) (lf 3408249) (lf 3408249))) (node (node (lf 1433647) (lf 8043564129339985739806) (lf 1433647) (lf 1433647)) (node (lf 5167947789) (lf 2550407176) (lf 5167947789) (lf 5167947789)) (node (lf 1153054011731607728) (lf 115454224154632) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 783715955829489692) (lf 1098987168514752548) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 7527046286980775231620) (lf 954862087988478004) (lf 7748524331441874059332) (lf 7527046286980775231620)) (node (lf 3825639449) (lf 7527109346167288709164) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 88521021112346) (lf 119311441748167) (lf 119311441748167)) (node (lf 138004481663163) (lf 1125976880844259340) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10330428900450345582600) (lf 117658683949142) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8523341879) (lf 9150666023434607001652) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 141301337702450) (lf 6241869901) (lf 6241869901)) (node (lf 3408159) (lf 693635709025861652) (lf 3408159) (lf 3408159))) (node (node (lf 1319057) (lf 6641539521041959993372) (lf 1319057) (lf 1319057)) (node (lf 47284235075655) (lf 1117010363385823310) (lf 47284235075655) (lf 47284235075655)) (node (lf 65978214719528) (lf 666610811518697480) (lf 65978214719528) (lf 65978214719528)) (node (lf 3441023) (lf 945840589646479386) (lf 3441023) (lf 3441023))) (node (node (lf 130854635823246) (lf 9297996769550045495326) (lf 130854635823246) (lf 130854635823246)) (node (lf 52232104534031) (lf 141303619682312) (lf 52232104534031) (lf 52232104534031)) (node (lf 65978550091828) (lf 945863679390810120) (lf 65978550091828) (lf 65978550091828)) (node (lf 756694358199435294) (lf 108856349179942) (lf 756694358199435294) (lf 756694358199435294))))) (node (node (node (node (lf 319503) (lf 810740302842593320) (lf 1098987168514752550) (lf 319503)) (node (lf 16174686377) (lf 8855256902879259574312) (lf 16174686377) (lf 16174686377)) (node (lf 1080978823225868432) (lf 1157560353560641548) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023543) (lf 1108016358136594440) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898509) (lf 918836589504331834) (lf 9224444002425929318470) (lf 44531361898509)) (node (lf 4228341811) (lf 8855392013067104190508) (lf 4228341811) (lf 4228341811)) (node (lf 5973401625) (lf 17247387684) (lf 5973401625) (lf 5973401625)) (node (lf 140754468896956) (lf 9076491716680959082510) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 837756402579759242) (lf 6198817656675055681552) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564861) (lf 102263037739066) (lf 1564861) (lf 1564861)) (node (lf 4649007398023202455582) (lf 1157552660871446598) (lf 4649007398023202455582) (lf 4649007398023202455582)) (node (lf 3375433) (lf 1098959680723795988) (lf 3375433) (lf 3375433))) (node (node (lf 89464347826477860678582280) (lf 819740902544556060) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 972891882211819716) (lf 1135024762298269782) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8389238829) (lf 1107966880112607240) (lf 8389238829) (lf 8389238829)) (node (lf 1116982327450206224) (lf 9224480007033692536858) (lf 1116982327450206224) (lf 1116982327450206224)))) (node (node (node (lf 13624369291) (lf 837764099630121004) (lf 1108013059601661990) (lf 13624369291)) (node (lf 93089501971846011145191444) (lf 9298077839840896450600) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 46734814781461) (lf 1071945231530573838) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440295513) (lf 693631310845132812) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1220629) (lf 1080973872671359048) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 1135001672554086444) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 137449758998564) (lf 16711884953) (lf 16711884953)) (node (lf 2105597) (lf 1044913185855160334) (lf 2105597) (lf 2105597))) (node (node (lf 846764701413228692) (lf 7822320286348798918672) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1614019) (lf 9150503904843137646664) (lf 1614019) (lf 1614019)) (node (lf 2105567) (lf 1157562557281550418) (lf 2105567) (lf 2105567)) (node (lf 3408225) (lf 9002956945263654748180) (lf 3408225) (lf 3408225))) (node (node (lf 4094009381) (lf 9298140883638609985564) (lf 4094009381) (lf 4094009381)) (node (lf 1053954476615417994) (lf 141303216980001) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16108085422) (lf 108856349065224) (lf 16108085422) (lf 16108085422)) (node (lf 89620398850072) (lf 137447141163044) (lf 89620398850072) (lf 89620398850072)))) (node (node (node (lf 112709673787525) (lf 95668451000366) (lf 1107994367903711282) (lf 112709673787525)) (node (lf 65424633258023) (lf 6862972516317008347180) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098997070630109380) (lf 909815645347594260) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854497302812360888) (lf 76969169698828) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 954862087250813060) (lf 136350381572174) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685058205) (lf 963865986225324078) (lf 12685058205) (lf 12685058205)) (node (lf 122610245001371) (lf 130849265991713) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408153) (lf 8781541969884674048014) (lf 3408153) (lf 3408153))) (node (node (lf 122608365592731) (lf 819738703521300504) (lf 122608365592731) (lf 122608365592731)) (node (lf 117111747289221) (lf 8855392030659290234956) (lf 117111747289221) (lf 117111747289221)) (node (lf 1597603) (lf 693631310173929480) (lf 1597603) (lf 1597603)) (node (lf 3506553) (lf 882790193923670042) (lf 3506553) (lf 3506553))) (node (node (lf 3154436111) (lf 8043591150937750011934) (lf 3154436111) (lf 3154436111)) (node (lf 114912724033677) (lf 10804936712) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846332147) (lf 135247849373704) (lf 16846332147) (lf 16846332147)) (node (lf 878304192388087836) (lf 1044946171204288548) (lf 878304192388087836) (lf 878304192388087836)))) (node (node (node (lf 3154255887) (lf 1116991674574110772) (lf 9224317900536851087428) (lf 3154255887)) (node (lf 8120639513) (lf 9150422824656682041388) (lf 8120639513) (lf 8120639513)) (node (lf 16577667287) (lf 909815645750247450) (lf 16577667287) (lf 16577667287)) (node (lf 1135045110511911098) (lf 9002902897670079692812) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 84628054252200188107194376) (lf 1117024659922944112) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325111) (lf 8855337975369133785142) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 141303753916466) (lf 8389369941) (lf 8389369941)) (node (lf 3522847) (lf 81367216193556) (lf 3522847) (lf 3522847))) (node (node (lf 3489988645) (lf 711654508266242076) (lf 3489988645) (lf 3489988645)) (node (lf 1646665) (lf 119855223881806) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 882783596853706760) (lf 136905372803273) (lf 136905372803273)) (node (lf 734170311808974864) (lf 8781532969282489057306) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 3288719377) (lf 8855355976573503766558) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929432590) (lf 1157503178955145228) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664576181) (lf 909835981346619400) (lf 139104664576181) (lf 139104664576181)) (node (lf 819744752982736926) (lf 130849266090022) (lf 819744752982736926) (lf 819744752982736926)))))) (node (node (node (node (node (lf 1335429) (lf 89620801503262) (lf 909834881834975270) (lf 1335429)) (node (lf 3288670225) (lf 8855419026968287068190) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 76968230133772) (lf 5436465169) (lf 5436465169)) (node (lf 136905641074869) (lf 1126008766681628680) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 5301985295) (lf 918834390481076278) (lf 7748542346939895201862) (lf 5301985295)) (node (lf 12416622761) (lf 9150485875051465343020) (lf 12416622761) (lf 12416622761)) (node (lf 14430134471) (lf 1157555956453589018) (lf 14430134471) (lf 14430134471)) (node (lf 68727732084797) (lf 8781695091172493295628) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1269787) (lf 136350381621368) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 1116992771199713334) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 1157540566109143108) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 1044916484390027284) (lf 3424565) (lf 3424565))) (node (node (lf 3691372583) (lf 9297870667660967264284) (lf 3691372583) (lf 3691372583)) (node (lf 57729259970569) (lf 136347898544206) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621449384) (lf 1071934784021839880) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 783715955024183312) (lf 8560181047596826542106) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 2751668233) (lf 92369916117032) (lf 1071967769371164710) (lf 2751668233)) (node (lf 3892740147) (lf 8855274917277769089064) (lf 3892740147) (lf 3892740147)) (node (lf 6040485971) (lf 693632416597884942) (lf 6040485971) (lf 6040485971)) (node (lf 69277286588502) (lf 639588116256112652) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 82209907429036952849072136) (lf 981891933633462330) (lf 9224480033421971603530) (lf 82209907429036952849072136)) (node (lf 67623924949019) (lf 9150548925446248644652) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973286937) (lf 108856349065249) (lf 5973286937) (lf 5973286937)) (node (lf 69826975227967) (lf 891790796242845710) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1286173) (lf 6641602564839673528336) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 8855419042361449857082) (lf 1548473) (lf 1548473)) (node (lf 778333) (lf 1157540566511796298) (lf 778333) (lf 778333)) (node (lf 3375445) (lf 909808493555761172) (lf 3375445) (lf 3375445))) (node (node (lf 15570763945) (lf 8043618171436002656284) (lf 15570763945) (lf 15570763945)) (node (lf 1663051) (lf 1117012562812010586) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 882790193923571720) (lf 1957999) (lf 1957999)) (node (lf 756694357796782104) (lf 115454224154660) (lf 756694357796782104) (lf 756694357796782104)))) (node (node (node (lf 42334217805837) (lf 963864889196724268) (lf 1108019656671526950) (lf 42334217805837)) (node (lf 134153036562613) (lf 9150548923247225389096) (lf 134153036562613) (lf 134153036562613)) (node (lf 102762974726248130400518164) (lf 1157560353694859278) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955257345633878072) (lf 9224065668171392303116) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 99516339658901) (lf 954875282128011340) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074925) (lf 8043618181331607306286) (lf 4094074925) (lf 4094074925)) (node (lf 52232909905995) (lf 107762944606246) (lf 52232909905995) (lf 52232909905995)) (node (lf 3482023) (lf 891790796242960398) (lf 3482023) (lf 3482023))) (node (node (lf 52231030431771) (lf 5829873772398985314328) (lf 52231030431771) (lf 52231030431771)) (node (lf 46734412161093) (lf 109959619133512) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105553) (lf 1157562558757945448) (lf 2105553) (lf 2105553)) (node (lf 3539297) (lf 84664945770522) (lf 3539297) (lf 3539297))) (node (node (lf 3020201997) (lf 8043537107742221467678) (lf 3020201997) (lf 3020201997)) (node (lf 5436448843) (lf 88520215609352) (lf 5436448843) (lf 5436448843)) (node (lf 111225898279995991730552880) (lf 134148203511816) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 1116982327987077144) (lf 1071964470836232228) (lf 1116982327987077144) (lf 1116982327987077144)))) (node (node (node (lf 112710479093893) (lf 1135002774548742190) (lf 1098989367538040882) (lf 112710479093893)) (node (lf 135252682408119) (lf 9297942734051098345516) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426915254355) (lf 1157555956050935828) (lf 65426915254355) (lf 65426915254355)) (node (lf 69827377979483) (lf 1044912086343532556) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14429905055) (lf 1080980469741125716) (lf 14429905055) (lf 14429905055)) (node (lf 1564735) (lf 1135002772065714222) (lf 1564735) (lf 1564735)) (node (lf 138003407790235) (lf 134151224066086) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375389) (lf 8781596013080202592270) (lf 3375389) (lf 3375389))) (node (node (lf 270367) (lf 8043681219631762702360) (lf 270367) (lf 270367)) (node (lf 8412670170696942895236) (lf 9298140910026889052236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134155989721284) (lf 891789696731021320) (lf 134155989721284) (lf 134155989721284)) (node (lf 3441021) (lf 1071941381091803162) (lf 3441021) (lf 3441021))) (node (node (lf 131403519221903) (lf 7527109338470707314718) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523139655) (lf 141300800765960) (lf 44535523139655) (lf 44535523139655)) (node (lf 1126035163149394130) (lf 115454224252936) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 963859940924637212) (lf 1071984262045827108) (lf 963859940924637212) (lf 963859940924637212))))) (node (node (node (node (lf 10000375941) (lf 1080953531370700830) (lf 1098986069003108390) (lf 10000375941)) (node (lf 11879702697) (lf 1080950780444147742) (lf 11879702697) (lf 11879702697)) (node (lf 7583965201) (lf 1157532865769537548) (lf 7583965201) (lf 7583965201)) (node (lf 134705544077493) (lf 1126010965704917000) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 86871083442314) (lf 981884785264377910) (lf 8781596043866528170054) (lf 86871083442314)) (node (lf 16711622825) (lf 8855355984270085161004) (lf 16711622825) (lf 16711622825)) (node (lf 16577716439) (lf 1157562553523453978) (lf 16577716439) (lf 16577716439)) (node (lf 8389566525) (lf 666610812726706190) (lf 8389566525) (lf 8389566525))) (node (node (lf 50031738740763) (lf 7379382255796850196496) (lf 50031738740763) (lf 50031738740763)) (node (lf 516145) (lf 9298276005921082507318) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 1157559257807093828) (lf 6376087583) (lf 6376087583)) (node (lf 3375425) (lf 81367216209940) (lf 3375425) (lf 3375425))) (node (node (lf 31338833174565) (lf 8043537106642709839900) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502125765) (lf 1080980467258097748) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846282987) (lf 81366276538376) (lf 16846282987) (lf 16846282987)) (node (lf 900809545336029200) (lf 9076707896060143026202) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 40134926016521) (lf 1080956280485314600) (lf 1044950569250865190) (lf 40134926016521)) (node (lf 33538661834789) (lf 7527172394363048755240) (lf 33538661834789) (lf 33538661834789)) (node (lf 981902380739748034) (lf 88520215805966) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136356019716310) (lf 9224011624975863758860) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 114910844559503) (lf 102265521160250) (lf 9224471046013926146158) (lf 114910844559503)) (node (lf 138001528610971) (lf 9298140892434703007788) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885015) (lf 141301337702436) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186097745982) (lf 1098956382188896270) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 85837127663781805736280084) (lf 7822194185559232315408) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515697) (lf 9150666026733141884986) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 1157559258209747018) (lf 761945) (lf 761945)) (node (lf 3424599) (lf 1125981278890770452) (lf 3424599) (lf 3424599))) (node (node (lf 3892690988) (lf 837755301054070812) (lf 3892690988) (lf 3892690988)) (node (lf 6040420427) (lf 1135039055949430896) (lf 6040420427) (lf 6040420427)) (node (lf 69826438094895) (lf 1044919782924828680) (lf 69826438094895) (lf 69826438094895)) (node (lf 878297595049787416) (lf 135247849373732) (lf 878297595049787416) (lf 878297595049787416)))) (node (node (node (lf 95117487743115) (lf 1135001675037114412) (lf 1044942872669356082) (lf 95117487743115)) (node (lf 1098981675520925844) (lf 981877086199955496) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704470319301) (lf 88520618442772) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775456473) (lf 891789696731217932) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 117110136316053) (lf 1117004868713644108) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107757) (lf 900815588220796974) (lf 8389107757) (lf 8389107757)) (node (lf 67626072629275) (lf 111061479538726) (lf 67626072629275) (lf 67626072629275)) (node (lf 3375377) (lf 7305793436785970806798) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572614550798350) (lf 6862900447727854010392) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5637767237) (lf 9298239987019668127816) (lf 5637767237) (lf 5637767237)) (node (lf 1990885) (lf 1157562559160598638) (lf 1990885) (lf 1990885)) (node (lf 3482023) (lf 909811792090529818) (lf 3482023) (lf 3482023))) (node (node (lf 103365905588364) (lf 774706005782396958) (lf 103365905588364) (lf 103365905588364)) (node (lf 6241755211) (lf 88521021014024) (lf 6241755211) (lf 6241755211)) (node (lf 132506789224625) (lf 107756703236104) (lf 132506789224625) (lf 132506789224625)) (node (lf 878288799225069596) (lf 945864778902454308) (lf 878288799225069596) (lf 878288799225069596)))) (node (node (node (lf 7526974222789667537028) (lf 900818892459933748) (lf 1099005860212703282) (lf 7526974222789667537028)) (node (lf 3825655833) (lf 9150395803058917769260) (lf 3825655833) (lf 3825655833)) (node (lf 12617996333166656897094) (lf 84664811528218) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 68177976049722) (lf 1125976880844161036) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 14362787998) (lf 1080981569252753494) (lf 14362787998) (lf 14362787998)) (node (lf 8523341883) (lf 8855392017465150701620) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967331803290) (lf 141300398063666) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3490077) (lf 9224443971639603740686) (lf 3490077) (lf 3490077))) (node (node (lf 1319071) (lf 6198817663272125448220) (lf 1319071) (lf 1319071)) (node (lf 5302198343) (lf 9298276018015710412876) (lf 5302198343) (lf 5302198343)) (node (lf 62129453998121) (lf 1071933684510195720) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359103) (lf 882790193923768346) (lf 3359103) (lf 3359103))) (node (node (lf 130853696299150) (lf 8043618172535514284062) (lf 130853696299150) (lf 130853696299150)) (node (lf 61028197556295) (lf 127554154201096) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528305913909) (lf 135247849472008) (lf 66528305913909) (lf 66528305913909)) (node (lf 1116982328255512604) (lf 1126030756914511908) (lf 1116982328255512604) (lf 1116982328255512604))))) (node (node (node (node (lf 122889) (lf 774711505823563816) (lf 945864778902454310) (lf 122889)) (node (lf 11879686289) (lf 8855211866882985787432) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 1157552656979132428) (lf 16174948553) (lf 16174948553)) (node (lf 9150688575524852891828) (lf 1108013059601661960) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1187857) (lf 100066497904694) (lf 9076843028238220197958) (lf 1187857)) (node (lf 4094124083) (lf 1080958476085739564) (lf 4094124083) (lf 4094124083)) (node (lf 5973401685) (lf 17247289380) (lf 5973401685) (lf 5973401685)) (node (lf 1153060609606975676) (lf 693632410490978318) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 120407194837147) (lf 7379400270195359711248) (lf 120407194837147) (lf 120407194837147)) (node (lf 466993) (lf 981886979388588090) (lf 466993) (lf 466993)) (node (lf 8523604047) (lf 945864784204152902) (lf 8523604047) (lf 8523604047)) (node (lf 3506497) (lf 945837291111497748) (lf 3506497) (lf 3506497))) (node (node (lf 57727112241161) (lf 774704906270769180) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035269) (lf 981902374967394390) (lf 128107132035269) (lf 128107132035269)) (node (lf 8389533773) (lf 1044916484389896200) (lf 8389533773) (lf 8389533773)) (node (lf 963859940119330832) (lf 9224317877447106904090) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 13624254603) (lf 783720904101576748) (lf 1126015363751493670) (lf 13624254603)) (node (lf 64324987412501) (lf 8855337967672552390696) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 1157536164438687758) (lf 1744981) (lf 1744981)) (node (lf 135805928128694) (lf 8781316788803793485836) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 7674638256168252850316) (lf 954873083104755784) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004373065261210) (lf 1080958477025542188) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368537) (lf 134151224066084) (lf 14564368537) (lf 14564368537)) (node (lf 1056893) (lf 891790796242862094) (lf 1056893) (lf 1056893))) (node (node (lf 103914386186389) (lf 819734305474789392) (lf 103914386186389) (lf 103914386186389)) (node (lf 2105521) (lf 1116994970625966138) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 1157555960211685458) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490139) (lf 7748542319452104507412) (lf 3490139) (lf 3490139))) (node (node (lf 1417261) (lf 8855401011470265925660) (lf 1417261) (lf 1417261)) (node (lf 129206375243915) (lf 141300398063649) (lf 129206375243915) (lf 129206375243915)) (node (lf 16108085482) (lf 2550431752) (lf 16108085482) (lf 16108085482)) (node (lf 878304192119652376) (lf 115454224252964) (lf 878304192119652376) (lf 878304192119652376)))) (node (node (node (lf 112711552835723) (lf 837765199141748782) (lf 1044943972181000242) (lf 112711552835723)) (node (lf 65424767508519) (lf 9298275998224501112872) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311307415701) (lf 882794047583322132) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905641238713) (lf 1071933684510392332) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 810733705035423876) (lf 117658683621454) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12685107357) (lf 1116988373153202222) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356819) (lf 127550328455201) (lf 138003676356819) (lf 138003676356819)) (node (lf 3490065) (lf 9224254820455253835790) (lf 3490065) (lf 3490065))) (node (node (lf 14966579355) (lf 7822176175558769311768) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 1135017065716875336) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 1157562559697469558) (lf 1925315) (lf 1925315)) (node (lf 3424633) (lf 1098962979258662938) (lf 3424633) (lf 3424633))) (node (node (lf 3288719399) (lf 8855220868584682405918) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082885) (lf 10804838408) (lf 114912724082885) (lf 114912724082885)) (node (lf 9445818464106941382832) (lf 127550328455176) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 810737553593761820) (lf 1107994367903711268) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 7527046286980976582788) (lf 963869287243235380) (lf 8781541999571487998020) (lf 7527046286980976582788)) (node (lf 8120639541) (lf 837764093925867564) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 141297579343898) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135045111048913114) (lf 7748515293456293724172) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 10330573015638421438472) (lf 1080983768276009050) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 4228243487) (lf 1080962875072053300) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 141302814277682) (lf 8389369947) (lf 8389369947)) (node (lf 3440927) (lf 693635709831168020) (lf 3440927) (lf 3440927))) (node (node (lf 29140078370853) (lf 6862900449926877265948) (lf 29140078370853) (lf 29140078370853)) (node (lf 117661167575234) (lf 117656200593486) (lf 117661167575234) (lf 117661167575234)) (node (lf 61579698176040) (lf 78067741605896) (lf 61579698176040) (lf 61579698176040)) (node (lf 3473791) (lf 1098962979258777626) (lf 3473791) (lf 3473791))) (node (node (lf 1450033) (lf 837756400565698590) (lf 1450033) (lf 1450033)) (node (lf 61028197556239) (lf 141303753916424) (lf 61028197556239) (lf 61028197556239)) (node (lf 68177573347380) (lf 1044942872669356040) (lf 68177573347380) (lf 68177573347380)) (node (lf 774708756708950046) (lf 111055640870950) (lf 774708756708950046) (lf 774708756708950046))))) (node (node (node (node (lf 581647) (lf 819747502097350696) (lf 1107994367903711270) (lf 581647)) (node (lf 16174686353) (lf 9150404808059149271080) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 1157562552583929868) (lf 1728595) (lf 1728595)) (node (lf 69827109511255) (lf 1126030756914511880) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 26939175854089) (lf 102265520767034) (lf 9224480031222948347974) (lf 26939175854089)) (node (lf 4228341787) (lf 9150539918246993887276) (lf 4228341787) (lf 4228341787)) (node (lf 5973385289) (lf 107756703219745) (lf 5973385289) (lf 5973385289)) (node (lf 69827243729007) (lf 9224065669270903930894) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 981871590655615114) (lf 6862900443329807499280) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564857) (lf 8043735281518988918842) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 1157555959406379078) (lf 14967070935) (lf 14967070935)) (node (lf 3457353) (lf 1107966880112754708) (lf 3457353) (lf 3457353))) (node (node (lf 89464347826477860678565896) (lf 7379535384781250838556) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1044949476249747652) (lf 9150666044325327929434) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8322416716) (lf 1125981278890524680) (lf 8322416716) (lf 8322416716)) (node (lf 1134996725959720976) (lf 3355754532) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 1155085) (lf 900814494413422636) (lf 1126027458379579430) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 1080956277062484008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158293) (lf 1071934785297694734) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440295481) (lf 693631310979350540) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 29139004497941) (lf 1117002669690388552) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124085) (lf 7896026214343152943150) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 141304022384676) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 1071934784022036494) (lf 2105593) (lf 2105593))) (node (node (lf 846764701413228684) (lf 8043681215233716191248) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1630403) (lf 9298077857433082495048) (lf 1630403) (lf 1630403)) (node (lf 1826977) (lf 1157555961688080488) (lf 1826977) (lf 1826977)) (node (lf 3440993) (lf 9224317874148572020756) (lf 3440993) (lf 3440993))) (node (node (lf 3020201997) (lf 981870489130188828) (lf 3020201997) (lf 3020201997)) (node (lf 8634058123378647646346) (lf 141303619682337) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040935598) (lf 111055640756232) (lf 16040935598) (lf 16040935598)) (node (lf 954852741401444376) (lf 891820483057057828) (lf 954852741401444376) (lf 954852741401444376)))) (node (node (node (lf 95118293082253) (lf 954858789453594670) (lf 1126008766681628722) (lf 95118293082253)) (node (lf 65425170161703) (lf 7527055302971760164908) (lf 65425170161703) (lf 65425170161703)) (node (lf 972894631594852500) (lf 1157536164841340948) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445854497302812229816) (lf 882782497342275596) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 954862087519248516) (lf 138549404860494) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16980091061) (lf 9150666020136072118318) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356763) (lf 130852689133606) (lf 138003676356763) (lf 138003676356763)) (node (lf 3424537) (lf 9076689875064563744782) (lf 3424537) (lf 3424537))) (node (node (lf 12819095695) (lf 7379535382582227583000) (lf 12819095695) (lf 12819095695)) (node (lf 125907840311429) (lf 9150539935839179931724) (lf 125907840311429) (lf 125907840311429)) (node (lf 1089999767986520226) (lf 76968229961736) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3539321) (lf 891797393312628762) (lf 3539321) (lf 3539321))) (node (node (lf 7449468967) (lf 6863008537417445982238) (lf 7449468967) (lf 7449468967)) (node (lf 114362968260804) (lf 107762944606216) (lf 114362968260804) (lf 114362968260804)) (node (lf 16443662547) (lf 137447141064712) (lf 16443662547) (lf 16443662547)) (node (lf 900809546141335580) (lf 1071967769371164708) (lf 900809546141335580) (lf 900809546141335580)))) (node (node (node (lf 25840603766799) (lf 1135006073083625524) (lf 8781695121958818873412) (lf 25840603766799)) (node (lf 12416639157) (lf 9297996777246626889772) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 1157536165243994138) (lf 122609976631495) (lf 122609976631495)) (node (lf 9298289549712696230074) (lf 9076689873965052117004) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416393365) (lf 1135039058432458864) (lf 12416393365) (lf 12416393365)) (node (lf 12819325103) (lf 9150485880549023481910) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 141304022384690) (lf 6241820701) (lf 6241820701)) (node (lf 3424553) (lf 882786895388770324) (lf 3424553) (lf 3424553))) (node (node (lf 3490021413) (lf 7822131141761518780444) (lf 3490021413) (lf 3490021413)) (node (lf 48933166964805) (lf 1117024657037197390) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803241) (lf 891790796242665480) (lf 136905372803241) (lf 136905372803241)) (node (lf 734172510832263184) (lf 9076680874462378754074) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 7583703087) (lf 981871586225799198) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 666609719321985036) (lf 1712209) (lf 1712209)) (node (lf 139104933028069) (lf 1044943972181000200) (lf 139104933028069) (lf 139104933028069)) (node (lf 837759151492251678) (lf 134148203626534) (lf 837759151492251678) (lf 837759151492251678)))))) (node (node (node (node (node (lf 1335435) (lf 954852741804097566) (lf 945863679390810150) (lf 1335435)) (node (lf 7583703081) (lf 9150566932148176764958) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 141296639705100) (lf 5436448841) (lf 5436448841)) (node (lf 139104664461525) (lf 1044946171204288520) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 43433863667727) (lf 100066497511478) (lf 8560199086184591867974) (lf 43433863667727)) (node (lf 12416622745) (lf 918828887218683948) (lf 12416622745) (lf 12416622745)) (node (lf 16577650899) (lf 1157559254988521498) (lf 16577650899) (lf 16577650899)) (node (lf 8389615709) (lf 9076842996352382992396) (lf 8389615709) (lf 8389615709))) (node (node (lf 32437673631771) (lf 138549404876924) (lf 32437673631771) (lf 32437673631771)) (node (lf 860289795624386718) (lf 954863185017077814) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6376087639) (lf 1044942876494856260) (lf 6376087639) (lf 6376087639)) (node (lf 3359031) (lf 1071938082556903444) (lf 3359031) (lf 3359031))) (node (node (lf 29689901285415) (lf 711654511487467548) (lf 29689901285415) (lf 29689901285415)) (node (lf 99135754527527676485877828) (lf 138546921832526) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992018976014504) (lf 1098956382188716040) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 810737552788455440) (lf 9002902905366661087258) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 4899282953) (lf 954855490918711336) (lf 1098989367538040870) (lf 4899282953)) (node (lf 3892756531) (lf 9150422822457658785832) (lf 3892756531) (lf 3892756531)) (node (lf 6040502355) (lf 1157509776159227918) (lf 6040502355) (lf 6040502355)) (node (lf 65978684325942) (lf 8781289767206029213708) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 82209907429036952849055752) (lf 1080966176089964602) (lf 9003056058540317540434) (lf 82209907429036952849055752)) (node (lf 8254873627) (lf 9298122878036193493036) (lf 8254873627) (lf 8254873627)) (node (lf 8120901657) (lf 108860308766756) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634747998) (lf 909805195020763150) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 15944730714125) (lf 6862963493724590800912) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548465) (lf 9150566947541339553850) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 1044946175029739594) (lf 778329) (lf 778329)) (node (lf 3391829) (lf 945837291111596052) (lf 3391829) (lf 3391829))) (node (node (lf 127555698294953) (lf 8855274910680699322396) (lf 127555698294953) (lf 127555698294953)) (node (lf 50033081294923) (lf 1135026961321525338) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574799) (lf 891797393312530440) (lf 69826572574799) (lf 69826572574799)) (node (lf 774708756306296856) (lf 127550328455204) (lf 774708756306296856) (lf 774708756306296856)))) (node (node (node (lf 24191134990349) (lf 981879287706239020) (lf 1126034055449444390) (lf 24191134990349)) (node (lf 1098981675520925844) (lf 8855419032465845207080) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 119311307530437) (lf 1157562552718147598) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775554793) (lf 76968364376076) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 117108525703317) (lf 963882481382768716) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074909) (lf 8855274920576303972398) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694859) (lf 141300398063654) (lf 67626072694859) (lf 67626072694859)) (node (lf 3514795) (lf 909805195020877838) (lf 3514795) (lf 3514795))) (node (node (lf 10551816850933027127310) (lf 6862891440528599253016) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 46184589230149) (lf 8855401035659521736776) (lf 46184589230149) (lf 46184589230149)) (node (lf 1712289) (lf 1157559260625666158) (lf 1712289) (lf 1712289)) (node (lf 3375473) (lf 84665751076890) (lf 3375473) (lf 3375473))) (node (node (lf 103365905588364) (lf 6420241643651337650206) (lf 103365905588364) (lf 103365905588364)) (node (lf 51132458688581) (lf 141296773742600) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507192074449) (lf 135247849357320) (lf 132507192074449) (lf 132507192074449)) (node (lf 1134996726496591896) (lf 1098986069003108388) (lf 1134996726496591896) (lf 1134996726496591896)))) (node (node (node (lf 112711552835717) (lf 95668451393582) (lf 1126010965704917042) (lf 112711552835717)) (node (lf 1515577) (lf 783720901618548780) (lf 1515577) (lf 1515577)) (node (lf 65427317907539) (lf 1098966829697499156) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827377979451) (lf 1071933684510408716) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12215107736) (lf 1117009266760155220) (lf 12215107736) (lf 12215107736)) (node (lf 4228341815) (lf 819754096684089396) (lf 4228341815) (lf 4228341815)) (node (lf 1126021967331868874) (lf 141303619682342) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3391773) (lf 8781695092272004923406) (lf 3391773) (lf 3391773))) (node (node (lf 270365) (lf 9298059816646293913624) (lf 270365) (lf 270365)) (node (lf 8412670172895966150788) (lf 9150666036628746534988) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 909804095508938760) (lf 1908841) (lf 1908841)) (node (lf 3473789) (lf 1098962979258679322) (lf 3473789) (lf 3473789))) (node (node (lf 131404458745999) (lf 837756397344473118) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028331806795) (lf 115459526115336) (lf 61028331806795) (lf 61028331806795)) (node (lf 2007157) (lf 127550328553480) (lf 2007157) (lf 2007157)) (node (lf 981874339434151964) (lf 1108013059601661988) (lf 981874339434151964) (lf 981874339434151964))))) (node (node (node (node (lf 13221601413) (lf 1116982328389730334) (lf 1107993268392067110) (lf 13221601413)) (node (lf 11879702673) (lf 1134993975972691998) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 1157533965281181708) (lf 14027432137) (lf 14027432137)) (node (lf 9298276040563618513108) (lf 1044950569250865160) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 95667176464522) (lf 1080963977066709046) (lf 9076743949046417866822) (lf 95667176464522)) (node (lf 16711622809) (lf 9150503889449974857772) (lf 16711622809) (lf 16711622809)) (node (lf 16577650887) (lf 2550431777) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792889672658288700) (lf 8781316789903305113614) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 49481915793435) (lf 5829873768000938803216) (lf 49481915793435) (lf 49481915793435)) (node (lf 516129) (lf 1116992771602710582) (lf 516129) (lf 516129)) (node (lf 6376054863) (lf 1157560357318737988) (lf 6376054863) (lf 6376054863)) (node (lf 3408193) (lf 882786895388786708) (lf 3408193) (lf 3408193))) (node (node (lf 22542605918217) (lf 7379472334386467536924) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 1135023662786642004) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 81366410756104) (lf 16040943819) (lf 16040943819)) (node (lf 918823943845543952) (lf 9224281848650087874586) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 40134926082057) (lf 1116985077504344104) (lf 1071972167417741350) (lf 40134926082057)) (node (lf 64325524299827) (lf 900812289685913640) (lf 64325524299827) (lf 64325524299827)) (node (lf 1089988771796639938) (lf 141296773939214) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 136356019716278) (lf 666609713080860684) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 114910844559501) (lf 918844286085726280) (lf 9224480053213180903534) (lf 114910844559501)) (node (lf 104466222637210) (lf 981879285223211052) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384921) (lf 127550328438817) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711701987074490430) (lf 1125977980355772430) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 85837127663781805736280076) (lf 8043555114444149587984) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515681) (lf 9298239979323086733370) (lf 1515681) (lf 1515681)) (node (lf 1056857) (lf 1157560357721391178) (lf 1056857) (lf 1056857)) (node (lf 3473751) (lf 9224254823753788719124) (lf 3473751) (lf 3473751))) (node (node (lf 376876) (lf 8043681221830785957916) (lf 376876) (lf 376876)) (node (lf 6040436811) (lf 1135043453995942008) (lf 6040436811) (lf 6040436811)) (node (lf 69276749652014) (lf 1098962979258581000) (lf 69276749652014) (lf 69276749652014)) (node (lf 810737553325326360) (lf 137447141064740) (lf 810737553325326360) (lf 810737553325326360)))) (node (node (node (lf 112709673787531) (lf 94568939765804) (lf 1071964470836232242) (lf 112709673787531)) (node (lf 1499191) (lf 9150666016837537234984) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 81366410862612) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775456441) (lf 909804095509135372) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 99516339626117) (lf 1135019267223158860) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389107741) (lf 8855337970971087274030) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357961242) (lf 141300800765990) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3408145) (lf 7453367389375915655182) (lf 3408145) (lf 3408145))) (node (node (lf 10551960982613844549646) (lf 7379409281792660979736) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 117111747322053) (lf 1080973870188331080) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 1157560360539963508) (lf 1876163) (lf 1876163)) (node (lf 3506545) (lf 945840589646364698) (lf 3506545) (lf 3506545))) (node (node (lf 12617883788) (lf 6862972508620426952734) (lf 12617883788) (lf 12617883788)) (node (lf 5167996941) (lf 2416189448) (lf 5167996941) (lf 5167996941)) (node (lf 1153054011731804368) (lf 108856349081608) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 756694358065217564) (lf 1044943972181000228) (lf 756694358065217564) (lf 756694358065217564)))) (node (node (node (lf 7527046280383705464964) (lf 918833290969448500) (lf 1108019656671526962) (lf 7527046280383705464964)) (node (lf 8120639543) (lf 7527091331768779194412) (lf 8120639543) (lf 8120639543)) (node (lf 12618104422856315822162) (lf 88521021095962) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69277487677498) (lf 891789696731332620) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 1253401) (lf 1117010366271782998) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 9298113875234985246772) (lf 4228309039) (lf 4228309039)) (node (lf 1126020317460381850) (lf 108856349179937) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522845) (lf 9076897040647423164430) (lf 3522845) (lf 3522845))) (node (node (lf 1319069) (lf 6346391615862070296604) (lf 1319069) (lf 1319069)) (node (lf 5839069255) (lf 1135019264740130892) (lf 5839069255) (lf 5839069255)) (node (lf 66527500509225) (lf 1098955282677071880) (lf 66527500509225) (lf 66527500509225)) (node (lf 3383707) (lf 891797393312727066) (lf 3383707) (lf 3383707))) (node (node (lf 1071961176731410574) (lf 8855274911780210950174) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 43435743043599) (lf 141302814277640) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727329169461) (lf 137447141163016) (lf 68727329169461) (lf 68727329169461)) (node (lf 1134996726765027356) (lf 1126034055449444388) (lf 1134996726765027356) (lf 1134996726765027356))))) (node (node (node (node (lf 319497) (lf 783718705078321192) (lf 1044943972181000230) (lf 319497)) (node (lf 16174686381) (lf 9297933724652820332584) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 1157555955514064908) (lf 14027399313) (lf 14027399313)) (node (lf 9298262528114529304756) (lf 1126027458379579400) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9346855575561) (lf 107214598553654) (lf 9003083073541012045894) (lf 9346855575561)) (node (lf 67624059232307) (lf 1135001672419491884) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973401673) (lf 3355738145) (lf 5973401673) (lf 5973401673)) (node (lf 1153060609606975676) (lf 7231817309306648477710) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 120409073885339) (lf 7822122127965194256400) (lf 120409073885339) (lf 120409073885339)) (node (lf 401441) (lf 1080966172667134010) (lf 401441) (lf 401441)) (node (lf 6375989279) (lf 1157540566243360838) (lf 6375989279) (lf 6375989279)) (node (lf 3522881) (lf 1044916484390043668) (lf 3522881) (lf 3522881))) (node (node (lf 57727112224777) (lf 6862999529118679597084) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 9150666042126304673878) (lf 128107668906181) (lf 128107668906181)) (node (lf 8389533741) (lf 1071938082556772360) (lf 8389533741) (lf 8389533741)) (node (lf 981874338628845584) (lf 9076870025646728658970) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 10403045515) (lf 810742501865848876) (lf 1071984262045827110) (lf 10403045515)) (node (lf 31339638464533) (lf 900812292907139112) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369429) (lf 1044923633766301710) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 9002677717688710758412) (lf 2039929) (lf 2039929))) (node (node (lf 936845490254913678) (lf 963880282359513160) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 137451571470490) (lf 9298276000423524368428) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711885001) (lf 141303619682340) (lf 16711885001) (lf 16711885001)) (node (lf 1056889) (lf 909805195020779534) (lf 1056889) (lf 1056889))) (node (node (lf 103914386186381) (lf 8043618164838932889616) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105505) (lf 1135009369135480890) (lf 2105505) (lf 2105505)) (node (lf 1827033) (lf 1157559258746617938) (lf 1827033) (lf 1827033)) (node (lf 3539291) (lf 8781559987581718446100) (lf 3539291) (lf 3539291))) (node (node (lf 3288703013) (lf 8855419025868775440412) (lf 3288703013) (lf 3288703013)) (node (lf 1053962173263995074) (lf 141300800765985) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131957436268718) (lf 3355738120) (lf 131957436268718) (lf 131957436268718)) (node (lf 900809545872900120) (lf 127550328553508) (lf 900809545872900120) (lf 900809545872900120)))) (node (node (node (lf 86321394720901) (lf 900815593925050414) (lf 1071965570347876402) (lf 86321394720901)) (node (lf 34638307680295) (lf 1116985075021316136) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771093) (lf 1157532866306408468) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641107641) (lf 1107962482066227212) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 954848893111279748) (lf 119857706909774) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16980091067) (lf 1135002771931119662) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066907) (lf 127554154201126) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522833) (lf 7453376396575170412558) (lf 3522833) (lf 3522833))) (node (node (lf 105014032031887) (lf 7527046284777389129752) (lf 105014032031887) (lf 105014032031887)) (node (lf 125907571875973) (lf 1080976068271784012) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925283) (lf 639588113840177160) (lf 1925283) (lf 1925283)) (node (lf 3449251) (lf 1125984577425539098) (lf 3449251) (lf 3449251))) (node (node (lf 3288719375) (lf 783713205037154334) (lf 3288719375) (lf 3288719375)) (node (lf 114912724082829) (lf 8657354760) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153054011328954544) (lf 130849265991688) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 819744752848519196) (lf 1126008766681628708) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 1171471) (lf 981883685752750132) (lf 9076689904751377694788) (lf 1171471)) (node (lf 3825541145) (lf 8043618180232095678508) (lf 3825541145) (lf 3825541145)) (node (lf 14564384979) (lf 882794047985975322) (lf 14564384979) (lf 14564384979)) (node (lf 1135045111048913082) (lf 9076680866765797359628) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 10330573028833030774804) (lf 1135026963804553306) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8523341871) (lf 1135006070600597556) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 141303216980018) (lf 6241869853) (lf 6241869853)) (node (lf 3473695) (lf 9002704743684521541652) (lf 3473695) (lf 3473695))) (node (node (lf 28590255439909) (lf 7379409283991684235292) (lf 28590255439909) (lf 28590255439909)) (node (lf 13423403202) (lf 1080983764853276750) (lf 13423403202) (lf 13423403202)) (node (lf 136905372803301) (lf 78067875823624) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506559) (lf 1107970178647736346) (lf 3506559) (lf 3506559))) (node (node (lf 3288719405) (lf 900806792127774750) (lf 3288719405) (lf 3288719405)) (node (lf 61028197523471) (lf 137449758998536) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104933028083) (lf 1071964470836232200) (lf 139104933028083) (lf 139104933028083)) (node (lf 783715955963707422) (lf 115454224252966) (lf 783715955963707422) (lf 783715955963707422))))) (node (node (node (node (lf 581671) (lf 837761900606865448) (lf 1126008766681628710) (lf 581671)) (node (lf 8855234388183685070992) (lf 819747499614322728) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 50033618231379) (lf 725160913396727822) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511223) (lf 5682236762817187397644) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 44531361898505) (lf 954865386523361338) (lf 9076743951245441122378) (lf 44531361898505)) (node (lf 8254906427) (lf 9298113870836938735660) (lf 8254906427) (lf 8254906427)) (node (lf 8120901717) (lf 107762944606244) (lf 8120901717) (lf 8120901717)) (node (lf 69827243728991) (lf 78067876003854) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 981886983952629915) (lf 7379409277394614468624) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564849) (lf 8043744288718243676218) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 1157559257941311558) (lf 14967070879) (lf 14967070879)) (node (lf 3359055) (lf 1125981278890672148) (lf 3359055) (lf 3359055))) (node (node (lf 12349472937) (lf 7527109337371195686940) (lf 12349472937) (lf 12349472937)) (node (lf 1044953874296258756) (lf 9298239996915272777818) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8322416684) (lf 84664811470856) (lf 8322416684) (lf 8322416684)) (node (lf 89619862372368) (lf 107756703236132) (lf 89619862372368) (lf 89619862372368)))) (node (node (node (lf 24740957921293) (lf 918828892922937388) (lf 1099009158747635750) (lf 24740957921293)) (node (lf 93091568025198314593222676) (lf 1116985074618318888) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327672045637) (lf 1157555955648282638) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077785) (lf 693631311784656908) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 46731190542357) (lf 1135017068199903304) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124077) (lf 9150404811357684154414) (lf 4094124077) (lf 4094124077)) (node (lf 51133398278219) (lf 10804936742) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105585) (lf 1098956382188912654) (lf 2105585) (lf 2105585))) (node (node (lf 846764701413179532) (lf 900799098767605776) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1663171) (lf 1080973869248528456) (lf 1663171) (lf 1663171)) (node (lf 1777873) (lf 1157559260223012968) (lf 1777873) (lf 1777873)) (node (lf 3473761) (lf 9003056024455457079316) (lf 3473761) (lf 3473761))) (node (node (lf 368677) (lf 1080949680932519964) (lf 368677) (lf 368677)) (node (lf 1053962173196812426) (lf 88520081375240) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974385) (lf 115454224138248) (lf 1974385) (lf 1974385)) (node (lf 963859940656201752) (lf 909834881834975268) (lf 963859940656201752) (lf 963859940656201752)))) (node (node (node (lf 112710479126669) (lf 963865988708352046) (lf 945866977925742642) (lf 112710479126669)) (node (lf 11437512784544570728486) (lf 783720898397323308) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1098997070630109332) (lf 945844442366623764) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445854497302006923448) (lf 891789696731234316) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12282224793) (lf 10939777102) (lf 12282224793) (lf 12282224793)) (node (lf 12684992669) (lf 9298239972726016966702) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855819) (lf 130850541649958) (lf 138003407855819) (lf 138003407855819)) (node (lf 3473689) (lf 9224263827654508593166) (lf 3473689) (lf 3473689))) (node (node (lf 14966579343) (lf 8043618169236979400728) (lf 14966579343) (lf 14966579343)) (node (lf 8412670172896167502018) (lf 9298113888429124780108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 76968364179464) (lf 16443580645) (lf 16443580645)) (node (lf 3375485) (lf 909811792090546202) (lf 3375485) (lf 3375485))) (node (node (lf 7449600047) (lf 8043600158137004769310) (lf 7449600047) (lf 7449600047)) (node (lf 936861435992506508) (lf 141300398063624) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16846348531) (lf 107756703334408) (lf 16846348531) (lf 16846348531)) (node (lf 918823944650850332) (lf 1126010965704917028) (lf 918823944650850332) (lf 918823944650850332)))) (node (node (node (lf 43432789811215) (lf 98966986276916) (lf 9076843027138708570180) (lf 43432789811215)) (node (lf 12416639145) (lf 837764097147093036) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 1157540563290570778) (lf 135804653068499) (lf 135804653068499)) (node (lf 1130536563082215610) (lf 9224263826554996965388) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 14563877013) (lf 131952335110256) (lf 14563877013) (lf 14563877013)) (node (lf 12819325087) (lf 900819989488533558) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 891820489163980868) (lf 8389369933) (lf 8389369933)) (node (lf 3522857) (lf 891794094777729044) (lf 3522857) (lf 3522857))) (node (node (lf 30239724216359) (lf 8043492070646436053020) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 1135039055815114830) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789159081) (lf 909805195020582920) (lf 132506789159081) (lf 132506789159081)) (node (lf 734173610343907344) (lf 9224254827052323602458) (lf 734173610343907344) (lf 734173610343907344))) (node (node (lf 3288703017) (lf 1080950779504345118) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 1157506477490077708) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028053) (lf 1071965570347876360) (lf 139104933028053) (lf 139104933028053)) (node (lf 878304192522305566) (lf 135247849472038) (lf 878304192522305566) (lf 878304192522305566)))))) (node (node (node (node (node (lf 1597579) (lf 963859941058854942) (lf 1044942872669356070) (lf 1597579)) (node (lf 7583703057) (lf 9298140884738121613342) (lf 7583703057) (lf 7583703057)) (node (lf 7583965257) (lf 88520081588236) (lf 7583965257) (lf 7583965257)) (node (lf 139104664461493) (lf 1071967769371164680) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 96217938927759) (lf 954863187500105782) (lf 9076707920249398837318) (lf 96217938927759)) (node (lf 16711622837) (lf 7896125292435443646508) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068487) (lf 1157560354500165658) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389615677) (lf 9076870017950147264524) (lf 8389615677) (lf 8389615677))) (node (node (lf 50029859676187) (lf 138551552360572) (lf 50029859676187) (lf 50029859676187)) (node (lf 516157) (lf 9150666024534118629430) (lf 516157) (lf 516157)) (node (lf 6376087631) (lf 1157552660737228868) (lf 6376087631) (lf 6376087631)) (node (lf 3359035) (lf 1098959680723779604) (lf 3359035) (lf 3359035))) (node (node (lf 1384489) (lf 6862945485923151052828) (lf 1384489) (lf 1384489)) (node (lf 99135164195684672269221896) (lf 9150666041026793046100) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1117020815994978472) (lf 1125977980355592200) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 819744752043212816) (lf 9076689881661633511450) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 22541666230281) (lf 963862690173468712) (lf 1107996566926999590) (lf 22541666230281)) (node (lf 1482805) (lf 9297996775047603634216) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 78073982910478) (lf 120410953392339) (lf 120410953392339)) (node (lf 69277219209270) (lf 9002650696090946486284) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 97316511015053) (lf 1116994973108994106) (lf 9224480037820018114642) (lf 97316511015053)) (node (lf 94905178124558541550665754) (lf 8855419034664868462636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384981) (lf 141300532297764) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634747966) (lf 1044913185855143950) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 51129237069845) (lf 7379472327789397770256) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548449) (lf 9298140900131284402234) (lf 1548449) (lf 1548449)) (node (lf 778321) (lf 1157552661139882058) (lf 778321) (lf 778321)) (node (lf 3424597) (lf 1044916484390141972) (lf 3424597) (lf 3424597))) (node (node (lf 127555698294953) (lf 9150422815860589019164) (lf 127555698294953) (lf 127555698294953)) (node (lf 49483258363979) (lf 9298276037806919712880) (lf 49483258363979) (lf 49483258363979)) (node (lf 69826572574767) (lf 909811792090447880) (lf 69826572574767) (lf 69826572574767)) (node (lf 878296495538143256) (lf 130849265991716) (lf 878296495538143256) (lf 878296495538143256)))) (node (node (node (lf 41784394776589) (lf 1080958479508570156) (lf 891820483057057842) (lf 41784394776589)) (node (lf 134152768102548) (lf 9150566937645734903848) (lf 134152768102548) (lf 134152768102548)) (node (lf 134704738771155) (lf 725164212334313492) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775554777) (lf 76969169682444) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 99516071190661) (lf 981896879892283468) (lf 99516071190661) (lf 99516071190661)) (node (lf 8389107765) (lf 9297996778346138517550) (lf 8389107765) (lf 8389107765)) (node (lf 50033349713947) (lf 108860308766758) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 1071934784022134798) (lf 3547567) (lf 3547567))) (node (node (lf 10551960966121102983182) (lf 7379400274593406222360) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 5100863557) (lf 9150548940839411433544) (lf 5100863557) (lf 5100863557)) (node (lf 1153043564894748832) (lf 1157560360137310318) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3408241) (lf 882790193923653658) (lf 3408241) (lf 3408241))) (node (node (lf 12617908397) (lf 6862963501421172195358) (lf 12617908397) (lf 12617908397)) (node (lf 5167996997) (lf 88520618311688) (lf 5167996997) (lf 5167996997)) (node (lf 132507192074417) (lf 137447141048328) (lf 132507192074417) (lf 132507192074417)) (node (lf 89620399243288) (lf 1126007667169984548) (lf 89620399243288) (lf 89620399243288)))) (node (node (node (lf 112711552966797) (lf 819754099167117364) (lf 1044950569250865202) (lf 112711552966797)) (node (lf 3825655861) (lf 6862999537914772619308) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003847) (lf 1157559254585868308) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727731871803) (lf 1098955282677284876) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14362591384) (lf 1135023665269669972) (lf 14362591384) (lf 14362591384)) (node (lf 4228341807) (lf 8043618184630142189620) (lf 4228341807) (lf 4228341807)) (node (lf 999919527894007962) (lf 141303753916454) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440925) (lf 9003083042754686468110) (lf 3440925) (lf 3440925))) (node (node (lf 270361) (lf 1080947481909264408) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 9298239989218691383372) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 945832893064773640) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506557) (lf 1107970178647638042) (lf 3506557) (lf 3506557))) (node (node (lf 104465417232526) (lf 7822257243650597011486) (lf 104465417232526) (lf 104465417232526)) (node (lf 44535523139599) (lf 141301337702408) (lf 44535523139599) (lf 44535523139599)) (node (lf 68727597867093) (lf 130849266089992) (lf 68727597867093) (lf 68727597867093)) (node (lf 981891931620196380) (lf 1099009158747635748) (lf 981891931620196380) (lf 981891931620196380))))) (node (node (node (node (lf 13221666949) (lf 1134996726899245086) (lf 1126007667169984550) (lf 13221666949)) (node (lf 16174686383) (lf 7379472340983537303592) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 945844441829752844) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040563618513076) (lf 1071984262045827080) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 95668115996815) (lf 1116992774085738550) (lf 9224317901636362715206) (lf 95668115996815)) (node (lf 9150418326558640242840) (lf 9298077842039919706156) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9076798002144061571270) (lf 10804838436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067245757) (lf 9002677718788222386190) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 49481915809819) (lf 6346382602065745772560) (lf 49481915809819) (lf 49481915809819)) (node (lf 1056831) (lf 1135007170112225334) (lf 1056831) (lf 1056831)) (node (lf 8523604055) (lf 1157562556342026308) (lf 8523604055) (lf 8523604055)) (node (lf 3440961) (lf 891794094777745428) (lf 3440961) (lf 3440961))) (node (node (lf 57727112241189) (lf 7527046286976412385308) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 8855419057754612645974) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846250187) (lf 81367216062472) (lf 16846250187) (lf 16846250187)) (node (lf 89619861979152) (lf 9002956948562189631514) (lf 89619861979152) (lf 89619861979152)))) (node (node (node (lf 9597722763) (lf 1134999476013858856) (lf 1098993765584617510) (lf 9597722763)) (node (lf 29140480991253) (lf 7896107275837910876200) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089990970819895490) (lf 78073983025166) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1117028513516011702) (lf 666609713215078412) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 792721505079378060) (lf 918844288233209928) (lf 9224480056511715786868) (lf 792721505079378060)) (node (lf 137451705696443) (lf 9150666019036560490540) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368585) (lf 141302814277668) (lf 14564368585) (lf 14564368585)) (node (lf 2105473) (lf 78068681326606) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736230924) (lf 9297933711458680799248) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105529) (lf 1080966173606936634) (lf 2105529) (lf 2105529)) (node (lf 729121) (lf 1157562556744679498) (lf 729121) (lf 729121)) (node (lf 3359067) (lf 7748524305053594992660) (lf 3359067) (lf 3359067))) (node (node (lf 475180) (lf 981870486714171420) (lf 475180) (lf 475180)) (node (lf 129207314784459) (lf 88520619204628) (lf 129207314784459) (lf 129207314784459)) (node (lf 61580100878382) (lf 1107970178647539720) (lf 61580100878382) (lf 61580100878382)) (node (lf 819744752580083736) (lf 108856349179940) (lf 819744752580083736) (lf 819744752580083736)))) (node (node (node (lf 95118293049483) (lf 810743601377476654) (lf 1126007667169984562) (lf 95118293049483)) (node (lf 31339772796967) (lf 9298239969427482083368) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319253) (lf 88520618459156) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775325369) (lf 945832893064970252) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117108525670533) (lf 112161125810252) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107381) (lf 900815591442022446) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357895706) (lf 115459526115366) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3440913) (lf 8781532962685419290638) (lf 3440913) (lf 3440913))) (node (node (lf 10671579279) (lf 8043492068447412797464) (lf 10671579279) (lf 10671579279)) (node (lf 125907840344261) (lf 9298276015816687157320) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 1157562559563251828) (lf 1876131) (lf 1876131)) (node (lf 3539313) (lf 1044919782924910618) (lf 3539313) (lf 3539313))) (node (node (lf 103365905588364) (lf 7379481342685233922078) (lf 103365905588364) (lf 103365905588364)) (node (lf 44535388872717) (lf 17247272968) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011731804336) (lf 111055640772616) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 774708756574732316) (lf 1071965570347876388) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 7527046286980976582794) (lf 98966985883700) (lf 1126035154961088562) (lf 7527046286980976582794)) (node (lf 3825639465) (lf 819749698637578284) (lf 3825639465) (lf 3825639465)) (node (lf 12618104422856315822150) (lf 141297579229210) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 139105067032763) (lf 1107962482066341900) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 48932092846101) (lf 1135024764781297750) (lf 48932092846101) (lf 48932092846101)) (node (lf 4228309023) (lf 8855419039062914973748) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 108860308766770) (lf 6241869909) (lf 6241869909)) (node (lf 3359007) (lf 693635708891643924) (lf 3359007) (lf 3359007))) (node (node (lf 1319065) (lf 6420178592157042720796) (lf 1319065) (lf 1319065)) (node (lf 5839118407) (lf 1080980466318344270) (lf 5839118407) (lf 5839118407)) (node (lf 65978214719560) (lf 1125976880843948040) (lf 65978214719560) (lf 65978214719560)) (node (lf 3408255) (lf 909811792090644506) (lf 3408255) (lf 3408255))) (node (node (lf 1071961176731410574) (lf 9150422816960100646942) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 61029271330891) (lf 141303216979976) (lf 61029271330891) (lf 61029271330891)) (node (lf 68177774944308) (lf 891820483057057800) (lf 68177774944308) (lf 68177774944308)) (node (lf 89620667678748) (lf 107756703334438) (lf 89620667678748) (lf 89620667678748))))) (node (node (node (node (lf 581641) (lf 878297596123529256) (lf 1071965570347876390) (lf 581641)) (node (lf 11879653521) (lf 7379517376979811090472) (lf 11879653521) (lf 11879653521)) (node (lf 16174948497) (lf 1157559254048997388) (lf 16174948497) (lf 16174948497)) (node (lf 9298276040562678857908) (lf 1099009158747635720) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 26939175854093) (lf 900822190994817082) (lf 9076870049835984470086) (lf 26939175854093)) (node (lf 4094124059) (lf 94566456344620) (lf 4094124059) (lf 4094124059)) (node (lf 8120901719) (lf 8657453092) (lf 8120901719) (lf 8120901719)) (node (lf 140754468946108) (lf 8781343811501069385742) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 120409073901723) (lf 8043483056850111528976) (lf 120409073901723) (lf 120409073901723)) (node (lf 96718788214909369626001440) (lf 1135009369000886330) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 1044943976006484038) (lf 8523603999) (lf 8523603999)) (node (lf 3547567) (lf 1071938082556919828) (lf 3547567) (lf 3547567))) (node (node (lf 57728185999369) (lf 8043591149838238384156) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769540) (lf 1080981566769725526) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7583932461) (lf 1098959680723648520) (lf 7583932461) (lf 7583932461)) (node (lf 1080953530431176720) (lf 9224443978236673507354) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 13624270987) (lf 819749701120606252) (lf 1099005860212703270) (lf 13624270987)) (node (lf 64324987297813) (lf 8855355982071061905448) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 1157552657113350158) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393833) (lf 9224038646573628030988) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 936845490254913676) (lf 981894680869027912) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 137451705688218) (lf 1116987274044571692) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564270233) (lf 141303753916452) (lf 14564270233) (lf 14564270233)) (node (lf 1056881) (lf 945833992576614414) (lf 1056881) (lf 1056881))) (node (node (lf 720662262378037388) (lf 900799095546380304) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9445588753034933305504) (lf 8855355999663247949896) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827025) (lf 1157560358258262098) (lf 1827025) (lf 1827025)) (node (lf 3375457) (lf 8781596016378737475604) (lf 3375457) (lf 3375457))) (node (node (lf 401453) (lf 9150566931048665137180) (lf 401453) (lf 401453)) (node (lf 981896882577490058) (lf 141302814277665) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131957436268718) (lf 107756703219720) (lf 131957436268718) (lf 131957436268718)) (node (lf 918823944382414872) (lf 130849266090020) (lf 918823944382414872) (lf 918823944382414872)))) (node (node (node (lf 95117487743109) (lf 918829992434565166) (lf 1098987168514752562) (lf 95117487743109)) (node (lf 65425170161715) (lf 1134999473530830888) (lf 65425170161715) (lf 65425170161715)) (node (lf 134704470204565) (lf 891801246838079508) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445854497302812360920) (lf 1125976880844144652) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 954862087519273109) (lf 131952334995534) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685058221) (lf 9150548926545760272430) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356811) (lf 141302814277670) (lf 138003676356811) (lf 138003676356811)) (node (lf 3375385) (lf 8560181040999756775438) (lf 3375385) (lf 3375385))) (node (node (lf 122606218076303) (lf 7379508360984463310872) (lf 122606218076303) (lf 122606218076303)) (node (lf 125908377247941) (lf 1135019264605536332) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 666609712007053320) (lf 1990819) (lf 1990819)) (node (lf 3473785) (lf 84665751093274) (lf 3473785) (lf 3473785))) (node (node (lf 7449485359) (lf 6862999530218191224862) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 17247289352) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 134148203528200) (lf 16577896691) (lf 16577896691)) (node (lf 837759151358033948) (lf 945866977925742628) (lf 837759151358033948) (lf 837759151358033948)))) (node (node (node (lf 2080514063) (lf 1080962877555081268) (lf 9076743947946906239044) (lf 2080514063)) (node (lf 8120639529) (lf 8855274919476792344620) (lf 8120639529) (lf 8120639529)) (node (lf 14564384967) (lf 1157532866709061658) (lf 14564384967) (lf 14564384967)) (node (lf 1135045111048782010) (lf 8781541968785162420236) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10330573028833030774792) (lf 119857707204698) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341855) (lf 8043618185729653817398) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 141303619682354) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 81366410887188) (lf 3490079) (lf 3490079))) (node (node (lf 2953117733) (lf 7526983236581629083676) (lf 2953117733) (lf 2953117733)) (node (lf 14362927298) (lf 1135026961187029070) (lf 14362927298) (lf 14362927298)) (node (lf 128108474212521) (lf 78068681129992) (lf 128108474212521) (lf 128108474212521)) (node (lf 3539327) (lf 7748515301152875118618) (lf 3539327) (lf 3539327))) (node (node (lf 3288719401) (lf 8043681222930297585694) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929465358) (lf 141304022384648) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664576213) (lf 1126007667169984520) (lf 139104664576213) (lf 139104664576213)) (node (lf 810737553727979550) (lf 127550328553510) (lf 810737553727979550) (lf 810737553727979550))))) (node (node (node (node (lf 1677860873) (lf 900812295390167080) (lf 945866977925742630) (lf 1677860873)) (node (lf 32439284441139) (lf 7379535391378320605224) (lf 32439284441139) (lf 32439284441139)) (node (lf 49483795300435) (lf 1157506477624295438) (lf 49483795300435) (lf 49483795300435)) (node (lf 66528440148023) (lf 639588115316588556) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82209907356971112272592904) (lf 963872585778118714) (lf 8781695125257353756746) (lf 82209907356971112272592904)) (node (lf 3959840795) (lf 954857687458938924) (lf 3959840795) (lf 3959840795)) (node (lf 5973385241) (lf 107760797122596) (lf 5973385241) (lf 5973385241)) (node (lf 69827243663455) (lf 78068681310222) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 981886983818403978) (lf 8043492064049366286352) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564833) (lf 9298122885732774887482) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 1157560357452955718) (lf 14967038111) (lf 14967038111)) (node (lf 3408207) (lf 882786895388885012) (lf 3408207) (lf 3408207))) (node (node (lf 127555698294953) (lf 837755297832845340) (lf 127555698294953) (lf 127555698294953)) (node (lf 1044953874766045382) (lf 1080983765792981082) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7516815404) (lf 84664945688584) (lf 7516815404) (lf 7516815404)) (node (lf 734172511369134104) (lf 108856349081636) (lf 734172511369134104) (lf 734172511369134104)))) (node (node (node (lf 42333143965709) (lf 94568939372588) (lf 1108016358136594470) (lf 42333143965709)) (node (lf 134702859460757) (lf 8855392010868080934952) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 1098956383061966862) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950812216) (lf 7305604284502109274124) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46732801155093) (lf 109962102554696) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124061) (lf 819750798149206062) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978123) (lf 17247387686) (lf 67626206978123) (lf 67626206978123)) (node (lf 3416479) (lf 1107963581577871374) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 1080943083862753296) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 1117002666804363336) (lf 1728707) (lf 1728707)) (node (lf 2105561) (lf 1157560359734657128) (lf 2105561) (lf 2105561)) (node (lf 3490145) (lf 9076897043945958047764) (lf 3490145) (lf 3490145))) (node (node (lf 499757) (lf 1134992876461064220) (lf 499757) (lf 499757)) (node (lf 1679437) (lf 76974471086088) (lf 1679437) (lf 1679437)) (node (lf 7584211049) (lf 127550328438792) (lf 7584211049) (lf 7584211049)) (node (lf 981874339165716504) (lf 945863679390810148) (lf 981874339165716504) (lf 981874339165716504)))) (node (node (node (lf 112711552868493) (lf 1080959579020197934) (lf 1044946171204288562) (lf 112711552868493)) (node (lf 16577405111) (lf 8043564137036567134252) (lf 16577405111) (lf 16577405111)) (node (lf 1098997070629994644) (lf 1157540562887917588) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 9445854496202495295672) (lf 909804095509151756) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14429708441) (lf 963886879429279828) (lf 14429708441) (lf 14429708441)) (node (lf 16980091053) (lf 1080959576537169966) (lf 16980091053) (lf 16980091053)) (node (lf 120410684874907) (lf 141303216980006) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490073) (lf 8560199055398266290190) (lf 3490073) (lf 3490073))) (node (node (lf 8191210140627843104910) (lf 7527172385566955733016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7822338331541218279556) (lf 8855401037858544992332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 76969169485832) (lf 15638241477) (lf 15638241477)) (node (lf 3391869) (lf 945840589646381082) (lf 3391869) (lf 3391869))) (node (node (lf 7449468943) (lf 819742002056183838) (lf 7449468943) (lf 7449468943)) (node (lf 114362968260748) (lf 108862456250376) (lf 114362968260748) (lf 114362968260748)) (node (lf 16577880275) (lf 108856349179912) (lf 16577880275) (lf 16577880275)) (node (lf 89620667285532) (lf 1098993765584617508) (lf 89620667285532) (lf 89620667285532)))) (node (node (node (lf 43433863553039) (lf 837769597188259894) (lf 9003083072441500418116) (lf 43433863553039)) (node (lf 12416639129) (lf 7527172396562072010796) (lf 12416639129) (lf 12416639129)) (node (lf 14967038163) (lf 1157552657918656538) (lf 14967038163) (lf 14967038163)) (node (lf 2072701) (lf 8781559983183671934988) (lf 2072701) (lf 2072701))) (node (node (lf 14564139161) (lf 131954482593904) (lf 14564139161) (lf 14564139161)) (node (lf 12819292335) (lf 918834387998048310) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 1157533969039278148) (lf 6241755165) (lf 6241755165)) (node (lf 3359023) (lf 909808493555646484) (lf 3359023) (lf 3359023))) (node (node (lf 3154452519) (lf 8855148809891132719132) (lf 3154452519) (lf 3154452519)) (node (lf 40136939708425) (lf 131949851967566) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835670185) (lf 945833992576417800) (lf 136904835670185) (lf 136904835670185)) (node (lf 756694357259911184) (lf 7453376403172240179226) (lf 756694357259911184) (lf 756694357259911184))) (node (node (lf 3288702993) (lf 8043735266125826129950) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 725164211797442572) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028021) (lf 1098987168514752520) (lf 139104933028021) (lf 139104933028021)) (node (lf 900809546275553310) (lf 137447141163046) (lf 900809546275553310) (lf 900809546275553310)))))))
set_option maxRecDepth 524288 in
private def p34964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x277e2a186b9161e1af4584859315fe0f841ed8033112622542ca89df14dd461e35e86bb22ef15742c040c78d7a2c2435c8b0f018e45f2366c6bb0d720cbc19485610c2e0d940078240818f224c44a86bd0d76150c29f80c70d9a0d341ed83e1074200cc2c1855d08be287600580088d9b1af458486bb161a031c50e856904ee1b3435c8b0f1126225435785430a7e0cd41978b050bce127427c86430ea21afc392859514de45cc499802712b2040405c8443068245da8c2c0330011031e35e8b090d722c3c44988950a86165453780c722ef0f6c1f0803313bf019400447538d722c3c16685010d7a2c24205820702d21aec58686af066a190c3a887530d7e1b0437286cf0e7604b405085330206050403a915313bd031e35e8b090d722c3c2ca8a6f018e1aec58686af0a7e0cd4197832906820d3458285e7093a13e48c185650c861d4435f8725088602e40808959017a45da8c1c333065e069a366c6bb161a1af45848333065e1b342b28569034e28728c0c13b22ff00e4004517b8d9e1b0436d80f68d9b1aec58686bd16121ae458785430b2a164c5378aff018e460c8bf83e10076017c0338933133205a41038501059a45e436686bf0dca04b4097917b094a46044ac40c78d7a2c2435c8b0f0b262bfc2ca8a6f0d762c3444988950a7e0cd4199832f065209e4139895915ca040406381cf00a600228c1c6bb161a2c1424e86b9161e179c35e8b090b262bfc2ca8a6f0d5e0ccc19486430ea61b0436791731266081c0e791798076017c499816922f1460635e8b090d722c3c44988950a8614fc19a832f020203242ca8593001229bc57f805307c145fe35e8b090d722c3c1a6917d8b262bfa8bdc1030d762c3435e8b090d722c3c35785430a7e0cd419480b908be04e42f289990c8604943a985950b261b045378aff0d9e0f8402f8933040e45e620580a4a2ef2664033813ca2eb09e48ba475f8ec21d7a8bac10112b145ce2a183350666017c05b51718d761af42c14c51803a31428b7c175195d1d8e3aa87628dc31b1c370516d99e60a846a1516b9a9e0a8467b51698d7a2c2435c8b0f06660ca42ca81cb14dd45762f0915ca2cf34841f58d4aa2cb00d40905163829e046a8b0c3c90755457e2a1853f001a0e828aec6b90ce6138455f515b89060dda8acc0350011455e11b817a86ef0cec1bb5143881a450a8aad131025d454e190853902bd45462af8364a29f00c4036514b8a66452c354514d8a66443c8a5d1290e6d1d763b5876d0eb945260b682d305f20cda215c42b09cd451e19591458636079a8a1c34d0731302e01880088bab1af420985d4981330246058336a2831af42ea513f8e1a0c5a4fac5bf0b5d10ae215842d0bc213aa4e7c9f500fe01f44e749f593ea01ec565513d86720d8a895d12b062d44ee19d8008a27300c403451378bba18aa89ac6c70e8544ce3608752a26314cc37287610e71446e88d812884730b9411c512f8ec21c9239fc6c50e7e14ca896c317221e44ae38591298eda1daa893cfe1098e3f7211cc2bb04ce087c18b912704711c063b08700a24f1c043b0870c993b328464e8336a24b157c1b15123893a110a890c457048532e62bf865e8e0732e465d8336847b04bc11e86e70eaa1c0a88fc5dd0ab54476206834d0741446e37583170d8a1c4a628cc4f18a20cda88cc29f1fdd445e17c82ac8d5b1ac428786aca22b1db438351138b16156a1b9c33b06e5444635885130d59443e35886aca21b1acc2808317025e1c34885c7610dc9442635b85c3062e1d243a58710a20f1acc35b859c8e531db439451058e8a440e3b6871ca2031af435c8b850b4e2df2512c333065200340e74a238d7a1aec5128a1f0ace288a866c5df219943fe0ec81b0972b1af435d8b94957f436c55f50fd87da0eb2877c38117e52c1e35e86bb0ad615b45834b958ad615b45ca50db8b16430635e85b2957f1ae4194832121822afc1568678a18f08c40bd4b0b8b2a29ba55fcb0b21de12ec8608333064233c40f490c719ea1aec19783210bba33e413181db157e436c21250fb867a00341eb8364a1f3003c004410d824a0432879c461084943c62f68422961743bc87885d90bba2c2c00a8be696172c2c6428d4d053e4392585d0f306420cbc1318b0aa1ef076c0d650f5886e0d2a585c4bb0d761ae41108b0b08452afe35d81db157e2af430d8424a1e70964643829f04b235348718cb6a1e34304863c6b9218d43be86086b90bc2431e8638674a1db007468850eb801a0022585c5eb0bda2c2a874c0bf18cd439e1e683aaa1cb096411250e18d761ae419783290c1e438412050e38462088a870c6bb0d72113c30650df805e023286ec3bf0755436e30f90d98c422b8286ac61f170543261f583ac94c71af435c90c914c5431e19483210559430635c85510b1e430433b90c709760c8419981e90aaa154c1d583c7079a43540ed81d91a12305461e90d7801a42f286ad0c90359434e1e383aa89031aec240862aa1a30a7c11250cf869a0f6a866c6bb2197121431550c98d7a1ae42cb859915b9431e69481db035a06f46544a6394c6164c53050c185224302862c1c3079a430e0928048a18342dc0d790bf837a32c285ec02f001142ee6418d29098e34ca85cc5970b322e7285bc1db036142d60ed8d3aa16734cc0ed8cd0a163101c102856b0b85) (ReplayFast.packedGroup 6 0x8f629f8335065e040204dc70d0de21b6435c86bd17560b340b2804b0d762ea43578543066a0ccc13991af12ce08f42928497172e037c0708a0b018e0bbc18b814d00ea02cc49f91b301352dfe22b8b7ea3671af41858097029a037c505409b8d7a1aec5d4823d092e2e5c29286d9235e259c139870d0de21ae45d582cd02ca012c35780df01c2282c06382ef062e053404d8bc0847b1af435d8ba90db246bc4b3853f066a0cbc11e80b9020146c639c86f10d721af45d5850102ca012c35d8ba90d5e150c19a83330c3e031c06e8a0b0a2214cc0a38075013202cc49f423d8d761af45d482730d722eac2f486af0ea2190c36c91af12ce14fc19a832f020246c411e4b7f96fe00228d8c5650d761af45d482270246012c2a1833506660cbc05b893f007e25648d881a722f146c62a1853f0742003c1a680da847b159435d86bd175209cc35c8bab0bd20b34280804b06660cbc11e8bc1034e065452851af84e6059425280bb01e946a60b38501017633fa8cec1c700e5465e0b3919c985b080c6724be18d761ae42258b9f8bb6183236dc7550db52da665a8c67045e33da56fd1a91a391b163878316809b0cd4017919680971af447e88ff0d8a002435e833506660c840178031173e079c8a98adf141601ec49f804d00962c2e5b489988d8b1af436289670d722eac35d8ba90a7e0ccc1978329001600340ce8be122be160c2ae845f04962e2c5858af2973f1ae435e8bab0a720ca4190802f006200cc6168abf056613ac6228b2f0cce2e7a8d6c55f0b0146ae1a6845e99cb059c07c80a519bf1b6c3aa86ce961b2e2c0688af28d8b00ec8d586bd11fa1ae45d588ff0d762ea42a1833500121b14017803100662c3405c9153137a282c0b2850119fe1b9c36087270d9246bc67280c7231a03841ed8b970682115c24b844317151b2635c86bd17561aec5d485e70bd22e2c0658af28d8b46ac01d86bd11fa23fc29c833506660c84004802f006200cc5869153137a282c8d691af018e03845cb85110d8a041c0828b9f165e13ac55f867103ce30b456f85b503be337a362c6b90d7a2eac166850102ca1abc1948321025a1b8c37586c90d8a1bbc3b381490d1a0ba433082b3165d46be35c86bd17560b3428081650d5e14e417791af025a1b8c37586c90d8a1bbc3b381490d1a142c33084eb173d46be35e8329064204141568b2e8e0b1db43824ce58d7a0cd48a98a0b0a7232140838b9f09d62afc67251ad8d7a1ae45d586bb17520cbc19485e50bd2091457951ab8a7e0cd4197800b02012c3635c86bd175601440278b0d13312dfe35e8543066a0ccc19483dd076200dc01c8b9f016604ec8a98b7f127e26f4505807d020e309285ac7590dbf1d0436f4cc9a35633241be90b519ad332666481db1a3546ae68481db198946a65f8837f1a1545d62b59174a2fb346469383eb1a7533fe166812e8e371c6c67f51798d7a45e42b3917ca2f31af48bc8b4c95fb15a457e51a7a3461cda8c0c3350652460406a51a58db61d5439d46c38d861b428d1c76d0ddd1d8e3b1872699ff33fc683838117b946860078364a2a3003c8a8519f890610b28cec0f9126604ba8cdc6bb0bae18ac8ccc4610841465635d9194a32f00c48a95195891a18aa8c3c6bb0d72153c2ab860ea1d30db41a4471b8e360e0c87451218a7e150c1cc918696d31af435c8b6922422eaa8c9c1cf16d245a28c8c4c50849463e05b893ea31b26648c4c6b92312164c2cb918b8ea62ae28c4c6bd0d722eac3a98b68a2fb15b4528517b9a1a0f1c69651798ad228d28bbc6bb0d7203140618610a2eb00ac5f651738d761ae45d6861f173145be299864322661cea8b4c6b90d7a2eac1998329039e44862cb8ab896d31af45b450e986fe34625f0c6bd0d7616245d4896714a22d342b6802d17d92da62c98b0d8b322aca585c5e921d12c2619783292242090236ac6c70da926663a9899895ff063466b4afd804e2fb2572c291035d2a462718c7e94df1aec35c853f0c1e18442ed845a93bf150c19a833300e601c401780b4847b059411e49998d7a2da435c8b6d0b2a2a424acc32906661af45b486b916da16540e58a9092671b943b086d88e931b0c3a44895809600223a9c3330652071a38dcbe117ba0df45f646178e961c6a308c6170a961842063c6bd0d722c3c5848b0b0d7a2c2435c8b0f22fa1aec586875312b209e40b380c715fa128435e8b09112a2c1402f8933040e45ec8bc46fd8d8e1bf244ac75312b2031c57e802922e624ca3a9c9df0d762c34199832922de45d444a80cb018a2b944cc82730ea6073a44ac6bd16121ae45878a6f0b262bfc8b789df1126225429f845f144a00240299168a2eb29bc4ef86bb161a1ae4587832f065217a457280cb049545be35e8b090d722c2c5874a6f8d7a1aec063917714dd1d4e01d86bd16121aec58680c715fa159c25086b9161e1d4c2c9893300be2bfa537c5e50d7a2c2435d8b0d018e2bf42b384a10d722c3c2a185950b2629bc57f917507c200ec02f8067126626643a9827704e645ba8bac6bd16121ae458786bb161a031c57e85670b262bfc2ca8a6f0bca277c250853f066a0cbc22b91690076017c0338933133245d43a94b0586660ca40e749df8d7a2c2435d8b0d018e2bf42b386b9161e225458285e713be44945128b0aa24b0d8c89285611a79)) (q (ReplayFast.packedGroup 6 0x2d44a0840b040e1af429c8b8500fa04a46198103020e04145d28b3509d630c41f586710b6630f2030c6b9009e150c1998335016a250429f832f020225a457e8c1f00fa2e12028c23d0d72150c29f800d0732277c56f8b52809f1ae44828907009e0024031806115e62ae2027c6b90096013c0288ab90b2e2db257ec0b9047a1ae41978329049626fc05d8af495e71ae45b6859700952ace05e84fb232d277e11e86b90d762eb429f832f0652092c22f8af50bd62e3247fcc290d721d4c0de8ab88dcf1d34369c7410da50ec6103840b014108f611e83b10da30ccc305c32f033a45c21acc5d70c5508f61ac86b90d762eb4482890700960cd429f832f065208f409c813d006204044b4860b16a6159c5f6802912820154004460b8d720cd41ac8329047a04f409c8031120a241c8af8008847b1ae41ac86bb175a012c19a85430a7e0ccc197823d02020e844b48b530ace182c5f6423d8d720d6411e8b5300961ae435d8bad0ace0cd429f8333065e04045f689690c1700b4373423d8d7226fc1ac86bb175a2414483804b066a150c29f832f02020e7c4b4823d001a182c4ef918314ae2bf444a89408c1726f41d883590d761ae429c834d07ae2e3430680bd0bb2317c6348c5b09ca13145d243b18d72462c35c83b10c162bd42ae85610d721aec5d685430a7e0ccc19781a70742295c8bc8173195d0ec635c86bb0aba15845d6804b0a8614fc3a98ab907620e5c5a98567153d0ec62a583b10d72241c8cf43b18aba15841ac86b90d762eb402585430a7e116c5c683b10ace0e845a943b198c2341c21c8d3086b31ae448289070a8646341ac85490a96158447f83db001646121b1c5db21c10d6636883590d72241c2a1853f07620e7c5a9871b08ae003c1b143b18da20d6435c8ab9231a241448386bb0a7e14e489089bd08ae003c5c6860d0bb2175c2478b9907622e9420e8aad837a32aa1d8c4e507620022368c6d116091bbe2ae855a8da34634029800b145104a60b4807d0a2a028436586d10eda1d2c37786e902960c1c0944a298d7224fe482890700111b0602586b90a8614fc199832f034e0e7c52b917516a50d668c6823d00761ae41ac803300a21b0455c8a29127e2a7e0de8cae9453463435e86bb0a8615742c0838d07b524fe35c86bb175a012c393c333065e15a4373c1a714ad1b06025893f231a02e42f2804b0d76150c0b28501059a04bc37385950d820f6c55b87270682115c8918a9e86b30d6419d8a1d04790d6602586b9120a1654426423d86761aec35c823d06b24634514856108ae003c306855700110d66582823d06762c2c51486bb0d720cbc1948a5100120d64120861094a30cbc1948241230d28a62a183e0937b15845f049bb8bae466c219860c9357059c13c84a501ea42d432149938ece1bae3a086ea92cf175c2ad48ff8a8623fc2ad49598ac2156a372c6e5137626ac08589848dcb1b944f98107165123fe2b083e08e1b0cec2ad46f9869a0f821d9c3b3054a0a7c67d423d86660ca40e5823c8d8f1b1c37c43b399160a84639423d876600dc11e43b38e1a0ccc1908b05047a2c2c1d883b3218207b419483350276012c35c88ff137e24fe2ca899291ff0cd48a98543066602cc02586b911fe16544a08ae3170a00f403f8bf891ff012c54b8a6513962ab42d48107190508f62a1823c8ea3012c35d8b330ad228a2372c109020a2822136c5bf0095033615281ae8137335c69f825919e5012e372804b013609b460b409b8ea2012c35e809b137a0ca419a813d11fa1ae447f86bb019a24fc5bf8610927f1af404d89bd0652012c19a813d019a45dc3a888fd11fe150c068918107bd033635d86b9019a033c308426d8ea21af42a18333066a012c05b893f0dca0ca404d89bd027a2fc404a8c4104da003c1f0426d8d7a0cd40258329013626f409d803504d91b96194804b066a1af404d89bd027a1ae45d586bb1752179c2f48b0c8d7f31ec1e68c0084db23f447f8008813b109c22d409b8ea2026c35f86e500961af42a183e112b202741368b8b069a2d324acc6bd00960ca419981cf1566150c19a803d231d1d46025833306521c968c989988e1b150c199832900721b260e5823d87be2c2a04ec6bd0a860ccc19a804b016e24fc39286e50d722eac28081650d762ea42f3849d047a33fc221803f0682027211ec6bd0a7e0cd419780b9017a08f2136c6bd0a860ccc19a804b016e24fc35c8bab059a14040b2853f065e04bc5e080b9005208f60808966813b0f844ac409b8d7a059402586bb1752150c19a83330db21d4404d8af3013a259c252827901ee03d405c80b7127e009c52886af06660cbc194824b034e17942b28642813b012c35e8543066a0ccc8c786bb0d7a2ea48da8b97092e1ce437886b9175614040b2804b0d5e08f4184826d018e037450585110a66053404e8099178108f63a886bd0d762ea48da8b97092e46dc39c870d0de21ae45d582cd0a02059402586af06520c8418b823d0d9218fc30f80c701ba282c28882e90a662cbc15681032362051c04e8bc0a36f1af429f8335065e0c4c1018a5102021aec35e8ba90d5e1b248d98642a36b1af404d8af30ea21c3435c8bab059a059402586bb17521abc2a183350666037c0708a0b018e09b41778317047a1b2406580b7171624fc24e82030c8629448d9c5652305) (ReplayFast.packedGroup 6 0x325464b81ad036206dc0df871904b6094c18b870b0e2a1db438b87070e860a9c263842508460eac232846309ee0f0c299471983620a440d6801d0032005438c84c70e392fce5f98b91837a2e425f9c1d903a23a7c5f98425098e25a47a24c018e160c5a5f9c46108ce0ddc7d74bf1830a06b40b9822097c30c5c38b871497472f842124b99972a2e645d18be7802a36f25d5c14f01152e8e12c8b9521ca0a4414f8ba3003a006400a871909761c747548b771ea11c7625d858b1756189431b867d0bb23d4c5bb8eaa8e33109421183ab075a119423183c307960f1c2cb83f90e421c743a5876d0e7a1c641c3856f179a1b025d1d0e5053e0a445ca81ad03a207645d18ea912d23d425f0c4bb16ed2e8e0d681d10b162e8c5e4c4bb175b162c33c867f173a16725d5c4bb08c235cc5d4c377174b2ddc7a44ba383b210941d583ad08ca119c23183fd078e0fe438e876d0e32074400a817f070e15cc5cec5bd0b6d2e665ca8b97802a36fa5cac1bd172706b45c8c17f02ed1c8e1d58425075a2e441fe846508ce0fe4881872297230eac212842307960f1c2318442971b063c5a1c1bd02ed2ca61128b29084925a601a8b4283e313141d641eb83d60c740f840c7818e2af44b44b8b8e8a1db437f4b85802e2fba586c6bb0c5a09345864ad18ce612ec1d640c7818e1aec568426d8d3609b25c1c01b18792c361128b0f084908f635c823c960b2c145878b0c962b012c35e86b916292dfe3408d3c961b1ae45864b15962a19945be4b799a36347c68c8d21145e1a6c0254b77829e459259fc333065e067252ac6b909c617743394175846205d250bca1714a92c0e2a1853f069e0e5a063c6bb160643540634b038c3618845814335866a150c19980b4945f16fc68d472d8e421d2c3964a2d8d7a28b4517856d0ad22cf2517c6bd0d762dec2b58b3e942f285c5174b7389be0ef25b6c6b909ba19ca064c0090192039a50bc621142d2afe2718abe96d318841124b018bd22da2568cb0116e5290e5218d46945b1af435d8a2c948f138c3394a459a422db46a94a318d76291452385671461290635e86b915a2165456a4a2f8d7629045174b71837a06ba5b6c4671a71290e68d84671a65290635d8a41172a290a5a3c22f02f528be5208b470ad228ba525c6bb00962e8c2b48a4a96c71af435c804b173a19945914b53897610925a8c5e7147d2cce340866a96431af44ef4b1f8d722ccc5878b210cc62c7a336c69b0cd92d362c9899896930de40c38588968b31fc69384cb07592cce35c8b3316392c662648424948b1af435d8b49173615b45224a19943218c2569cb8315a6169c5bd4b17837606ba580cb010c3a2dc2520c6bd14812c1e0e881b095f7349c8be83ac95f307442dc4ad98d7a1aec35c8b16948329045ca8b4494ab1aec025917914aa15ac5a84abb829e03aa51ec5a70361286e55e86bd162a169c58c4a19849a089250bc6bd0d76285c5838af90ad22bea50bc6bd0d76286450d8567142d28ee33183ac945b28ec51e85671459295635d917914a925a635d896915b2187430d8aba95b31aec4b480c70c3e2b625a1c14f0121290e2b38a42966b353469b89bd1a192cce5c8866517252cbe14881b0965318843364b17974e293c2b68b4a961f19a4333804c961b2c145bc866516ed2c2e15281b0960b1ae45898b190cc62c5a57fc3c718ed298600e8ce894bb29842d28a5c950b2a5c2a183a307be1af45428a9314ba169c56b4afd8cc629ea57ac3bf07512bce8768ccc95c70df41a34adf8382305256bc3cd18292b2e53a866515552af62d585a900952ae65b18b610b2a2a2252bc9990d7a1ae45aa8a298b4a2a142ca8b5693bf2b2c5a185a7167924de4e78936937f059405e827501f1181601481ff007a33922fbc5f70c0a156a4b4cabd21b22b5a1cec417043602d21cdc39b0a7a0e724a0c2e10d2d24fe20685468b871adc2e14907882a02ca34ac6090d2923fe35c82870bfe196a09ec16d02791c9e29b83de8e4b058c1fe80850d9314cc8d3814c8d831ad424e85328c1708c411b8f208903176c19f844f085d066e29991a501e904a601983b6809b066c35c8129009a00bc49f41298252002c240423d8bba19d20cdc33306521c942a183e1025301340948a29005e00dc2a1833306521b22094c23d0d721aec5d683350a8614fc199832f06520034007813d016e092c08089bf12822bd44b480bb18ce2f242f58029171a0d4c5a940618d7a1aec1c691ac809b23fc02686b9120a241c35d83350a8614e419983210252066c1c680b512821204030860b02be037c06e8b0f0c6245cc5f98095183219c60058c0a8c170cd435c8543066602d44a08321141a01ec0f38ae280c30cbc199804d0252066c35c89690a860cd405a8941071a182c0308027033a295a305d15b0099120611e86b9066a14fc1978329049604044ef845f15ea25a463380bf1719066e35c86bb175a012c39386b906660cbc6578bed034e2bfc52b41298d720134483837480c32f7411e8bf10d7214fc5f38459086e2e32028c2770335013e2ef8480809b013435c854306660cd405a89410d82157c305404d809a150c35c83e122d22db2026c6b9120a241c19a85390642013c506815f009a302c50e8050809f1ae4482890700c2002c8c2806101721ae402789bf0076012c2a18333066a))) (q (q (ReplayFast.packedGroup 6 0x1445e68292a2d32f248a1846708c206c4148801906ee3eec75183c7075612ec2638ba4a2bf1bdc18b4ba9803a450c2c58ba9035a07640e8858b16e62e741e38ea112d23d1a5d4c46108c611941bb8ba8994b44843929103194a450c00e8faf04b23ebc1128291053e00648af5165a2661dc28afcea316a62e92881c38d06e93296230915108ce450c651c0151b712ea66518ca50b4606bc0d68b9d052207641e583c31d461c4c88183f9075a12ec2638ba8a2ab1c8439d5151871a0dca559cc4d1e851c968a88725156631fe7cf80171b65295663f83ad20023d6425d801b14a9454e1d28424956706f42c581af15661764387801702f637241188dd695670a445595151a242450c1ba8379071a2e8c7ce5143837a06b45e4c1d1179130ce255865a8e8f1bec346875f0e8d29565bb8eb08e4b44842c5846708c611945cc8f9f037a30cc80081d583aa1764387cff1218e40620eac55f037a06bc1d1913500063fc4392870f227a0d8421983bf084612ec0ea470f94aa1c3a89ac3390abe156a387ccc71e1e003c1c98221044e08c480c84570e1e036c09883dea24b098c13f80e6a24705b42a351218b46020c2d183a308361c1e3308706a23707041e6910d83aa440625d83aaa1db06f40bd41d5835e168414881d4a1d70dd41bc8ba2a1c30e0c6d250d982de05ac07350d7829e022286ac3c721e942c61e39067898e0eaa155c2a90555417e20880b485570aac19b4fdb837a3d4a7ecc3c71f6f10e41a54f53832a05da619c3c718660d2a790c18702ed36f65cc8b7299ff00c48754ce186f20d1a66ec2df0d31331e1178220997310ec2104b9d835a167c0e88b9c992f10e42104c958462088263fc3c7075131de018800d067200224acc3390bb22562639c43708411c967ad8cc7098e0a7c1d583ad021e06c41e582f30e4931a639f877498c30de41ba4c5b8cfe16f42cd4c4d92d22ddc0e88b2e986710741d54c31878e0d2a128c1c1079a1682041c083083619841284c1f86e20ea41bc83bf06c12fce0188131023d2fc619d8c0a97470f1c1a34083837a020c0d681af03a20a445d18bf31ff12f262c585ba9747119c7f88b9988c20dda5c8c22702f52dce26384249567109425d867c8107020c0de81af14ab087c0bd4083837a198404181ac937f115c2b08714935705948aa494182ca446a302c4090c091db60b2910c8ec3127c5594755867244923a5c03916e51d0e24f89be8e831ad44d5473d82ca33fa38bc6bb1971190e35a86428c831ad4320412d82ca04b2095c165025504be0b2812e8d531ac435446ab8d621aaa352c6b10d491a9e35886a6813f05a404f463f8d6a18fa052c169014902860b480a081f3059c07c40f382ce03ca07ac16701e903c60b380f081ef059c07b468d8d661a32376c7170dd91cce3a087328def1d0437b47218e961c82395c7550e551cc63b087308e131d84384472f8eda1cba299c7430a651cee39e85328e731cec29947378e7214ca389c7370a650c5e38983168e231c4418b49078672435a0a3c163028d05260b181488297058c0a5414582c60512051c169014505360b1814c8ed7163c52a46958d721a52391c6b912811c760b8890682530cf409443b182d20ec238ac33923411b3619c86cc8e1f0ce48a8470b895e450a37fcabd220102de0b880b6816305c405840af82e202ba05ac171016904e60b6813886c30ce41b040b382e202ca09bc16d026d04ee0b6813a87730cf41dc45d38d7a174a2e8c6bd0ba1173e35e85ce8b9b1af42e6435f86720d7a1b2c33906c910b619f842c8df71adc858435d86720d721bac33b06e910be19f842e88630cfc21843b5867a0ed21dec33d077904060b78100876f0cf41db43bb867a0eea34cc6b90d31197e35d865e8cbb1aec32e465b8d76196a32cc6bb0cb1195e35d865682bf05ac0af46978d721a5a349c6b90d251a4635c8690873b05c41ce43e783320a4e18b870f0eaa1bea0eac67f0cf5020e0de8225044208a4118822f010608841138225053e0a6414982911ec640f42ec81d50842189421284330c6a12ec30985490cf9075666e8cd908ca119c231901706761bfc25d84bd16ee3aec0ea831707ce1c542d087170ed21a3237fc42307561c8c27b81d507cd020e14881d1037a2f2404143e7877e0f0c1e383e70d830c5c29991350e290f9e6608ce1189a158422b91a081070eb4041872284a332447d28fa3191a3e6c7d3858b0d8206c40d6829105260a6414f81b703823d0c72280310e3a108421284ef0976130c37f8251062e2e6438a811f1d3a1c5c09887431dee10d41f385328dff189431b867d0bb23ea2360cfa7191a32445c8825704a22e8c0db81bf062e1c2c38a876d0e2e1dac37f874303c21c74210842509de130c35586230d820f9e1f383c307512e8e1288257191a32440d7829105260a7c7a18b991d3a075418b870b0e2a1db438b876b0e861da438e8421084a13bc26186ab0c4618dc360868d078616825ccc71d17452e460e88225052206a45f9871d88c2119c1bb8f9e8e0f1c1c38e905f171a3ec238ec25917222fc45c882591fb63f5c7ec90e505220a7c0c2801d0326006438e8b9908492e465c881d11fb63f5c872829103522e645f9cbc908492e66230846706ee3f22383cb990e0e419c5c68fb28e0f2fcc3838719837a06b2383cfb51f6e) (ReplayFast.packedGroup 6 0x1c1e2af838d06c119e60c5867921d63e7233cc0511f46324c647837506ee0e2c1c4847b0a8d11962f0844d085a10bc1af84710712134a0c5c661037a062c1e383ab0b42167c1a3834b02f605dc27782c70bda1d1a231d03702f608c47fb418b80a21c1c2328b8d037a186433c81af035a0b9c0e9818b08c6256400e907292b306f40d781ad05220e1c63584e11ae2368a231c1bd070e17842af895908c62e5c1df83ab0b3e12ec2de842f069a11142258b9d8b0a1604145865a972f157c1b2844d089636548ab8e1692b3157c0de81af05220e1c2f0833f0b16457464f855b077e000c1b0836507260e54226844b1982300c2698c4c8cf301443838465171a06f433c9009035e06b414881d1175a06f40d784e122323d6233cc5e1037a157c4ac8679085e12ec1d583bf079a32941b2470f8abe0d94225870e92b317840de81af035a0a440e88958971b2e5480986ef802e3742232c707037a2e5c3778387171a11920c5c1bd079a0124023825102ee0ea42cf8165059a100c0c7818b22112e360de81ad03b206bc14885e10b16327c88d83bf173a06f41c38b8d1be535c614f8ddc92b3162c4ac8674973b162c8ae81d1070e31ac5ce85b6992332444838cc0973b2e746b8835f06ba003c2b08d6c9ae311342258d6d9922330400689070a9e0d82660cd5722ae35b2648cd8522ae35c25cec5e10baa104c1988b9d09a531ae0e88bac8ddf450c3774679889a112c33c44d389a6151a626c5e10cf9312600681771cc606546ae4c0386620c9c0b6817123392e7622284a908592e5e0de80510c720e1c5c68e0c92b319fc2dc85bd0b391c1e1bb80510e0e25648818b9520112566241858b037a2e741df83cd0e4a0e1c1ba838d1be11c968028e610abe0e3400683608e0f450c37781bd070e2e3470746efa06a3f6c6ea4679a07a455c78b463b83a216ea31cd02b1fb63742313c56106c116b6225842c8987178421844bd8382391a21ac58b036d10767dd80171b6d0f2e113822087870fac1d44293881e174212dcfcf002e3702129c58b12b108d62df857283af0b8433d41bfa246046a0dbc5d90ddd065e263842281073db464a8f8480a30f0c0cb808303ae1984028823503b60f2c5b983ab075206b40d884bb036e07040df82910e0e1adc2d2862704b2096c12982a7222a0a4c6008c9718d6300c5f98c48879711841bb8b968787020c0cb81d7078e0dc600a8db6846b3f0c1e383ab0976131c00e8f511f9e08d464b8f0506e206b40d881c105222fcc729437183b231347544235878e0eac230841d06e607761bc834483af06f40d7829103ae0eac2d084bb0cf1075e0de8083035a076c1c3819700a20f1c6fa4083832e01440418fa71f3a0f1c31d4083832e01440de8083035a2f240de81af05220f1c0eb900107d6119c5b98a5483af06f40d683c719820f3472d83c3079606bc14881d703ba441c2618b9916e63d6411a8f0d16a62fca11ac42102f610d411a82bb0d81020e0de808319b240242b283c716e206b4173817b02ee0d1c2cf82bb04de07dc2039108832f01440cb8371097a16b43928639172d2e9610681e8972f076c1d483eb172d1c962d68724972f0ea41d581b107e612ec2638291174a3a8a559c5bf075606c42cd84bb052219e2392c46719451a8e1c483748b5b16b40ed8b7303620a4431c83a907560fcc25d87070b7e440c35147078b3619e633f86778cf2154433b46a39e9e2ddc753463983b606b42cb91530b5d16b623081db22a216b42df8b968b5b11842d6861b06e600541bc856f1b7d12f61b884bd003a3f3a25ec41b03c3440c0f04371837a06b40ed8371070e119600e8dfc88c700346b54387831a05da1b8c41b220606f40d681db03c30e8c38341d583be06b20cbc05103aa3e9c0cb8f9f08ce0fac8b483a916e60de41e68f4303c239142a78c7683c30efc1e68361001a39120cbc05103aa3e9c23183670682065c8818fa4832f01447d384c3192232342df838708ca0dc40f081b7037e0ea41d583e5097a065a261c4c307de0eb2232c6390ade126c210446386ce3244646834108c2118c23291511f4a18ec0f0c5bf06e20e1c0db81bf03c118ee1d483ab07e612ec2638ab31d3907861e581e0870f077435185ac86e316fc0d781ad0b3a167c17381d709fa0b040f0c3c3032f1b0439d863b0c2e15bc2b88197070d07560de81d50a9215541b881af035a0b9c3928565224207840ef8bc9079a443475989071cb944860d68467202e077c75989071cba0f345e44725837a06b4041872517920f3464d910d87d6307c0068b8b802e3572392c46719350dc68818b990e4907560ea81bd224206bc0d682e70e4a15942af81e117920efc1e6842108660d941ae800d06f245a472e41e1a02e10941b883a90b3e006c1f181fb0b862e2c0f04371a21a0e941bc8370a2d30fac1b8512183aa440c3924bc9875216a42cf4725837a06b404181df03a22dcc5e489690e4944361df83cd06c232960068e64993f06f488641d588ca118c23381bd1732075464dd0151fb637325e4cf6117533f6c6cf47259d723f6c6ba4051a2421c94652916917922ea40df81b7228619845b981b105220064028801d1f763a8c1e39101174901465b9856506ea0de4028825904b6094c153911517460a4e64f8c9b180101460c286270c4a005435882eb04ee)) (q (ReplayFast.packedGroup 6 0xd64230841f0756348a1acc04b0d7a1aec5c7861b06b2108c59a4a3b8cc214e427289bd144528c62a1913d06ba00341ef4a23875634aa34ec6bd0d76150c29c8b9b11f22d9427583df18ee0f6a342d1a715521af435d85990d0a1d4c5574685a34e2aa402586630cc214e419483210d0a040c27582b316c51a1e34d8d448d0b15941bc8aa9077e469c2cc856d13661a0402586bb0d721a14289869d22f6288c1e38687156e34aa511c04b14763402343d1a70b320f1c0bd8ca88d0b15941bc8aa9077e469c2cc856d136628c457f84a1080a1a1435787371446442c3434aff97660f1c5da4a3195fe31ea4d9c6bd06c228948c18a128d0f198429c83791552012c8d386630d0a1a1c2b68a3109ca1a042b286bb0d7226cc1e38d191a56176c3068a4906e526ce29c84e500961af435d86b91a02342c1e685db0c1a04b4524862b1366186c8bd4a318aca28c2511d1a70d0a128435784050e26468c5114a31a30628c2511d1a71552012c33186bd1446044408a8a0305ee0522511c56d234e2aa4025866506f215948c18a22a34f2aa456cc37923662b6255bc2270bae183a554d1a70ace16fc2ca86810b262adc33191d50cc21aec2a1853906660ca40e38aa9151a0f6c4de84e4956f1aec1998329038e2ada8ead1d11a89474e35e8b0787562c3c58385b8a3a31af457ccaf90359469e2b2918315892fbe680838317c52e8615081b0958b0de435d86b915b215ac2b38a5295630e045f74a4ba34e342c5628d0308763152524c539144f109c2724751944e1d445878a4a942b1af435c8a150ad22ac2513c6bd0d761ae45248b0f0cc62cb45988569144d292635c8b63174215a4524866514412e8635d86b91742199459251cf86660c840f451cd8d7a0ccc190876b8b6607a211ec329064208f43b582ac96db17845b64483890610c28e5cf5317ed47261df8346a38f17b40bd51c58a7e470e2138458a383063c66851bf886e107a8dec3c9075146ee41588310b4e20528dcc8650b4a217a8dbc1b1157a0eb28dacb0f036146c63af8736a35b18dc6a24adb80c2460a569cadb0d7a1aec5694add8b4a2b72674cce91aa6096467d51a7958a34d421c8c66958b10dc21f8c5e95832b145604c8599ee0a7c64251a5891a0dda562c6bd158a2b228cfc53f233d468669b869b1a712b162d28ac4a33f0e841ba519d9a861a6c69f5197854243928c9c48d0c61297635e8a5ca31f1d243b94ae1873e0d82566c39f15992b6e55e86bd0d762b6c2d28ae09a33349c688837d1a0129966908d0f06fa350a52ecb2114ba2992590cabd0d7a2a4c2d38a96959f1c843b94acd8d7a2c8455e8acd0b4a2b3a66bc1bb02ed2fb6150822497af346400b8bec979f2f5c5e78c93032632ba5ebccd717da063c5eb4cd7831a065466b518b8bd23512189c1690e761ce436186db01460c4c07c5187826e04ec16c80d8a3030b4c09d517d841e17428bcc30302bd45de1448100a2eb16fc2cf51738bc213842175171a032457600b8dd6a2a70bfc8a8c27f04c5450e048912b8116448e10680b69bdf00546f74da39eb200546d15121979206b288dc37906e544667ad80171b3d44567f8910d802e3722883c01d0e1d4416346875f227d41ce1f981df08e311c40d6502b808e00841a34f85838206ba7a8c01d002a37f2723c2fd0559130e27084c29bff0b3c1564df5867e302a6f8c0151bfd304616b8209066d303e6088c0f066d36961fc91050b8536562ec8d718c1219ea6b6c0151bbd335612c82208bdf18dc2f74c9f84b2061264dc40f228132460e081ac989b123c0734c49886e3c6260fc3cd078e396a5e9c0171b9529561f683a88e4b0dfc6d5470f802a36922d7d12b0d55118e00a8d82883b16dc10d808c86bf004c6e6418b8382011a039c42106f211841b9405188c6062c1af80510bc201cc20e83a907560fac25d8fbb186210cc217441d88c60d7c03983c7083911c61d485970b5d118e0c5835f00a201cc23181ad03620704148847107520eac1f583f309763a8c72589070aaa3132238c5970b5e0fac232cca31f3d118e0c5835f00e6076c63f435fa2b6014603980511f4601cc0288be680e7062c392807322b606f40d68bc9078e076c0d7829120020fac88c8a5480e71c940c58073037a06b40de8bc9079a0efc0ef81db06be17842af846307d60eb425d842f098611342258461183e000c00b8c9088c73974006870e86bf06f45e483cd077e077c0ed81bd1892178464d83eb075a12ec21784c3089a112c2308463183e3f6c1a88d6c80e71c940c581bd035a2f241e683bf03b6440c0de8c4900e63f6c1af844d089636348ab8dd686bf1784216835f08e22f5c5e98389193d01ce66b8cd500e611942258f1522ae40da392c18b037a06b40ef81db035e014439282911d6e404c1f583ad1fea12ec14f8b771ebd1c960c581bd035a2f241e383cd077e076c02887250c7133061e38678994b10cc61840738d463292037c073000201ba652c5e1085e10b423884d2993f134c2a3847b0985323e3398c6b85aa1a62601c2db0d312eb6140865a83c307840354b97849a08820c5cb97003a062a0f0c2dd038d062e5cb81e10316328a5cbc1e1031631fa33cc3ab097610bc219834a83c343ac33c818b03c12e36225913c83c3456c0f0495989060dca3a3c0151b81078602881e11f7d) (q (ReplayFast.packedGroup 6 0x15342a1855f0aba342c1f08c97006628746334a5f9a62157469a4a4580b2297c5228d31195647040bb4a4580b2271452f86610a9214fc29c8333065e0ca4190855f0aba11646818d3519561a042d083bf07a22914607915702f613a462f822714f3002c09880da94bf28ec52f89c514e6198c2d04a738a961aec879862a94bf27142a586bb147618ac2308549077e2d4c522c6610d720ccc1948321077600e401982b303962b2c5878afc9477271433080590a921ae41998329064229141df91890d36468451d83bb007200cc1598c87039613245654a3b8cc229148c491a10d361ae429f853906660ca42748a3b1a9a1a0452f855f1a1a116421b81c71539297e69f85bf0b3928ee2a7854d0d761ae429f85611a1a32dc1e8817b1832089c51d8610948b1af435d8a450d3601343408a590abe15746858cb502ee2d241a34a59809616fc35d86b9148e15846838caf02f60d2c524c22708661842523c04b009a16fc5bf4a45a2ea34fc2d0855d0d0235324e2c54b0a921ae45228673148e168c29c833306520c8401c80370066322c0af82b3188a07b460d81cb03be07044e28a590216297a523c54b0d721524522867307760efc4d98a470abe2922523c6b90a961524522867300b20eec1df89b3148e1574524d1751a85291e6878d3921ea353a522ca4500b2152c2a486b90a7213a433a8abf052206bc0de8c92948b292425d8059148e34e4212846106ee2912524c4bb00b2152c35d862b08c229242128d3894b700dc0484a498a9208f2523c54b0a921ae45234a1b838e01ba02cc54916da15341998329064243043a5915b056629241d9805903da286c5c18d1a9437286c56040598a9243042a7854d0a860ccc1908037077200241f0805903d2437a524c54916da15343a590c10ac2292438d83290666071c19082b30d7a1aec35c832f0766090c5398a7d14ee29e453d8a670b4a462a524c03307ae0ee2517c02919c918f638c8ca68b730ccc19481cb150a29040e081df18290fa6199832903960fcc56f892900fe296a1a2c5650a8614fc5798a49068a18f40068a2f14fe1af42d9858b0b7207441f48a60945f292431e800d0aca150c29f8a2f14ff0efc5704a2f868a2bcc35e85b30b16474c690463d868a1c6c8e843e9a36a0eaa1a2c34515e60d642a18a2f07be0fa455983cd18190fa62b286bd0a8614fc1f4839f15a50fa6199832903961aec35c86af182a2b5c5dc83a9038226641f183e9151e18f45464a2f8a860d145248af306b2159435e853f001a0e7c1b083bf145e2b4c5c2463d8d021a2431b863d18d21a92517c6bd0d7228bc68d8b4b14fe2cf2559c6bd0d7228bc68d8b6716aa29fe3408abd1566459a1a2c5650a8614fc1cf834514922bcc53f83bf079a0d840068c1694ff29fc68e4ad38b7e0fac59e4a7f8d7a0ea41f58d4523a616cc2c58d4e94932bcc1ac854307b614fc2b28397149229fc34ec6b90d3a12ec0d78291161e19dc3424a7f8d7a1ae45774a4986660ca456981c714fd0d161ac85650d7a1ae42a1853f068a29244de83db072e2b4c577c5970b322d2a569c6bd0d722cdc2ca8b3a94931aec35c835915e62924306843315a6466c68a801d19a12b4e1ac8af3068a292435d86b90c1a10cc0de8ca7196e32ac566c46708412ac61f58ca694931af419483210aa2175c2ec85db055e16cc29c84e50aca2de452485bf07d645a458a8a44949314e429f848f14910d161ac86bd0a7e14e41948321068a15442eb85d90bb6123c27282af035a07442da8ab11493290c58f8d4a868b2bcc1ac8345137a06b40e88a49156233046844a498d7a16e21a2d1d10d761ae4306843315e60d645588d33035e0a445248d09078e0d12524c6bb0d721834219833908ae29442ad85911492108a558c5650a8614fc0d681d115990d6635e8359146231842148ab106b22bbc56981d10d7a1aec35c85bf174e2acc2cc81ac956331845588d1a95df34441c08be286b331841ac462586e6118424686251aa52b660de8aae93eb27d40ed8ccc956f076c6734a49897619da518c58b0b65288e2ee91948853318421449b386660cbc1948321037a1c0a38dc1bd03823012214c5650d761ae452483590bba10a4306860f16121c6a214c3590d7210a425d8a490bba19cc2c586bb0c5a19dc14885650ace15b451183790a8614fc55b89b315b228c463b845d07be003c1b04ad9999206c255bc6bb14920d642ee90ca94cb241c61e435986b234841c08bf69493159c025835906f215945248a651aa628c431b861b0866353c4de84211a712aa61128cf69493292455480511a212aa6524838100a22f8a524d0ef1a3d28ee338845a93671ae429c83291365288e35e8333065e067c41549b389ce445c33b44298ace2b642b6856706f2159421483bf0b3226cc5f7869d878e06b41d691d1157a3422342cd2f078e343a214c3ab06b234bc2b383790a8610a41ed8a3108661a1469589bd0846348a342c4330d76179431b85e91a5a177431584610d0a107c69146858d7a0cbc1948427089a091457744298ada159c2b286bd230628da1acc3790d7a1aec35c85430a721984554804b234e198c34086850d3a0d641ed8b6109ca10a41d58b9f1a5510a635e854307b614e45b084e500961aec2198429149218ac5af861b069634321acca311476288c2198341137a) (ReplayFast.packedGroup 6 0x1642f7854b0a921ae42df85931a4e34f43408d430ce612ec1d3435186b617bc1f2835506a2290c1a7837486a30d541f285610abe28b41ad854f147e0dd41a783511426241c5228d3d18260f3450a4a458a9e1af43a9890714a61c6c1e68a8a94271af451b85990ea6284a51fc35507ca15842af85ef145a0fcc1ad86bd0d7630a461b8c4106ea0d445228bc486ab0f942af85ef145a0fcc55e835b0a9e1af435c83330642013452c85a5149e0dd41a7835516ce0f3451f913b14a600bc0f64a53980a06545e04a3f986e241c60943e587ca150c8cf835a87df06f454543e58a8601641ed8a2d06b617bc35e86bb0aca15742c4837914a6290c1f283ef06660cbc1948321147e2e8c64e4a3f8a8601641ed86bd150a2a0c51b8a3f078e2992542cba30a96152435c8d0b0d02343c1bb91c50ce52a0e35e833306522a0c5ac8599038e2a62541c6bd0d761abc27c8a65078e2d9450a8277093a2eec8b74a6da2661ce2532cd0b142a17b452fc59902f5294e35e86b9009a16945278b67078e32845ee818d198928b62f780590d7a1ae46548a2d009a16945278be3031a3332516c05919520d6c2f786bd0d7628b42af85611a4e34ac2df8a4d86ea0d445f18a45832a2d445264a2d8bde01642a183db145a290e2d28b4c945b01646548d010d7a1aec51685639a56158c2c48379068e16640bd85ed069128b602c8d010a860f6c35e86bb0aba349c5168599147728dc5b2856d068d28b602c8d0119520d6c35d86b902f6089c30884330c7b31841a4435b80b217bc2a585490d720d6c33a82910c7a2af43aa81bd03551d565588ca88c7b0ca419981c700b2150c2f786bd0d7218f454a8b7d0b7e165c5ab83db0abe2a7a31ec3290666071c02c85430bde18f42cc8a5707b60d3c2af8a2d153d18f635c85490a960d6c33984bb06520ccc0e380590a8617bc35e8a930b7e164c52b83db0abe2bea1adc3290666071c02c85ef06b632a40de91cf14b90d6e2f7835b157a0fac31e435b86520ccc0e380590a8617bc51d8b210dfe26cc2cc868114ae0f6c1ad834f06ae28b43aa4a3b88e217ba50ec6b90a96152433984bb0b4a0e9a50ac6bd0d762d942f38b58938b00c409880708bdf32c40de8a150bde351c65889c51a9634ec02c8d290a9e14e45728751097613940278d1b21fa28741d58a6515ad27162a585490d7219d41488b708bdf285469d86bd0d760ccc1948a1d0ac2351431b89c50bde16642c981c7155d17be50e8a151a7632c42b08d450c6e1aec35c8a530bde05cc3a98ab4938b285469d8a1d0ac2351431b86bb0d7227141a78a3b1a961a045628b4e94770164694854b0a921ae48808672938b285469d8a1d0ac2351431b86bd0d761ae4199832916d627145b24a1d80b234a468483c70a860f6c50a8d3b0d7a1aec35c8cb10ac630c41a38433158a1844113817b02f216542b68b64942b157c68486bd0d7616241bc8059174634a24e2c595038e2a3202cc753138a15248608a151a8e016450e855f0ac246b469d4a1d8a9243044e28a5f0d7a34245228a1d15160f4460a8033077128765228549218227146848059147628546a38a4314be1ae45418a1d182a0f4464b89990c3a29b4070834b068e255421b85670e8128764e285492182290c6848a1d14752a0e5528593150d29162a490c1138a342451d8a430a860f8450ecc970066318c005854f0a9a002202cca3b0a9243044e28a4314be153c2a686bd0d761ae42a18ab5155e164c54680591a120f8464b8033143a318a02cc5492182271402c8a5f0d761af455786b9156a164c5468d3b069e32c4541856b02ed285652f89c50a92430435e86bb0d72285455a8aaf0b262a34522856106ae32c46a291c7153529164e28549218228ec52186bb0a9618b41268d09084228ec4e286bb0d7210cc21b8a9d1a89016652f8549218228ec4e280590d7614fc2af855d1a1211646a284371535285651d8549218227145218a151a76157c2ae8a44942b28ec2a490c1138a290c52f8a850ac23514210856506660cbc2f3819f14292a1651d8549218227142a586bb0c5a093452186b9148a2a142198a9d8c22089c1108cf4950b152486089c514be32c4542856d02ed2a162a490c1138a0d246844a81a18242fa522cd0918e63512521cb99147627142a585490d7a1aec52285b5148618ac11e846119ea2c346a54a43938a152435e8a450b6a01645428a3b0a7e14e42478a43217e2a842c98a871502157c2ae8d0921ea3512540c6bb15461af45508d3b1606159c5404a85938a01642a486bd14be2a1452285b4950b1ae41948321150a08f467a82af1a960a8453d4a858d7214fc29c848f14862a9252fc9c50a921af452285b5217d29162a491cc947701642a489c5218234ca4e2c059138a2ab451d49c58a9228ec52f8a450b7e166c1df89c50e3600cc1dd84bb14e5271652285bf138a012c34d8a7f1475297e4e28a450b7e012c34d8a3b14be29fe0de8cb694bf16fc025866314e529164e28a3b148a157452f8681037a32d252fc9c5009a1a6c522855d0a7e01642af845914761af435c8a5f1a9a343421b8b890b2e0d2a52fc9c51476152c35d862b08c22c340de8c9894b3013435e86b915ba2b52522ca9f14772714522918914b2271402c8a45009616fc026868114be46244cc854b0d7628ec31584610a9e))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc65d81a714863d4c35e86b906a50d3e19a8577070a0d3c1a8835a870b29141a88577066a0de41adc3471a1d0d662cf85bf15f2352a1a8c3350aee0d1403086bd0d720ccc1978cbb034e290c51b8a390b2a05da1a7c3350aee016435e86bb06f210a42c08d42866b0d1419a835122b60d3a1a8c54307be00341ed434f866a0d3c006853f0016116c25f80590d7a1ae43ab8a6f14960d441e38c551a1633ac1198aeb0b262bb21a8c6bb0d722d745ad8b0115d10d3e1998329039e0cd41a7835103820d621aac6bd0d760d521acc359231a12fc35e835b00a2436c6a3435994460d121a8c335069e463425f86bd0e360d6c86d8c14869f0d1425f80590d7a1ae4199832f06520c841e6834f181e01845128adb0d3a304c529835906a20d4e2cc8597149d0d46507835314210cd61a284bf06660ca43a98335000a155c50a81c7232a284c038871b107a0f341a843358ea60d1419d84bf0a720ccc19783290642002419a802f006a072c3aa83cd0d7e1abc2738c0f098e0e123aac34522b60d1419d8009066a00d43aa919521b60ccc194802f03961d4c8c684bf0d7a14e4273838521760d6c0e083508eab1ae429c8329064228b219ad0db06690d4625f805118310cd63aa8333064207b41a284bf06522fc419a81cb06a20f345318ad703be2fe23aac3330652071c1a2853922b6139c1bb848d0ea612fc1c28a1d098e28ea3a9c3450a860f6c03086bd0d720ccc19790db149a1d543a9819f179e2986417882b0b2a204a526c345097e29341bb848d00a2310a526c345097e29341bb848d00a2351a52ec51705ee452a52bc2f70d5529361f98af4948b0d1435d8c611671290e6a18bf7032a32ea520c51705ee1b0251fc461197116e689486aa87d3138408d435186660ca40e5832103da0fa45fc8c3d03820d421f4c54307be12fc1f485b8947712fc0288d3692db25b44e48109138d28b62f082ad09ce19da514c42709cd2876199832103da12fc6128c8307e6077c5208a5c942b1ae42aa85570ce5284e35c8329064215542ab867513eb045415649bb80fa0ea24ccc5550aae19cc08b86748eaf0cbc19482408eab150c1ef890707b51d46280812e8da304b41d886c30dd1185e2df8d32870b1af435c838515122aac2c98aa6870b06cc35e86b921720e122bbc6bb0d7a01642bb86168d9b09e425286410b861d243ab469f80b21aec35c89ba8d3b016421986cd0e2a305c21d8bfc8c2f19841a285390c2e456c27246178c2e198434e91830ea11a761948321055d19ae0d785990cd5185e25f834500b20ddc23086170d3a1a7c1df83cd182600341b284330d5e107c69846afa2b60d1234fc617075612fa34ec617097e434c6834617868a185c1ba84bf0a8614fc1d284c51a62013c1d086610d7a26f469e8681009a46745838d3a8c2f12fc33086b906520c841d483ad168a46241e383cd098a2c3c3318d07182634c40068df5055e22a22f7c5c30dce028a1a2c589068917065308d20868b01641a28bd68b1301643684577967e160a2b1c583030e2d0a2a5c035175512fe666801517c50fbe246826287cb1aec8c943a7964e04144dc40598a921af42d9805886ab0d545b243858d7a1ae455c434f86660cbc1948321079a0f1c604405980b20d3c2bb918286a30ccc19081ed14b9016602c8351195206f4790834e86a301642a183510abe15741ed838506520ccc0e386bb0d7235146588d09078e06f454783a715190e161a883290666071c2a180590abe0f6c1c283c706ea266435e86b914ae28a41f78754870b0d441948333038e150c02c855f07b60cbc1908c9d037a0e14197832906660c8464e81bd00b21a721d3c5e706950e164cc86bd06b72a2c2d283a886ab1aec35c8b6b0b2a2a321a8d183069f016435e86bb0bde0d441aa804d07ca16fc2d3834f0b1211c4693434f87ca17bc1aa804d0b4e0d44238837907ca0d3c2cb85ef06aa16fc1a880590d761ae46548d270abe15746808d2b069205ec2f58b80869f17bc1f285bf00b21af435d834f1a4e157c2c48ce11a010d3e1aa83510d720d6c5ab80590a860d3c1ed435b86aa0d4435d86b917021af435d858906aa0d4435c8b410bde0f942df8bb706aa01342e0835106b60d9c02c86af09420e1430b8a1d1a860e9c34f84bf0e750e1635c8543070a0d041ed8b5687cb0d541a886bd0d722df21aac35106b617bc02c86bd0a860d541ed83e50ac627d40258a1316aa01648bd869b0a961a12509c6bd0d7614fc027845916f62d545b783c70bce342a4fac54300b20f6c19983290b26071c52b45638ac60d441f285930751158e2b183e506a2152a2b1c04b0aba0f942a1805906aa0f6c1a8835b0bde1af435d8563233a27d402c869b0cc645ec1d34563809615742a1805907b61af429c804f09ca158c6838d43078e198c5b0456380b214e402784e50d76012c2a183db0d7a158c33189f59a1e1a1451d45638d7a2dd21f2c3e50aba17bc02c8d2706a227d21f2c05919520d5468086bd0d76158a1aac35b00b21af435d855f0ac20d541f28ca91a4e293469543e586aa012c2b0835106b617bc1f28a130a96353a509c69b0cc635340278a731a690f962f783510abe15841f286810a9632ec4d991ca8a971ae42a5854915a10f9669e86811a861ae42a4854b0cea0a4433984bb236d0d562b0855f06a2) (ReplayFast.packedGroup 6 0x24cc07a42b78972197a15ac5f905b6156c155c58b0d2d09262a78582848f01c403582130169012e0258c10837f012c0df423d8096134a0bac04b0555026e025893e80cb012c8a440618096151a02cc04b066d014e15082a51de5013e15a8319056d01361248323048d012e35d86bd00b2013402785d900a632d40de804b00ca34f2025c04d009e17641a780531a8a0cd42c786b906520c848ba83bf009619dc1dd80390559012e0308335009a163c11e804f0bb20d3c0298d450b7e012c67b8d4d0976138c2128c8516d1014e1a7804d009e176419a858f16da1af435d86b90a7e0ccc1978329038e090c0ba80530c6e026c65885bf155e2bc45d3871b0b3217b41aa8b8707ae116204dc09b02ea014c31b832f009a013c2ec832904860ccc0e386bb037a08c4535409b82ea014c31b83290666071c1a786bd0d7633d464c85bf15b1014e02c86bd0d76014c64c856319e50196790858280a70cd402680590d7a1aec35c80650b06061c029809b044a0a4414f867709c631ba04dc6bb0d7a01642c1818700a605d412c8c9280cb0cd4026858f047a026c0324175865e013402785d90652090c19981c7066a163c11e834f00b21af435d8d4719f229fc65b81750462061c53485830b7e34fa032c335009a1ae4679822505220a7c548867680c3013419a858f16da1af435c8cf100c216d40e881b105220a7c33b84e318f9018619a804d0b1e2db403285390a7e08f4247804f0bb234d469b80611a6218dc19783210c2e15c42b7818706f2098c50b4065866a01342c78b6d009e176469a823d1a6e01846988637069e185c1a240618d761af402c8583030e0cd4026858f16da013c2ec8d3519e232ac029c1bd02e9013e19a804d0b1e1ae419483210ce619d427182ac809b01842a890c1009e0ccc194832100a6012c02682af06a633d42ca806486a7014c026804b06660ca41a98595038e2a5a1a9cabd00a6013402585950359014e029806106a6175c027835b0d0233dc33186650d7610942308a1886b70cd40308363076600e41ad85510b1245b42df859b077e0ee21b1c35b06520c8415786bd0d720ccc59685a703d22b1a1adc329064201841a982af0bae014c02786bb0d72351467a868105422cc435d8225049a18c411184610bd610821a9c35b1a8e0d4c30e8385009e08941b14353870a1aec35c832906420abc1a98b30870b013c1ad82a119e90d4e1ad8053009e198c1a9435b809e1a6c55b804f0d3629fc0278363054206aa029c061009e014c1ad85db0bbe0e143438d4c870b014c030835b0bbe013c1b182a10d020e121b1c36319e90e16194832100c20d6c15780530bbe013c35c8333038e29ec0de8a7f0d3632c21adc053009e018435e86b906520c84699835b0bae34d41578cf10d020a845998b2d097616945824053809a012c027833306520c841c280530b2a0abc67880658542071c53e405386520c8403082af0bb6016435e86bb0b0201340258557009e0cd42a1853f066646342ca868122d629f40e5805300ca0f5c89d8398870b018402783851a7634c42ed8a46870b012c030804f0c2e176c026804b0b7e1a046a243638d3633e21add1a11a650d661d38a0686a7351c5948cf486a3041c4d44065944a150c03283e0818f2b1c564866315850186030804f066a0cf402c86b906660ca419082af018e0d442ad81c710722134332884a86a3018419a858d009e0d443408d4519ea1aec02c86b90c1e089c0ee804e86a3018419a858d009e33d4150832906420abc06386b90666071c53d426da31e170a063c351150101860278061161e031c331804b0b2a0ccc19481c7164206aa063c5a306660c840f486ff14b1018602780610d02013434d832906420abc35d8b3305420ecc67c862b0c5a118406385bf0b4e33cc02c86bd0d76160c0c3804f054209340c28cbe818f013c3408335067a016435e86b916c623ec26f855b19e20ebc8df859d083e33ac0e0843321f61a72030c04f00b21aec35c80610c560d643078227018e33e40eec2a10445031e35d862b0b460ccc197832104c607a4063406180b21aec35c835306b218343078433044e013c0ee806105420d6a030c53f0a7233e4675826d137a018467941dd809e016435e86bb06b60a8467c826d0d3633cc8c481dd0b010186030848e86b7013c336822319f10d660278d4d22d619b21a9c6bb0c5a09341a9916b15510d4e35d862d06520c8415785a300b21ae429c83330c1a183c21981e9219a038c1a9835909d20ecc5614359866a0cf429f832900720464068813d14a233fc22d4353a19a168c8cd90b286a30cd42c690be869f0cd42c690c0809f170402785891a85013e1a88335009e16346a585bf0096154402c86bb0d7233ec1a78d530c6e18746a783cb0c1d0d4619a804f0b1a352c2df8344869f013c2a89194809f0ccc1978329064233ec1a7804f1a721a7c6a7835119f6088412683e486a308c4381434f99f643046a585bf0096354c1a783510c3618741ac83531a710d6602c836286a71aec35c8421149208821a8d0c11a9616fc2b7837919d218921a7cd5306520c8415783352182352c2df833d00b21af435d8d4f0c6e23e4595855b07661d2c2f1434598c215ba19ac3350aee0d142a1834f07b601846a183bf0d7a26cc1ac434f868a0cd42bb834f0d0a01846a18bf70666)) (q (ReplayFast.packedGroup 6 0x281221ac1a702d604141898171003e247a0d3c313065a05c40b5816102da0c9c198816f12fa245c174868913721a6421a85ff0bfa265c06b89b1057609c405f849f175e1bc44c58963136a081c36286db01f200a40d389ac8de3009c10186f101f11d6e01d80a4886b05b40b889170662151434489b9062626dc13c84a5086a45044da82070d6a0c9c34c85e502d625f417480c702c21b9428b829717c21ddc3ad86ab0b7e190a21ac16d136e1ad419386970d3217940b5897d05d205c448b87e70fca05842a283310aca10d432185d10eb626d41038be1057a071c4c8468982d605b44be82e906260b044cf89b704f21294359816d02e2245c0b5897d018e05842a283310dca145c3448565228226d410385bf0b5d1a260b5816d12fa145c3598171122e05844a489b5040e102c5f086c10eb61a24321494982d605b44be85170d6605c448b81610a8a0cc42e885a30d561dc43ba91330c861a244a4873e933f0b04359867f02d605b44be82e902e2245c18980c70a820cb40b08545066219dc372899f2282197432f8d41136a18642f285bf040e1a9c3b787770ebe2f84346827109f2265c30189b0933f031c0b68171122e2fd40148027135a15fc4c5498d804e2fd24c4c403133d25960b8816b1236081c4f6494f82d605b44f78107134d0d460b5816d06a1252e20189e4928b05ac0b6816f128a041c4a5494d8762049407a4949880626ba1acc1050a02281a189c16b02da05bc4a781051291031e19386610d2e05c40b5816102da1514198816f0dca1ac41ac894d13d624d459389a312ba145c28080c712ca081c1018b23144245042bd857d164a2c4458984a50052102403e873b06261b0c092809e92cb05b44d183270cc21a5c5938501059a05ac4f5851705ee05bc4ae8171126a1ac40b08545066225945f087770eb6443c30c8989164645042b2898d164a15e4588840909461b024c6c3270cc21a5c593816f12ba12943408642931305845f0874f02de25740b889350a820cb420586bb0d821594252865d164925960b589eb0a2e0bdc0b7895d02e224d43588541065a058413a826b04f209c45108af7164a2b9c4b18b230816259432e89130c3218a458d910f163a124c63449658aca15fc2e18b110e9a128c39f49638a8a0cc42bd9140818f0c9c330869702d605b43728359129a151419885a30ba22c8c2d380c712c30cc418f81e892b71b0c388495784d6457c0a6435982d605b4334866506b125360b5816d0cc60d461a889f0928f31e41e68bfe927f24fc78384391f8924fe21b843b1df524f614280cb127712cc080493992722fa40c78bd0927306340ca8cd29267044c09d492780ce04f2489c2870c06197a228c45100c1242e16b82408eaf072441e47558002458a3a9c43906911c6e21c84228e2f16341de43ef865a05ac18f816f01ca0fbc073470382e205ac04546ff8d0210fc11b85f28d7f08bc11143118d021682183c12b056705248d186e2813b05c40b5816d02de000437f86bf00160acc489890b123a0c1c05e893921b2027408d893b020e1c5c63a430782e20acc0b7890b02da244c35f800b0dfe00045e390d90e06027449c84fb093e0c1c188817102d6247449e851700260532378c6db0d890c4637886f322161b6c097831101e90c1e1838309064204ba381c17102d624740b68913023624ec0838c468dd7145c17b814a85671afc0058703178e007c35f800b0dfe05ac0b6816f128e253438d810712c61d5427d86bf00161c0c37f8c530e3605bc0b5894d02da251c083810512b61d5c4b18927056619bc3a989650ece1bac39e42b382de05b44a3816b129a1c6c081810512b60c9c18f82b2924f0cb4193816f0bca10dc1258c5d12ae13742f6869312c91d5e8698c588eab05bc0b58961013a039a3a9c6610cde25943a5c2cd0d191c6e381816f02da1afc005800102d6311c08c8291129a1c6c03d81b08e3705ac00086bf00161c0c0b8808b18391c0e35f86ff0e060004005816f02d625340b689470e36046c4b1810717960054638471b82de05b44a3832d02d60c9c073809d12c2030412089568e071bfc381801f17b51c0e38b80010e06009c0b5816d12ea05c403b808b17851c0e196816d06621c0c38bc0bd069102762a0809c8e0706744c446ff801a1afe5de8015180d1af61c1837d17bd073628d8a288393072419281cc8d77081c20585c28d7309e425286af81ee337c051469f8952123a34ec3c1078a1ce234ac2790c7d1a1e00c835e8d0b1324211466d85b61a5231bc037077118c62ea83748c4b16341dc4617882a02d22fcc5f90c2e0fcc1fa90508c2f41841f690548bf33b1c76183eb1d89178e33b867d0bb21a622e0c5b30b7616c610791408b370dd41bb84298a3610a22c4c3c9068d15de28f91788ae31a042f94563a3621a322a3c4c50845150e1c183468a7f104c2e94539a0a60dfc825452f86fe0d1a269c28901c9069e2bf81a6897f0df41a444298952026a1c5c38b00c1107e10882d100b10f9600b801d1b9d0ece01b858f07750e163148bac86c712ac32e435b8a5614b4297866505d644121aac4850bbe10b21a9c28b0e2d0d3e1728267227d0d1616f8696866f12e41468100866b0cd401f8043124d0cd64c6804112250cce25484b701d10cbe2d885d0836f1a5c2c581b70d310ca600580d28643) (ReplayFast.packedGroup 6 0x1b94284873f0a661dd436a86e1003e17442d186ab0616245c1a889e1004e25244e0401f82d6069c1848127128a06dc4a784a502da25cc27a8161065e14cc13c81711236259400f83518dc21b543f3432f824e05ac0d3850713c906de184816b034e049c0b6832f06a206dc28486e486a305ac0d3816d12e6049c4a28541065a127c24c84a313ce27a44f086e5053625941ac83a70cba197c48986290bfa275c4ed8351058e02ec13882f10ed90e9e14d896502d627b4197817112360cc418f85650afe270401380a50da61d342e185a30b4e07a44e6435982d605c448d816d12e6151401d803f0df2278a14dc54506620a6a197c16b02e2246c2a28331081610244f689e1053715e48a041b7824e05ac0b681a712e613d40b8891b128a05842a283310e7e1cdc299876722161b5437081b713da45044b18579138227841018275122d06de093816b02da069c4b984f502e2246c4a280c7064e151410381b70bca1a641a885930b2a278c4b6829b13ce0cbc4eb82712352245c01d86f913c10cbe0b5816d12e60b341968327065e00ec3a8824b8172092a197c3270662073a14dc16b02da25cc1938331017a1a8439e41b782d605c448d816d12e60c9c3a589f10d3217f42ff89e713ae09c44cb41a7824e25140b8816b02c205b4193816f020e142c48886e50d6206dc4d2840b034e1a5c34c85e30bca163c14d894f0bfa17fc4d0899501ae13bc24f80bf0e6e316489784c708810a6e19381a70d2e178c2c785490d3217940b8816d024e041c48881b7134a102c0b586e50d62142c4a2854504f2129419783590ace266c14d816d024e041c0db89a50a1605ac37286b102e224442058945094a031c0b0873f0eea28f40a1435982c2349432184c114d90cbe31a817102da24444d2840b02c215142b285810c861d6439f829b89e213bc4ce90cf1341069e14d817102da049c0838911036e2694205820702d61b9435881a70a162514063816106a219dc2798d490b7e3504197894f04f21294360873f0d161d64321432f82e205b44888bf50052009c4cd857f130d0a6e0b8816d024e041c48881b7134a102c103816b0dca1ac40d3850b128a031c2a0832d02c20c9c2d186ab0ee61dd43a485c30aca0c4c34b835109e61cfc252894f0536197a189c3270b16178a14dc5e50ede1d7c3ba816102da13cc346873f058e127c4ca8603134106de0b5816d0dca1ac40d38171024e041c48887d90fae142c4a280c70a8a0cc42e891410b46050435583510cee1dd427981b7129e258c4c68986836f05c40b6891102c212944c4873e834f05b40b5852c824f05ac0b681a713d614b40b681a7134605ac4f588a3114215141988127164617448a08141074e14042d1816f12ba0a6c59284a5061205c449a80c702c21b9428b86ab0eea1cfc2018b128287145c52b4141864e06da093c16f034e257414d8b25094a09e4184816d134605c449a816b13d6058419383310d12049c16481c714e9049e0a0840b040e1b0418b81270dbe03d20a0c2070286050418b86d30dbe253214dc309034e05bc4ae816d134605c449a816b13d6031c2a0832d02c20c9c1ac829b04ea09c45108ae712c62c8c372840b0a2e0c4c34c865b06a60e9c30c8b110a02128c52e431382de25740b689a302d627ac0b085e50c0617fc58d83a709f6127c2b1430982d605b435886e48537069c3448359053605bc4ae816d134605c449a816b13d6031c2a0832d02c20c9c1988317227e1b4c36f83130ebe2c441978a21004e1d0c58d83090d32197c1d385791646102c2ca80a514ea1a8601d81ce865f069c34483590536031c197468982d627ac0b6852d85ee1b921acc16d034e268c0b589eb064e0b141668ae7086a0e9a197c16f12ba05b44d18171126a05ac4f5854102c20c5c89f86df0ebe0c4c588835306122c6c24f80bd01e90c4e36f86d30946245a184c5e50bfa0e9c280868c853705c449a8203040e28844b18b22834f031c0b8816b02c205b418981a7020a0afc48f829b0a4a14b4295849f094612944ff89f7140a0c24372832f06b22f8410182071386252450143598a8205ac13a8271138627643018352865f1504196816b0eee1da435486190cb617942fe8990861305ac0b682eb0dc90a6e0b581a7020a031c0b6829b13861b94189827502e205ac082891f0406009c15f81610a8a0cc435882eb0de22f8418b81250eee1b4c052852708161aac50185a30ba10a6e0b581a7020a05c448f8313018e05840b683270d120a6c184826b04f209c44ee8a0513b2258c501840b0dca0cbc30c86291402143c35487750e7e0d6421ac5ff0d310cbe0b5816d020a1b940b8891f08160afc2a0832d02c223fc32e8bad06b2281c33b85650bca354434687650ece1d2439f86a10d750a6e14d81a7020a1a240b8816b123e031c0b0816d064e1514198843503f2081c4e88a03065e17444a485a313ee27ec37285e30812144c34b86ab06b231a24c8c68d140d10d60d3810502d610d44ec831302e2247c0b08689057e1b1436d83170da6245c4fb894914060c9c4c886990c12265c4ff443582c2069c0828689057e1b1436d8313017610d407c4997817a007c07c4991834e04140b5816d064e0cc4503898b8b2a071c4b649498a8a0cc42be9140922f00a420487e781f20494052468982d61adc35a8a0312c6))) (q (q (ReplayFast.packedGroup 6 0x4e2370c29f21c51b7e1e383c28dab14f422f46d388be10b2368cec704623b9a2f1c2310bc517c60bc83490ada17c2350c2e507cd19de00e86768d2b3aec00e8ed88d1300546b94687846e178a1c8c39108ee0dca33bc0151af519a600580d88c8712b406c4607806618161ea83b88bff005c6ba45f3a33217ca2cdc59b077917de26e83bc8be7446c1a445e38696297c2f945ad85422dc22b1c2a121c514ce1bf83488a5b13a400f44c18546088a24cc37506ee0ee421483bc88e3083c0f343b3869612ec1df83ba87631ac452043a782ce255a125c16904950e2e0b18a5c837f00c40df414185ca05021a7c2bb069d0e161c4838a86b7128c30241fb8bb616b2093c1fb024d0d662c5911e811f129404743538a021d2a0d1c561001e115c89e41a183460cac0d0435180361a1a197c4a50d290c4e00589c486171774319430985ba249a15bc4b112250ad601b8702856712d41a9429b851a0ada12ec4ab0709091616d869282c308240f341418576099c38841278b52170a08eced71dca0fac76f410b8416031e17f81e681330cac1928240812f03dc12e87050dad023e13c864080ef06ec0bd406f8bbe1214218401f82d605b408e801f02820c9c19881c700ee00ec037801f02da031c0b88925125a243c174850b09ea0afc159812c80ef01bc00f816b02da04740b883270a8a0cc45ff81cb038201dc1ef8947125101de0b5816d023a007c0378331064e072c5ff81c102e2249449680770cc2243c15f84f5018e142c0b78909065a0e8c2c784cf0e6a1bb409580b9017602f4491892b1b2a091203bc171064e1a5c6448667125d01be00f816b02da0474063808f00de31e404b803700ed025e1df83b680df0efc0b8816d07460f1c4a38c7500de00340d9806b005e025c610408f82d605b408e801f0282007c0b5816d023a031c2a2808f013231e41ef89bb0216308203bc077184102660b5816d023a007c04c8c21035a00dc0b8816b024d03be2798667099d0266063809780f606b2047c01f02d605b408e80c717620584193833102de0a6c5ff81cb131e25545448a7109ea142c17482bf011e31e415a86610766133c61087350e62025c04c86ed17c21cdc077812a856b0c9c34b8c890cce2a3a047c3a9011e06b214dc17102da0c9c1988a1a849709d437841ed8aba19142c041b78aba19142c141a7898a0eaa0a0c1bd18d9031e0d38141003e05ac0b6811d0626320406389f30b4e25844e640c782d605b408e801f0282069c18983270bc6163c063817106620c7c15f824b09ea06dc490829b03da01d4368803b007a072c4e5429b82d60c9c19889d50352071c4e541b798f206dc640424b990231e40b58a09036f169c2d28470834f05ac0b6811d003e32240d381410b2a0c9c19881b70cce071c4e441b782d6069c0a08595064e0cc40e389c6834f05ac0b6811d003e32241938697036d023e0e8817102d6023a0a0c01f02d605b408e832702821a5c64481a7036f281c4f886691419069e0b58141003e05b408e8c89034e27ac33189f2834f05ac3338665141105060a0816b0a8a0cc418985d113f9050600f816b02da0474193854506620c7c18985e30ba232042c78a03141616ac63c89d3074a07b40a089f8811f023c0d3414187be042e0178702818f007c0b5816d023a151419887c912e625f43e5810b12fe17448a08141018d042e0b5816d12fa25cc08e801f0216031e0638982824f0744044410b82d605b408e801f021632041938697130a178c2d385a50b1e11c463c410b82da05ac00f811d0216049c4c141a780fe3082093c3270d2e162c34c816d02d61f2c0b789430f92092c2fb897112f6035c05f8c46821705ac0b6897d12e6047400f867f018f199c33b8c88803f1504196817102d605840b6832702de031c093801f021604244a1890d034e25fc35b8207081606dc14d85a30dca0c4c17586970d56260c3b78773225213cc160875f0e921c4c34685c3094a17942b2865f13010a6e14d816d024e007c085816b02120c9c34c8983034e25fc198898a853706dc0b68127003e042c0b8816b021224340d3897f0816081c35b816f1286031c0b085e50536260c27982c10d1a1d9c39f849f094a25ec4c0860312e21b94138835a853706dc0b68127003e042c0b8816b021224340d3897f0816081c35b816f1286058414d85ff0c1226044bd8279094a13bc39f86e505d60a5c18b429b864e1a5c0db816d024e007c085817102d6042448681a712fe081c35b816f1286031c0b0854506620c7c4b882bb04e21b942f182eb0b1e0c5c5f086d30eee1aac2d3896f03da01d41d8803b07be072c4bb804112d906de093801f021605b40b58109036d092e30382b4834f049c00f8109021605ac0b681a7036f141c4bc41a7824e007c0858109036e069c0b5816d0f961f242a283310ba245040a08983058213cc3598171121a05bc4a180c702c21cfc29987670dc21a341258975005219dc5fa424b8bca06dc0b5816d0f961f242a283310ba245040a0898302e224340b78943065a0c9c14d8949130225ac13c85e9004e25c412580f8836f05ac0b7816d1286128c2528975053626020d3c01f02d6049c085810902da05c4486840312f1007e0b8816b034e246c4a58127128a06dc4a784a504f20c240b5816d034e25cc27a81711236031c0b085450662) (ReplayFast.packedGroup 6 0x98a000c0d7140e001c00080d71416007c04e800f0ea10276196832706620c7c628401f81ae001c505801d141e267a003c0d700020074671400181ae0d9c29d82b101ae0d9c00f816b02de03940738629000217942a0832d0a8a0cc418f85490a9a153c2b0855d072e45040cf86bd013a45640f385b502d9000600f80d7140e05ac0b780e708c215141e58001000a001c018803906b20f7c0b88a0f06c905c600e8cc319b62624665416d8a8a0cc42e9832d034a0c7c0f7891d185630e45e18c3513be064c51985a51469007e06b8367003e14ea04ec17102de05b419385450662027401d801107c2073c05c83351672257c59b8a2b07df15a43a0401f82de05ac0738461064e0c7c156801f097610944e740d782d605bc07280d707de315c49b8a09065a05ac193816f0a76175c07386290482283421984390c26158467e453b8a8214ec0b5816f18990f2e0b5816d16a6046a06bca0902d605bc072824d141e05b40b783cb01ad284608d82ac926f28240b6816f126e1d4400780d5141f10cc506c16b02de46640734937926e31940b5816f01ca093464a8c4a926f24dc0b5816f172e0392505c16b02de28fc0734937846608bc65942b1856205ac0b68327063e24dc157803902310ac629d82b094132f9400a8cce939f05ac0b780e7091a333c00e8d1286230f340e083108d7b273c35e8cfc940f007466749cf8d7a34141c08bda926f14ec193831f055e139400f4931833a161248ec17102d6247235ec6bd17d60dfc68b491d939e24dc4988085123924de0b8816b126d281607e845501a9114e2298060940712b4259842c9403085c05b49ff9d6a3aec1f58eb292ff0a941508f448f570c6c18c82408ebb0c0407447378a261ac410385a5225908ee133821f04751cc628786650d521d74346462788b6189c22e45318a623dfc4bf90828a6314c484784cb1f0114c626384c51f1114a619e917e899f0e94278873707f31cc4267431586d20fe2186c531062a0c3429485a50b86463c35547a78f661e9c00487a503521ea23d3c7a703521eaa3d9c7b10f6600224fec2dd03891f6617f87d893f7084c0e247338e661a323fec7fb0ffa00224fcc41100ba0f7a4eec41713b927de16c813c93e70bcc0a546f184f61bc24f8c13b01a527be2af83930b0927b64f68f551e9a13147a549eda24e132c2648fd693d7400c1e88e5e93d341047b184cb204525c64b890331ebe132c80f497192e213242628f5c92e325c47b449e793ce4014805843b1e19279e4f38c491e25279e21f8439205d279614280e493c30aec4f049e3882e174a4f0c26f1801277610d80b293b7176c21749d985fe083c02c49d7894e146c03049d584d20f9a4e9c60d05b609024dec9bd2279274646687570b2a23224e4c4ab0c8e27224e6c5871397160410c819c9393195425c80e901ce271e1808262938b013c4e1c2af05fa046a4e0c0050262046a4dec365085210ba4ddc51d01cd26e62a78283050e161a4dbc86b10de0da443949b5a27a26ce25380609363070c41d49af8a9e2e724d6c595119926a608c851d023d269e0ec81df2059269642f88330b2a218a4d1c2a11b61268601980391c710e9e17783a687171ac41c545f78b1e17da4c0c55d1301049e2008126877700e41dd49238072248a303c58d0c0d267e0b7816d01aa313a4cec1310231266e1428242932f13641de4995867642f24c8c0330931263e16882ac931b00546fc498b898e428a15ac037056926261f5842122d20d0c1d443bb8b1e0eea491c58f1245261e2078982930b161c4c1c2190ba126062eb86450c1925fe264908892fb085c05a497b882a0e824bcc27d04c525de75680131b8d1d462a084590ea125d6394846e92e72e648c8452d8026376a158c31f064e0ac42964971898e40a24b7c233098125b6109873c92d704ec06b49658542371a4b1c0131ba925562eb895492c3443c4aec14d0d8f1b1c3bb43b786ea0ddc1bc8461084a12ec8e483b692af006474649558c8a184a4a7c6450c55253622d861292970a847b44571846615c21b1c6150c1a0a1c1b146358b1e18d224cc58d093125261198fd0928f06f487b4945863a071a4a1c3f3075924d624383768777138c1dd475182de0c9c0b6832d0486035a31ac3bd09ae1d42308c29f216d166e78c80191d1d0ad615a859a80e710e403987528b3b05cc31a859d0cfe184211ac383032a08d2497c3d1038645d22cdc59b0c6d24b6273867c92570a0432f4929811e42d407b45f1887e17c2493c29f1f0924961e8834a8ecf10e487484208e9f00747d247338e661d9a37ec2152281066637d81990dfa1d3a335c2a50cd51a1e21f86869247138c1de4921845e05e2377c01d0ddd247e25d90f0923706f406649179efa0a7c8274913846243b2488c29f035d243e23c9136921b0df46f245e3886e178a484c37d1b7d23fe7da81931f35228e21c8d8a876710e41d9871a8fcf06f45a342a38546438a2b9cf530ae60d1a3ecc20d00b11f2e21b84391e611db61be817715c615ce2cb85728ed3129c22d4759827201a23a8c0330dda0ee23a6c215043601b23a5c3bd0a3613a23a1c06920be01c239ec2d7038d1cd612182d901a91c462638b7306de0eb2382c2cf04850ec60b183b08e070a7c5b846f9822a1b92378c2f900b11bb61ea8060837f1b540df46e585a6)) (q (ReplayFast.packedGroup 6 0x1ebc3d687a3000600141ba87b515422a7c10f80b70f6604c415646c18ca619542ab8003000a1554145828705020a34191831b14f62a341ba8a8b0d821ed43d787ad0f462a742fe8a9f00c22a8410f87b3055a0abc26a867295432a4c29c8a66953f1f1420b84110f82164c3db4a9d951a1ed452387bb00c2105c20887c10f6e15ac1a190071be606347e046c186460cac0e386c09537127c25188b29533114407446c194f619543298a8d15160dd432485570aaa0a2c143828106460c6c48686c1055a13848b98a978bfa19ca360c31b06460a04143828b0ca6192432a8a7b151a0dd4545890d0aae155436084e122e617f433d490d855e2434433881910d221ac016896514ce2a3c0c78a9584b2384a547c2a11bb52436547881b103e207410f85391bba24346ef45398a720e041c19046952736d47d783811f692a3e547883910fe225c0b9802d1b6a2a466e282591b652a3e5478a85005a087c41d817311fd2a3e4b28173106e2a2610f8a679b92063c6f2496592ca36d2360c6550ca629ec546828b050e0a0419181390d821f6c3e987cd0faa1f5c3e7802d043e05cc6da46c182ce19543298a7b151a0a2c1438281051a09945338a89017602f4433881910de21a4435883510e207f417284a307fe17f443d86b30a021b02546c415073e11ec0304a89951628fc544881910d221ac0168d89053e363a545c0030a9e2e32544ca89150e451c04380e495132a240b98837107220ec0be821f005a3722544c81303522072543c81502e620ca542c81b005a2202534ca6900c129ee324865505020a3453d837501ca03a4541c51f091d2a0641f8369108529fe41d80bf02e628fa53ec7db0fc60da43ef47e1817e02ec3f04a7b8ca61954002855506560c6c20a8061016a0e7c1bb851f012217040f44a758076071409e87a500861e7a539c061072e11ec22d4a718f4605f43d44a6f82220392536ca6b00c1299e15f82c9058a299a535c0e914d3147c0724a65843212b414480610b8a067a363c1490d8e1aa2531c6b7040a300231fc5110a2e23c2139c5eb04e618fa52fc0c30481296607580e705f2454252bca5702ba296452b800514bb29240484a59800a295c28f809103a2146c2ab855514b22cbc33e4a598a3e146c00289370242296452e8f9908fe0a7c85384c7114124de002804f05f624da52cc51f0a3600140908a2914ba0a8423f88a1098a3e4252bc557000a155400e8a570a36147c52c81eb0b66083c0f382fb0cfa048452f8a2909123e1a52fc489213529768378a291ee9296652b801d14b2122476d4a598aaa295c2dd801d03b221641f98489212d295e00e837700323b6a529c4710b6529461d28422949f155c224842c8f5702643d581e8949b0f242a64a4b8416079a524c0e722a603aa523c557085a146c217447b88f60dda522c029004e21ac40c857f8afe0682521c0c1017e1e7a302c0050aaa1812515ca2b1069240648088e70bd621ea4e9c5570a9e013414289d2820f000c00288a1020e1ff2520c54f081a103c2c049cb8342153c25b8289139528fe77b8efb1b163c0c1c18193103d28f61cd8a3b147e36dc6dc837d147928fe51d81931f3a0e0c51ec8bb0ad222e251dc82b105a159c40f479b8006155c2a7873d038e034c19182df033a1e6c45e860f10f620bc01588ae8ebb1d740af4a3985aa0aba51bc8ab0b56214a51ac1c11c7128ce0e08e2c945b25fc516493f927e3efc7ef843f1e0128b67dc829f1ea9264e4c9812a8eaf070c1e687569453132c5144a2b908203043e74a29854a2282512cef5045e3dca511c2d103892886108819c943b2874117823720d5287679e82311e4d286e2b281a094330b7c50bc215038d285679582311e81284e001800505a207240358213038d283e03581c8941b0ff41d283f6941708240f44a098aae000c2a7861501b63c62503c1d9031a20524d2c1d91349277e4c98352938b001416789c493b32764738829f1c85276615282a11c79275e0de8e49078e39324e7c899119e19940e081bd1cad26f60a78118936b007429848f38b2e23ca461c8c3017a1eda01fc03d007e20f2267c50707fa133a4b6c003000a01ac4b6807093670bf46ff499f8342204c3d288491082155c001854f106a184c06c85eb017e22bc78381951e7926466e98e1304b237924c4c565127232340c98bcc92bf081c051444d801e1134000416d81ce03ac259816c926f046c16982ae923b0b8409c48af915e36d46e182331b1522be4578de9046e363a457c231045e365a3ecce111b7e08c46f2475187260d82378c5db08960002376c15f063a02d2362cf9305423dc235ec58f05690006000842c8c6b104c518454d915a22bc2ad4001800226f22a2c0010fb1150600089b488a70004229453b800226ca24cc00113b1114600089d688530004378441f800218d21e5c0010dd90e160008990866b000424c433180021142196c00108510c9e000841e863f00041c2404b8002012a11ec001047905d600081748137000404d40618002018202cc00100b10ac630084b10536197c12f80e883df00dc38b41cf8d620bc436241a5806a055c8a14171829e2aec0b7c0e702db09fc080416b809a21a206bc0370c49027622b8364803f0764419400180022f6400080151979001e0de85a080030004196816b063e05bc86c80e5090a) (q (ReplayFast.packedGroup 6 0xee4410836106ea207c22c84f31212109c1188829074a3822267c28b051a0a1c40c828101de0c8c195831b0c92195432684cf082a104c368c82b0efe208c0028555106216cc2d281e9102a023403f86d11d51133e3d1882302ce206c001854f06ea207c25180290efe105c208882b10420d8435b8539043e207415682af020619842678829022e039232ac28b051a1e8c32488230a4a0a1c40c8281103603bc2a7832b0636195c32981e9102a20c42d586550b0a207c20b89f48cab205441180050aaa1054206838f0efe02341dc807f0bf23aec12c8ee88ca715943d1816710361554191831b0b4617142db882b135e451c07286b7082a053c3bf82ad040e1aec40e874902811926146828101d21494146828114d114961468281095603a2285c029103d08e641080f99056165c40940ef851603bc07c88230a2620c207cc0ef050e03e4437851310f903e618d828d05020a1c329864901de08e432a850300c20c8c397850b0a2603e2285c4cd0006221410f86d71136034c156811502222354285880281f30a2c07786550a060184132828d04721cbc2938525000a1554191832b11061054206879d0e020ee410180b919ca03e401d86dd038a1b0c051807507e201fc8a38a871b75220e07782810ca6192432a850300c20a3414382390e5e224c54686d68eb7109c30a472f805a009c36085130f3a105445f46c1916210543c743a191fe06340ca8ff684731ee428987c681df0a34191832b01de0e8411c44ef80561ed21d0c28d01de1b043bc83a10f6e0a2c3d182870f5a0a043d786490ca619542ab854f02e613bc30a911d06ea1ed40158a91152513be145828d01de1e8c14387ad0d821de41d087b705021ebc32486530caa000c2fe80d909de1b5e45b84cc89df00ac3da840d14d90ec677b81931e050e86146828b0f460a1c3d68003000a0c8c19583bf074217f406c87bb14ea071c3d2806d02e604f45218e2c87430c8c19587c50b3208e60e387a481df1b04329865505160a1c146826506460cac11c80ef1032208c3bf84030dae071440982c303fe0e844108041076217f42cc882e8763206400180d9104a04f424f80bf09ee1f345fd89aa8743103403083a1073e0d341bb8825065a147c24f88290fe220c427783b08daf0a2c07786c1050208e43298655051a1b5c39788208daf000c002832306560efc3ad40ef81de08e436086530caa000c002828705020a34191832b0636009c3c386d70e5e1d6e0e3806c8e5f10341cf8a6906ed1b5e3c281c50f0205cc47f821f0f120ab415789230dae1e3420683de8daf1e042ea85970f2d03be11c86c10ca619542ab8003000a1554145828705020a34132832306561c0405c80d901a6115c2fe83a1081a0ee407281c701e201b436b89f112661cbc08181110cf603bc266888311161d6c442886f043e226a445c83d139e23323adc3a50eb5220e4458875043e22823adc9eb1c0a1ce60c78dba81df208c4178821105220741d280ee8e031924329865505160a1c140826506460cac39c85fd0e02206c40c8825116e02fc6c74701899a1c0445b890d110e02fc6c9818f1b151c06266878510de1c0443884030406363424f80bd01ee1f4c36e813d0d861d6a39cc5570006153c00285550c2a1ce42258a73081a104c1dc81c700da294426688830e0221b460f8dce910722dc44188910b262232528c82f1042164c4154739886600142aa845b069a0ee439c881b1032208c41088b71bc629446f048b7921a096445b8dc4921b36cc1178d8c8e73116c266890d073e1ce429b8dd91b9a36cc6c68dd1091e08bc2338872921b0ddc351823b8912018211cc6c10c92194c001854f05160a1c1408375047244f422b8a8b08662434440881f12f608ec4c88739031e36d2486c90d005a27d6014877e921b0dd411d87391bd6377c5668de28e731c0439c88b7045e206c0c78d928e7300746dc470190ce20644c88259031e371211dc3751bb237345668dd084730dd436086490ca60a2c1438281047208ec39c870110361dfc01484f31322242411788b71b1924266ee837d1bbd22de11782591b311ce6433881912f62a842798733152a374a399c18f1b960df46e6470192f62a84279822f1b261b660c78d8c89e736e44848db68477194c14582870502220440f886b12f608ec44b821f099b299c6da423b850e21ac145881f0ca61954191832b06360ab4157823b0bfa22cc0e38a7e84771984081886b0bca155c2a78615117a116c163841b09c222dc2798733099908e60b386c10c92194c32a85e500060a2c1438281051a0994191832b063602e406c80d30bfa2a3411d897b0e02220443588bd0f161acc10182390db2225a11cca8904711c064bd80610006034c06c80b906ea155c2aa84a315421c0439c813b00762a6433d890d0f12226c2018c2c921b2a3c14f8965031e36aa39cc5570aaa04c40e2890d09b619ea380c00301a61b6653782ac8477059c40d88191046207c417877f09460ffc35982c7005203e436c86db0e021ce411d84f3103a27d44144a8d800603642278375153929ee411881f06d2209a4bdc027005a1e2a360c6490ca61954001828b050e0a04146832306560c6c36080d901a6113c22b85fd12f60dd453d8a8d153b14dc24780e8951b25ec2ab8555016e04c402d82ad0cea243253dc00301a6) (ReplayFast.packedGroup 6 0x2b464bd86d8959b02ec05e8870959703b407242ab958e0aaa564c219033d2b1e2aa8ac58b821732561c95309e60e0c1bf8fcc958300746d949539b6e3f040c98f9c8db3364c36c8d8a8cb3356c6b4818f1ab916be35885ae8937126c2518952851b12e4146865c8bf73ea46eb8195206d0b1e2ba82c71ba915d60c6818f1c1d0aae2ba83250d32196415585fb06b217322bac659055615d41ac85d2957f3c9479484371e3d2af67808f3904623c92356c2f10d592ae60b988af1ca2064c72249df82e624fa32cd141064a1a5a2fac1bd1c990aae4ef8ab90cb217d42ad91410b9a0c941554ab9865645022dcc6b105d616e44f04ab78d62143c310914c93bf17ec2ba832b0cb104b617b86a880f3277c0964021804207e403c80a2956b0f4c0304ab38a3a02424edc44b13b50ca60988328956300dc2fb475b8bb619bc3ad45498a9215443094aaf882a022a556c48b00c12a463aa8a9116ed2aae26a847c95530fb40f84aa78b1628c42dd820f018d2a9628d84ea95471b5c18181188ec7178419f91128e1308240e3434f8a3a45e2153c2bb043e0d3c38482a68d1b279c0c6893e862f07f4161831688831a343b18440883f00cc20f4429859e10a2235c7130e5211aa54fc4b50cb52a7601985f695330c6419281e6952b0f440e085a088e7177c216847300c12a4e090811b15230b4c09e4a8d9c5e070c77b4a8987a214ba542c20b228a067253fc1bb035929d613d82630632090a12fc02304be18ba292c52500c11c9653a837d0e4929d68708f828e6b1cd406c4a73864a0cac1214a7184f60392537c3d1068d29a6227917294cf461c06a4a51895a03524b5c66912d523fe28788fe8f4f143c3d34a4d843209f402c4321817a13ec1904a458b1616d218ac3ff0629066e0b384fb017a066a51ac517010a16ac4b049f5851206724f8c4011b49190628482f10c3a1aa48b28640825b1404166812c939f0bbc28a814c935f005470088af19a926ae25480608e5f0be419346e78812128c01482710176339235dc6bb0dce1cba145c28b00b115f62ed844f085914fe10c857d0a7d257e2fe865e921b081c2b391088aeb15d48a04321864204aa47fc61b0d5123562fe865a916f14740af46dd837a28d224ec3230db909ce24e82728eab1d548ac488389720a3432d47a78c421aa218ac50d06291dae1b4846e8e5f102c4af4701837a0704725447d8bbe11f421846eb818a040236ec32503391b5e16782fb00b11abe0e082510cce06ba32bc62110b919563d687c10f6a15ac3ec44ef92f613bc3bc46538aaa16ca324c20503fa211a2f7c85911ae169c46e44878bf2087c51b4287800600143d3402380461922078c935073d03be3ba86f70dd5008e2438287051a03bc01187ad148a00b43c2841510d503be145853d090e03bc001854f000a155414380f110de194c1ba886b0bde105c20888770b0a0ee41b0886d0ad637cc6fd8e05068626dc1d28871238621d22f7c28d050e03c43d6865310d6128c140886707f6121c13287850bde080c8a380750d5d194e14380f10502219c243855506560c6c20a84130ed617be3c2886f000a213c046817d00fe35d2125c32b0636451c0f480750b4617ba011c5550046092c292c4130b65092e011828d05020a2c243824b06460c6c32783a1043e1492327c54f0b8a1612292c525005a25ec44b841714620aba292c003000a1ed43d9802b055e1de420b8a30832315542dd4023851a0a041458487049603bc195831b03d2064401183a1043e0b1c292864f0ca61ea43da85a900561f0420b87788ca700b44bd8855082e16a445c464f8f7200b44584525858e0e840028415011a1494318c7a9004e1e0a292c1df07cf3a748718ebc858f40d40ca8fa680470a34145848706560c6c0f4828104960644002855507ce1054206838f011a0ee416380230ef10b1e01387b9058e1ea21f3c54f000a15542c28375082e103c4bd808d07721ee43d48779058f01fc4ff424b8f5e2a1401384150f0d0646538817d005a009c42a84150f0503c6125848701de0a04146832b063603c40c88865099e07a2125c0ef039e121c0be828101e2224a116c5550b8a16da0e7c2c71b910646449832306361334163821f02fa22ac43282ad228e053c07240f181de22bc05c84870aae000c2a780050aaa0a04146826506460cac18d824b0fb21334163818f03222f346e1822d01e219342d98417081e104c31881c707720d840368dbb09e636dc5268d5a81e3168c0f481db0f5221440e786db01e10b1e6eb82311b65092e35880ef115e02e42438281051a0994195831b0aca133c0f4864d0496216444287b905da07dc0be81671b92375c11683e684971ac424380ef05020a3419185ab0b4a1ea4428885f05e2105c2bc878310aa1a642518863058e092a267c5550b8a16ca243c0ef05160a1c140828d06560c6c40c84cf090e149432b88230c92194c0f48815106216ac326cdc10dae379a243c6550c9e193426782870516206407780030a9e0a04146832b115e03a406c80d30dba018405b848708fa01741cf836108b11b7641887d91046000c2a78555082e104420a882b0b660d841ba881f0b4a13cc48486d78462385a32ac28b1046193c32684cf050e206407780030a9e00142aa8281051a0cac18d88af0fb2036407486d101ca147c030840f0826)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xba40828369092a05241c5c46f0e561bca149c38b0a460a4c44b83df0ffd148e403889f07bf041411e42938006001424a82930ffa200c1758369158a1aa2149c495047a04b4082877111361cac3b540b7a26e155c31986190aaa198433a867305f2039c25c80b706ee1b1c27b83df0716148c14988bd11de203c46d849506d22b1409645238f921f8c1c58a7d0fb604b424a8ac489ef045427b438b8a460e2a149c6c70aaa155c33991370c6619d417c80e7097202dc1bb86190cc2048c28083df05260e2e293850f0a260e2c45a4293a26e15542ab86750ce618cc17c802301ce12e405b837702460f7c28081650d8e1ac430c86610bde08f417b812d0ede1dd43af86f706a605342f280750cbe2a9c08182ad064a153c14989308bdf201c40185ef0ffd0f7e01185570a9e103404d84db09ae0ab44c78325059e0f7c32f8aff069a18521efc40d000600142bc8a3103d20f7c04887428d8f15542ab8673226e18cc33a82f901ce12e405b861911e2204448288dd0a22058c35986c7055a263c19282d3109a1fbc28085ef117e165447e8579193517be24a836907fe17ba363c6b311ba136c08a809b00c21fbc45f83fb0a0212541b485ef92ea1c4a05bc5570c66155433a82f90ce618643308a13016e0c9415681030bde2c9411e8b228bdf2004467823d8c7e0bdc36340b7816e168c2aa91370046155c33a86730c660be40f4823d148a10122ccc5970b3223ea2e3c9a510ad0b2e41588b9108e2b4c43b423d8aae18cc2aa867505f202dc2d181e9226e008c03286731426039c25c866109ba0b2c11e44058bde46e42d585a911f90e2e469880307162372165c3550006001403880e7004618642ab854f127611341658091015d0b2e1fd8003000a01c420287ed134a0b2c59185ab11a6200c1c5c4950715101640088cf10ae28d446042cb800a02244d285c703b6307c75a40b78a9e155489b80230aae19d4339863305f2284c07384b90c32000c0028661080a0b2c05b84e106aa08f4156832505a601c4466865f127611344ef81e909fa001404489a50b8e18d24efc5c514612696419859910c5233689b80e70afa0cda2e3c5c700f601fc40146359c4a0f4476745c78efa1e7451a86c089fb024c20a86c10ffe22fc51a8854816f198489b85550aae19d431982f90ce6284c20282cb01ce12e400280b709fa253c2e382ad064a28c48a0841701162a9a2e3c0030a9e136c030863506ee0d8446644fd804615542ab86750ce6284c25c865f146215e42e340b78a9e155489b80230aae19d4339863305f2284c07384b90c32000c00284fd06c20d944ef865f05661174593839308a6031406584db00e20ab419281e9016e022456b86d115aa3aa44d28fa693bf000c2a78365226e039c22b833689fb198489b85550aae19d431982f90ce6284c20282cb09fa253c1bb88cd8736171e41d8599117913f689b85550aae19d431982f90ce6039c25c800308b213f416782d313bd13f6011800304862ca2165c0230aae153c2aa854d100220f4466863f059613f42f282b30e0a2c82202c4050b8e0de41b980030a9e0d842aa91370046155c33a86730c660be450980e70972186400286611656116422f84e1018a032c1568071064a0ae40f4819d16422b5c3268b2d209a3f0c83f86e11ef12cb61bf83d115e12cae89b85570c66008c2aa867505f2039c25c865f0b8e153c1bc8673085a2c9c2c2819d00060c945398b29855a0cdc08a80da964f291419285cb055a136c0304a45800a15540ba85d10a6e0ee427345c78006153c1bc8361226e008c2aa85570cea19cc31980e70972101432f85c7085228c42e2823d00ca12e422c800313bf036c19b48e9906223a442689df10f9171e2a785c70b0a082c52244058aaa155c33a86730c660be450980e70c321012509c98f022a284a202c5e50aaa155c33986750cc22c9c31f84fd080a12544778599108513f646788cd05ee050c3b787750ebe1bdc1a981490fba040c27bc2d30559101620284f709fa1fb447380c50df12c9e3f9880f0b322002592c7f30b32203a202c40507162c8e426859912091fb627e84ff0fd92c8640088cf104221b441e81630c7e0bdc13781fd0b5d2c7e0158780820f041c084810510112c6e5618b1b163b06540c6900696372c4c6f949c99392018258ac2fb0ce92c4e39984f29623147417e811702bd2c3e75d818d1d512c362d4807f1d192b7e0be85a91d7524660b1816912311b6617c8262824b35a40928daa87631b6456f83b096131fa453e87db0fa21f7c2d4856b21212c1e03d8ee4960b1fbc3e88a350fbd2c0e28b895d0d4d2c0628d806095ff12d41cb4afd8a3603aa57dc4b901d614740304af99e6e3cbc8648f32888313e42204af7805a2bd64a98df3031e372a047c08f094a03d685a80f49303260462d81ec95e7070470f4af19c7e39e473686e11c952bbe01b833495db0f348ba4aeb83be2e82574c5df086106662b5819895cf14dc2c685c095cb082c17f81e895c304c489c46f18ac21bc256fc18d032a3c5256ecfdf04663eca56dc19514392b163b8872b08dd1ab631086ac922b05a40b28914936b0aa433a4577810e15da2a9c9b512e10aae155855315892b662fe8458886b0b6c21a4ad790fa21bc3fb8a35109d2b5654381730fe6213441f8a3585e628d2569c1731585) (ReplayFast.packedGroup 6 0x153c2ab861315422c6c117887110f210fc21c856d214905262a7858708260922085c10b0326065474e412f83b2077c81a410b9d4e063475c40b7821602dc757410b83b2077c7fc40b783b63b1a040c12f021623c417b80810c7e02dc2ab85550cc2292407580e710ba09fc36c8675113e0a7c0d4814910861bdc50c877511d6169c355425190ca186c430412d9156186c453410b810204b4097863f016e155c2aa8661149203ac073827f0db2098c33a82e306320c740e38251057e0bcc21a810b10d10bce15f8163044e042c429883903ea0b0c17485af04de067440e42e9946e226a085c6b102c60a7c0a491a30dee1dd435582e9033a042a174c1a90b5620fa15fc30d1155094617482510c360c1c4554251914e06a44304105820a08bc1188f30820b252477e4081825a04bc31f8163016e1984040825108ce292407580e704fe1b64131831d057e0bcc53a8105079d0f7e43e861b10f10f3e7fa8fb3033a378c1ef818d1061041605b812f025a020412880eb05e629d4073827f04c6155c36c81630c7e292418e82bf0a9e1984261842d08660f3c22680c5033a0f847cd8f4507be22ac08287ee87c30f846e485331fdd0f860b183df11561fbc4188105031a36821efc61b114e2184416887903b6074c2dc43cf8aae0e2e0b6842c85e702dc096808104a2039c075827f0db2098c18c831d057e119c0e382e90aae06f47d9842d0afa05b2174c84d0c36212215fc5550aae19d423384b911aa10b400e8ff48527186c30f8892850b240c310888e84a30ddc11ecd6d1fe1020611e825111e204bc31f866110ba020417b8eaf03b625740a14081825e020442e4251800a024411ec0b7149108ae14187048453105c2d9412d816e04b41bb9059003a3ff2096c0b714b208ac11e80b7025a409c11485550aae19f414284bb025e18fc8688292825b02dc11485550aae19f414284bb025e18fc330812d04a20a4e212842300320074249838b028d094633080b7025e155c2aa812d0cea19fc0028fab1ece04641288e690262331c78d42858aae10b4818801d06ee423211ec5550aae19f4271812f016e19840968f67050a076411e8a4910c90a162aa85570cfa138c05b800514ba3a62096c63f053e22ac17b812d14921dd442986f701020532114c0eb0aaa155c142867d097619d4219812f016e198452480e704fe12cc13188d505c60c6418e822905260a7c455885303b6076458142939f560a7c0e381bd107108a631f823d029223c448186f3092e08a2142c0b714b10986062811a84570934075412f825e201440888070a1e02dc2ab85550cc2292407580e70fea09fc25982f50db219d433e88d50976203430d849711fe1dc4114c72b084611b2097c0b70aae1554114812f14b219f2114c0b70aae155452c8674825f201c24988110d62143c00180050cc219bc3fe82eb0452203430d88ff0ede1dc43ba910b225e44cc13987f701ce0b6c21989d3050a02e406182430f9217940b282bf09f61cfc097844307f600ec1e7834107c22002114c0eb000a000c33787fd004602dc1318a4906320c743fa81c703521fca065c067039102de89b80b7086a008c2ab86330c3200142aa866106ee032c33e8521077a0b5417c82ad0206039c25c806105d216ec048822915ae058c31f823d11ba21942fc82f3010a05248d186f704c220c4137822b1432213456a8c27062d08ae13788dd10ca021417985550b7610141ef822b1d5109862aa85bb05f201640f9872f149a213420282c318760a4c7544229800a02442aa85bb05f201641de83771012201c40888030fee14143fa82610bf20bd42d587f10e5e293410b87f310161df4161816900fe1cdc1148ea885d300142a28499011628c40f54261900620441fd81f3000a15542dd80910fea0bd42d586a90ee61b0c3a482610efa01fc58780a28577063475d4261843613f437d880a8197155c319826101950a4e1148c008217213c40a82e9040a07f442f8a191065032e05b866f226e10d401185570c66186433080cb0526058c31f810b05761ac417b812d0eea44a437b814d00ea2a9c0f58b0515ae0b8402c81f305d228d444d89e110450ba642989e110290aee455887d0fde20c417482bb05c209bc1ef8a1909320c321efc8dd02c628c447e8a632346053403a808503d62192085c293016e44dc0118661021622ac3f782e100b20844105830d909a0c1e0d48864821718fc2ab86330c320bdc09687750dee053403a810b160a0b840d086450d310a4e89b80b7086a008c30c8003000a19843fe880710221f2440187f705d6143c17086a900b244a414987f10422082c3f981a90fe90a4e0f986b105d627840b48989061a1df410d880a8197155c319913701ce02dc33784350c32000c00286610246059414983070d62148c28783df0a221ff417586a922520cdc06580da8a23186433082f7025a04143ba889b0dee28d40a6885300ea2a9c0f540cb8972008c2fe895f01960acc2bc87f70fe2202c10289e087bf198430c85230a1e0a4c0738377226e000c002823d0ffa0afc17586a90ede442c19b80b9025613fc27d88010e162012183c0b70cde44dc07388f1102222ac46e851105d20afc08283df0a560c1c05c833687bf19bc455810505d223c428881490de61cac30c836f08dd0a4e14988f1102222ac46e88bf0a22)) (q (ReplayFast.packedGroup 6 0xc942c281391c8e197c2be892c8ee3092c20680810312194c01183770a7a155c2a781c90c7e1dc43c6826d0b0a1cbc32e865f0c661e4439980dd007a13bc4268847107e1694707478d81020ddc329824b081a1dc40e4863f0a6e0014046878d007a1ccc1f0813b0632057a3c6c405109a210c423883f107620cc2878207150201fc4f8477183921dc413684051cee23e447f47718392153c2c2872f1ca235a40c68e62849702040c48653004614f42ab824b0c66196c3c681c90f2200fc3b888e911f306f472948e986ee072401f87710beb1c040028555077217d41f588e391ae23462cb88c08ee3155c319884d1086211c41b86211d0e169441f403f8ee200fc41e47918aae15541f0813b0d1e0b4c33a478d8a6e000c00286d180da01ac16e83e1038e0c74104808d02bd092e04086530602092c505853700060014046815f141e0f862ab85550226044433e424b8312020418086530a6e15642ab80050aaa0ee4125808d029e07a419291170cea19f434c85fd0855092e20c8081060214dc0af84c30312194c0f584050046037413186190a7a0fec2ab80030aaa19842bf821d00b205d415c8675086a0b8434780d30cbe11744f788e907c2192412588af04de18c434682f5122a1e44471873711a1092e43988770a1e092a1f0c6d1103106262aa85b30102155c315818905260a1400285551292101418181e903d609b4192832b04920f8420683b90f1915a646c856911ad1e361bb853d0a6e155c2a7855502020e6c55d844d055a24b21f0c0810aae18ac0c48293050a23f44a4840504da092418181e9064a282c0f583770aaa106455d82ad0cfa1e344ae897514760f8448185a511f125d6849801d20712576002800300d21f7c3c788b111b2235c41f803d0ace3a124adc8bf1172169c42a494986ee425c00e903e85270c048a8428585260a1447648fd8f26101447e82890ed523f62088003082a153c1b0858106ee23ae35c86a49113427c83d90911dca3a0c1f691bc8d4b153c2c085570c5622220c4c5570c560ddc04080030a9e15540c48415082216041b085b30d4a1e4c20286b9111320c441688271476186c854479386062e9235cc2c7147a3f8a0c4c5570c5602040c486a589fa03a2149c29311e2187444444fd860225e2136c30309f9092e13686a48313155c315837707f600142aa8661031210342d983b91292092c418877f1056209c41188210a1e081c30d85a50d4a425c850877307da0fda125c9490492155c315824b11fa23ac3cb87c10c36080c01386b91b8a063c6ec424b831225242aa85b306f209242ab862b040a15a43c986b90f8e092c4ad87b88d73009c35c47938f3a1e4c360861b12b7169485449498aaa16cc124890311f21e643e1882d11b2009c2d28574831325240c487bd87c223e42b588ba87c315a42b688b88313252427782490aae18ac709818904971ef43e3861b0f8506266df8dd30312155c3158e1313220fec04086b911f223b43cc888f0602098c1f0824b03b2094235cce130d721e7430d87928d73374c709899107f602044ad88eb11120c04131824b0d72076442e495b86ee37ec29b83fb01020a4c23383010d72383403a84c302bd252612485570c5620c4416877f104e1e8c51d881f0c3600a4709408f84f2023a39cc4ef0aea1b3c1f58dcd1bf6063c6dc46cf9c0a1ce46e745759b8215d46ea43e184ea080c05186b90d9e23b436d83e101ed187e3de87b50c3e1e92482c1eb07621dfc4158815161a208a47fca81107523ee01386b8919b068401f80f907622334479c7cf106a02ec3d248cd8aaa00141dc884b0bea165c1d288d6807f1dc401f87ce918f06f4727484b91e6231a3b8c84b007a1dc2425c77b00821f72407c1bd146520163c3821f0f111fb62fe86988fc70dfc0c690148f930c940f4808c8f1b14dc2ac8005011a07a4192813b02720f543bec0c508551b1e2ab855502261b1a3b8c03f0f19010e1d28844807f00fc02187808a9b07242a688da8d5327442ccc5990d51164e4e88003000a01ac0e485930b32212a2c9c1c90b32164c423476f8f0200a43d2476b842e06723afc377015602a40ce81c90e5d1cce3e78a7d0e011536477884b0c3e22f212fc55704bd0f0e00284170006103c2a7841306c215541dc83770aae1d3410a82190b9618fc39783c310760b942a643c380562c6c56187330cb20b1c6fd8e0507a20f0a39fc1bd15851cbe41388131046187c40f4713841e07a237dc00301f603a413d80d88d8f044433d46a9908e164c425466f8aaa00141dc866f107620fc4198a8100fe3b6c0288ed48cdf000c2a783610aaa00141dc85570e020b942a68369118118fe3c987810f1e1e2c30fc3690e0117be16e8a0e85cb01044eb42a785ca0a9a2dcc5550b6d14ce2aa83070b6d0fde361872101420f341fb452b853e06c2293c25512b5148e0c686ba8a43283427891548a2300142aa808d082e16da282c00503c602ac046450186a614044c944fd841607a224bc4970fea01fc3be4497810a01f43c1449395961e8a22dc0230af62b22221c00501210f8624b849511750f3e58487cc861b14f4002855508b60f4c1dc4307841a079a179c37f103d0b8e00281e903d6083404542bf8a9e155c3098003227a0afc49f8ac311650afe1d8854f0aae184c001913d057e21ac56d88ae857f) (ReplayFast.packedGroup 6 0x18420983ef081a1ccc60186c70b250fbe05c808101be1554002851f0952018420683b908261794534873303921f2434f8389071e06843db87e111660b943cc877f07de1e5a459c84910260fbc42347e1919623241f788208f6f07243d287b705ca1de23e4c5cf0f8b155c3164733826225b22bac5750e661f4a3ddc3b1101e204a346c30303d1173e071808084e70afc1c0881881ff155c2aa86748197018425980e88103032c2e7806101fe02042ab866104e61a3421687a7896218aa305c10520ae182c7d7468d86ee1a32197c003055a0b4c16780d281eb09e407a832e8dab153c0ce81a104321602352c02d005220643b587848d1b198404080ff0b9e032c03082730aae000c2a78633226e037425a84b10c96191c89e8735009a06841c0886b10e220643d689e7127e0ec457b818f087210fc852438183420134001854f227a22bc29c8105070222cc3528824870324fc3468a1d0702207a139c5570a9e271c074833306ee12e450184b301fa274c36a89cb0b0e0afc412882d1036209c40c883104e60bc48b287a68efb221442885ab11251dc63cf87a5007a1de23b0c16902ce1de23afc0050426082404647598aae155434789b4883b00142aa81e308391cce2ba8acd0f591cbe1bb85570006153c0748333097212cc07e913d1396274c2c38613057e209c40c881f10461f3441283690182041455f46d58c3212e414982848b9f02042ab85550a3a173c33982fd05aa054c156429b8aaa16cc0f5840512ae3c5a07fc6d50536032c04080ff0dbf054c03046d585360c8c06580811c8e173c07f80608a1713bc3bf850b0f451a960168ac315b61eb229cc5390742207a337c575076220b4412877f0f9a17ac01e8e348b2b08bc7f3442b8a9e161c3d18819103e28ec3bf80290fb110663e087a50b2a1f1214dc0e904f60a6c1918023019602042ab854f0856391c20c86130b9e018419884af0656008c2a7858722820ddc18d85550b8207a420288ea8b9f155c2aa851d0cf9106604083230d3210622bdc1bd102515d652187e10f75153641a88770b2a21ea215c08106560c6c0a781e70196020401180e902a601841bb827b05360c8c19585570a9e155420c85bb0d3217443098249080a12bc12d82c70d490a6e13e80e88197020400180050196103c20b8413053610ac18d83230046106450b869900da1e4401f854d149a03a22a6c37702921cbc27786588857032c20b800308260a6c1e1840f0a9e0d842aa800507720ddc040819d0856153450c868f00da01642ba87910e5e0c0c4bd803f0b7635946b08d630dbe35aa2a6c42b0bca032c1e184170006104c14d819d081e155400283770102155c33086750ce60bf427b8a1300d600fc39985750a9a1cbc4bd80791abe1c0c6ad442b81960f0c001841305360674207854f06c2155400283b90a7a14dc04085590aae15ec33a867305fa05d438284f70856034c22f457b882e000c209840f0a9e0d841bb800514321a64601806d05720b842ba872f01a600fc399827512f61d8436a88af10e10a6e06583c30006103c2a7841306c2105c1bb853d0a6e02042ab80050ebe15ec2e78a190d3201b418c82e10c7e00fc14d85c503d2023406e815f0c66130c32d84590cde0a1445a88c511be0d0c73a429b8006103c002841700da104c1bb855715920a6c397862b05260a143ac45cf8af61d7c06583c30826105c20783770102155c00180050aaa19d4339818905fa05d438284f71426133c035803f01ba0a6c5788633050a26dc7378e5504623a222bdc75f01960f0c2aa8005081e0ee429b85590aae15ec33a867302ea10ac273857d127515ee3af80cb0786105c20780810006001450c868f0af601b43c843c38b920f0a2bdc40f082e285c01f8003000a01b42aa855700b20c0418186330b7602342e787710af60a1473480191c511dc629e80030292040421a85fd01b51d7e0658413082e103c1bb80810aae000c002832b0646008c13f8289038e18ac142814900da1cbc20c86990f2200fc3acce551cd2063c742441986460c6c2ab85550cea19cc08b82ac8313155c2aa867505fa1dc2065c54f0312008c06584150832187e3b585848aeb187c3dc4419883202040c4865301961e4c202841500460ddc29e85570cba197c319868f0602016410980ad042e092c39744198102062432980cb0f26101420a80230aae153c2aa86750ce62c443af8187079f1614125c2c70aea3e9c0c98fe2819702040c48653004614f42ab824b0aca197431983010ee2032c29e81890046092c2b2837712be000c2a783650736106210ece3311f228aa065c0810a7a0624011824b0aca197c2ab865d0c660c0406e865306ee000c2a78005081a06843b8843512be1a3c89e80d900b2087410480cb011a0f3c4828acd0f6a1de43d1802b1625087600180d90a9e44f42b281a1000a0b2c10e81eb029e1d6448e872f0e660ec42b58acd0f691dc62ab80050aaa19d4339811716221f24723424b849610341df81890ca6008c1bb80030a9e00143b883d50efa01a43c6832714161614202808d11d10c9e2ab8555064e084433a82df00b123a6772909f14aa42423c6c31912891df62068537010215642ab80050aaa0f843c6808d02be1d7418c82fd02721df433e478d81020f840c48653004614f429b85570a9e155418181e904da))) (q (q (ReplayFast.packedGroup 6 0x49407fc9b301fd0a9e20783b8824b023c00180d3024a15d4407428f8a9e08742c080a503420a3a10ec54f004612ac15b4125843a049408485cf0102153c25382a703ae008c15bc9310cbd0a9e040851f094e018410e800301a600b408485cf0aae153c2aa81d70bfa19d4339875b061a073210ec00301a600b408480810a3e155c2a780050aaa08742538061081e0ee41b081cd08be0a9c307868f07110a9e0408555000a147c2538061081e0ee40e68557152d09c634c8674843b15d400180d3101e023a0e5c66f1031049601680810a3e001418e815f024a083c0464125805a0c94723800301a6023c08485cf0aae15540eb83750e0219d434c85fd0aea007454640a58a9e1b542c383b10855023e0e4808f005a042400185cf0102147c2a7883710761e043e7876f04d6128c20480a50282204c10181250172299c67284a7007e018420781d70b0a0ada092c8131076153c02681cb017a21043018587109215b409241cb9b12363c3818d8a814b000c06988f3106a363c10f81ae811f00b408485cf0102147c3d781cb0f6a1de4204879f0ec200f404781410f4613bc13480a48283000c14186d5033a29cc04c860314cd023e3bc879f007a07fc0d987b50812000c3b080d30f5a0a9c27787a3011e067418d83230046057c72387c300ea1ec435a80a10d860502047c3250416391c143402d8212000c2e78103011e008c39e80d3005a1ebc3bc879f0f5a099c162821d036607fc01e82a709de1e8c22d819d04161f0419287a90d6e0bb44a085750fda106210ec02d039707243d2402d80060424047873d01a6020425585cf005a26640e582710bfa15d410e42718046153c32f8271143228842c24271907620d43b788ae843b19140e481a115a2204a0e5c0810956008c08185cf11aa2a6c0e48837106a1f3c420826b058a0c82016c51f095601841fd80230ec200b443588670fa61e14352826b007a02965df80a4805b008c081802d03961f6c01e878a8397147c2558061036600fc20782c304e2000c06983fb0ec20d6c25181cb005200f434686cd0fbe1fa412a82590e6e1fba0e5c2c302061dec3cb878f01761adc3998805022e1e5427a8507226204aa016c2c304e2000c069821d06b60a9c01680290efe1dec0ce80bb03e6072a153c68d1ab608bc6ab421d858609c444087db0f1602ec0ff81cb97f61ccc71782551281023e08480030b9e08741f782c90daa068410c8323050615940e580d30a4e0a9c45d87b511021f6c3c5886b007a02ec399808f1c5d0a9e2e78109043a0fbc16486d5050606842b282190646072c29382a70f861e643f585f510f207fc37342a78b9e04240018661020608741f782c90daa099414181a10aca086419181cb0a4e0d6c06987610d6a128436887410ef21eb40ff82a70f62045c3df86410f8d1d06014877b0f0a02ec399808f15191cce71881bb1df1023e12c808e86b71ebc3c387d510ce02ec1ad46d18d9a1a3425086b50ec219643bc879f08120292366cdb303763572346cdb50376357a32cc2591251149e00180d3109220ec47988350f4a1dbc6c58d8f04621d02164c761105a206c40f87a30efe1f3435a82790052102405281c91025029616481ff007a02946ae85271abd0fbe084854f030e13bc2c3865907de17d42b687db0f1600f40e4883a8beb1e643f5803d039221221f7c1090a9e061c2c384ef0cb2173c6df81bb07de072441b43ef8212153c0c3858709de06046e9421d8212173c0ebc54f0b0206840e481d7103e1e8c409877f14761f34014803d1ad1075e0e4854f0b0213bc32484cd0cb21dc43de8dd30382212441d8847106e101c12c86cd0313070487b41098212053c04081d70bea155428f84a900c2103420981c9007e06242db8405003d0626040851f09520184084814f082615542d981ea8213075c0c485f5010208741f780df0aaa155c08483899c8e19f2084c00301a6147c2548061081a104c2ab854f064a0c8c0ce8149039200fc3dd88f302120b54307854d15722982084c6dd0392000c06988cd10961f74084889883af06242fa85570aaa0f8409d918103ad06262fa821d07de020406f851f0952018420985cf0aae000c2a785550c5a16cc0c4868d064a1a64499861301a6109c4a68389150517d600180050102147c2548061081a1b4210ec0050102147c2548061081a000c36883ef0102037c2aa80050a3e12a4030840d0772104c2ab800303921a3419285b303121a643c885fd007e034c10e840503d6053c723867d09ce456c2fa869f907e211c2d2884c843b072410e468d8392020428f84a900c2103420980050aaa16cc3468189011a101400f803f07c20b8409d401f8392389447c801f1cc90fbe00180050102147c2548061081a0fbc01184130aaa1ccc036869f0e7b10d44cc47338f1a072439e890b0ebe1ccc0af43ef87de020428f84a900c2103400180050f5601b43c6873d0ebe057a3d5c3ef0102155428f84a900c2104c34fc5b30102037c2aa80050a3e12a4030840d0772155c001869f011a056c34687ab14e6299c19781cd1ae11a7e04080df0a3e000c0af831906360624121813b0482164e30480d487df0fbc0a7815101021554002851f0952018420683b90826173c001809903ce1cf403689f7007e15542db85570c5a101474380511cfd0fbe040851f0952) (ReplayFast.packedGroup 6 0x8246e9430d8a9e0e22183c08100ce12a4256854f0a7a12ac016830d060e0e2610881a10ba21602183c209060e0d6e3c68a0a8413153c2c382fd0412174c197c7bd14750c360408067095212ac016800504920c34193c2fd01160582186c08100ce12b42548249095600b40028307011608240408067095a00b406380e4860f153c2c3850b000a022400c8d8082c3155c2aa8161162a28642d942fd90aa21842b68814849312a4255854f034228842c0807b8646285a033c06714320b7c124807a8593076c74e42c783b63af2162c5810b0a008c510407b80f6159403382df143200b4002808b03d604242028ea91d763b1c3c681c719ba0cac10881b704c63ba412c8787111a148c40d407b805a01ec108819f04fa134a03dc2c500f600b403c42bb857602aa162c067143200b400285550f1a022c0b085b6857700646e942b782861a9c406861d0ff101ee03382df1432072401d877f0e1220ac2058207005a1fc4330881500f6028436591292376050c41840ff9d72076c77240678392000c002824700c2019c207874d03c101e6002808b03d6092c07f810b015635cc0c78d7480cf091c03081c9007600b42ab854f000a1554330878d056e019c0af808b02c216dc15d80230cea0c9c202898f0b0a040c125865f105e1f342f28078857715542db8a410342027a15bc1c90f1a000c002806b0537155c2aa867309ee19d2124c1c7041216e204fc09f0492001404480ff23760a3e3de80aa848f02042ab85550a3619ca0afc0810aae155419686728283153c2c081a10856142c26687bd0caa22bc7088dbf1ba609d44358879192a128c32c4109892e200c3c7807b10b103fe24b81df10b103ce77386e11d5102b615d8d828157042c6c0409f8a9e161404f87bd058e3f8a04fc54f0b0a001404487f10efe205451d8b06805b00b404f8081015602b407980030a3e02c429e841506ea13840a8830713ba123c51880df0226155400284110772153c1b085cf0aae2664202862d003e10d456c80d30aea042412d40f38aaa0014001851f016210441dc89dd02be073406f83190636461c53382410aea0a6a056c09f01562c4401685cf0102147c2ab80030a9e00142aa80f300c21054208841706c20ee40568071022615dc0af81cd01be0c6433a808f027210d433440ad8102147c04f80ad0f1a057a056c02d0102147c0798061082a0dd405680ab0b9e155c270848f02a2266416f862d00460162079c0ab013e000c002853d01fe044c12380ff0102000c2a784a9094e44f449180f281ff020429e809f005a147c37640ab815626642aa8005077a02ac04f802d0b9e020428f85570006153c33e82fd060e03fc03084150822105c1b08141015a05d4011808e828300b404f82fd060e105c20285550b76020406f82d507c2173c34c801f015e153c20b84110aaa1014001841506c216ec10b808f0b0a10d42fe80d90aea28fc084c7571e6903fe016809f0a7a02c405583e10006027c04085550952147c2a7853d0a8200141de824701e714f41ed40ab813e020428f85570aaa057c17e867c813f00b42aa80870b76020404f84a90a3e000c2a7853d0a8212ac2e7808f04361742047c5570c5a15542dd83750a9e1604202808e813f00b404385cf0102147c001854f000a155403084150822105c05583750a220d841dc8405013e008c10e80f302b60162079c0810aae153c2aa868f0eb219d433982cf0eb6139a04fc5570a9e1604316808f83421ae4418881b105a28ec30e8974805b020406f85570aaa00b407f80f3013e1cf421a808e81e70b640688139009a1824363409f8212000c07f82150342142c01682d9044e173c2ab8005013e0c6c18e8243048218b43c8878d00da326c079881b14762642079c2b70999027e08480ff042a0684285802d05b2089c2e780810a3e155c2aa83e1136604ec09c815f0cea00ec05c807502820184248809f099a2b1c162409f8a161e8c40f877f01e6102466f809e8283000c2a7913d0342142c14782c9058a207c24d81408593000c002840f143201b2162c1a10a160ade3de81d6851f06842668de5103e0dd448442158a9e26e44e641d79b7e01dc3818d69026236aa0a0c1a10f46206c4168a3b04f219646e941259c42388c12c8e2881ff00b41f080ff005a0b8434c80810a3e03fc01682e102762474334810906ea129c2e78557089e17f4316848e81ff00b42ab85550d8e19d417e832f0dc900b608480030b9e020428f85570a9e0014016803b00d601a407f80d30282075c30a8125042a103c0e38c9b00c20c8c2558a210b0d04962ba800301a60a3c0f982110249075e04085570aaa129c03083d90ed2109c339414181fe0014001802d00d201ac1df803b0212173c040851f0a9e155450c82df19ba071c0f982110412161409284a70a7617f41e583d906ea1d7c2db84050d7228ec47441258a9e161400180d30aea0ec43d1881b1056207c3bf849b04d6101c51740ff800a000c0168069021203fc33f84350f3633742c9809881ff266407f408f936619d2016c1090102147c2ab80030a9e155401681251366023c0268a67094e01840a0867b084e073422c83d306c105060928c03011f00b409281090006050404781b30b9e153c0028555056e10d430481d70b0e44f406a8099193600fc40783b913ae230c3ee42b7805a)) (q (ReplayFast.packedGroup 6 0x155401e82e306321a6458a403d80be00b40028091007e040c033813b043a20cc3fa885910a21e0c0b182ef0a2a100c0ff814b0dea468c36180a1007a1f4407281cd109e0b0c1338c01187e30bc1188c26843b019c01f802d00be0874148800501220adc15d421d800a024415d824f023208740e680e4843b21a40d48834839b0b644cd413b80ce00fc4918005005a024402f80810276048408c8125097604bc1ba807b043a073415d421d825e2144429821f109e29cc16c8243050626e4011881513c60a3a0e6c12f06ea093c0e6834d13fe0eb475a41f583b63b3a0e6c837035221fa09dc02d007e019c08182a9039a0994011813b043a07d215bc2b7000a024487180b682770a44002802d0122019c09d82bb036104ee0e6802300ce0014016809100be093c41987f510b2214409d8861150e0b0c28a86b505120e9c3d4424f816e08c415b41f5800a00b4048805f109e21bc3fb8867106a21e415d816305de14540fa86b513e6468c0dc8c00839b019c01f8103000a00b4048805f0e0a05d410b821b039a093c15b82bb046221dc437886715be206215dc2c91d510ade1638ee6849f20cc3fa885910a2213c40a885f02c60bbc28a82670586298c8d1814a839b3a7c05b8a87109d019e01f8923000a00b404880810212019c03d8375025e05861238c6b0249019e0168161021200fc002809100ce0a4410f8119057601345398131015d019e03381b08277017c4198201073a217a033c02d02c200fc491805f0cc2077c17680670276200c3f981f5039a1fc40be826919b2408c7d383f1037216bc40841cd80be00b43f981090cc2085c0ba826500460a24141880d0f420aec35a81670586300489482b7102104ee0ef802d02c2042401f80050122017c2a78085107e0e7409d81750046073405a81a1082a16020e6c54f1046160c0be8569206904ee0ef8109042e29cc41182bb02fa05cc7d3406782761fea01fc005005a0244033803f073a042209dc085113500fe002802d0122017c09d803f000a00b4048805f039a0c141c488330fea2164428851505de058c15e829f1d263a44611814b049e06d48af4389853e076c749434d82fa05e2182c85303b60f9a09dce9f016e03ce0de883280cf019c002802d012210140794067807e049401680810a9e0424097813b00ce008c255865f060a161410b805880cf04ec040803f024a00b4084812f00be153c2c081a10a9e16040b0832f00ce0aec10ec99b01c904ee01f85570aaa04ec0afc2db0ce904ee1928081007e04940168109025e058402f82bb043a0c8c192854f0b02067c1978066825f12a420a8060824b02042ab85550a3619f2033c12f10a62a1c10f8fb4807f00b402f808100ce057c0928405000a0244001813b00e22774084803f1c46389c70f86e11c3904ee001800505a61b94156813b063601b4382841700c2129c321412582be019c016805f010214d412382d5055a0c6c092848b0cb5049620280050efa02442ab80030c5a049409d839d00d904960028091000601c44ee8109007e04920afc15f18d6091a0afc067005a02041c4840f0809019e002802d012202042aa815f00ce0ef41ad8b0108220424079ce9701e63b1a033c15f00ce0dd4002802d0122020403d81cd021210441a683ef848e0e26030835b895a03921a6c00501220dd403d81cd06b60b54156831b0e0a0d3415d435b80363f3a1a6c2310036425215dc84f10de02143fb41cd81e63a5a0afc005005a02440af8699000a00b404880670aaa0ee41ba815f055a0c6c382831d0006153c1b0805f0102155c123867309ce073415d86e50276036403684ad00c2105c10e808e8577000c2a78361000a01c400f8485007e1dac61989dd0b0a0cbc444415f80be000c002832505a601c400f80af007d019e02f802d05760c9416a82d302be019a15dc081095200b402f82ad06360c7438282bb06b60e241a6809b08b211ec3854389805a017c03380c501c90d6e002802d0122017c00180db02760d6c30b806c86b71a640af42bb8952001404884610aaa04e4033840d065a46ac03083bd148e0aec193c0b502110aee74b8ee116e63b8a033c0050122000c038871d021200fc712405f805a02042ab80050aaa0724033821300b6017c254841500c2146c123867d02360b7c15682fb0327024405a41618ff22214042885080f717e405b885880bf017c510807b064d017e0e4806700be058405480810a9e064c2c28587143212ac12380608327017c1ad85550b660724033805f02c202a4109914082c305840f5405f80060724033805f0a9e0d84016855507120e740c983270b0a0dd42db83e110aa217c40a8ac30ad62c6c3f182ba87c3077c1258823010a1fc21c4c02d0885064e001805f0a9e0d841098555073a02d430283750b6e1a54124885510b227fc19388150b0a02ac0c98b12864f153c0d08a2100461602124c37501120924183837f03b63ac2183c1db1d65092645c85a91161082613e80e48113076c6ba4067805a001410481d10112020403384a9095a153c29e84ab0492161c2858307061a1bf4197430d83b23602183c08100ce12b425482490a16153c25585871ba60cbc04080670952153c25582490b0e14f437e42098102019c25484ad095614f4016854f000a0c1c10482490b0e142c1938dd28413153c18685870a16) (q (ReplayFast.packedGroup 6 0x2dc415d414181de074402e802d010211840028555088605042fb83bd097607b410481db084a3ada104c4251dc507b600285f70102118421289a6807f077c01f413b83a20aec0ff813b038620f41e683d11d9905060a0802d01de0744030844300be01740408003000a07b41bc812f081a042403682bb03fe04ec2d4883f0d82010446041ff9dc21d5c00f41ed828200b407781d100c2110c01e805f00ba020423081ff0412165c0f681d102120214208880084130204230802d00be00f402e80ef00c205040ff81d10412042420888d08413017401680ef03a2018422182bb010200f402f814108c206f40ffc37503a2110c001854f0fe620ec41f80850b523b8476c81ff08221e041008ecf227a2a2c21984211dc508061bf837d0d7507fe001854f06c220f41e38ece828300b407781d100c2110c02f805d0006153c002814103fe080429f841706c20dd4084806d057606f441e883f0c6a076c4ff420183a2110c405884711ae02140f641ff83a2110c2078411108e04240f6c1bd0575050601e8061010200142fb821d081e07b2077c03d010200142aa80ef028217dc1de84d700c207fc153885e83ff16f403080050aaa0ee40f6c40d06ea123c0f681a0828300b407787f500be20cc02e8661028214dc281885910ca0bdc4c1885f080a080420086ab0ee61d2450d85c28283017c077883300ba00b403081410822105c0afc8570b2e217a0a0c44310660504206885902120dd40de8ea91d4a0fac75141418f0620cc001854f000a01b442b82e506c20e4c0d040ef80ce01762d1802d010200142aa86610b7616cc105845b02820184281851b024a0a6c13b82bd05f60ab402c80750116040c1338a0100ba03ba0a0c5550b6616ec0028229099e451c56440a5906a1e9405f8840807b07fc0a080a5007a00b4104815f05861a64123414186320502104c699010212b425381ff014a155c2aa86730cea045437c822b12d507360e689010bce21e20ffc02d014a09c4104803d010200b405281ff04e209dc16184ab01ca243c36c42c3800a15540308229057a16ea114c229011509c613880a5010212b48bb42bd85f6292a13bc55505360af40e54271814a07fc115800301a6029401e808104e2146c5328a3084e3155c2aa8c8e8487129c52841ff8102057c25685550aae19d401680a503fe03944bc83190d3107fe04084ab121d057e09280a5007a018413883250646277c0cf40a58aae155405281ff04861c140af41ff814a07fc01689e482c3099c077c801119e03bc0a140a582c20292133c27704ce052c37a86f70e421dd435588dd141a23da13bc803101213c450683a507f21c7a133c163061e0bdc17788dd120623dc44983fd0a4209fc25287c6814b020405284a9007a017c01680050aaa01842068aaf082616dc54c86990b3220f44d688c884ab0f440c541cd8bda2402052c02d010202940e6832504aa1a641f74255839a0cac18e80a5007a168c02f802d0102155c2a783fb0a6e14f432785c90a0a0dd432f832f0a6603943e28101091e113412a826704ee219c43587850056264213bc2c30fb22c7c41d426790320b0c40942558596095440d8819103e1fc4416877f1232099c177890c839b00f42aa81cd0b6509561978254839b07341638081095a00f418c829b00c200b40028555082e022c12bc1e70b75095612a826904ee223a12ac2cb0c920b2488482b7060a264429c825504ae40e2182c83702e6219a164c93919590b1e1638059007a155415e8270858f02940e6803d010212b41ba802d0aae000c2a780050aaa198418d802301f61f141638061091e0b2422f8699084e0d8433d83d915260ab2164d173055a09c2163c54f0b0e0dd42d1855508fe16ec22e82bf03ce206c3f8882d106201d4178861d1605072e0168081000a146c0e542bd85f616ea0e6c0a503990a6e12382d502490506170829a814b00f42aa80a505fe16ea052c081014a000c070814101a50ade3a78fcc82830a6c1708698814b020412e80030a9e038405284a708be11741b0847f00c210442078140814b020407083750a9e09742c380a5103220b43d18825017e17ac154cf190293007479840a5810203841ba83b1057e15d48b9891d053500f602f80810aae000c2a78555007a09740ff80a506360cac13e827f02920aa4123829b0ce601840698451095215d42c383b10ba62982154c0a506461a62147c86f0b56213a0e5ca110249052605283230d3200b4052832b063607a42218081007a097413e814904fe14f419181ff00be155c00180050aaa0a6c33a80d30e860ab405783e908ba15d44cf83b103950296040803d03fe11842ab80030aaa029418e832504c6038423c8485091a0a3c1568699053619cc06984bb09c611742ba842515f10a3e052832504e3155c2aa8270814b00f42ab8555014a016417c827084cb08cc2ca414d8a2e0532052c03d03fe020412e802d0aae000c00285550632098c24580e108f21214030826505aa0b8433e811901a6139c22e8575014a0ee2132c03d0632098c040848b08f2018424280e103fe09742ab80030aaa0a6c339867501a60aa422e84e70aea0874052c411081a103c052421d800a15541dc41ff8aae1554539827b0852057c12141cd805a039209dc1df03b63882033c20b033a0c6c0f4403f83b23e9a01ec02d0aae) (ReplayFast.packedGroup 6 0x28a4779442b8aaa16ec03d44258aae280c23a841d8eba039a20cc02d1ffe00546f641e985f607a2204c62b125618ca203c5df08e61344217439387260d72200c1df03b63ad21fec47f02ba05b21fcc02d0ec505be0b780ea838f17bc0e343f19afa07646e743ef810e45e21f4c44507690f9e1f3829f054a416a1f3cf6d05423e221c3c1c1118d0e1600682a6866b00d48958968862f0c5c72c431f877e069a18bce671c8a08546ae430f890a4404574430395de163418b831f06ea0cd41bb838506f200e41f3846108261704881830f06062c645378e2b002635ba181c58d070a0dd41f383170826170419a80390dba2bbc18f9103061e0de41d1838714de0c0a1c3ca6f1c760e1c6ac430f861e0ddc2308b191da60064807435995ea2c744a9431f862e0cd401c831f22b60dd41bc803306b229bc740891b1c810f9e2c685b2863f456c18f43b589a2018218fc31706ea0cd41c2831f007241e47398f77075b070406643a7922e0e2615282a11ed50c7e8818ae7063d0d665378e4e861f0c3c74a434d846e2b7218bc3170b1a0dd41da84d706ee12a429243219aee07646e4431786ee11dc145430f80323d62145c37506ee122404d41259722049213cc3c70b4103de13c80f68423084414543059fde00546ee430393423932177c1d112d10b962308aba859b00e42fb42cb805a0d62164c4ad16010b1e2088b008587125455b42c1902e205400440578f46254402b8894857b14341b4849508d50ade01a8090855b00c44ce42a7867a461214dd0dd00d509de00b8ac084e33eb400a8dc684cf0f5c06b424f849e41a4265905c849f131c2649064848f070457642418b0e261c2c0422b930a16020fac22b03ea3ac2115c1d903be402210dc3c718620d1c21983791301085611881fe836f19142ae81b70b0e104c1cc41ff832a05e20cdc49f033507ce18e8aa2812f09ac04b41ed85821cc20f0c24f0575075e17b8b02839b09bc18b41cb893e0c820d2c5370349067e21981cc82c30b34280414d85ee0532010c4090041057e0058ae08297175c4a74143896223520a0c4b112bd04962ae8954815712bc04d40a1839208440f04081867243e2036c4ab00c1017e0e1838680bb0c0c17f80e4808709ac13c888e807b2c6c3f18ac2805b00f42ab8081008612ac2a784a70c1a1a3c309805f0a6a12a4001853d0a8200b42aa837500ba01b403a80a10156161c1ce81250b6e0f82092c54f0b0e20cc42a873f102902ae0508081005a017c021803d0956153c2ab84a70c261834347805d095214f42aa8283042e067c2c085bb130502860408043005a017c01e84ab0a9e155c25386130c1a1a3c02e806d00ea451c2a2835a80db0204016805f008600f429a84ab0a9e155c25386130c1a1a3c02e84a90a7a155403685810b0e26e44c185bb09320d6a036c2270006153c2a08375000a068403680910b620cbc0d083750142204c41d817b158502861ba81bd056d01b60d0839d01560cbc0de8ea680bb12a41ba85350006153c29e8541095a12ac002808b042a0684285805d021202ac0de8d7280bb12a425582150342089c001853d0b62451c19782411bca075c121404380be00b400180050142010c092805d082e104c036837501f303e43f9883f00fa1e0202ec043014201d4016805c824b010c0508075005a103c02ec061024a0e7409e81088087028403a804300ba017c01685550cc216cc0f588150fea216442f840510ca192420081430ee61d242e180ff8aca092a07cc01b0e010286021805f005a001407f80a101f204940a0809105f60b8a0a0c1eb106610140de8ea881f3010c02e805f005a153c002806101f210342088585011601e40f5881481f3153c002814101162abc1ba80a90b0a03e4409869f049503e62aa80050772238c2a7858500060d8407c88211192233c2d2824a81f3153c2c280f90b2e275c45c83d1163505060f5815f1065028607f804300be00b4001854f000a15540508061082e104c207808b06c20ee40f5809c814303fc021805f005a001429b8503024a0a6c8be85d110661fd4048885910ca0c740f9821b05ee0ab43c181030806052c37a86c3014200ec08540ff805a0204002855501fe28c420780611602049413b85bb077a0bec4fc820f0116079a07fc5550b66001401680ff01220794045841d0b460204330841700c2140c28d812505360ab402c81030046058207fc05d0aaa03fc03081250b6616ec09ec2fb08e103fe02f855501fe16ca085c1bd15e503fe00280030a9e104c20b85c506ea0d8403680ef828206f4055c813107602ac0858b12813b000c002806d1066215c1728782808715540e885bb000a00b40e8809101de017c0408555057603fc030851b048e0ef40f6809d080a3b840de883f008620f204ec03d0536017c001854f000a174418e874d039604ec04e813c83db19fc002802d03a202441df8007057503fe002802d03a2024407782bb00ba017c2a780ff081e1034208858500f215ea07fc0030a9e00142aa83b901fe01b420a841706ea0d84124869481ff0aec0e880030a9e04ec0ff8361072602247ed80fe82833a845798ea31ae60dfc41d40ef83a215542dd803f00be00b40de87f3010a20fa02ec02d000a017407781d1028214dc0928091052207b44be8108841300fc0ec9023202e06f41f6883e83db))))) (q (q (q (ReplayFast.packedGroup 6 0x76405d4141805a1474275405d8aaa07ac02e8a52827302642aa81410b7604e210ec0990aaa04fc07380e5015604dc2dd80bd02720506029802d053e0a847c68f691d36076c1f988588273014c016829f05423e5a09bc55503d62a648a384990b6502f6016804f1136155442985bb146e021405dce971dc228a477540ab805a2a9204cc02d000a15541de809909d21d2c4dd409b880a04246c140998aaa00141de83b9005a013c2a784d10156018455a809b0796103c2088375017604dc20e84270132161428580bd09e604e41d38359103904e602987030e4902f6016804f112e04e44b240998a9e06845428581045a008c0ce831d013222dc2ba8109080a3a3205dc555000a0ef41dc84d10156000c1e58a67084e1072055c555000a0ef4268842480a7155402981d1048a08742ab80bd005a014c0e8824f09d210b405d8555056a013c00283b9011a05040558411112e226c44f806106d2293c223846a849f0014559421d80a6074405e802d000a146c274821d049e023423a82c6849f014c0e88555048b16ec05b40a5814a07440d482870477227405f8868843b087405d4053817a02ec016804f000a1554029823b0a360ee412784ab07960912127c053005a013c05e823b000a02ec2aa83b9065a225c28d88a7049e2c041e5840f1482072445288390ace06f47da424f817a08ec016851b08ea13a211dc02d009e014c44f889b06de08ea122c1c9107206f425e423b86ee10645858f6c81e7072441c4053817a02ec2ab80050aaa03cc1dc81410a3a08ec029820f8c562922029c005017615541dc81410a6e10640168023049e083c15e824505561a4434b87230c8a0c641318052848b0ddc016804f0512091215ec5790ba90a2601683e70502199415e88ee850323c41b488be849f02f400280bb0aaa0ee40a0851d0b660b8c17f80ea80a7008c05e8419000610d40a180db15f615d4029423b805a03cc1bb83e710b20dbc42e40f3883200b424d823b10ca1994431834501e509062a78240847700b405e8005017615541dc832d093610642ab851b09d2153c001842700020e2411d847500c108ee016837507ce00142aa83b90a7a0f542078411027227640e485b306fa0dfc0e188470f0207ac34f80750d7505ae42b885b068621520a0c02d017a13a42ab842d06ee0f9c24d80bb015605041e5813913b207240e18a80828300b42ab842d06ee0f9c5278447009a11cc4db4139805a0f2c4ec81c91361041e42c885d06d2215205ec0bb0aaa00141de40bb805a02ec27681070512007405e4107805a13b40278f6f0272093c45040bd883200b4027849711420f9c1ba8377095208ec1c781a1017a133441440bb820e1064016804f0aae02ec217814102d60a0444d88a109960e947b6889908f602ac1ba4289883200b40278a291ead0a062ab842f086600b431e83e682d7155c2419050828302ec20c802d009e0504514801d1fe5050600e8f56827310641528f6e8177106c0838419005a013c25d84eb0a3a146c23d8a47086602ec7b79051054a226c0b5889e817710cc2818107083200b402780bb11e2227c46988070d620bac1f3866502c60fb41f188ef047e17f4476834b06920f1425086c88177106421985030a6e041c05d802d009e155c00180050272186431580230502050457f8245057a1acc14487fd112e058c1b4849508d21cac34e83aa857b00b402788a9117a0da41f342818832041c016804f029608fc12282bd050222a215ec02d009e1064122810702d61a0482b4289805a0a060b583e6848b226c46e866511b508fe0168690827310cc20c802d009e04e411f889b11ba1994310861b11b6221446c8281028508fe083816b19da33bc1d5834907820f1415e416b86d20d2209cca571ff9041e05d8419005a013c2ab855507123dac8248fef113628a427684eb0a3614dc29a847b113e411c1f58369209a225c2d983970af204b43158a56817700b42ab854f01763ec423884ed09d6113429a84ce817705ac20c802d009e1114276849708b2228405d8377002e0f9a05ec1a1074220a205dc419092e00b402788a1017602f409c8875091600b434982df093a041a09cc02d009e2284122848a8183000c2a7913d06ca12a404d40bd805a013c450841908ae068c47b866511ea0d1442280bd10ea08fc34b40bd8aae153c11381730c2615fc41440bb8832125c247844f017a21d406080bb0fca04e4192832305ba0674083c84502e620a205dc02d009e02ec3df80df1276041c1448f57031a20a2060c8750aae153c47086130c2a02fc0608337123a1e7a05ec02d009e228420c848d11c223dc33288f5123a10d43f289d3017a1efa246c02d0cda122e47a866511ed111620c802d0aae000c2a7844d00021114225804d099e1164227848d091621d4333869110f5133e01684eb0a3a146c0b7447389361064152847300a5126e0168a2c82d71064016804f0aae153c6d08de114520a9427684eb0a3611340fd88af02d5125e26284cb1ee1123e2278419005a0134246848b10ea131426586c4891b113c20c802d009e08dc5148a2489171064016804f114221a42658473846e3dca238c419005a013c2ab854f1ede0a94450824f089a276c791804d20c608dc434446b809a00b402783e70c1621a222cc419005a013c7a28a291f61113e20c802d009e) (ReplayFast.packedGroup 6 0x186c07a415b8496383c83d82f32121053629e832b0169050e2a78581065e3f9481c907d2126384c0c682f282830c7419282ae827300b4096c2cf055d03ce05280f301ef067c48085e911c903ce2ab862b0a9e184c00180d901ee02fc079825110b903de2ab862b0a9e184c00180d9113e04b43d8823b1e7d03ce0798ffb03b23b22079c02d05423fb46638f40817f00b483682a1215d0296439886910e2213c1ef887d10f6067c17384f903d9026615090fe812f0294143885b017e213a014c8550f5200a43c1407d80460672033c02d06360c8c157405380fa00540338053005a0a7c4d14087851e21f203ec06700a60a7c04c4067805a013c07b887f012e186403385a300fa155c00180050aaa22ac319862d0d6203cc178802310a6078c0f28059057204e404380df0f121ecc44d85b32222116c40e876104d61ddc1018be0827300b402788ab01ee025c43f82f10c32019c2d1807d00ea000c00287fd0a2e443c44d87750dee273a07bc02d009e03dc45540ff8a1a0da418a872d08dd03de04b861900ce168c03e8075005a013c2ab8003000a03dc31580e30ffa145c07f40f780ce01f4016804f012e18642d1807500060014314889f0a1e03dc0ae87fd01ff0bdc4b040f780ce00b42ab80050aaa03dc218842d09d612c41dc83b5081e16ca07bc07d00ce0ddc016804f09d222840f7855281e7019c2aa863a812f019c2aa85bb005a013c079807d1136021c3c4840300ea000c00280970526271c27e87b300462074453820311f5025e016804f00fa226c45580670b4601d443f80f701fe01841998897012e227c3568acf0629025e016804f01e622ac1788003000a037c04b87b281ff00b402780f311560bc403e889b010e1e2420181690a26019c2aa85b30d62168c03a80050826103c44b83b91132050445084f10a420b0c251889f01be1ec207bc0f302ba01f2079c02d009e22ac002807d01220014016804f00061ff403e807501e603fc43f814d0de61b6c37b82f70d62058c03382ff1492078c131897901c20c8c011827b103a1ecc4538869094a03dc0e691af004e20e43eb878900b6071207fc005005a013c00187fd05ee145c03385a300fa01d42aa86210c3a053444f88a70dee12ac01187750452018428d8717027103ce002802d009e000c3fe82f70a2e019c2d1807d00ea2582033c07d00ce03cc05d80ea81e700b402780f31156019c44f80ff025a188401189c710fd03fe079802d00ce0ddc027889b113e01f40ad80ff06de425a07fc8ab146e169438988a481e7019c2ab80f30c6601f40ae80ba81e71864016804f1136019c03e80750aae000c00288ab0c6618ac05d830101ba1ecc07f83ef15ca1c4c3c480f3103903fe016804f00fa22ac033889f1136143403a800510a6023451b82f5221e1dcc3908315112e105425a806081db12cc07e89d28177001404882ff05c5019e016804f00ce22ac28f80bb10a60b8c18e8537113603b42d285d1114903b6016804f0176214c033851f05c60bfc43f831b1156001400187fd05ee146c2aa83bd0a0601f403a81390eea1bdc0a64067805a013c05d88530a9e22ac0768061113603fc20b8415114a019c2d283cf103903fe016804f113602ec42988ab00fa01d4001800501161e240ad826d01be1c4c40e87b301e7229401385a501fe1aea076c02d009e22ac0018005095a1ecc076887f05e2025a076c02d009e02ec42982ff01c60b8a05dc07d000a074405d80e3012102ee0e8807d005a013c05d87b101be110a05dc02d009e21fc17681d100fa014c2ab80ed02ce09ac0728a6b02b622ac358809700c202ec07984eb04b205f4450881d0a12050c242862d13da076c0e9910f0eee2f8415c81b9042220e20a1c02d0286076c85684cb1f29050e0ed90a0812f014c016804f092211dc23c8475094e12ac25484e90182229c44b88a10c3a025c10e81431ef642042649076843b3e1c84d84c92119050e135837f06fa196204bc097201a0dfc80d40f3805a013c0e8807d017613ac45082e913d102ee00285550c6e104404640ab88f2098a04cc053005a252a03ec05300fa0a7c03e802d00a60a8474d80191ed1021614085ab020d01f604c802d009e00142aa889b00fa0ee41de80ab10a6050c042821d07aa02ec0794085805a013c04c889b00fa00142aa83b9077a02ac4298143113e0ddc00184d10a3a22ac2dd8a370ffa021476c8ee308ce28d210ec02d0aae13a45018060817706cc1bb80050aaa0ee41ea8411081a02ec31f414385920f5420881c90f1220e405dc07f021502ae2aa800500fa0ef41dc809903d616cc055840f059102ae002855500fa0ef41a7821c80fb02ec03e80ab0286087609b80ea828701f401680ab06ee0014027800301761ff444d855510a616ec51b80850d2902f62008ee080fb00b4027889b000a000c05d87fd0a2a155445580bd05ee07ac8a381370b4616cc43f81390eea1bdc03e4139805a013c45080530aae1aac88786630c32096430e88a912e2229c0a1842e80fb00b4027814d00fa0e743c440bb805a013c0a088a1013202ec455889b0aae037c06e8377113e18cc43f85310c42087409c898b214d087674c83ed1f1504e651484c9213902ee2ab80df08610266016804f000600142aa8099043a01742dd813911361ff44298a37028222844f4802d009e)) (q (ReplayFast.packedGroup 6 0x8c001855516ee03a44e381370c8e192c2dd8735009a02cc1c08087049501b605c80ab0046010c029800300da0394089851d00c212d425880f301aa1cbc4e386470c9601340d08133800603542ab854f0c2a15d409980b31e3206347834133800603542ab854f0c2a15d46cb40e581560346073806d8a3601b2065cea905763a9475183eb10b102e60558053000a02e4258806101c6032c2f2802d0156008c05c84b100c202fc029800301a2034c0998245055d038e0a9805281a3034438280c081b32aac02940cb82b2048205cc0b90bca02ac011804300a6040c01680030e6a03cc02680e310f61eb4438849f09f2039479d8f250d060a8443480cb0fa604ac37187290292036413581ca829321bc011825d0db221cc30c850d08d9032e029802d0222032a072c5e5009a010c43d80e510e210dc340804d005a000c2a78f2d1e3a44f41598819031a366a072c02d1e12077477c40e3815603cc01185e500061cd405c8043005a153c55e80e301ca3bec784913d096a2a7c030865f126a07942bc860b1dfe194c26290c91e0903962f2802d01e62af4001854f0462285478f913d06ca12d41df806103ca069c79140e38bca00b455e80050aaa10dc47380e3046228541a583bf0772039479184c511c1039625d85e521e22af2071c91f005a3c240028555077a23842628efe817317940558043005a02e402680bf01c6239c4388233046e1a047dc40e38156179405c80bf01e60134071843f08760d3405580e501e7014c2ab842f09aa01b421640e5815629b4001854f096a12ac1ba913d136e41c2071c5e50172013405580bf0aea008c02985570006153c002855504ba0ddc21680e7029e271c0898153077a018402e842b096a192c2dd8233227a26dc0d0808710e220641ac87cb2115036643388910bda221a05fc023096202fc030845d08fa196a05fc0530962018426a845c8157039405f855701c618ac02980e502a6018405f80e3029e093405580430aae153c2aa84fd138e0174195806704f616ec30780f3095e161c05985d3080a092a05fc0e50156010c029802d0aae153c002855502a6053c0748061094e11e423b860d009a017407b85bb0292044c08883bd0856166c06c80bf045a0a8482281db215505262a785570c1a013407b85750292282202dc2dd00b627ea072c053005a0014072811b0242032e16980ca81cb02ac0218053005a155c2a780050aaa039c28d8451033601843068375009a03dc07281690aea045423c847509ca0ee4184809705fe25e40ae4097809a025a0b4c3750551036611d87b0816701341bb881914f6182a055c04300a6155c001854f015602cc08981690c1a036453887348337146c4d5416980a602ac059811302b31144073414d805a35546bb8d731b0e047e0dd80f5854206ba058c0530162448c15b40b380a6047c0028121043a02ac098815316ee018402e8491029a09b40b480e306561bec13d80b308a612bc07a414d8aaa01742dd80610086155c001854f01d20ccc25385410c1a036439a89b914e6174c047411f80a602ac099802d0222032e15782f901c902ae029802d0006034c0558061018204e44e28159039903060298005135102ae00180d501a6090c22a8449015629d439740ab8aae18aa021c22904a2047c02985570156053431680cb049e147c0608061095212b41ba814f00ba010c0cd8ed1003641d20cdc557023e05343168555049e02ac28f8061095a014c11480cb0952053c02e85bb06ea0944021819b0482006477442418aae047c0a6862d049e02ac28f80cb00c212a41ba8053045212b40a7805d04a2010c0cd84050482076c0b542418aaa093c055851f00c212b4029811f0952053c02e85bb04822b1a0cdd01b00363afa021c5550b7600b411680b7008609cc12c82a12082077c7604043805a22143d7888f1126221c44083ff00861ad4289819b0e461f52127c0cb0aae10b40a680ab023e014c016854f02a603a403080ed0e5e184c17086928197053405580530502054c065414d815608a4128811f00a600b4136832304fa09fc13d824f0d260a040a9814f00ba01841988491095e053407ac50b01e90a0628f853a84db155c13180e30c55093e01685570a9e0c8c13d86130d2502ae1148251023e014c01685570a9e001408c82e10d26093c030826d0a76184c140827b01550a061ad826c84e7229c30e88aa84db155c136424f8452093c08f85570a3609b6315912501d509460168a38849f014c01680050236048417082ae848b0be4535423f8efa20dc0dd8e24845b2194430861d10a108a601683190d2d08760a880528423014c00280c30232046c2148afc823f00b408f869683db014c0a9802d000a07b2101c4631d7507b6157826315fa04820bec24902f9079602980050aaa265a0f1c0bb01c9074e029800502ae022a0e6c51b01cd047e11f8053000a0b8416a8119023e14744e4403d8aaa16d41c1837f212200f48dd419f8aaa16d42a78585103e256c12540418f0a20d4020886c82fb07d4125815b1b060e0c40f40f7833e03dc43841698aae038c31584fc82bb153c2c385570006184c06c827281eb153c2c385570c5600b407a8dd31c2a37948cb8e1281eb0bf419080f51ae607646d940f58a9e161c1b9802d01ea2c4c0c78a8f112d03d6413882d0f46206441889210462) (q (ReplayFast.packedGroup 6 0x23c011861f051901a6026804300a600b44b4854b05c610440548319039201d2032c04d008615540758065082616cc0218413081a10540028aaf04fe155c03489f50afe0c74315826280d30ddc0028555077207ac08480cb00d2101405640698212010c1fd80530206000c00282c110421dfc41588230fe2209c0fc85a90a1a0fdc37a89f280cb0134075806506ee010c001854f000a15541e18417081e27d404583b906c2031c08480690196021440a8783020e21540158d7a810b0ddc0fa80bd00e229ec056808900f30fac1bf88b080e30c1c76c4069818e0642032c653009a03ac13f8377017607ac20286950a9e04243b5858507c2092c40a404d808614f4029814f01ba037c1bb806906560f0c08080790ca607ac202804d00ca40fc774909703b2041a032c1eb080a010c29e810100a6153c1428071051a02dc2c2876b1442057c0328ebb1d52096411f404d83d60ddc021802d000a155420683b9010a0a14441857f0afa013475d90172082408c554902c810b3ba400d909680f3155c31940758d2e1aa2034c0df01ba155c319805302a2053c0f389f501be0ddc06e8043005a025c02680691d7e3aec7608eb30d36101446e8413010901a606f806586ee0d42026c04d00ca01a40ec807190ca195c42840699c32281c7f4406586ee010c0028555080a1df40ef8413081e219442c885d020e0ee41f98621210d01361bb8043000a155402684050efa104c20783b90856096476d81db020d01366c18ee91d523b1c0c682591035010e03a807100d2013402180530aae000c2a780050aaa097c03c8065013e018408081e501c6030407582ad0242030c05884bb0c2a18ac09b8409021216ec052913d06ca15e41df840507563b82052c06907ba0724085813b1065027e038855700f210b41bb804d0086153c25c84b701550196038855700f210b41bb804d0086153c03689f500ca018425c84b701da03f404f406580da01e4038807504be0134001853501c60404075821100ca036a03cc07100ea097c1bb8069009a010c01685570aaa12cc49e893b00c203140f280e3018203ac148806d05f2031c05a85bb085618ac157810905a2032c03c8399073e1c2c2bc84570b8e07842a64079809a27d403a807106ee01a41118a8703c219140d185d302f901d6038804d00a601d4259806102a603ac0b7827f0db20314060407580e2155c034804d0086014c2a7855500f212dc0308153149203ac0b7827f0db2449415680c106320c7405881c500ea297c2dd89f50212183407b80a51d560784543407980e2155c2168377009a010c2a78079063a0c9419581ed00c212e4055c0ed01fa272c04fc5870c1a02ca03cc0030a9e44f4034804d0086014c2ab89f5016a027c03c84b9066e220c030861502a6084204fc07100d2155404b8a490b75025e029855502a2095a03cc54f0b0e01c41bb8069009a07ac2e9809f028603741424075809a010c2ab854f066e220c061861480e3013425680610a36147c0168053000a048449b806d00d20c9c02684ad00c20794034851b0a3e00b40298005024224dc2aa85bb091201ec038806702360b4c52f806d00ca010c2ab854f019604044e080c5144608fc30a888301ee3af412c8eec80e301342568aac80d30134029802d000a01a425680610a3e146c15b8937024101a60268053000600141bb8069096e01840ab81d3056e08340d28abb1492097c0b7854504220ab409880db05a21c2c0384069809a010c02980ab00d2008c25c80610a0603040ab81d3056e1dac5248053056e016c03a85570c3218cc05d85450b460ae416c80970d6602e405f80790ffe22fc44b866503ad01a6055804d00a6155c00280690c5e09fc0a789690a9604642a28135016101a6029800501a201a40aa809080d3034417f806881a30134034827f138e4492055c0ab00a6155c0a7820f12d102ce15f80b2815701b40338075009a010c0298103005a12e4030850301ca055c22d82b705f60b8c36b82af0b460ae416880690db2186404b86b3017202fc03c886b0ffe22fc40f80ab107502fe029810311ba200c4378823015620fa05cc0530206201c47888731086209c055c163028e0bdc13781fd22bd025e46d88bd11de01e624a80fe80d32aec029404d809a01b40558023033a01a2036c02d028101a602680b90156010c036806900c212ac25880e700a600b40888117138a04ca034c04d0156008c04b804d0156014c01680e300d20adc068893680d302ac07180d903ca000c036804d0172014c016800500d204f41ce850b021236146be8d871ae635d46bf8645098a36040a6818f0536045441440698156008c07180d903ca14d4001806d009a010c01685570a9e00142c286530cbe01e41578139064a0b4c1688615016a034c03487270c4d01e6026831d05f202d403c849280db013405c80ab005a12d4030806d0af2039406a864501c6194c0f580bf05a60abc18e80b5080a042477340bf8156008c02687050172000c069859b017e15d2072c0530aaa055c15b82fb0b660b8a06ac0ab096a01840268023012f1b64535406d896a018401180f10cb90136029800500da048405c80ab0046000c026819d034228841058217011a054c03084b10ca21cd404b859a809b014c002806d02421b7c03680ab0aae12ac21884b506ea12c402980050242) (ReplayFast.packedGroup 6 0x27e01e91a5220d0276242814a810f002c043400180020e1204dc001054d02060008080812f000454840958002094a047c0010ea902260008528810f00044ca40858002259a041c0011be901f6000913480f7000463b407980024562038c001019101a60008bf080cb0004605405b800219c202bc0012275013600089068013000400440418002156a01fcca5024900f601e803f1ec22ea47a1403f807a367c01e8f67007e00b40208f5f009a3da488180691eb501360288f66808300f4020803f071a2562020c0171eb500f6038804d007e015c01e8041005a016c2b0802d002a36ac6d88da1031e131421189210866362418f871480b701941c681a3002a36846c4822f19a900f602b803d00b6456c00a8079003a020a03cc2591b4100f601e804d00ea00fa02dcf8f00b63dc203ac1fb154a276a026c04d00e10106020801500b6368201fc03f1b4501c600a8dae80cb0194034870e80db076c5d0406988ce464201fc069005a0f1c01f8f5b0a5e367a034c02d21d6441a033c5db1981019600e8f8880bb0f2433c405b8462335202bc0151b39014e0d48184809b01440164043a1aa3d92020c0151b5900fe875802c807b00546d44029800200a2016cf5d002a369a014c55d0e19009e2238406804744dc2588408803f109c3b44005862e398a001c01b1ae9000602180530006153c00080230826105c207837506c2152c00f85c50342142c0148027005a001440f877f104601fc6bd837d1af1001601680430046105c00080030826014c2a580050aaa103c1dc801f0b8a06842858029004e0fc42a7836106ea0d6458983c7115900b601480270086008c20b80010826007c2e281a10a16014c2a5830d1ba500a602980430046105c2a5800100b9009e0218023082e00042098003003e17140d0850b000a155420783b90a9e0d843d4881510ae215457b83c70d9d007e00285550086008c20783b900a6105c2a580010006104c2a7836106ea07ac00f80270a1600a442c88150e72172c0e3809c8053077c0444027803e014c0218023082e152c0028555081e0ee4209837503d601ec10c819d04fa0a0c033877d010e087c243889a803f014c0218023082e152c0028555081e0ee4209837503d601ec001854f06c200b42ab8029229e009c22d8219033a09f4141832300ce007c34b888b0082183c31a8805012a1932013c0530086008c20b854b03d600142aa840f0772000420983750a16360c6fe8e07004e0fb43c740298086008c20b8005081e000c2f78a1700470004021853d07f6014c2ac80030a9e00142aa865300521054208837506c20ee401f806512d2101402681b300b607240d0824b02b6067c01e80570f9a2084415882310620cbc251816709fe1adc28982f50046197430c914c809b0194202804c80cb00a4329800103d61e4c0f1404d808600a4329803f082201341258238809b00a40d0803f808610542a785850b02085c03e40298ca6000402183fb00a600b400285550ec2152c0f58405005201342b28065081a0e3c1dc807b00d200fc084802702a21e3c3bf87830f3a1de43cb812703ee144c17a82750e8a442489482b90d560abc14a8788804f009c42c88150c6237f41f68e06804f01fc3dc8823004e07646ea40698ca6014c2a5804303d61014014804d00ca00142068003014101962a782c4809b07ac00180050342092c3bf8823058201fc10140298ca6014c2a581eb080a013401481a103d600b42a780650b02360c6ea8de71c36008c0ec82a1033a01b4429406580860e3c6fe801b1b0500a632980530a9607ac2028029007f3b1c0168eeb0b5a3aa2014c65300a6152c0f58405009a061c00080430a7a00a4032828b007e0f54104403f805200fc0f5801f038602543c04065807e07ac0298003229e335c00f402983d6010c029800300521e0c2068095229e007a026c65300a6152c0f580010086000c032850b009a10348a7810b080a23e40e18095007e1e0a032c65300a6152c0f5806502a2026a032c1eb005a10146c18dd51b82379c70d82a103b2214c5438139109d01363d28781004e204a01ec1eb0a9e16141ba885910be215440a856b023a00f484f83ed212100f61fa83f32109000602680430a7a14dc029802d0006153c002855500ca00042098417081e0d8404583b9007a01a424284e50242046c033806d027a0b4c52f8101021229e451185bb00e901a600285550086103c1dc803d082e022c2a7800308260d841ba80e10a6e014c03485c50b92299412b878d229e03e41ba80ee80d30014045837503d6042434a80050aaa0ee41ba81eb00f6153c00183610efa01a442c816b13fe0964768406986ea02f4038808900f207d201ec0430a6e00b451380430a7a014c00281210236019c3754001809a010c02980030a9e0014042840d007a44f41e983d900020984549403d8ca601a40f5804d0086021420881090a7a0a2c206853700a6001401e812100020f2c0e4810b106620ec3c08847049201c410081f4807b07ac2a7806d13ea10142c2819f1b0600f476740858ca601a40f5804d008614f402980030a9e00142aa83b90002048408d806700da040409880c5015e27f41b2810900eb04ec04e40018ca601a40f5804300ca03840268537005a155c001854f09ca456c21384850002101403a81090d2901d6021854f082a)))) (q (q (ReplayFast.packedGroup 6 0xf9c7c28af08277029c099d15b003102ee09d8edc814f2e540534019803219da053c0bb008600240218339001e01e401689ed009a029c0a582a50265052e33583aa814f029c7f04133826606ba048c53d012105261a08c1e816f0ce405b4025a2b60092044c4e90112139205bc035016d051e38090f680830cfc2c685df0082051c20383d30c49051e1ab8624818f0cfc2ed80c68187030c1de41438b1a010209fc1c307a2011a09ec29121c504ee0098e02827306541c18572826f00343784135846201da094ca7909660ca2092c27700723f3a068c33f098645cc270814f012e11fc23a808f01a206fa08ec2771f91043e2b0844b0bb6276c0fd83af06c60d7434b82db09520c8c32e854882130ebc1c983b48207167c0c383790aba16f42c240f780a23712075c0391fd502ae58c82a50992043c230813f01ee03aa053cdbd1fb902462ae810880db456c05d4063a34a02fa01cc5a30072456c05f4039808601b401c80bf0156018c04880a7074600b43088102815700940588fa2814f1af408e409180c602fc01c86bd005a00940539103098e0a7c087813f012242dc6d94091802a3e94055802f0121018e0368039017e018c4918025024a362c0398db6824b1af401286bd023a0054081cf9d026a30c2031c0bf00721af40318dbb220636fc03d82471ab5018e05f803922061af4031807b020602ae12380aa823b3bfc0398fbc820701448d28fe4807309dc01c915b08c900e601c806c804b00947eb4039823a00e4081897f216e3e8a081c103024a047401c81291e8e01cc7774125820600e409280251fae3d3400083871221049601c804f023a040c0928973014d04ce0e08e4c824b1a8c00091030b9a0494094c37708c22c62092c1c90dba3d3c4bf85bf14ed04767dc8fe100723d540818277053e36f47ee812900023e1472b410384ee3f2c01c8f491faa3bf426481030e363eea081c2771f5e3bf47e580391e92047413b8fd51f92151c219896f1fa21584081800d06ca0efc833411d84ee3f5401c8f49020609dc7d78efd1faa3f2c01c8f4912de3f442b0811c82071c0406640438086004c00a8e9c815700547224043815636ca01cc039024a04cc081802504e213144a18689008504ce0928039026601b401282710a8e04d400a88a31b6d04d677b84391f3904ce09286a3009a032a092c03904ee3ebc13b8fd505423f2c26289431d460bbc0d840398072040c4bb82a115d642dc74e4039824a00e4053406d9b6a00547cd403980da00d402b8039002101b613b8faf1faa01b47cf41299faa3f847e380731e110496053827708ca000409241278e0206ba092c6a30195046619f848506aa053c04f816c81b70f643a840a79b76018e00a8fa080ab01540314097867e036a02ac33f09be0152031c037067e137c04b842f0aa20ef202ac063025100e619e8079029e00e452d854b00aa029c0f48118824310442a540439d3a010c7d6411da1f610cc34240f5838203d208bc5610bb61132004c00f06720022085c5610a7a0e54084c6510455002601b8008818f158402040278b1a00cc30383bd004e0ed2061c3b50892101a05fc0bb18fd02965ca80a52206030c05f9039032a029401283a306760854490904300263c6c2b084571d7e003c38a83bf00f20352061cdd9017f02948818051017e00940618013045e0e8c0858921044200b40ca824d02123ae417291908187014405280c3004a25cc1d1833b1d823c740078079019d030e00980bf80a200944b98dda814b2e548758dcb0676029480782a100263ac405f809f162e396a05fc6bf1e190296028900c804b456c0128be722b63e8c012c025018e02fc0528015022d02968ad8e61037637440098eb7006a02045a38f12804b031c05280bf002a456c8028e6119ae00942c440bf818e02948ad80bf0fce005478940bf817e031a052d15b067637440528d6700b6030a063d15b018e3e8c8ad8be6822f456c5ca8dd0818f0e8c063411582c20122089c1bb03a904465d0818317d9040e0818e9e821b13ac0a7816c82171304084cfad207607fc6ed41078996439a080c4cb054a0432048c1b103a2024207fc0ff045e0402081c0191f3504061198fa881ff3bdc1188f1881f3099478240f7849a2fb2011c5df085a177401140f3846e17c2078c205033103be18d81f281db14b476040e7a1a63e72071cdbd01c5039600e80ae81c72e545f340e181622e5406fc0151b7503760c790e5172606a464f40db89c245cc04bc08f012d036655780ca81ab419c01640cf9b7a00b2047c079019e023a069c01d1319034602680968197053c19a40c381863642064c03509b6055c08d40c78e0600b2014c5d90051031600e8dee8183030411040c3845e24840c08220814b06ec05240c1830205e205fc00b00d1020e0058082817b162c03e40bb803a328a05cc33d09c60eec031c07900c6023a05bc081012d02c600e80b0816700546da40b1815a163c15a80af972a328a056cb95002a02ae00c8d728137002c04d40a582ee05fc64840a1802a37ea04fc02f0079010e1f981f0805b027c0168f691e8616b47ab403d80160022016c09f1e862ea404f8f61007a3d0c0168f5700863d6419c855f05963d8c0de87e70e323bc45e4800f077e1c1c88c4043805a0284021821b005902862ee8cc11ebd021619c85610109) (ReplayFast.packedGroup 6 0x38c001856501d62f445ea833f01da08bc6c6809f0902357425d9161023e022a076c17b02f2088411181b9036a09a435040eb97a22f5400981cf218e438c64a8179037206d414c89d481c709dc071801d002e372c00c804d039e01dc6ae40e3803a000a06ec0970075017602e811c81b7000c045c103156200ea03cd15b083601840538fba8023006419f80790116004202cc05903b903468ad823c819339940058f16816b02d46ae40c79e1a002c72d40c39b92150c7fb40bd802602f47788f0b05463bda05ec0bd03021bfc7cd40bd9eb225bc7f740b580163632043c0871ebd020e0418278810f39840058f128077050c0438e6b00763eb2043c0b5201e021c0a640b5809a03b201dd01d1ffe00ec0dd80b512223da205ac0d90169021e8ad90330be6456c81984391e3a021c05a405f8606017a05ac0ad01d9026604c80b2811303740594023a2b6008a006c00d01b5015e01a8056810700fc1a5817b0bda004a012c303004901fe181816680eb030c081406b8e063fba034cdc91fb63fda030cfa322b63e7a023c047035a024c03f81d102ba055a025d1a51e36434c8ad8f13098a014478e40459fee02f47fc4019826e01a402581fb008a19848ad847f13b613ac0a5801900c101a60fd89db0a36112c2b0835d009601143308075025e152c099844b13b60114330804b00ea07ec2b0835d0a36456c097854b00c30d440a8404b808a198422580c70b1a276c0258355021d012e0858060808b012c022915b029901862b0844b0212031a025c0450096016e0b1816c8097013402540599e1e08bc7f8404ba2b62ac42259173005a045c081804b1cba3c3c8628f9e80972ac42259173005a045c13b8103002e35748628d8c808b00745ca915b194500c600990e318fd002e03480450626057c00580310262016408d805b00960ab40a080b500c2136402683da80d3002c025804500b6057c098803100d2018428e82ad025a0c7407781928017020c005804b0a6a04a4044806980962fcc16780e2809701ec0254059808a016c09486de8097011402d831312460f6a022c78d008a002c03480ad02a50116018804505ae053c0b4805900960342022c129065204c401889bd01f60b44157817501920114090806080b7057c2088312808b04c4018800b00d6084c18940139f52004c81e915d20320c0c081804521d6402a022d15d2032375c8818fdb206d004e7d4805b1bae05bc0ac902f22ba406408981030026399c075833b06ee027c23089e70841004e8ae90190226040c6eb80451f5206ec00981570d7a03348224113a2ba40640228159205e131c08981231cce4584881900a8247457480c8113008a375c0ac902f0026055c19d9103013e279c0cb41139f52016e2fd8b42808b3d947d4811322ba406402d8e67037601140c2405ba2b640bc19d900b00b6279c2f94045806a056c0e890d701263ea40dd81af0522011409189bc82b729fc7d4411382b6055c7d4807b0226399a0adcfa9009a399c8ae9019220617ec66b4159a2b645c2081c17d020605fc801410382b6061c7d08ff306820f94808810307ca40440438158830f01cc788418583aa055a0bfc17f2206056a0bfcfa102fe40820c0c43f0ae105fe7ed8dce82fb407c8ad815a82df004c0abc1571d6205bc75a83c707520d1c1bc836b06ea3aca0b7c16f1d62055e6ba80431d5e1f9c745815722063ae46ba8043032a05f466b8e2082fb0ce40a88eb70002016c75a8dbd1d2505be0b78d75013638841e881c1205505be74581511d6e17fc0398eb282a3456c0a8416da2b602b40a8416b802a055a068c21321ad023e19f84e122e6025c068808f011505a613d89e482af005c0ab416780723e9a0b1d15b06a1057601a808c822300546e380150606382c6f680c3a34a029202fd1030682030c0ae805f124202ca02fc0a70682030c088800100be38da0aec18f031a3852088cdf7014e366a05cc1110165019605c8065027b0d440268eb280cb02e4006833900ca005c3818d9e817305740de83511d6602e4809811912223d6a05cc1bd06a23acc6e690010e063d6c0a780b920220f1c2a18fb7202a3c3c01f82ad027a406205cc0b90b5a40720aec15d002e1f9c3818d8d0106367a0aec0171baa37446e581bd0fce1c0c5a185e31b1a367c0c38dd702f6002c0988a0502ba06dc6e941618e061f9c778415982b2373a0aec2270b7e0df425f876d0ade10cc2ce415b87ca40420acc0131d69040e72f90031b9e456c80f89eb0bc604e40e18cd714de4094081902082af0d7c7594003802e000a0aac0171bb1054e1a881518bfe3aca0a6d01d0287005c6ed40eb801a03aa059cb95016503ae1eb870681873f1c05380ea810b00cc04240a98bb60cfc2c680c30c0e1702045c02f0bb6053c1c5847f08ea0184054808a818715740a140858b1a030a011cb950bbe029c092858b017a02142428022821b0d54242806f07fa043206cc03501b103861e680e0818b456c062401f803e1e9c22f40d9829e03641ba414b8242032a061c607018504ee2ef84850c65038e098803113862fca070c6af075500a62c78028814f2e5403680a7172a02c40218339001e039403c802d01c2038c0588b951f6103860538b950162010c19c800f01ca01e401680251b7a0382053c13b009a029c007813b022e456c19c8079003a)) (q (ReplayFast.packedGroup 6 0x1cc78540198022006c72c80210682009c00990d50206107c1c88018804f004400d8e59037a0d040138103078e0144061803f1ff9009e01480188043000c00d8ff50006008200dc1c100360f440bd83470b3e05dc13780f10056062a00dc3d10382006c0818bc90e31006e0de81d502ae00dc64881d1011a024c09f4019813602c401980190b1e01a43f38f0d16860ecc1d84019800602c431c401780d63d62008c007003244540118bd3002e1d9c008803b023e02d405591188023001c00891150036055c081870316e2446414884e316ed008e003910d0022040c3f380070036005c0ab803701023632010c7e70e06021a008c0070022006600186ee80230e8c0038011002e1c440168d5d00f602d43b38dca8023001c88681bb07460f3438183a9008e00b2003c011004602bc7cf81bb000e4004010801907923fc414f83a9008e3d6a00cc0af020608f401080af1f3e0044011811f053e006401d40218022049a003c0af1f3e001c01d85ad0479001e0578007002602bc7cf8011004604d411e40078cc202bc7cf8011004606ec2f280211e1e26fc1df8ff10e0604540034021847a02bc3f38f9e802300446518b950023000c01083a3202604f48008fd900223c3a010c0210206009c0009000804f00840818033004e00ec017809b1e1d00be001858f0766404a013c0030042009c80090131f3e37340818033027205ac80a891b1eb6002c787868708720ecc3a98013084216341bc8461012205c2013c0210002040a010c02101a5008e72e8b951c95008600a80b101d5007e0888fea8033248c7ad40118006404c081800b21623d6a001c00300b5001615082a51ead000e0018b9500da000e8ad8c7f000a006400980030022040c04580d70d020efc00340118022001400c80130746007c01686e10006168c72c8cd7020e00ec2f08045032a372200fc0050022007c047803a803f0064009856306223962002c011003e00448ad80211cba001472240219f0a004414f82a101ba456c71d8f5900423d6a00fcfef1cb200840684011804e00bc886802f004e007c0aa80270022008c0ee803a8047008c013800c80230cfc026809f005e008c013810301fe0044016803100a200ea018c4cb012e039a017c023004e040c00f915b067e106c7f8901b00c2014402c4027803e456c19f80270bca02cc04f801d135d009e02680c50046456c00e8df1172a019c7e44023805e0cfc01e800303de181c1da802f09be17dc0548023016600740384023800607bc26f80a904ce0e8c05e808a803f008c00181ef0bbe009c042802f0082181c00f840680470134001833f013e0434242835507f20c2c89b860100460ac2006c0510205000e001800d01c6443400e800c8047177c12e864b0da500368ad800d1ea2405a006c023001a251c076400d8062008c8ad800d0836040c80d8dcd00c2014407440318046003454e8031007603448ad85ad1f3d00c654e915b0166005470191971c01008e0068023006202c48ad80b3006a09640c48e7a806b456c059818917da39f2018d15b1cba07041d181d502ae022c02a80cd1eb5008e011915b020639740e083cd2241008e8ad8146801b456c0068023006a1c0487b81528047456c01183e701a2012485b8030801b008c1aa806f0bbe000c027855f001a01f41f48590809f034401185df090a0d543d3804922b61b4c0058098804703448ad802301da2e540324023a2b601bc26e804f0976177c03b8023172a01746f74077a2b6439c72e4049813a000e00180490032034403b8913172a004a03bc0490682000c8ad807902490126024800301a10126024800322b6022480a901720023e7c8ad833f0fce08d449780771cb90226024800322b602245588b950142013c12d80ed048e392a044d15b0092000c051808901dd028e8ad803501330f9c112824d0275013e06981028093000c02480ad009e05b4056915b03be14ac7ad9073059a040a027c00322b6405a024c00322b6012484c8ed90132405a024c0030092456c5758ecb1dae35ec09c80428093456c05d4003803a000c027801d00d209da010c1c107a2028c06d8925068e168421e843f0d16062c024812b0dd21b0c01040a387a20704024892501b62a541e880a3068e0d4c3b286c304aa00860108c90814707041e8818b0b3e3e143328667053a0f441a3837b1512102c10386b309f60594648801b0146080436586c30b52468c39d814506da146206dc3d10696036c07983ad08360f440e081af0b420d1c14b837b21861102079c01707a207044928ae30b420d1c2f3818b1922167c00d836d0d76169c31140db803a0eb406d83c9061e249c7fe40898172426c04480a080bb456c02e8e4a81df3e7c7ea91971fa503b68ad833f0086027c09240eb8172380a074c0d122b60cfc00a816b00b300ec04f8058812f0cfc00b81dd003608bc08f81571aba01de04f8d8c80e311d48ad83e7044a093411180e901fa0412027c277003a0016071915b002e00141d180551562022c02782a121c6004c00c81dd035e0e6c6e581a11ba605cc1be8a1e800b001400e8bd3003a01c40098067020501c6071801d000a005c19f823100ee01c404f8bd31ba603cc6c64071803a2e2a002c01d01c600640268013026a001201ac48506aa0cfc08c803500aa053c04b80710219038e00e8277002e) (q (ReplayFast.packedGroup 4 0xc0c04a80d9005a00347228ef7020604047d6400d84ee001c18180430016001402680d9005a02541bb84610166007c58c8024800b00340058005014e00e40598277000e02c402f830301f20772006c00b000a029c01c8277000e037c05c801f002a03da002c005008609dc003800b001201fa002c0030016003413b800700863e8c0818005019d00367d58277000e010c35e800c8017002c7ce8011020609dc87580068023000c0218fa3002602fa005c00b00062f9a005c37101ca010c00980df0746002c01687110021002e1b880150086007400380d900163f646c54013806e0eda008cdbd000d0016001804d019614dc27280b680030004009801700220c143f380c701ea00ec49180748003006400391a50032001c0028103060606f4000801b0fce00840ab81d512c5008600c800700121af471780f50075006e00c8007220601a2002c019000e06f40528ffd00a200ec0d780e1000a01ec72c401986ce008a009c021037a006c00880190bc61f9c5a18013004e00ac025810307620c0c01480c900760754150815705de06aa015c02700321f9c00881bd0036002c6ae81391cc600ac081814901060292015c3030192075406c8156804f0064381801b1c76058404d802c803306f400c803b004e00140d740278022006c72c80210016) (ReplayFast.packedGroup 2 0xc0028001000e0304004817300a60892004c003000200140608183043e06c2003c0011726000a002c0b300030004001c063001a000c0028277000e010c00580a7001e26fc0048fa30206015c1df80d4801b00e400687471f4d003601c800b000a09dc0038043009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34964 : (runProg 6 (evenMask 217) (s34964,get4 s34964 0) p34964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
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
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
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
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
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
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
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
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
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
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h73 h75 h82 h83 h85 h89 h103 h110 h115 h118 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u175 := (R Z3752 u196 196)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s34964 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4218,(R Z7588 u83 83),(R u65 Z20 65)⟩,⟨(R u32 Z1216 32),Z5298,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2038 48),Z6044,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2986,(R Z6854 u68 68),Z2986,Z2986⟩⟩,⟨⟨(R u3 Z317 3),Z4474,Z7768,(R u3 Z317 3)⟩,⟨(R u96 Z1446 96),Z5467,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,Z6334,Z2229,Z2229⟩,⟨(R u54 Z3163 54),Z7021,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R Z617 u68 68),Z4722,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1604 96),(R Z5681 u103 103),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),Z6540,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3564,(R Z7208 u82 82),Z3564,Z3564⟩⟩,⟨⟨(R u3 Z944 3),Z5070,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1828,(R Z5835 u103 103),Z1828,Z1828⟩,⟨(R Z2675 u115 115),(R Z6742 u68 68),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3990,Z7454,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z4278,(R Z7606 u83 83),(R u3 Z148 3)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5368,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6110,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3018,(R Z6888 u83 83),Z3018,Z3018⟩⟩,⟨⟨Z377,Z4534,Z7813,Z377⟩,⟨(R u21 Z1484 21),Z5495,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2259 48),(R Z6364 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3228,(R Z7085 u82 82),Z3228,Z3228⟩⟩,⟨⟨(R Z670 u73 73),(R Z4783 u127 127),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1647 96),(R Z5742 u127 127),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2453 u103 103) u127 127),Z6600,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3684,(R Z7239 u89 89),Z3684,Z3684⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),Z5141,(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,⟨(R Z1870 u68 68),Z5866,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R Z6782 u68 68) u89 89),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,⟨Z4054,(R (R Z7493 u82 82) u83 83),Z4054,Z4054⟩⟩⟩,⟨⟨⟨Z263,Z4342,(R Z7629 u83 83),Z263⟩,⟨(R (R Z1354 u82 82) u89 89),Z5404,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2159,Z6160,Z2159,Z2159⟩,⟨Z3077,Z6939,Z3077,Z3077⟩⟩,⟨⟨Z478,(R Z4590 u103 103),Z478,Z478⟩,⟨(R u32 Z1523 32),(R Z5534 u103 103),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2304,(R Z6409 u83 83),Z2304,Z2304⟩,⟨Z3333,(R Z7106 u83 83),Z3333,Z3333⟩⟩,⟨⟨Z739,(R Z4903 u127 127),Z739,Z739⟩,⟨Z1712,(R Z5766 u103 103),Z1712,Z1712⟩,⟨(R u112 Z2483 112),Z6670,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3763,Z7291,Z3763,Z3763⟩⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5197,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1925,(R Z5956 u68 68),Z1925,Z1925⟩,⟨(R u54 Z2843 54),(R (R Z6802 u68 68) u82 82),(R u54 Z2843 54),(R u54 Z2843 54)⟩,⟨Z4106,(R Z7525 u82 82),Z4106,Z4106⟩⟩⟩,⟨⟨⟨Z290,Z4410,(R Z7708 u89 89),Z290⟩,⟨(R u75 Z1405 75),Z5427,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2189,Z6212,Z2189,Z2189⟩,⟨Z3105,(R Z6964 u83 83),Z3105,Z3105⟩⟩,⟨⟨(R u75 Z548 75),Z4654,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1561 96),(R Z5585 u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2340,(R Z6437 u83 83),Z2340,Z2340⟩,⟨Z3439,Z7148,Z3439,Z3439⟩⟩,⟨⟨Z777,Z5014,Z777,Z777⟩,⟨Z1761,Z5807,Z1761,Z1761⟩,⟨(R u113 Z2556 113),(R Z6721 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3875,(R Z7417 u83 83),Z3875,Z3875⟩⟩,⟨⟨Z1173,Z5258,Z1173,Z1173⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5996 u68 68),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u113 Z2936 113),(R (R Z6831 u68 68) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z4162,(R Z7551 u82 82),Z4162,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z4234,(R Z7593 u83 83),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u96 Z1229 96),(R Z5306 u127 127),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2048 48),Z6062,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2991,(R Z6860 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R Z347 u67 67),Z4490,Z7775,(R Z347 u67 67)⟩,⟨(R u96 Z1456 96),Z5476,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2233 75),Z6346,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u54 Z3175 54),Z7034,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z628,Z4736,Z628,Z628⟩,⟨(R u32 Z1628 32),(R Z5704 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2404 48),Z6556,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3591,(R Z7214 u82 82),Z3591,Z3591⟩⟩,⟨⟨Z990,Z5078,Z990,Z990⟩,⟨Z1845,Z5848,Z1845,Z1845⟩,⟨(R Z2679 u115 115),(R Z6749 u68 68),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z4006,Z7460,Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z159,Z4294,(R Z7611 u83 83),Z159⟩,⟨Z1309,(R Z5372 u127 127),Z1309,Z1309⟩,⟨Z2115,(R Z6116 u82 82),Z2115,Z2115⟩,⟨Z3035,Z6899,Z3035,Z3035⟩⟩,⟨⟨Z383,Z4546,Z7838,Z383⟩,⟨Z1502,Z5500,Z1502,Z1502⟩,⟨(R u112 Z2273 112),(R Z6372 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3234,(R Z7091 u82 82),Z3234,Z3234⟩⟩,⟨⟨Z692,Z4804,Z692,Z692⟩,⟨(R u96 Z1651 96),(R Z5746 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2460 48),Z6616,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3716,(R Z7245 u89 89),Z3716,Z3716⟩⟩,⟨⟨(R u21 Z1044 21),Z5146,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z5870 u127 127),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2797,(R Z6786 u68 68),Z2797,Z2797⟩,⟨Z4066,(R (R Z7498 u82 82) u83 83),Z4066,Z4066⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4358,(R Z7689 u89 89),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1358 u82 82) u89 89),Z5410,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2166,(R Z6177 u82 82),Z2166,Z2166⟩,⟨Z3082,(R Z6949 u82 82),Z3082,Z3082⟩⟩,⟨⟨Z500,Z4606,Z500,Z500⟩,⟨(R u32 Z1533 32),(R Z5541 u127 127),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2314,(R Z6416 u83 83),Z2314,Z2314⟩,⟨Z3341,(R Z7125 u89 89),Z3341,Z3341⟩⟩,⟨⟨(R Z747 u11 11),Z4916,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5779,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2507 113),Z6698,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3829,(R Z7402 u82 82),Z3829,Z3829⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5217,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1931,(R Z5964 u68 68),Z1931,Z1931⟩,⟨Z2876,(R (R (R Z6807 u68 68) u83 83) u89 89),Z2876,Z2876⟩,⟨Z4122,(R Z7531 u82 82),Z4122,Z4122⟩⟩⟩,⟨⟨⟨Z294,Z4426,(R Z7717 u89 89),Z294⟩,⟨(R u32 Z1418 32),Z5439,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2210,Z6232,Z2210,Z2210⟩,⟨Z3121,(R Z6969 u83 83),Z3121,Z3121⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z4670 u127 127),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1575 32),Z5618,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2344 u110 110),(R Z6448 u83 83),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3455,Z7168,Z3455,Z3455⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5056 u127 127),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,(R Z5813 u127 127),Z1770,Z1770⟩,⟨Z2646,(R Z6725 u68 68),Z2646,Z2646⟩,⟨Z3879,(R Z7422 u83 83),Z3879,Z3879⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5262,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1988,(R Z6005 u68 68),Z1988,Z1988⟩,⟨Z2959,(R (R Z6836 u68 68) u89 89),Z2959,Z2959⟩,⟨Z4174,(R Z7562 u82 82),Z4174,Z4174⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4250 u127 127),(R Z7597 u83 83),(R (R Z87 u68 68) u82 82)⟩,⟨(R u96 Z1238 96),Z5320,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2071 112),Z6076,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2995,(R Z6871 u68 68),Z2995,Z2995⟩⟩,⟨⟨(R (R Z352 u67 67) u103 103),Z4506,Z7783,(R (R Z352 u67 67) u103 103)⟩,⟨Z1466,(R Z5480 u127 127),Z1466,Z1466⟩,⟨Z2242,(R (R Z6351 u82 82) u83 83),Z2242,Z2242⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z7068 u82 82),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z647,Z4757,Z647,Z647⟩,⟨(R u32 Z1632 32),Z5712,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2408 48),Z6572,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3617,(R Z7219 u83 83),Z3617,Z3617⟩⟩,⟨⟨Z996,Z5097,Z996,Z996⟩,⟨Z1852,Z5855,Z1852,Z1852⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6757 u68 68),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z4022,Z7472,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4310 u127 127),(R Z7616 u83 83),(R u65 Z225 65)⟩,⟨Z1316,Z5377,Z1316,Z1316⟩,⟨(R Z2135 u73 73),Z6136,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R (R Z3050 u115 115) u127 127),(R Z6906 u89 89),(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨(R Z401 u68 68),(R Z4558 u103 103),(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R Z1515 u89 89),Z5504,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2280 112),(R Z6388 u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7097 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z702,Z4816,Z702,Z702⟩,⟨(R u96 Z1655 96),Z5750,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2469 48),Z6632,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3735,Z7262,Z3735,Z3735⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5173,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1906,Z5895,Z1906,Z1906⟩,⟨Z2817,(R Z6792 u68 68),Z2817,Z2817⟩,⟨Z4078,(R (R Z7514 u82 82) u89 89),Z4078,Z4078⟩⟩⟩,⟨⟨⟨Z282,Z4374,(R Z7697 u89 89),Z282⟩,⟨Z1364,(R Z5414 u127 127),Z1364,Z1364⟩,⟨Z2176,(R Z6184 u83 83),Z2176,Z2176⟩,⟨Z3092,(R Z6953 u82 82),Z3092,Z3092⟩⟩,⟨⟨Z504,(R Z4622 u103 103),Z504,Z504⟩,⟨(R u96 Z1547 96),(R Z5562 u103 103),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,(R Z6424 u83 83),Z2332,Z2332⟩,⟨Z3395,Z7135,Z3395,Z3395⟩⟩,⟨⟨(R u75 Z762 75),Z4937,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1752,(R Z5787 u127 127),Z1752,Z1752⟩,⟨(R u113 Z2515 113),Z6710,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3859,(R Z7407 u82 82),Z3859,Z3859⟩⟩,⟨⟨Z1148,Z5230,Z1148,Z1148⟩,⟨(R u54 Z1943 54),(R (R Z5977 u68 68) u83 83),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R Z2890 u118 118),(R (R Z6811 u68 68) u83 83),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z4134,(R Z7536 u82 82),Z4134,Z4134⟩⟩⟩,⟨⟨⟨Z298,Z4442,Z7734,Z298⟩,⟨(R u32 Z1425 32),Z5455,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2217,(R Z6298 u83 83),Z2217,Z2217⟩,⟨Z3151,(R Z6991 u89 89),Z3151,Z3151⟩⟩,⟨⟨(R Z586 u11 11),(R Z4690 u127 127),(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u32 Z1579 32),Z5647,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),(R Z6508 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3462,(R Z7189 u83 83),Z3462,Z3462⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5060,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z5825 u103 103),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6731 u68 68),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3883,(R Z7437 u89 89),Z3883,Z3883⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5266,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z1992,(R Z6020 u68 68),Z1992,Z1992⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z6841 u68 68),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨Z4190,(R (R Z7579 u83 83) u89 89),Z4190,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4262,(R Z7602 u83 83),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1245 96),Z5359,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2079 u103 103),Z6096,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2999,(R Z6879 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z357,Z4518,Z7793,Z357⟩,⟨(R u21 Z1477 21),Z5490,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2249 48),(R (R Z6360 u82 82) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3210 u110 110) u118 118),Z7080,(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R Z665 u73 73),Z4768,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1643 96),(R (R Z5731 u103 103) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2427 u175 175),Z6580,(R Z2427 u175 175),(R Z2427 u175 175)⟩,⟨Z3652,(R Z7224 u83 83),Z3652,Z3652⟩⟩,⟨⟨Z1014,(R Z5137 u127 127),Z1014,Z1014⟩,⟨(R Z1866 u68 68),(R Z5862 u127 127),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u54 Z2754 54),(R Z6762 u68 68),(R u54 Z2754 54),(R u54 Z2754 54)⟩,⟨Z4038,Z7488,Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4326,(R Z7621 u83 83),(R u65 Z238 65)⟩,⟨Z1328,Z5388,Z1328,Z1328⟩,⟨Z2145,Z6154,Z2145,Z2145⟩,⟨Z3060,(R Z6932 u82 82),Z3060,Z3060⟩⟩,⟨⟨Z459,Z4574,Z459,Z459⟩,⟨Z1519,(R Z5508 u127 127),Z1519,Z1519⟩,⟨(R u112 Z2287 112),(R Z6398 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7101 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z720 u110 110),Z4861,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5758,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2475 112),Z6652,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3759,Z7275,Z3759,Z3759⟩⟩,⟨⟨(R u21 Z1100 21),Z5185,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1920 u103 103),Z5938,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2838 u103 103) u115 115) u127 127),(R (R Z6797 u68 68) u82 82),(R (R (R Z2838 u103 103) u115 115) u127 127),(R (R (R Z2838 u103 103) u115 115) u127 127)⟩,⟨(R Z4090 u103 103),(R (R Z7521 u82 82) u89 89),(R Z4090 u103 103),(R Z4090 u103 103)⟩⟩⟩,⟨⟨⟨Z286,(R Z4390 u103 103),(R Z7703 u89 89),Z286⟩,⟨Z1375,Z5420,Z1375,Z1375⟩,⟨(R Z2183 u110 110),Z6202,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3100,(R (R Z6960 u83 83) u89 89),Z3100,Z3100⟩⟩,⟨⟨(R Z509 u73 73),(R Z4638 u103 103),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1557 96),(R Z5576 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2336,(R Z6433 u83 83),Z2336,Z2336⟩,⟨Z3433,Z7141,Z3433,Z3433⟩⟩,⟨⟨Z766,(R Z5001 u127 127),Z766,Z766⟩,⟨Z1756,Z5798,Z1756,Z1756⟩,⟨(R u113 Z2520 113),(R Z6716 u68 68),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3863,(R Z7413 u83 83),Z3863,Z3863⟩⟩,⟨⟨(R u21 Z1160 21),Z5242,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1963,(R (R Z5986 u68 68) u89 89),Z1963,Z1963⟩,⟨(R u113 Z2924 113),(R (R Z6816 u68 68) u83 83),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z4148,(R Z7540 u82 82),Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z4458,Z7753,(R u3 Z306 3)⟩,⟨(R u32 Z1432 32),Z5461,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2225 75),Z6318,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3155 u127 127),Z7006,(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z591,Z4710,Z591,Z591⟩,⟨(R u96 Z1599 96),Z5668,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),(R Z6528 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3467,(R (R Z7204 u82 82) u89 89),Z3467,Z3467⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z5065 u103 103),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1818,(R (R Z5831 u103 103) u127 127),Z1818,Z1818⟩,⟨Z2671,(R Z6738 u68 68),Z2671,Z2671⟩,⟨Z3974,Z7449,Z3974,Z3974⟩⟩,⟨⟨(R u32 Z1209 32),Z5281,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2002,Z6032,Z2002,Z2002⟩,⟨Z2979,(R Z6848 u68 68),Z2979,Z2979⟩,⟨Z4206,(R (R Z7584 u83 83) u89 89),Z4206,Z4206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4222 u103 103),(R Z7589 u83 83),(R u65 Z22 65)⟩,⟨(R u32 Z1218 32),Z5303,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),(R Z6045 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2988,(R Z6855 u68 68),Z2988,Z2988⟩⟩,⟨⟨(R u3 Z319 3),Z4478,Z7769,(R u3 Z319 3)⟩,⟨(R u96 Z1450 96),Z5470,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2230 75),Z6336,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3165,Z7023,Z3165,Z3165⟩⟩,⟨⟨Z618,(R Z4726 u127 127),Z618,Z618⟩,⟨(R u96 Z1606 96),(R Z5684 u103 103),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2401,Z6544,Z2401,Z2401⟩,⟨Z3566,(R Z7209 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u3 Z953 3),Z5071,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1834,(R (R Z5836 u103 103) u127 127),Z1834,Z1834⟩,⟨(R Z2676 u115 115),(R Z6744 u68 68),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3994,Z7455,Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u3 Z149 3),(R Z4282 u103 103),(R Z7608 u83 83),(R u3 Z149 3)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5369,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6111,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z6890 u89 89),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z378,Z4536,Z7817,Z378⟩,⟨Z1485,Z5496,Z1485,Z1485⟩,⟨(R u48 Z2260 48),(R Z6365 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3229,(R Z7086 u82 82),Z3229,Z3229⟩⟩,⟨⟨Z671,Z4800,Z671,Z671⟩,⟨(R u96 Z1648 96),Z5743,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),Z6604,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3707,(R Z7240 u89 89),Z3707,Z3707⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),Z5143,(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,⟨Z1871,(R Z5867 u127 127),Z1871,Z1871⟩,⟨Z2787,(R Z6783 u68 68),Z2787,Z2787⟩,⟨Z4058,(R (R Z7494 u82 82) u83 83),Z4058,Z4058⟩⟩⟩,⟨⟨⟨Z267,Z4346,(R Z7630 u83 83),Z267⟩,⟨(R (R Z1355 u82 82) u89 89),Z5405,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2162,Z6164,Z2162,Z2162⟩,⟨Z3078,Z6945,Z3078,Z3078⟩⟩,⟨⟨Z497,Z4594,Z497,Z497⟩,⟨(R u32 Z1530 32),Z5537,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2306,(R Z6410 u83 83),Z2306,Z2306⟩,⟨Z3335,(R Z7119 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z740,Z4904,Z740,Z740⟩,⟨Z1723,(R (R Z5767 u103 103) u127 127),Z1723,Z1723⟩,⟨(R u112 Z2484 112),Z6672,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3764,(R (R Z7398 u82 82) u83 83),Z3764,Z3764⟩⟩,⟨⟨(R u54 Z1114 54),Z5203,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u54 Z1927 54),(R Z5958 u68 68),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2865,(R (R Z6803 u68 68) u82 82),Z2865,Z2865⟩,⟨Z4110,(R Z7527 u82 82),Z4110,Z4110⟩⟩⟩,⟨⟨⟨Z291,Z4414,(R Z7709 u89 89),Z291⟩,⟨(R (R Z1408 u83 83) u89 89),Z5429,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2192,Z6220,Z2192,Z2192⟩,⟨Z3108,(R Z6965 u83 83),Z3108,Z3108⟩⟩,⟨⟨(R u75 Z557 75),Z4658,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1572,(R Z5586 u127 127),Z1572,Z1572⟩,⟨Z2341,(R Z6438 u83 83),Z2341,Z2341⟩,⟨Z3451,Z7154,Z3451,Z3451⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5016,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1762,Z5809,Z1762,Z1762⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z6722 u68 68),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3876,(R Z7419 u83 83),Z3876,Z3876⟩⟩,⟨⟨Z1184,Z5259,Z1184,Z1184⟩,⟨Z1978,(R Z6000 u68 68),Z1978,Z1978⟩,⟨(R Z2942 u89 89),(R (R Z6832 u68 68) u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z4166,(R Z7553 u82 82),Z4166,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4238,(R Z7594 u83 83),(R u65 Z66 65)⟩,⟨(R u96 Z1232 96),(R Z5309 u127 127),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2050 48),Z6064,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2992,(R Z6862 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R (R Z348 u67 67) u103 103),Z4494,Z7778,(R (R Z348 u67 67) u103 103)⟩,⟨(R u96 Z1457 96),Z5477,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2234 75),Z6348,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u54 Z3176 54),(R Z7040 u83 83),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z634,Z4741,Z634,Z634⟩,⟨(R u32 Z1629 32),Z5705,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),Z6560,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3614,(R (R Z7216 u83 83) u89 89),Z3614,Z3614⟩⟩,⟨⟨Z991,Z5083,Z991,Z991⟩,⟨Z1846,(R Z5849 u127 127),Z1846,Z1846⟩,⟨(R u113 Z2718 113),(R (R Z6750 u68 68) u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z4010,Z7466,Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z160,Z4298,(R Z7612 u83 83),Z160⟩,⟨Z1312,Z5373,Z1312,Z1312⟩,⟨(R Z2131 u73 73),(R Z6118 u83 83),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R (R Z3046 u115 115) u127 127),Z6900,(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨Z389,(R Z4550 u127 127),Z7850,Z389⟩,⟨Z1508,Z5501,Z1508,Z1508⟩,⟨(R u112 Z2274 112),(R Z6376 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3235,(R Z7092 u82 82),Z3235,Z3235⟩⟩,⟨⟨Z694,Z4806,Z694,Z694⟩,⟨(R u96 Z1652 96),Z5747,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),Z6620,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3719,(R Z7247 u89 89),Z3719,Z3719⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R Z5147 u127 127),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z5871 u127 127),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2807,(R Z6787 u68 68),Z2807,Z2807⟩,⟨Z4068,(R (R Z7499 u82 82) u83 83),Z4068,Z4068⟩⟩⟩,⟨⟨⟨Z276,Z4362,(R Z7691 u89 89),Z276⟩,⟨(R Z1359 u82 82),(R Z5411 u127 127),(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2170,(R Z6178 u82 82),Z2170,Z2170⟩,⟨Z3086,(R Z6950 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z501,Z4610,Z501,Z501⟩,⟨(R u32 Z1534 32),(R Z5543 u103 103),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2315,(R Z6418 u83 83),Z2315,Z2315⟩,⟨Z3392,Z7128,Z3392,Z3392⟩⟩,⟨⟨Z748,Z4926,Z748,Z748⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5784,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2508 113),Z6700,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3830,(R Z7403 u82 82),Z3830,Z3830⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z5221 u127 127),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u54 Z1932 54),(R Z5970 u68 68),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2885,(R (R Z6808 u68 68) u83 83),Z2885,Z2885⟩,⟨Z4124,(R Z7532 u82 82),Z4124,Z4124⟩⟩⟩,⟨⟨⟨Z295,Z4430,(R Z7720 u89 89),Z295⟩,⟨(R u32 Z1419 32),Z5440,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2211 u11 11),(R Z6293 u82 82),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z6970 u83 83),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4678,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1576 32),Z5634,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2345 u110 110),(R Z6496 u89 89),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3456,Z7169,Z3456,Z3456⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5057,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u3 Z1772 3),Z5814,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2647,(R Z6727 u68 68),Z2647,Z2647⟩,⟨Z3880,(R Z7434 u89 89),Z3880,Z3880⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z5263,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z1989,(R Z6006 u68 68),Z1989,Z1989⟩,⟨Z2962,(R (R Z6837 u68 68) u89 89),Z2962,Z2962⟩,⟨Z4178,(R Z7563 u82 82),Z4178,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4254,(R Z7598 u83 83),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u96 Z1241 96),Z5323,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2073 112),Z6080,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2996,(R Z6872 u68 68),Z2996,Z2996⟩⟩,⟨⟨Z353,(R Z4510 u127 127),Z7785,Z353⟩,⟨(R u21 Z1471 21),(R Z5484 u103 103),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2243 48),(R (R Z6352 u82 82) u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3206 u118 118),(R Z7069 u83 83),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z648,Z4758,Z648,Z648⟩,⟨(R u32 Z1636 32),(R Z5727 u103 103),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2409 48),Z6574,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3618,(R Z7220 u83 83),Z3618,Z3618⟩⟩,⟨⟨Z999,(R Z5101 u127 127),Z999,Z999⟩,⟨Z1856,(R Z5856 u127 127),Z1856,Z1856⟩,⟨(R u54 Z2748 54),(R Z6758 u68 68),(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z4026,Z7473,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4314,(R Z7617 u83 83),(R u65 Z227 65)⟩,⟨Z1317,Z5378,Z1317,Z1317⟩,⟨Z2136,Z6140,Z2136,Z2136⟩,⟨(R (R Z3051 u115 115) u127 127),Z6913,(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨Z403,Z4562,Z403,Z403⟩,⟨(R Z1516 u85 85),(R Z5505 u127 127),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2281 112),(R Z6390 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7098 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z703,(R Z4848 u127 127),Z703,Z703⟩,⟨(R u96 Z1656 96),(R Z5751 u127 127),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),Z6640,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3739,Z7265,Z3739,Z3739⟩⟩,⟨⟨Z1095,Z5179,Z1095,Z1095⟩,⟨Z1907,Z5914,Z1907,Z1907⟩,⟨(R (R (R Z2834 u103 103) u115 115) u127 127),(R (R (R Z6793 u68 68) u82 82) u83 83),(R (R (R Z2834 u103 103) u115 115) u127 127),(R (R (R Z2834 u103 103) u115 115) u127 127)⟩,⟨Z4080,(R (R Z7515 u82 82) u89 89),Z4080,Z4080⟩⟩⟩,⟨⟨⟨Z283,Z4378,(R Z7699 u89 89),Z283⟩,⟨Z1369,Z5415,Z1369,Z1369⟩,⟨Z2177,Z6194,Z2177,Z2177⟩,⟨Z3093,(R Z6955 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R Z506 u73 73),(R Z4626 u103 103),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1548 96),(R Z5563 u103 103),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2333,(R Z6425 u83 83),Z2333,Z2333⟩,⟨Z3397,Z7136,Z3397,Z3397⟩⟩,⟨⟨(R u75 Z763 75),Z4945,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1753,(R Z5788 u127 127),Z1753,Z1753⟩,⟨(R u113 Z2516 113),Z6712,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3860,(R Z7408 u82 82),Z3860,Z3860⟩⟩,⟨⟨(R u21 Z1149 21),Z5231,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1951,(R (R Z5978 u68 68) u83 83),Z1951,Z1951⟩,⟨Z2891,(R (R Z6812 u68 68) u83 83),Z2891,Z2891⟩,⟨Z4138,(R Z7537 u82 82),Z4138,Z4138⟩⟩⟩,⟨⟨⟨Z299,Z4446,Z7737,Z299⟩,⟨(R u32 Z1426 32),(R Z5456 u103 103),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,(R Z6308 u89 89),Z2218,Z2218⟩,⟨(R Z3152 u127 127),Z6994,(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R Z587 u11 11),Z4694,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨(R u32 Z1580 32),(R Z5649 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),(R Z6512 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3463,(R Z7191 u89 89),Z3463,Z3463⟩⟩,⟨⟨Z894,Z5062,Z894,Z894⟩,⟨(R (R Z1812 u103 103) u115 115),(R (R Z5827 u103 103) u127 127),(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z6734 u68 68) u82 82),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3884,(R Z7441 u89 89),Z3884,Z3884⟩⟩,⟨⟨Z1201,(R Z5267 u127 127),Z1201,Z1201⟩,⟨Z1993,(R Z6024 u68 68),Z1993,Z1993⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z6842 u68 68),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨Z4194,(R (R Z7580 u83 83) u89 89),Z4194,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4266,(R Z7603 u83 83),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1247 96),Z5360,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2083,Z6100,Z2083,Z2083⟩,⟨Z3005,(R Z6880 u68 68),Z3005,Z3005⟩⟩,⟨⟨Z359,(R Z4522 u103 103),Z7796,Z359⟩,⟨(R u21 Z1480 21),Z5491,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2253 48),(R Z6361 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3222,Z7081,Z3222,Z3222⟩⟩,⟨⟨(R Z666 u73 73),Z4773,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1644 96),Z5733,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),Z6588,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3656,(R Z7225 u83 83),Z3656,Z3656⟩⟩,⟨⟨Z1015,Z5138,Z1015,Z1015⟩,⟨(R Z1867 u68 68),Z5863,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z6763 u68 68),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,⟨Z4042,(R (R (R Z7490 u82 82) u83 83) u89 89),Z4042,Z4042⟩⟩⟩,⟨⟨⟨Z247,Z4330,(R Z7622 u83 83),Z247⟩,⟨Z1330,(R Z5393 u103 103),Z1330,Z1330⟩,⟨Z2146,Z6155,Z2146,Z2146⟩,⟨Z3061,(R Z6933 u83 83),Z3061,Z3061⟩⟩,⟨⟨Z471,Z4578,Z471,Z471⟩,⟨(R u32 Z1520 32),Z5526,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,(R Z6400 u82 82),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7103 u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z721 u110 110),Z4863,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5759,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2476 112),Z6660,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3760,Z7277,Z3760,Z3760⟩⟩,⟨⟨(R u21 Z1101 21),(R Z5186 u127 127),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1922,Z5942,Z1922,Z1922⟩,⟨(R (R (R Z2839 u103 103) u115 115) u127 127),(R (R Z6798 u68 68) u82 82),(R (R (R Z2839 u103 103) u115 115) u127 127),(R (R (R Z2839 u103 103) u115 115) u127 127)⟩,⟨Z4094,(R Z7522 u82 82),Z4094,Z4094⟩⟩⟩,⟨⟨⟨Z287,Z4394,(R Z7704 u89 89),Z287⟩,⟨Z1378,Z5422,Z1378,Z1378⟩,⟨(R Z2184 u110 110),Z6204,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3101,(R Z6961 u83 83),Z3101,Z3101⟩⟩,⟨⟨(R Z510 u73 73),(R Z4642 u103 103),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1558 96),Z5581,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2337,(R Z6434 u83 83),Z2337,Z2337⟩,⟨Z3434,Z7143,Z3434,Z3434⟩⟩,⟨⟨(R u75 Z767 75),Z5002,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1757,Z5799,Z1757,Z1757⟩,⟨(R (R u113 Z2521 113) u115 115),(R (R Z6717 u68 68) u82 82),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3864,(R Z7414 u83 83),Z3864,Z3864⟩⟩,⟨⟨(R u21 Z1161 21),Z5247,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5990 u68 68),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u113 Z2927 113),(R (R Z6817 u68 68) u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4150,(R Z7542 u82 82),Z4150,Z4150⟩⟩⟩,⟨⟨⟨Z308,Z4462,Z7755,Z308⟩,⟨(R u96 Z1440 96),Z5462,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2226,Z6320,Z2226,Z2226⟩,⟨Z3156,Z7007,Z3156,Z3156⟩⟩,⟨⟨(R u75 Z594 75),Z4714,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1600 96),Z5669,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),(R Z6532 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3510,(R Z7205 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5066,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1820,(R Z5832 u103 103),Z1820,Z1820⟩,⟨Z2672,(R Z6739 u68 68),Z2672,Z2672⟩,⟨Z3978,Z7451,Z3978,Z3978⟩⟩,⟨⟨(R u32 Z1210 32),(R Z5287 u103 103),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2030,Z6035,Z2030,Z2030⟩,⟨Z2983,(R Z6850 u68 68),Z2983,Z2983⟩,⟨Z4210,(R (R Z7585 u83 83) u89 89),Z4210,Z4210⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4226,(R Z7590 u83 83),(R u65 Z29 65)⟩,⟨(R u32 Z1219 32),Z5304,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2041 48),(R Z6048 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2989,(R Z6857 u68 68),Z2989,Z2989⟩⟩,⟨⟨Z320,(R Z4482 u103 103),Z7770,Z320⟩,⟨(R u96 Z1451 96),(R Z5473 u103 103),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2231 75),Z6340,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u54 Z3166 54),Z7025,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z621,(R Z4730 u127 127),Z621,Z621⟩,⟨(R Z1624 u127 127),(R Z5692 u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2402 48),Z6546,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3572,(R Z7211 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z5072 u127 127),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1839,(R (R Z5837 u103 103) u127 127),Z1839,Z1839⟩,⟨(R Z2677 u115 115),(R Z6745 u68 68),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3998,Z7458,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z4286,(R Z7609 u83 83),(R u3 Z151 3)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5370,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6112,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z6897,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z379,Z4538,Z7820,Z379⟩,⟨(R u21 Z1486 21),Z5497,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2261 48),(R Z6367 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3232,(R Z7087 u82 82),Z3232,Z3232⟩⟩,⟨⟨Z676,Z4802,Z676,Z676⟩,⟨(R u96 Z1649 96),Z5744,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),Z6606,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3708,(R Z7241 u89 89),Z3708,Z3708⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z5144,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨Z1873,(R Z5868 u127 127),Z1873,Z1873⟩,⟨Z2795,(R Z6784 u68 68),Z2795,Z2795⟩,⟨Z4062,(R (R Z7495 u82 82) u83 83),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4350,(R Z7631 u83 83),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R Z1356 u89 89),Z5408,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2164,Z6168,Z2164,Z2164⟩,⟨Z3080,(R (R Z6946 u82 82) u83 83),Z3080,Z3080⟩⟩,⟨⟨Z498,Z4598,Z498,Z498⟩,⟨(R u32 Z1531 32),Z5538,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2312,(R Z6412 u83 83),Z2312,Z2312⟩,⟨Z3337,(R Z7120 u89 89),Z3337,Z3337⟩⟩,⟨⟨(R Z745 u11 11),Z4910,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5775,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2485 112),Z6692,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3826,(R (R Z7400 u82 82) u89 89),Z3826,Z3826⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5208,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1929,(R Z5960 u68 68),Z1929,Z1929⟩,⟨Z2872,(R (R Z6804 u68 68) u82 82),Z2872,Z2872⟩,⟨Z4114,(R Z7528 u82 82),Z4114,Z4114⟩⟩⟩,⟨⟨⟨Z292,(R Z4418 u127 127),(R Z7711 u89 89),Z292⟩,⟨Z1413,(R Z5430 u127 127),Z1413,Z1413⟩,⟨Z2201,Z6222,Z2201,Z2201⟩,⟨Z3109,(R Z6967 u83 83),Z3109,Z3109⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4662,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1573 32),(R Z5597 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2342 u110 110),(R Z6440 u83 83),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3452,Z7159,Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5019,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1763,Z5811,Z1763,Z1763⟩,⟨Z2628,(R Z6723 u68 68),Z2628,Z2628⟩,⟨Z3877,(R Z7420 u83 83),Z3877,Z3877⟩⟩,⟨⟨Z1194,(R Z5260 u103 103),Z1194,Z1194⟩,⟨Z1980,(R Z6002 u68 68),Z1980,Z1980⟩,⟨Z2946,(R (R Z6833 u68 68) u89 89),Z2946,Z2946⟩,⟨Z4170,(R Z7555 u82 82),Z4170,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4242,(R Z7595 u83 83),(R u65 Z68 65)⟩,⟨(R u96 Z1235 96),(R Z5312 u127 127),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2067 112),Z6068,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2993,(R Z6863 u68 68),Z2993,Z2993⟩⟩,⟨⟨(R (R Z349 u67 67) u103 103),Z4498,Z7780,(R (R Z349 u67 67) u103 103)⟩,⟨(R u96 Z1458 96),Z5478,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2235 75),(R (R Z6349 u82 82) u83 83),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3181,Z7049,Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4751,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1630 32),(R Z5706 u127 127),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2406 48),Z6564,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3615,(R Z7217 u83 83),Z3615,Z3615⟩⟩,⟨⟨Z992,Z5092,Z992,Z992⟩,⟨Z1847,(R Z5852 u127 127),Z1847,Z1847⟩,⟨(R u113 Z2719 113),(R (R Z6751 u68 68) u83 83),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4014,Z7467,Z4014,Z4014⟩⟩⟩,⟨⟨⟨Z161,Z4302,(R Z7614 u83 83),Z161⟩,⟨Z1314,(R Z5374 u103 103),Z1314,Z1314⟩,⟨(R Z2133 u73 73),(R Z6120 u83 83),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R (R Z3047 u115 115) u127 127),(R Z6903 u82 82),(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨Z395,Z4554,Z7851,Z395⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z5502 u127 127),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),(R Z6377 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3236,(R Z7094 u82 82),Z3236,Z3236⟩⟩,⟨⟨Z695,Z4808,Z695,Z695⟩,⟨(R u96 Z1653 96),Z5748,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2466 48),Z6624,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3721,Z7256,Z3721,Z3721⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5152,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z5872 u127 127),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z6790 u68 68),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,⟨Z4070,(R (R Z7500 u82 82) u83 83),Z4070,Z4070⟩⟩⟩,⟨⟨⟨Z277,(R Z4366 u127 127),(R Z7693 u89 89),Z277⟩,⟨Z1360,Z5412,Z1360,Z1360⟩,⟨Z2171,(R Z6181 u83 83),Z2171,Z2171⟩,⟨Z3087,(R Z6951 u82 82),Z3087,Z3087⟩⟩,⟨⟨Z502,Z4614,Z502,Z502⟩,⟨(R u32 Z1535 32),Z5547,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2318,(R Z6420 u83 83),Z2318,Z2318⟩,⟨Z3393,Z7129,Z3393,Z3393⟩⟩,⟨⟨(R Z749 u11 11),Z4927,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1749,(R Z5785 u127 127),Z1749,Z1749⟩,⟨(R u113 Z2509 113),Z6704,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3831,(R Z7404 u82 82),Z3831,Z3831⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5224,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u54 Z1934 54),(R (R Z5973 u68 68) u82 82),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R Z2887 u118 118),(R (R Z6809 u68 68) u83 83),(R Z2887 u118 118),(R Z2887 u118 118)⟩,⟨Z4126,(R Z7533 u82 82),Z4126,Z4126⟩⟩⟩,⟨⟨⟨Z296,Z4434,(R Z7730 u89 89),Z296⟩,⟨(R u32 Z1420 32),Z5445,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2212 u11 11),(R Z6294 u82 82),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z6983 u89 89),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z565,Z4682,Z565,Z565⟩,⟨(R u32 Z1577 32),Z5636,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2346 u110 110),(R Z6497 u89 89),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3458,Z7170,Z3458,Z3458⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5058,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u3 Z1774 3),(R Z5816 u127 127),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2648,(R Z6728 u68 68),Z2648,Z2648⟩,⟨Z3881,(R Z7435 u89 89),Z3881,Z3881⟩⟩,⟨⟨(R Z1198 u85 85),Z5264,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1990,(R Z6008 u68 68),Z1990,Z1990⟩,⟨Z2965,(R (R Z6838 u68 68) u89 89),Z2965,Z2965⟩,⟨Z4182,(R Z7565 u82 82),Z4182,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4258,(R Z7599 u83 83),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u96 Z1242 96),Z5325,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2074 112),Z6088,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2997,(R Z6873 u68 68),Z2997,Z2997⟩⟩,⟨⟨Z354,(R Z4512 u127 127),Z7791,Z354⟩,⟨Z1473,(R Z5486 u103 103),Z1473,Z1473⟩,⟨(R u48 Z2247 48),(R (R Z6357 u82 82) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3207 u110 110),Z7072,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z654,Z4761,Z654,Z654⟩,⟨(R u32 Z1639 32),(R Z5728 u103 103),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2410 48),Z6576,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3619,(R Z7221 u83 83),Z3619,Z3619⟩⟩,⟨⟨Z1005,Z5116,Z1005,Z1005⟩,⟨Z1858,Z5857,Z1858,Z1858⟩,⟨(R u54 Z2749 54),(R Z6760 u68 68),(R u54 Z2749 54),(R u54 Z2749 54)⟩,⟨Z4030,Z7484,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4318,(R Z7619 u83 83),(R u65 Z231 65)⟩,⟨Z1321,(R Z5381 u127 127),Z1321,Z1321⟩,⟨Z2140,Z6146,Z2140,Z2140⟩,⟨Z3052,Z6914,Z3052,Z3052⟩⟩,⟨⟨(R Z404 u68 68),Z4566,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5506,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2285 112),(R Z6392 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7099 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z705,Z4854,Z705,Z705⟩,⟨(R u96 Z1657 96),(R Z5752 u127 127),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2473 112),Z6644,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3741,Z7268,Z3741,Z3741⟩⟩,⟨⟨(R u21 Z1096 21),Z5183,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1918 u103 103),Z5922,(R Z1918 u103 103),(R Z1918 u103 103)⟩,⟨(R (R Z2835 u115 115) u127 127),(R (R (R Z6795 u68 68) u82 82) u89 89),(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩,⟨Z4082,(R (R Z7516 u82 82) u89 89),Z4082,Z4082⟩⟩⟩,⟨⟨⟨Z284,Z4382,(R Z7701 u89 89),Z284⟩,⟨Z1371,(R Z5416 u127 127),Z1371,Z1371⟩,⟨Z2178,Z6196,Z2178,Z2178⟩,⟨Z3094,(R Z6957 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R Z507 u73 73),(R Z4630 u103 103),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1549 96),(R Z5564 u103 103),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2334,(R Z6426 u83 83),Z2334,Z2334⟩,⟨Z3399,Z7137,Z3399,Z3399⟩⟩,⟨⟨Z764,Z4957,Z764,Z764⟩,⟨Z1754,(R Z5792 u103 103),Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R Z6713 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3861,(R Z7410 u82 82),Z3861,Z3861⟩⟩,⟨⟨(R u21 Z1151 21),(R Z5234 u127 127),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1954,(R (R Z5979 u68 68) u83 83),Z1954,Z1954⟩,⟨(R Z2892 u118 118),(R (R Z6814 u68 68) u83 83),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z4142,(R Z7538 u82 82),Z4142,Z4142⟩⟩⟩,⟨⟨⟨Z300,Z4450,Z7739,Z300⟩,⟨(R u32 Z1430 32),Z5459,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2219 75),Z6310,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3153 u127 127),Z6999,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R Z588 u11 11),Z4702,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1581 32),(R Z5652 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),(R Z6520 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3464,Z7199,Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5063,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1814 u67 67) u103 103) u115 115),(R Z5828 u103 103),(R (R (R Z1814 u67 67) u103 103) u115 115),(R (R (R Z1814 u67 67) u103 103) u115 115)⟩,⟨Z2665,(R (R Z6735 u68 68) u83 83),Z2665,Z2665⟩,⟨Z3885,(R Z7442 u89 89),Z3885,Z3885⟩⟩,⟨⟨(R u32 Z1203 32),(R Z5269 u103 103),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1996,(R Z6026 u68 68),Z1996,Z1996⟩,⟨Z2973,(R Z6844 u68 68),Z2973,Z2973⟩,⟨Z4198,(R (R Z7581 u83 83) u89 89),Z4198,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4270,(R Z7604 u83 83),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1250,(R Z5362 u127 127),Z1250,Z1250⟩,⟨Z2084,Z6102,Z2084,Z2084⟩,⟨Z3006,Z6886,Z3006,Z3006⟩⟩,⟨⟨Z360,Z4526,Z7801,Z360⟩,⟨(R u21 Z1481 21),Z5492,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2254 48),(R Z6362 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3223,(R (R Z7082 u82 82) u83 83),Z3223,Z3223⟩⟩,⟨⟨(R Z667 u73 73),Z4774,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1645 96),Z5738,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),Z6592,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3680,(R Z7226 u83 83),Z3680,Z3680⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),Z5139,(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨(R Z1868 u68 68),Z5864,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R Z6779 u68 68) u82 82),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,⟨(R Z4046 u127 127),(R (R Z7491 u82 82) u83 83),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨Z261,Z4334,(R Z7627 u83 83),Z261⟩,⟨Z1333,(R Z5394 u103 103),Z1333,Z1333⟩,⟨Z2153,Z6156,Z2153,Z2153⟩,⟨Z3066,(R Z6935 u89 89),Z3066,Z3066⟩⟩,⟨⟨Z472,Z4582,Z472,Z472⟩,⟨(R u32 Z1521 32),Z5529,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2300,(R (R Z6406 u83 83) u89 89),Z2300,Z2300⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7104 u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4867 u127 127),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5764 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2481 112),Z6664,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3761,Z7280,Z3761,Z3761⟩⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),(R Z5189 u127 127),(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R Z1923 u103 103),(R Z5954 u68 68),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2840,(R (R Z6799 u68 68) u82 82),Z2840,Z2840⟩,⟨Z4098,(R Z7523 u82 82),Z4098,Z4098⟩⟩⟩,⟨⟨⟨Z288,Z4398,(R Z7705 u89 89),Z288⟩,⟨(R Z1385 u11 11),(R Z5423 u103 103),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R Z2185 u110 110),Z6206,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3103,(R Z6962 u83 83),Z3103,Z3103⟩⟩,⟨⟨(R u75 Z544 75),(R (R Z4646 u103 103) u127 127),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1559 96),Z5582,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2338,(R Z6435 u83 83),Z2338,Z2338⟩,⟨Z3436,Z7144,Z3436,Z3436⟩⟩,⟨⟨(R u75 Z768 75),Z5007,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1759,Z5800,Z1759,Z1759⟩,⟨(R u113 Z2550 113),(R (R Z6718 u68 68) u83 83),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3873,(R Z7415 u83 83),Z3873,Z3873⟩⟩,⟨⟨(R u21 Z1163 21),Z5253,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z1972 u110 110),(R Z5992 u68 68),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u113 Z2930 113),(R (R Z6829 u68 68) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z4154,(R Z7545 u82 82),Z4154,Z4154⟩⟩⟩,⟨⟨⟨Z309,(R Z4466 u127 127),Z7757,Z309⟩,⟨(R u96 Z1444 96),(R Z5463 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,Z6324,Z2227,Z2227⟩,⟨(R Z3157 u127 127),Z7008,(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R u75 Z595 75),(R Z4718 u127 127),(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1601 96),(R Z5671 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),Z6534,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3515,(R Z7206 u82 82),Z3515,Z3515⟩⟩,⟨⟨Z941,Z5068,Z941,Z941⟩,⟨Z1821,(R Z5833 u103 103),Z1821,Z1821⟩,⟨Z2673,(R Z6740 u68 68),Z2673,Z2673⟩,⟨Z3982,Z7452,Z3982,Z3982⟩⟩,⟨⟨(R u32 Z1212 32),(R Z5288 u103 103),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2032 48),Z6036,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2984,(R Z6852 u68 68),Z2984,Z2984⟩,⟨Z4212,(R (R Z7586 u83 83) u89 89),Z4212,Z4212⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4230,(R Z7591 u83 83),(R u65 Z30 65)⟩,⟨(R u32 Z1221 32),Z5305,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2047 48),(R Z6050 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2990,(R Z6859 u68 68),Z2990,Z2990⟩⟩,⟨⟨Z334,Z4486,Z7774,Z334⟩,⟨(R u96 Z1452 96),Z5475,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2232,Z6344,Z2232,Z2232⟩,⟨(R u54 Z3167 54),Z7032,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z622,(R Z4732 u127 127),Z622,Z622⟩,⟨(R u32 Z1627 32),Z5702,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2403 48),Z6548,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3589,(R Z7212 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z989,Z5077,Z989,Z989⟩,⟨Z1840,Z5847,Z1840,Z1840⟩,⟨(R Z2678 u115 115),(R Z6747 u68 68),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z4002,Z7459,Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z158,Z4290,(R Z7610 u83 83),Z158⟩,⟨Z1307,Z5371,Z1307,Z1307⟩,⟨Z2110,(R Z6115 u82 82),Z2110,Z2110⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z6898,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z382,Z4542,Z7832,Z382⟩,⟨Z1489,Z5499,Z1489,Z1489⟩,⟨(R u112 Z2269 112),(R Z6368 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3233,(R Z7089 u82 82),Z3233,Z3233⟩⟩,⟨⟨Z678,Z4803,Z678,Z678⟩,⟨(R u96 Z1650 96),Z5745,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2458 48),Z6608,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3710,(R Z7242 u89 89),Z3710,Z3710⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5145,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z5869,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2796,(R Z6785 u68 68),Z2796,Z2796⟩,⟨Z4064,(R (R Z7497 u82 82) u83 83),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4354,(R Z7688 u89 89),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5409,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2165,Z6174,Z2165,Z2165⟩,⟨Z3081,(R (R Z6948 u82 82) u89 89),Z3081,Z3081⟩⟩,⟨⟨Z499,Z4602,Z499,Z499⟩,⟨(R u32 Z1532 32),Z5540,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2313,(R Z6415 u83 83),Z2313,Z2313⟩,⟨Z3339,(R Z7124 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R Z746 u11 11),Z4911,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5776,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 (R Z2487 u110 110) 112),Z6696,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3827,(R Z7401 u82 82),Z3827,Z3827⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5211,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u54 Z1930 54),(R Z5962 u68 68),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2873,(R (R Z6805 u68 68) u82 82),Z2873,Z2873⟩,⟨(R Z4118 u127 127),(R Z7530 u82 82),(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩⟩,⟨⟨⟨Z293,Z4422,(R Z7712 u89 89),Z293⟩,⟨(R u32 Z1414 32),Z5432,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2203,Z6224,Z2203,Z2203⟩,⟨Z3115,(R Z6968 u83 83),Z3115,Z3115⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4666,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1574 32),Z5603,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2343 u110 110),(R Z6444 u83 83),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3454,Z7167,Z3454,Z3454⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5053 u127 127),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,Z5812,Z1765,Z1765⟩,⟨Z2645,(R Z6724 u68 68),Z2645,Z2645⟩,⟨Z3878,(R Z7421 u83 83),Z3878,Z3878⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5261,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1981,(R Z6004 u68 68),Z1981,Z1981⟩,⟨Z2958,(R (R Z6835 u68 68) u89 89),Z2958,Z2958⟩,⟨Z4172,(R Z7561 u82 82),Z4172,Z4172⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4246,(R Z7596 u83 83),(R u65 Z70 65)⟩,⟨(R u96 Z1236 96),Z5317,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2070 112),Z6074,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2994,(R Z6870 u68 68),Z2994,Z2994⟩⟩,⟨⟨(R (R Z351 u67 67) u103 103),Z4502,Z7781,(R (R Z351 u67 67) u103 103)⟩,⟨Z1463,Z5479,Z1463,Z1463⟩,⟨Z2236,(R (R Z6350 u82 82) u83 83),Z2236,Z2236⟩,⟨Z3191,Z7050,Z3191,Z3191⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4753,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1631 32),(R Z5707 u127 127),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2407 48),Z6568,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3616,(R Z7218 u83 83),Z3616,Z3616⟩⟩,⟨⟨Z993,Z5093,Z993,Z993⟩,⟨Z1850,Z5853,Z1850,Z1850⟩,⟨(R u113 Z2724 113),(R (R Z6753 u68 68) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨(R Z4018 u103 103),Z7471,(R Z4018 u103 103),(R Z4018 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4306,(R Z7615 u83 83),(R u65 Z221 65)⟩,⟨Z1315,Z5376,Z1315,Z1315⟩,⟨(R Z2134 u73 73),(R Z6127 u89 89),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z3049 u115 115),(R Z6904 u83 83),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z400 u68 68),Z4556,Z7852,(R Z400 u68 68)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5503,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),(R Z6380 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3264,(R (R Z7096 u83 83) u89 89),Z3264,Z3264⟩⟩,⟨⟨Z697,Z4811,Z697,Z697⟩,⟨(R u96 Z1654 96),(R Z5749 u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2467 48),Z6628,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3733,Z7258,Z3733,Z3733⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z5167 u103 103),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1905,Z5887,Z1905,Z1905⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z6791 u68 68),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨Z4074,(R (R Z7513 u82 82) u89 89),Z4074,Z4074⟩⟩⟩,⟨⟨⟨Z281,Z4370,(R Z7696 u89 89),Z281⟩,⟨Z1362,Z5413,Z1362,Z1362⟩,⟨Z2172,(R Z6182 u83 83),Z2172,Z2172⟩,⟨Z3088,(R Z6952 u82 82),Z3088,Z3088⟩⟩,⟨⟨Z503,(R Z4618 u127 127),Z503,Z503⟩,⟨(R u96 Z1546 96),(R Z5550 u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2319,(R Z6422 u83 83),Z2319,Z2319⟩,⟨Z3394,Z7133,Z3394,Z3394⟩⟩,⟨⟨(R u75 Z761 75),Z4932,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1750,Z5786,Z1750,Z1750⟩,⟨(R u113 Z2510 113),Z6708,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3832,(R Z7405 u82 82),Z3832,Z3832⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5225,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1937,(R (R Z5976 u68 68) u82 82),Z1937,Z1937⟩,⟨(R Z2888 u118 118),(R (R Z6810 u68 68) u83 83),(R Z2888 u118 118),(R Z2888 u118 118)⟩,⟨Z4130,(R Z7535 u82 82),Z4130,Z4130⟩⟩⟩,⟨⟨⟨Z297,(R Z4438 u103 103),(R Z7732 u89 89),Z297⟩,⟨(R u32 Z1424 32),(R Z5453 u127 127),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2214 u11 11),(R Z6296 u82 82),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3141,(R Z6990 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z581,Z4686,Z581,Z581⟩,⟨(R u32 Z1578 32),Z5643,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),(R Z6499 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3460,(R Z7188 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5059,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u3 Z1783 3),(R Z5819 u103 103),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z6730 u68 68),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3882,(R Z7436 u89 89),Z3882,Z3882⟩⟩,⟨⟨(R Z1199 u83 83),Z5265,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z1991,(R Z6016 u68 68),Z1991,Z1991⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z6839 u68 68),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨(R Z4186 u127 127),(R (R Z7578 u83 83) u89 89),(R Z4186 u127 127),(R Z4186 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4260,(R Z7601 u83 83),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u96 Z1244 96),Z5353,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2076 112),Z6092,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2998,(R Z6878 u68 68),Z2998,Z2998⟩⟩,⟨⟨Z356,Z4514,Z7792,Z356⟩,⟨(R u21 Z1474 21),(R (R Z5487 u103 103) u127 127),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2248 48),(R (R Z6359 u82 82) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3208 u110 110) u118 118),Z7078,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z660,Z4763,Z660,Z660⟩,⟨(R u32 Z1642 32),(R Z5730 u103 103),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),Z6578,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3620,(R Z7223 u83 83),Z3620,Z3620⟩⟩,⟨⟨Z1009,Z5122,Z1009,Z1009⟩,⟨Z1865,(R Z5859 u127 127),Z1865,Z1865⟩,⟨(R u54 Z2750 54),(R Z6761 u68 68),(R u54 Z2750 54),(R u54 Z2750 54)⟩,⟨Z4034,Z7485,Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4322,(R Z7620 u83 83),(R u65 Z233 65)⟩,⟨Z1327,Z5386,Z1327,Z1327⟩,⟨Z2144,Z6148,Z2144,Z2144⟩,⟨Z3054,Z6916,Z3054,Z3054⟩⟩,⟨⟨(R Z405 u68 68),Z4570,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z5507 u127 127),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2286 112),(R Z6396 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7100 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4860 u103 103),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u96 Z1658 96),Z5757,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2474 112),Z6648,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3758,Z7274,Z3758,Z3758⟩⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5184,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R Z1919 u103 103),Z5930,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R Z2836 u103 103) u115 115),(R (R Z6796 u68 68) u82 82),(R (R Z2836 u103 103) u115 115),(R (R Z2836 u103 103) u115 115)⟩,⟨Z4086,(R (R Z7518 u82 82) u89 89),Z4086,Z4086⟩⟩⟩,⟨⟨⟨Z285,Z4386,(R Z7702 u89 89),Z285⟩,⟨Z1373,(R Z5417 u127 127),Z1373,Z1373⟩,⟨Z2182,Z6198,Z2182,Z2182⟩,⟨Z3099,(R Z6958 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R Z508 u73 73),(R Z4634 u103 103),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1556 96),Z5574,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2335,(R Z6428 u83 83),Z2335,Z2335⟩,⟨Z3432,Z7139,Z3432,Z3432⟩⟩,⟨⟨Z765,Z4981,Z765,Z765⟩,⟨Z1755,(R Z5794 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R Z6714 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3862,(R (R Z7412 u83 83) u89 89),Z3862,Z3862⟩⟩,⟨⟨(R u21 Z1152 21),Z5236,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1957,(R (R Z5980 u68 68) u83 83),Z1957,Z1957⟩,⟨(R u113 Z2921 113),(R (R Z6815 u68 68) u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4146,(R Z7539 u82 82),Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4454,Z7752,(R u3 Z305 3)⟩,⟨(R u32 Z1431 32),Z5460,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2224 75),Z6312,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3154 u127 127),Z7005,(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨(R Z590 u11 11),(R Z4706 u127 127),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1582 32),Z5658,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2359 48),(R Z6524 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3465,(R (R Z7202 u82 82) u83 83),Z3465,Z3465⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5064,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),(R Z5830 u103 103),(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,⟨Z2670,(R (R Z6737 u68 68) u89 89),Z2670,Z2670⟩,⟨Z3886,Z7446,Z3886,Z3886⟩⟩,⟨⟨(R u32 Z1206 32),Z5272,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2001,(R Z6028 u68 68),Z2001,Z2001⟩,⟨Z2978,(R Z6847 u68 68),Z2978,Z2978⟩,⟨Z4202,(R (R Z7582 u83 83) u89 89),Z4202,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z4274,(R Z7605 u83 83),(R u3 Z146 3)⟩,⟨Z1255,Z5363,Z1255,Z1255⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6104,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3009,(R Z6887 u82 82),Z3009,Z3009⟩⟩,⟨⟨Z375,Z4530,Z7804,Z375⟩,⟨(R u21 Z1483 21),(R Z5493 u127 127),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2255 48),(R Z6363 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3225,(R (R Z7084 u82 82) u89 89),Z3225,Z3225⟩⟩,⟨⟨(R Z669 u73 73),Z4779,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1646 96),Z5741,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),Z6596,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3682,(R Z7238 u89 89),Z3682,Z3682⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z5140 u103 103),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R Z1869 u68 68),(R Z5865 u127 127),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R Z6780 u68 68) u83 83),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,⟨Z4050,(R (R Z7492 u82 82) u83 83),Z4050,Z4050⟩⟩⟩,⟨⟨⟨Z262,(R Z4338 u103 103),(R Z7628 u83 83),Z262⟩,⟨Z1352,Z5399,Z1352,Z1352⟩,⟨Z2156,Z6159,Z2156,Z2156⟩,⟨Z3075,Z6937,Z3075,Z3075⟩⟩,⟨⟨Z475,(R Z4586 u127 127),Z475,Z475⟩,⟨(R u32 Z1522 32),(R Z5531 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2303,(R (R Z6408 u83 83) u89 89),Z2303,Z2303⟩,⟨Z3331,(R Z7105 u83 83),Z3331,Z3331⟩⟩,⟨⟨Z724,(R Z4900 u127 127),Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5765 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2482 112),Z6668,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3762,Z7290,Z3762,Z3762⟩⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),(R Z5192 u127 127),(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1924,(R Z5955 u68 68),Z1924,Z1924⟩,⟨(R u54 Z2841 54),(R (R Z6800 u68 68) u82 82),(R u54 Z2841 54),(R u54 Z2841 54)⟩,⟨Z4102,(R Z7524 u82 82),Z4102,Z4102⟩⟩⟩,⟨⟨⟨Z289,Z4406,(R Z7706 u89 89),Z289⟩,⟨(R u75 Z1396 75),Z5426,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2188 u110 110),Z6208,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3104,(R Z6963 u83 83),Z3104,Z3104⟩⟩,⟨⟨(R u75 Z545 75),Z4650,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1560 96),(R Z5583 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2339,(R Z6436 u83 83),Z2339,Z2339⟩,⟨Z3437,Z7146,Z3437,Z3437⟩⟩,⟨⟨Z774,Z5012,Z774,Z774⟩,⟨Z1760,Z5803,Z1760,Z1760⟩,⟨(R u113 Z2551 113),(R (R Z6720 u68 68) u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3874,(R Z7416 u83 83),Z3874,Z3874⟩⟩,⟨⟨(R u21 Z1164 21),(R Z5257 u127 127),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5994 u68 68),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u113 Z2933 113),(R (R Z6830 u68 68) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R Z4158 u103 103),(R Z7549 u82 82),(R Z4158 u103 103),(R Z4158 u103 103)⟩⟩⟩,⟨⟨⟨Z310,Z4470,Z7763,Z310⟩,⟨(R u96 Z1445 96),Z5464,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2228 75),Z6328,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3158,Z7012,Z3158,Z3158⟩⟩,⟨⟨(R u75 Z601 75),(R Z4720 u127 127),(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1603 96),(R Z5679 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),Z6536,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3536,(R Z7207 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u3 Z942 3),Z5069,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1822,(R (R Z5834 u103 103) u127 127),Z1822,Z1822⟩,⟨Z2674,(R Z6741 u68 68),Z2674,Z2674⟩,⟨Z3986,Z7453,Z3986,Z3986⟩⟩,⟨⟨(R u32 Z1215 32),Z5293,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),Z6042,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2985,(R Z6853 u68 68),Z2985,Z2985⟩,⟨Z4214,(R (R Z7587 u83 83) u89 89),Z4214,Z4214⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34964 ok34964)
