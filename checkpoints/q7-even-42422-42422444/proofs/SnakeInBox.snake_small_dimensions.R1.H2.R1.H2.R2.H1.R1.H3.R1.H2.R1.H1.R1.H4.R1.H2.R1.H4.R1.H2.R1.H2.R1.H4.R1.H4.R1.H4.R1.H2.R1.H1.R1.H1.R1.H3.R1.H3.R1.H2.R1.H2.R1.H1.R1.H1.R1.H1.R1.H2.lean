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
private def s31848 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 1135006073083625524) (lf 1138821) (lf 1138821)) (node (lf 11879653521) (lf 882794047985975322) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158341) (lf 909808493555646484) (lf 64327135158341) (lf 64327135158341)) (lf 2056315)) (node (node (lf 95668115988618) (lf 6198817656675055681552) (lf 95668115988618) (lf 95668115988618)) (node (lf 8254890043) (lf 1098956382188716040) (lf 8254890043) (lf 8254890043)) (node (lf 9150562459341049888920) (lf 8781559990880253329434) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3359023)) (node (node (lf 120409073901723) (lf 9297996768450533867548) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564857) (lf 1098987168514752520) (lf 1564857) (lf 1564857)) (node (lf 1826977) (lf 1044943972181000230) (lf 1826977) (lf 1826977)) (lf 734172510832263184)) (node (node (lf 89464347826477860678582308) (lf 7379481350381815316524) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1053962173263995074) (lf 666610812726706190) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 132507124957360) (lf 878304192522305566))) (node (node (node (lf 4899086345) (lf 981886984287633466) (lf 4899086345) (lf 4899086345)) (node (lf 93089501971846011145191444) (lf 108856349065249) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 882786895388885012) (lf 134704470204565) (lf 134704470204565)) (lf 8389566525)) (node (node (lf 1220629) (lf 9150359758868735950864) (lf 1220629) (lf 1220629)) (node (lf 137451571470490) (lf 882790193923571720) (lf 137451571470490) (lf 137451571470490)) (node (lf 122610245066907) (lf 115454224252964) (lf 122610245066907) (lf 122610245066907)) (lf 3457353)) (node (node (lf 720662262378037388) (lf 9150359766565317345310) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 46184589230149) (lf 7305550241306580729868) (lf 46184589230149) (lf 46184589230149)) (node (lf 134155989721284) (lf 1108013059601661990) (lf 134155989721284) (lf 134155989721284)) (lf 1116982327450206224)) (node (node (lf 3288702989) (lf 8043735281518988918842) (lf 3288702989) (lf 3288702989)) (node (lf 114912724033677) (lf 891790796242845710) (lf 114912724033677) (lf 114912724033677)) (lf 68177573347380) (lf 878297596123529256))) (node (node (node (lf 42334217707533) (lf 963882481382768716) (lf 42334217707533) (lf 42334217707533)) (node (lf 65425170161715) (lf 127550328553505) (lf 65425170161715) (lf 65425170161715)) (node (lf 14564384967) (lf 9224470996535902896148) (lf 14564384967) (lf 14564384967)) (lf 137454927200446)) (node (node (lf 954862087519248516) (lf 6198817663272125448220) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16980091067) (lf 134148203511816) (lf 16980091067) (lf 16980091067)) (node (lf 6241869853) (lf 1107994367903711268) (lf 6241869853) (lf 6241869853)) (lf 3490139)) (node (node (lf 122606218076303) (lf 9297969747952281223198) (lf 122606218076303) (lf 122606218076303)) (node (lf 47284235075655) (lf 693631311784656908) (lf 47284235075655) (lf 47284235075655)) (node (lf 1117020815994978472) (lf 1071967769371164722) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 954852741401444376)) (node (node (lf 3288719375) (lf 10804936712) (lf 3288719375) (lf 3288719375)) (node (lf 100948774286038799349235726) (lf 891790796242960398) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2023543) (lf 837764099630121004))) (node (node (node (lf 7527046286980976582794) (lf 981902377450422358) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8120639529) (lf 1044912086343319560) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 1071941381091803162) (lf 5973385289) (lf 5973385289)) (lf 3424537)) (node (node (lf 84628054252200188107194376) (lf 6715389547731715719196) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325087) (lf 115454224252936) (lf 12819325087) (lf 12819325087)) (node (lf 1827035) (lf 115454224252966) (lf 1827035) (lf 1827035)) (lf 3375481)) (node (node (lf 3489988645) (lf 981871586225799198) (lf 3489988645) (lf 3489988645)) (node (lf 128107132035271) (lf 891789696731234316) (lf 128107132035271) (lf 128107132035271)) (node (lf 7517102126) (lf 8781695123058330501190) (lf 7517102126) (lf 7517102126)) (lf 918823944650850332)) (node (node (lf 3288719401) (lf 1125988427059118094) (lf 3288719401) (lf 3288719401)) (node (lf 14027399313) (lf 7748542316153569624078) (lf 14027399313) (lf 14027399313)) (lf 113643749955258445950943320) (lf 954858789453594670)))) (node (node (node (node (lf 106663500660868) (lf 100066497511478) (lf 106663500660868) (lf 106663500660868)) (node (lf 32439284441139) (lf 1044923634571608090) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 1098959680723779604) (lf 64327135043605) (lf 64327135043605)) (lf 16980599003)) (node (node (lf 82209907429036952849072140) (lf 6862900443329807499280) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341787) (lf 81366276538376) (lf 4228341787) (lf 4228341787)) (node (lf 51133398212635) (lf 3355754532) (lf 51133398212635) (lf 51133398212635)) (lf 3522871)) (node (node (lf 981886983818403978) (lf 9298077833243826683932) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1548465) (lf 1098989367538040840) (lf 1548465) (lf 1548465)) (node (lf 122060287901856) (lf 1126008766681628710) (lf 122060287901856) (lf 122060287901856)) (lf 774708755769425936)) (node (node (lf 127555698294953) (lf 8043618180232095678508) (lf 127555698294953) (lf 127555698294953)) (node (lf 1053962173196812426) (lf 693632410356760590) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577896691) (lf 107212987547678))) (node (node (node (lf 40133852274697) (lf 1135009371618508858) (lf 40133852274697) (lf 40133852274697)) (node (lf 134702859460757) (lf 134151224066084) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098995421161226388) (lf 1044916484390141972) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 139105000128700)) (node (node (lf 46732801187861) (lf 6862891440528599253016) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124077) (lf 1044919782924828680) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855819) (lf 891820483057057828) (lf 138003407855819) (lf 138003407855819)) (lf 3457359)) (node (node (lf 1302559) (lf 783713201815928862) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 9076437672385918910476) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129453998121) (lf 1126034055449444390) (lf 62129453998121) (lf 62129453998121)) (lf 756694357796782104)) (node (node (lf 368677) (lf 8855355999663247949896) (lf 368677) (lf 368677)) (node (lf 112713499443340) (lf 1098956382188896270) (lf 112713499443340) (lf 112713499443340)) (lf 139104933028053) (lf 900812295390167080))) (node (node (node (lf 41784394874893) (lf 1135019267223158860) (lf 41784394874893) (lf 41784394874893)) (node (lf 16577405111) (lf 1098986069003108385) (lf 16577405111) (lf 16577405111)) (node (lf 14967038163) (lf 891797393312612378) (lf 14967038163) (lf 14967038163)) (lf 1056881)) (node (node (lf 14429905055) (lf 6862900449926877265948) (lf 14429905055) (lf 14429905055)) (node (lf 12684992669) (lf 107756703236104) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 1126010965704917028) (lf 8389369933) (lf 8389369933)) (lf 3440993)) (node (node (lf 8191210140627843104910) (lf 7379535385880762466334) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 76968364376076) (lf 1646665) (lf 1646665)) (node (lf 137454927306954) (lf 1098993765584617522) (lf 137454927306954) (lf 137454927306954)) (lf 1116982327987077144)) (node (node (lf 7449468967) (lf 137449758998536) (lf 7449468967) (lf 7449468967)) (node (lf 5436465229) (lf 1098956382189010958) (lf 5436465229) (lf 5436465229)) (lf 7986659382) (lf 954857689941966892))) (node (node (node (lf 2080514063) (lf 1080983768276009050) (lf 2080514063) (lf 2080514063)) (node (lf 12416639129) (lf 1125976880843948040) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 882790193923768346) (lf 5973286937) (lf 5973286937)) (lf 3375389)) (node (node (lf 972878685320454292) (lf 9297933718055750565916) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1564855) (lf 135247849472008) (lf 1564855) (lf 1564855)) (node (lf 1826975) (lf 135247849472038) (lf 1826975) (lf 1826975)) (lf 3473785)) (node (node (lf 3691323431) (lf 8043735266125826129950) (lf 3691323431) (lf 3691323431)) (node (lf 8560262142083443769540) (lf 1071933684510408716) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943791) (lf 9224480031222948347974) (lf 16040943791) (lf 16040943791)) (lf 981874339434151964)) (node (node (lf 3288702993) (lf 81366410862612) (lf 3288702993) (lf 3288702993)) (node (lf 50033618231379) (lf 9003056021156922195982) (lf 50033618231379) (lf 50033618231379)) (lf 136905775554793) (lf 1116988376039227438)))) (node (node (node (node (lf 107762072780933) (lf 1080963977066709046) (lf 107762072780933) (lf 107762072780933)) (node (lf 1482805) (lf 1125988427864424474) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 891794094777745428) (lf 134704738771155) (lf 134704738771155)) (lf 16846250203)) (node (node (lf 114908697059469) (lf 9150296708473952649232) (lf 114908697059469) (lf 114908697059469)) (node (lf 8254873651) (lf 1044916484389896200) (lf 8254873651) (lf 8254873651)) (node (lf 67626072694859) (lf 115454224154660) (lf 67626072694859) (lf 67626072694859)) (lf 3408193)) (node (node (lf 51129237069845) (lf 8855419025868775440412) (lf 51129237069845) (lf 51129237069845)) (node (lf 1450145) (lf 1099005860212703240) (lf 1450145) (lf 1450145)) (node (lf 1990891) (lf 1098989367538040870) (lf 1990891) (lf 1990891)) (lf 837759150552727568)) (node (node (lf 127555698294953) (lf 9298077842039919706156) (lf 127555698294953) (lf 127555698294953)) (node (lf 42336231399437) (lf 7305604285601620901902) (lf 42336231399437) (lf 42336231399437)) (lf 16577880275) (lf 981891931754414110))) (node (node (node (lf 10403029131) (lf 954873083104755784) (lf 10403029131) (lf 10403029131)) (node (lf 134152768102548) (lf 108856349081633) (lf 134152768102548) (lf 134152768102548)) (node (lf 65427317907539) (lf 9002893894868871446548) (lf 65427317907539) (lf 65427317907539)) (lf 16846348511)) (node (node (lf 117108257235077) (lf 711652309242986520) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094074909) (lf 2550431752) (lf 4094074909) (lf 4094074909)) (node (lf 1126021967331868874) (lf 1071964470836232228) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3424597)) (node (node (lf 10551816850933027127310) (lf 9297942726354516951070) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8412634141899923931268) (lf 666609714020384780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61579698176040) (lf 1098986069003108402) (lf 61579698176040) (lf 61579698176040)) (lf 878297595049787416)) (node (node (lf 103365905588364) (lf 88520619204628) (lf 103365905588364) (lf 103365905588364)) (node (lf 44535523139599) (lf 891790796242862094) (lf 44535523139599) (lf 44535523139599)) (lf 139104664461493) (lf 963862690173468712))) (node (node (node (lf 112710479126669) (lf 131952334995534) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655861) (lf 639588113840177160) (lf 3825655861) (lf 3825655861)) (node (lf 14967038151) (lf 1071941381091786778) (lf 14967038151) (lf 14967038151)) (lf 3547567)) (node (node (lf 117659959279768) (lf 7822131141761518780444) (lf 117659959279768) (lf 117659959279768)) (node (lf 4228341815) (lf 127550328455176) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 1071984262045827108) (lf 6376087639) (lf 6376087639)) (lf 3539297)) (node (node (lf 270361) (lf 7896044219945569435678) (lf 270361) (lf 270361)) (node (lf 57729259986953) (lf 909804095509135372) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389238829) (lf 1108013059601662002) (lf 8389238829) (lf 8389238829)) (lf 756694358065217564)) (node (node (lf 131403519221903) (lf 88520081588236) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448841) (lf 9224254820455253835790) (lf 5436448841) (lf 5436448841)) (lf 16577650871) (lf 1116987276527599660))) (node (node (node (lf 43433863553039) (lf 1135039058432458864) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622837) (lf 78067875823624) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 1044919782925025306) (lf 16711885015) (lf 16711885015)) (lf 3522845)) (node (node (lf 50031738724379) (lf 6863008536317934354460) (lf 50031738724379) (lf 50031738724379)) (node (lf 516157) (lf 945863679390810120) (lf 516157) (lf 516157)) (node (lf 1056863) (lf 945863679390810150) (lf 1056863) (lf 1056863)) (lf 3391869)) (node (node (lf 31338833174565) (lf 9298140884738121613342) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044953874766045382) (lf 1098955282677383180) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 7584161873) (lf 1134996726765027356)) (node (node (lf 7583703057) (lf 1044916484390002708) (lf 7583703057) (lf 7583703057)) (node (lf 6040502355) (lf 693635708891643924) (lf 6040502355) (lf 6040502355)) (lf 136905775456441) (lf 900818892459933748)))) (node (node (node (node (lf 319503) (lf 918836589504331834) (lf 319503) (lf 319503)) (node (lf 64324987412517) (lf 3355738145) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319253) (lf 1071938082556919828) (lf 134704470319253) (lf 134704470319253)) (lf 8389615733)) (node (node (lf 936836693155233932) (lf 6862963493724590800912) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 138001394393243) (lf 1125981278890524680) (lf 138001394393243) (lf 138001394393243)) (node (lf 104576584825608357357961242) (lf 135247849373732) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522881)) (node (node (lf 85837127663781805736230924) (lf 8043537107742221467678) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 5682236762817187397644) (lf 1663171) (lf 1663171)) (node (lf 1089999767986520226) (lf 1098993765584617510) (lf 1089999767986520226) (lf 1089999767986520226)) (lf 954852740864573456)) (node (node (lf 475180) (lf 8043618185729653817398) (lf 475180) (lf 475180)) (node (lf 100344237589254090412032012) (lf 9224065669270903930894) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68727597867061) (lf 1134996726899245086))) (node (node (node (lf 13624369291) (lf 1117002669690388552) (lf 13624369291) (lf 13624369291)) (node (lf 31339772796967) (lf 127554154201126) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856315822150) (lf 9002956945263654748180) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 16577847487)) (node (node (lf 810733705035423876) (lf 9297870665461944008728) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8389107741) (lf 111055640756232) (lf 8389107741) (lf 8389107741)) (node (lf 1126020317460381850) (lf 945864778902454308) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3473751)) (node (node (lf 10551960982613844549646) (lf 7822230222052832739358) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 47834058006599) (lf 9002677717688710758412) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835670185) (lf 1098987168514752562) (lf 136904835670185) (lf 136904835670185)) (lf 878304192119652376)) (node (node (lf 12617883788) (lf 2416189448) (lf 12617883788) (lf 12617883788)) (node (lf 61029271330891) (lf 1071934784022036494) (lf 61029271330891) (lf 61029271330891)) (lf 9298276040563618382004) (lf 1134999476013858856))) (node (node (node (lf 112711552966797) (lf 981901277938794580) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639465) (lf 76968364179464) (lf 3825639465) (lf 3825639465)) (node (lf 5973401685) (lf 891797393312628762) (lf 5973401685) (lf 5973401685)) (lf 3490065)) (node (node (lf 48929945329673) (lf 9150296715071022415900) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309023) (lf 137447141064712) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 1126030756914511908) (lf 6376054815) (lf 6376054815)) (lf 3457393)) (node (node (lf 1319065) (lf 9297996769550045495326) (lf 1319065) (lf 1319065)) (node (lf 99135754527527676485861384) (lf 1098955282677268492) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8322121772) (lf 9224317900536851087428) (lf 8322121772) (lf 8322121772)) (lf 819744752848519196)) (node (node (lf 1071961176731410574) (lf 78073983025166) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432137) (lf 8781541969884674048014) (lf 14027432137) (lf 14027432137)) (lf 66528440393817) (lf 837765199141748782))) (node (node (node (lf 783713206245908618) (lf 5829873768000938803216) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9150418326558640242840) (lf 909805195020582920) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368537) (lf 7453376403172240179226) (lf 14564368537) (lf 14564368537)) (lf 3490079)) (node (node (lf 102815008792731) (lf 7896044218846057807900) (lf 102815008792731) (lf 102815008792731)) (node (lf 499761) (lf 1126007667169984520) (lf 499761) (lf 499761)) (node (lf 729121) (lf 1107993268392067110) (lf 729121) (lf 729121)) (lf 3506557)) (node (node (lf 26940786647049) (lf 7379535391378320605224) (lf 26940786647049) (lf 26940786647049)) (node (lf 5235114059) (lf 9076689873965052117004) (lf 5235114059) (lf 5235114059)) (lf 132507192074417) (lf 878297595452440606)) (node (node (lf 16174686383) (lf 84664811528218) (lf 16174686383) (lf 16174686383)) (node (lf 1089990970819895490) (lf 81366410887188) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 1121531563521933528) (lf 963869287243235380))))) (node (node (node (node (node (lf 1335429) (lf 837769597188259894) (lf 1335429) (lf 1335429)) (node (lf 16174686377) (lf 891797397272313882) (lf 16174686377) (lf 16174686377)) (node (lf 46734814781461) (lf 945837291111481364) (lf 46734814781461) (lf 46734814781461)) (lf 68727731871803)) (node (node (lf 1187857) (lf 6346391609265000529936) (lf 1187857) (lf 1187857)) (node (lf 67624059232283) (lf 1107963581577674760) (lf 67624059232283) (lf 67624059232283)) (node (lf 1794139) (lf 9002956948562189631514) (lf 1794139) (lf 1794139)) (lf 3375413)) (node (node (lf 837756402579759242) (lf 8043681221830785957916) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564849) (lf 1107994367903711240) (lf 1564849) (lf 1564849)) (node (lf 1777873) (lf 1071965570347876390) (lf 1777873) (lf 1777873)) (lf 734173610343907344)) (node (node (lf 89464347826477860678582280) (lf 6862999537914772619308) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 981896882577490058) (lf 666610813532012558) (lf 981896882577490058) (lf 981896882577490058)) (lf 132507124760752) (lf 900809546275553310))) (node (node (node (lf 2751668233) (lf 981891933633462330) (lf 2751668233) (lf 2751668233)) (node (lf 93091568025198314593337380) (lf 108860308766756) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098997070630109380) (lf 891794094777843732) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 114852675792889672658288700)) (node (node (lf 29139004497941) (lf 9297933711458680799248) (lf 29139004497941) (lf 29139004497941)) (node (lf 137451705688218) (lf 891797393312530440) (lf 137451705688218) (lf 137451705688218)) (node (lf 138003676356811) (lf 127550328553508) (lf 138003676356811) (lf 138003676356811)) (lf 3539273)) (node (node (lf 846764701413228692) (lf 9297933719155262193694) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5100863557) (lf 7748272099076415275020) (lf 5100863557) (lf 5100863557)) (node (lf 1908841) (lf 1126027458379579430) (lf 1908841) (lf 1908841)) (lf 1134996725959720976)) (node (node (lf 401453) (lf 8855419042361449857082) (lf 401453) (lf 401453)) (node (lf 114362968260804) (lf 909805195020763150) (lf 114362968260804) (lf 114362968260804)) (lf 139104664576213) (lf 810740302842593320))) (node (node (node (lf 42334217805837) (lf 981896879892283468) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258023) (lf 891820483057057825) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577667287) (lf 84664945770522) (lf 16577667287) (lf 16577667287)) (lf 135255903944894)) (node (node (lf 12282224793) (lf 6346391615862070296604) (lf 12282224793) (lf 12282224793)) (node (lf 12685058221) (lf 135247849357320) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 1126008766681628708) (lf 6241820749) (lf 6241820749)) (lf 3539291)) (node (node (lf 122608365592731) (lf 8043600158137004769310) (lf 122608365592731) (lf 122608365592731)) (node (lf 117661167575234) (lf 7305604284502109274124) (lf 117661167575234) (lf 117661167575234)) (node (lf 16846282987) (lf 1098989367538040882) (lf 16846282987) (lf 16846282987)) (lf 963859940656201752)) (node (node (lf 7449485359) (lf 115459526115336) (lf 7449485359) (lf 7449485359)) (node (lf 100949364644900102929465358) (lf 909805195020877838) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 66528440148023) (lf 900814494413422636))) (node (node (node (lf 7527046286980775231620) (lf 1080981569252753494) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8120639513) (lf 1071933684510195720) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 1098962979258679322) (lf 8120901717) (lf 8120901717)) (lf 3473689)) (node (node (lf 12416393365) (lf 6862963500321660567580) (lf 12416393365) (lf 12416393365)) (node (lf 1564859) (lf 127550328553480) (lf 1564859) (lf 1564859)) (node (lf 14967070879) (lf 127550328553510) (lf 14967070879) (lf 14967070879)) (lf 3408249)) (node (node (lf 3490021413) (lf 1080950779504345118) (lf 3490021413) (lf 3490021413)) (node (lf 128107668906183) (lf 909804095509151756) (lf 128107668906183) (lf 128107668906183)) (node (lf 61580100878382) (lf 9003056051943247773766) (lf 61580100878382) (lf 61580100878382)) (lf 89620667285532)) (node (node (lf 3288719377) (lf 725164212334313492) (lf 3288719377) (lf 3288719377)) (node (lf 16174948497) (lf 8781559984283183562766) (lf 16174948497) (lf 16174948497)) (lf 113643749955258445950812216) (lf 963865988708352046)))) (node (node (node (node (lf 10000375941) (lf 954863187500105782) (lf 10000375941) (lf 10000375941)) (node (lf 3624304691) (lf 1071945232335880218) (lf 3624304691) (lf 3624304691)) (node (lf 102762974726248130400632852) (lf 1125981278890655764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980598971)) (node (node (lf 82209907429036952849072136) (lf 711647911196475408) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8254906427) (lf 81366410756104) (lf 8254906427) (lf 8254906427)) (node (lf 67626206978075) (lf 107756703236132) (lf 67626206978075) (lf 67626206978075)) (lf 3359035)) (node (node (lf 981886983952621706) (lf 981870486714171420) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1548449) (lf 1126010965704917000) (lf 1548449) (lf 1548449)) (node (lf 1925349) (lf 945866977925742630) (lf 1925349) (lf 1925349)) (lf 783715955024183312)) (node (node (lf 15570698409) (lf 8855274919476792344620) (lf 15570698409) (lf 15570698409)) (node (lf 1679437) (lf 693632410490978318) (lf 1679437) (lf 1679437)) (lf 16846332147) (lf 954852741804097566))) (node (node (node (lf 40134926016521) (lf 918844286085726280) (lf 40134926016521) (lf 40134926016521)) (node (lf 103366442524820) (lf 3355754529) (lf 103366442524820) (lf 103366442524820)) (node (lf 1098997070629994644) (lf 1098959680723894292) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 16980590780)) (node (node (lf 46182978256917) (lf 8043483061248158040088) (lf 46182978256917) (lf 46182978256917)) (node (lf 4094124061) (lf 1098962979258581000) (lf 4094124061) (lf 4094124061)) (node (lf 120410684874907) (lf 909834881834975268) (lf 120410684874907) (lf 120410684874907)) (lf 3539279)) (node (node (lf 34636696870927) (lf 8043564129339985739806) (lf 34636696870927) (lf 34636696870927)) (node (lf 125908377215173) (lf 9224011624975863758860) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500509225) (lf 891820483057057842) (lf 66527500509225) (lf 66527500509225)) (lf 774708756306296856)) (node (node (lf 499757) (lf 9298077857433082495048) (lf 499757) (lf 499757)) (node (lf 114362968211596) (lf 1125977980355772430) (lf 114362968211596) (lf 114362968211596)) (lf 139104933028021) (lf 918826693899681832))) (node (node (node (lf 112711552835723) (lf 116559171977294) (lf 112711552835723) (lf 112711552835723)) (node (lf 16577454263) (lf 1071967769371164705) (lf 16577454263) (lf 16577454263)) (node (lf 14430134471) (lf 909811792090529818) (lf 14430134471) (lf 14430134471)) (lf 3449251)) (node (node (lf 12215107736) (lf 7379409283991684235292) (lf 12215107736) (lf 12215107736)) (node (lf 16980091053) (lf 108856349081608) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 1044950569250865188) (lf 6241755165) (lf 6241755165)) (lf 3473761)) (node (node (lf 1318945) (lf 7527109338470707314718) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 76969169682444) (lf 48933166964805) (lf 48933166964805)) (node (lf 8389533773) (lf 1126015363751493682) (lf 8389533773) (lf 8389533773)) (lf 1134996726496591896)) (node (node (lf 7449600047) (lf 666609719321985036) (lf 7449600047) (lf 7449600047)) (node (lf 5436465225) (lf 7305793436785970806798) (lf 5436465225) (lf 5436465225)) (lf 16712130775) (lf 963864889196724268))) (node (node (node (lf 3154255887) (lf 1117012565295038554) (lf 3154255887) (lf 3154255887)) (node (lf 16711622839) (lf 666610811518697480) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 891797393312727066) (lf 8120901657) (lf 8120901657)) (lf 3391773)) (node (node (lf 1269787) (lf 6862972507520915324956) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 137447141163016) (lf 12819226783) (lf 12819226783)) (node (lf 778333) (lf 137447141163046) (lf 778333) (lf 778333)) (lf 3506553)) (node (node (lf 3691372583) (lf 8043744273325080887326) (lf 3691372583) (lf 3691372583)) (node (lf 972891882211819716) (lf 1098955282677284876) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 131957436268718) (lf 9003056058540317540434) (lf 131957436268718) (lf 131957436268718)) (lf 981891931620196380)) (node (node (lf 7583703085) (lf 882786895388745748) (lf 7583703085) (lf 7583703085)) (node (lf 49483795300435) (lf 9076842997451894620174) (lf 49483795300435) (lf 49483795300435)) (lf 136905775554777) (lf 1135002774548742190)))) (node (node (node (node (lf 122889) (lf 1116992774085738550) (lf 122889) (lf 122889)) (node (lf 31339638579237) (lf 2550431777) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530389) (lf 909808493555662868) (lf 119311307530389) (lf 119311307530389)) (lf 16846119099)) (node (node (lf 114910844559503) (lf 9297870661063897497616) (lf 114910844559503) (lf 114910844559503)) (node (lf 67623924949019) (lf 1071938082556772360) (lf 67623924949019) (lf 67623924949019)) (node (lf 50033349713947) (lf 127550328455204) (lf 50033349713947) (lf 50033349713947)) (lf 3440961)) (node (node (lf 85835946946058649289785356) (lf 9150566931048665137180) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 855787295642878112) (lf 1108013059601661960) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1925283) (lf 1126010965704917030) (lf 1925283) (lf 1925283)) (lf 900809545336029200)) (node (node (lf 3959808045) (lf 8043618181331607306286) (lf 3959808045) (lf 3959808045)) (node (lf 6241755211) (lf 7453178238191565750286) (lf 6241755211) (lf 6241755211)) (lf 16846315731) (lf 1080953531370700830))) (node (node (node (lf 13624254603) (lf 963880282359513160) (lf 13624254603) (lf 13624254603)) (node (lf 134153036538004) (lf 108860308766758) (lf 134153036538004) (lf 134153036538004)) (node (lf 65426781003847) (lf 9224254823753788719124) (lf 65426781003847) (lf 65426781003847)) (lf 16846282975)) (node (node (lf 117110136316053) (lf 8043492068447412797464) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107765) (lf 3355738120) (lf 8389107765) (lf 8389107765)) (node (lf 999919527894007962) (lf 1098986069003108388) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359063)) (node (node (lf 10551960966121102983182) (lf 6862999530218191224862) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 8412670170696942895236) (lf 7231790286609372577804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803273) (lf 909835981346619442) (lf 136905372803273) (lf 136905372803273)) (lf 810737553325326360)) (node (node (lf 12617908397) (lf 88521021857818) (lf 12617908397) (lf 12617908397)) (node (lf 52232104534087) (lf 909805195020779534) (lf 52232104534087) (lf 52232104534087)) (lf 139104664330421) (lf 981877088682983464))) (node (node (node (lf 112711552868493) (lf 136350381572174) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655849) (lf 666609712007053320) (lf 3825655849) (lf 3825655849)) (node (lf 16577650887) (lf 1125984577425539098) (lf 16577650887) (lf 16577650887)) (lf 3375377)) (node (node (lf 14362787998) (lf 7895918118056491204636) (lf 14362787998) (lf 14362787998)) (node (lf 4228341807) (lf 130849265991688) (lf 4228341807) (lf 4228341807)) (node (lf 6376087631) (lf 1099005860212703268) (lf 6376087631) (lf 6376087631)) (lf 3375473)) (node (node (lf 270353) (lf 8043618172535514284062) (lf 270353) (lf 270353)) (node (lf 57729259970569) (lf 945832893064970252) (lf 57729259970569) (lf 57729259970569)) (node (lf 8322416716) (lf 1099009158747635762) (lf 8322416716) (lf 8322416716)) (lf 774708756574732316)) (node (node (lf 104465417232526) (lf 725164211931660302) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965257) (lf 7453376396575170412558) (lf 7583965257) (lf 7583965257)) (lf 1117028513516011702) (lf 1135001675037114412))) (node (node (node (lf 5301985295) (lf 1135043456478969976) (lf 5301985295) (lf 5301985295)) (node (lf 12416524441) (lf 78068681129992) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 1098962979258777626) (lf 14564384921) (lf 14564384921)) (lf 3359007)) (node (node (lf 50031738740763) (lf 7379535384781250838556) (lf 50031738740763) (lf 50031738740763)) (node (lf 516153) (lf 1044942872669356040) (lf 516153) (lf 516153)) (node (lf 778273) (lf 1044942872669356070) (lf 778273) (lf 778273)) (lf 3416479)) (node (node (lf 22542605918217) (lf 9150666011339979096094) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874766045380) (lf 1125976880844259340) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 7584161841) (lf 756694358199435294)) (node (node (lf 11879702701) (lf 1071945231933227028) (lf 11879702701) (lf 11879702701)) (node (lf 120410953392339) (lf 693635709025861652) (lf 120410953392339) (lf 120410953392339)) (lf 136905641238745) (lf 918833290969448500)))) (node (node (node (node (lf 581647) (lf 102265520767034) (lf 581647) (lf 581647)) (node (lf 64324987412501) (lf 8657453092) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771141) (lf 1098959680723795988) (lf 134704738771141) (lf 134704738771141)) (lf 68727732084797)) (node (node (lf 7674638256168252850316) (lf 7527046280379342618640) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 138001528610971) (lf 84664811470856) (lf 138001528610971) (lf 138001528610971)) (node (lf 104576584825608357357895706) (lf 137447141064740) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3547567)) (node (node (lf 86322065875085) (lf 6862963501421172195358) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 639588115316588556) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1126015363751493670) (lf 16443580645) (lf 16443580645)) (lf 963859940119330832)) (node (node (lf 475182) (lf 8043681238323460374586) (lf 475182) (lf 475182)) (node (lf 114912724082885) (lf 78067876003854) (lf 114912724082885) (lf 114912724082885)) (lf 66528305913909) (lf 1135014319085289502))) (node (node (node (lf 1155085) (lf 1135017068199903304) (lf 1155085) (lf 1155085)) (node (lf 65424767508531) (lf 130849265991713) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311441748167) (lf 9224317874148572020756) (lf 119311441748167) (lf 119311441748167)) (lf 16577716415)) (node (node (lf 954848893111279748) (lf 7822176175558769311768) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12685107381) (lf 115454224138248) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 1044943972181000228) (lf 6241869909) (lf 6241869909)) (lf 3539287)) (node (node (lf 10671579279) (lf 8043591150937750011934) (lf 10671579279) (lf 10671579279)) (node (lf 5302198343) (lf 9224038646573628030988) (lf 5302198343) (lf 5302198343)) (node (lf 1117024664621449416) (lf 1126008766681628722) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 900809545872900120)) (node (node (lf 103365905588364) (lf 2550407176) (lf 103365905588364) (lf 103365905588364)) (node (lf 52232104534031) (lf 1098956382188912654) (lf 52232104534031) (lf 52232104534031)) (lf 9150688575524852891828) (lf 783720904101576748))) (node (node (node (lf 6346382602072256233604) (lf 1080980469741125716) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3825639449) (lf 76969169485832) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 909811792090546202) (lf 5973401673) (lf 5973401673)) (lf 3522833)) (node (node (lf 48932092846101) (lf 9297870667660967264284) (lf 48932092846101) (lf 48932092846101)) (node (lf 4228243487) (lf 107756703334408) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 107756703334438) (lf 6375989279) (lf 6375989279)) (lf 3482023)) (node (node (lf 1319057) (lf 8043681222930297585694) (lf 1319057) (lf 1319057)) (node (lf 114912455614661) (lf 1125976880844144652) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 7748542346939895201862) (lf 1957999) (lf 1957999)) (lf 837759151358033948)) (node (node (lf 130854635823246) (lf 1098966829294845966) (lf 130854635823246) (lf 130854635823246)) (node (lf 16174948557) (lf 9002902898769591320590) (lf 16174948557) (lf 16174948557)) (lf 66528440393785) (lf 900815593925050414))) (node (node (node (lf 86871083442314) (lf 6346382602065745772560) (lf 86871083442314) (lf 86871083442314)) (node (lf 1531963) (lf 945833992576417800) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 7748524308352129875994) (lf 16711885001) (lf 16711885001)) (lf 3522847)) (node (node (lf 120407194837147) (lf 8043618171436002656284) (lf 120407194837147) (lf 120407194837147)) (node (lf 499745) (lf 909835981346619400) (lf 499745) (lf 499745)) (node (lf 106390194915959185433296928) (lf 1126007667169984550) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3539325)) (node (node (lf 57727649128485) (lf 8043618178033072422952) (lf 57727649128485) (lf 57727649128485)) (node (lf 6040420427) (lf 9224263826554996965388) (lf 6040420427) (lf 6040420427)) (lf 132507191877809) (lf 810737553727979550)) (node (node (lf 11879686313) (lf 88521021095962) (lf 11879686313) (lf 11879686313)) (node (lf 1089990970954113218) (lf 81367216193556) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1121531563521802424) (lf 981883685752750132))))) (node (node (node (node (node (lf 1335435) (lf 900819991971561526) (lf 1335435) (lf 1335435)) (node (lf 16174686353) (lf 909815645750247450) (lf 16174686353) (lf 16174686353)) (node (lf 64327135158293) (lf 1044916484390027284) (lf 64327135158293) (lf 64327135158293)) (lf 68177976049722)) (node (node (lf 26939175854093) (lf 6420178585559972954128) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228341811) (lf 1125977980355592200) (lf 4228341811) (lf 4228341811)) (node (lf 51133398278219) (lf 9224317877447106904090) (lf 51133398278219) (lf 51133398278219)) (lf 3391797)) (node (node (lf 981871590655615114) (lf 7822338307344378200092) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564833) (lf 1126008766681628680) (lf 1564833) (lf 1564833)) (node (lf 1777825) (lf 1098987168514752550) (lf 1777825) (lf 1777825)) (lf 878288798419763216)) (node (node (lf 89464347826477860678565896) (lf 9297969755648862617644) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1053954476615417994) (lf 7305577264003856629774) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1085498367650955440) (lf 918823944785068062))) (node (node (node (lf 4899282953) (lf 1080966176089964602) (lf 4899282953) (lf 4899282953)) (node (lf 93091568025198314593337364) (lf 115454224138273) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 972894631594852500) (lf 909808493555761172) (lf 972894631594852500) (lf 972894631594852500)) (lf 139105067245757)) (node (node (lf 46731190542357) (lf 8043618164838932889616) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548349) (lf 909811792090447880) (lf 1548349) (lf 1548349)) (node (lf 122610245001371) (lf 135247849472036) (lf 122610245001371) (lf 122610245001371)) (lf 3375437)) (node (node (lf 846764701413228684) (lf 6641611579735509680158) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5637734469) (lf 8781289767206029213708) (lf 5637734469) (lf 5637734469)) (node (lf 66528037642313) (lf 1099009158747635750) (lf 66528037642313) (lf 66528037642313)) (lf 734172511369134104)) (node (node (lf 4094009381) (lf 9150566947541339553850) (lf 4094009381) (lf 4094009381)) (node (lf 936861435992506508) (lf 1044913185855143950) (lf 936861435992506508) (lf 936861435992506508)) (lf 139104664576181) (lf 819747502097350696))) (node (node (node (lf 24191134990349) (lf 1080976071694614604) (lf 24191134990349) (lf 24191134990349)) (node (lf 65425170161703) (lf 891820489163980868) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976631495) (lf 84665751076890) (lf 122609976631495) (lf 122609976631495)) (lf 1056893)) (node (node (lf 14429708441) (lf 6420178592157042720796) (lf 14429708441) (lf 14429708441)) (node (lf 12685058205) (lf 137447141048328) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 945866977925742628) (lf 8389369941) (lf 8389369941)) (lf 3375457)) (node (node (lf 12819095695) (lf 8855256897381701435422) (lf 12819095695) (lf 12819095695)) (node (lf 13423403202) (lf 7748326142271943819276) (lf 13423403202) (lf 13423403202)) (node (lf 16040943819) (lf 1126010965704917042) (lf 16040943819) (lf 16040943819)) (lf 981874339165716504)) (node (node (lf 4228243495) (lf 127550328414216) (lf 4228243495) (lf 4228243495)) (node (lf 100949364644900102929432590) (lf 1044913185855258638) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8054038614) (lf 918828892922937388))) (node (node (node (lf 7527046286980976582788) (lf 1117010366271782998) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416639157) (lf 1098955282677071880) (lf 12416639157) (lf 12416639157)) (node (lf 5973385241) (lf 1107970178647638042) (lf 5973385241) (lf 5973385241)) (lf 3490073)) (node (node (lf 14563877013) (lf 7527046286976412385308) (lf 14563877013) (lf 14563877013)) (node (lf 12819292335) (lf 130849266089992) (lf 12819292335) (lf 12819292335)) (node (lf 1827031) (lf 130849266090022) (lf 1827031) (lf 1827031)) (lf 3424633)) (node (node (lf 30239724216359) (lf 1116979577060179998) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 945832893064986636) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175194347) (lf 9076843028238220197958) (lf 16175194347) (lf 16175194347)) (lf 954852741669879836)) (node (node (lf 7583703087) (lf 81366276644884) (lf 7583703087) (lf 7583703087)) (node (lf 1080978823225868432) (lf 8781596013080202592270) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 113643749955258445145505848) (lf 981880387217866798)))) (node (node (node (node (lf 13221601413) (lf 963870386754863158) (lf 13221601413) (lf 13221601413)) (node (lf 3892740147) (lf 1098966830100152346) (lf 3892740147) (lf 3892740147)) (node (lf 102762974726248130400518164) (lf 81367216209940) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 139105067032763)) (node (node (lf 82209907429036952849055752) (lf 8043492064049366286352) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67624193450011) (lf 81367216062472) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232909905995) (lf 108856349081636) (lf 52232909905995) (lf 52232909905995)) (lf 3391803)) (node (node (lf 1286173) (lf 8043735265026314502172) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 1044950569250865160) (lf 1515697) (lf 1515697)) (node (lf 1990885) (lf 1044946171204288550) (lf 1990885) (lf 1990885)) (lf 810737552788455440)) (node (node (lf 15570763945) (lf 7527172396562072010796) (lf 15570763945) (lf 15570763945)) (node (lf 5436448843) (lf 693632411296284686) (lf 5436448843) (lf 5436448843)) (lf 16443662547) (lf 963859941058854942))) (node (node (node (lf 40134926082057) (lf 918844288233209928) (lf 40134926082057) (lf 40134926082057)) (node (lf 134153036562613) (lf 10804936742) (lf 134153036562613) (lf 134153036562613)) (node (lf 1761367) (lf 1125981278890770452) (lf 1761367) (lf 1761367)) (lf 16980541628)) (node (node (lf 99516339658901) (lf 6420178589958019465240) (lf 99516339658901) (lf 99516339658901)) (node (lf 8389107771) (lf 1107970178647539720) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855771) (lf 945863679390810148) (lf 138003407855771) (lf 138003407855771)) (lf 3375445)) (node (node (lf 52228882915343) (lf 8855220868584682405918) (lf 52228882915343) (lf 52228882915343)) (node (lf 8412670172896167502018) (lf 666609713080860684) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 65978214719560) (lf 909834881834975282) (lf 65978214719560) (lf 65978214719560)) (lf 878296495538143256)) (node (node (lf 368653) (lf 9298113888429124780108) (lf 368653) (lf 368653)) (node (lf 44535523139655) (lf 78068681326606) (lf 44535523139655) (lf 44535523139655)) (lf 136905641074869) (lf 92369916117032))) (node (node (node (lf 86321394720901) (lf 117658683621454) (lf 86321394720901) (lf 86321394720901)) (node (lf 135252682408119) (lf 1098993765584617505) (lf 135252682408119) (lf 135252682408119)) (node (lf 16577650899) (lf 945840589646364698) (lf 16577650899) (lf 16577650899)) (lf 3482023)) (node (node (lf 14362591384) (lf 7526983236581629083676) (lf 14362591384) (lf 14362591384)) (node (lf 16980091037) (lf 111055640772616) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 1098993765584617508) (lf 8389369885) (lf 8389369885)) (lf 3490145)) (node (node (lf 270367) (lf 837756397344473118) (lf 270367) (lf 270367)) (node (lf 57729259987013) (lf 882782497342259212) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389533741) (lf 1071984262045827122) (lf 8389533741) (lf 8389533741)) (lf 734173611149213724)) (node (node (lf 7449468943) (lf 725164211797442572) (lf 7449468943) (lf 7449468943)) (node (lf 7583965263) (lf 7453367389375915655182) (lf 7583965263) (lf 7583965263)) (lf 16712130743) (lf 981879287706239020))) (node (node (node (lf 25840603766799) (lf 1135026963804553306) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622761) (lf 693632409685573640) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 909811792090644506) (lf 14564384981) (lf 14564384981)) (lf 3473693)) (node (node (lf 32437673631771) (lf 8043564128240474112028) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564847) (lf 891820483057057800) (lf 1564847) (lf 1564847)) (node (lf 778329) (lf 891820483057057830) (lf 778329) (lf 778329)) (lf 3539321)) (node (node (lf 29689901285415) (lf 8855419026968287068190) (lf 29689901285415) (lf 29689901285415)) (node (lf 1044949476249747652) (lf 1125976880844161036) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1974385) (lf 9003083092232709718120) (lf 1974385) (lf 1974385)) (lf 1080953531236483100)) (node (node (lf 3288670225) (lf 891801246838079508) (lf 3288670225) (lf 3288670225)) (node (lf 5772050515) (lf 9003083042754686468110) (lf 5772050515) (lf 5772050515)) (lf 136905775554745) (lf 819754099167117364)))) (node (node (node (node (lf 319497) (lf 1135007172595253302) (lf 319497) (lf 319497)) (node (lf 33538661834773) (lf 10804838436) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704470319301) (lf 945837291111497748) (lf 134704470319301) (lf 134704470319301)) (lf 9298289549712696230074)) (node (node (lf 114910844559501) (lf 6641602564839673528336) (lf 114910844559501) (lf 114910844559501)) (node (lf 8254873627) (lf 1098959680723648520) (lf 8254873627) (lf 8254873627)) (node (lf 67626072694811) (lf 130849265991716) (lf 67626072694811) (lf 67626072694811)) (lf 3473729)) (node (node (lf 85837127663781805736280084) (lf 9298140883638609985564) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 1126027458379579400) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1044950569250865190) (lf 1990819) (lf 1990819)) (lf 918823943845543952)) (node (node (lf 3892690988) (lf 8043618184630142189620) (lf 3892690988) (lf 3892690988)) (node (lf 5167996941) (lf 8559982882616152113166) (lf 5167996941) (lf 5167996941)) (lf 2007157) (lf 1080971123556745246))) (node (node (node (lf 10403045515) (lf 981894680869027912) (lf 10403045515) (lf 10403045515)) (node (lf 1098981675520925844) (lf 115459526115366) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 12618104422856315822162) (lf 8781541973183208931348) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 16846282943)) (node (node (lf 117108525670533) (lf 8855148807692109463576) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094009373) (lf 107756703219720) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967331868826) (lf 1126007667169984548) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3408215)) (node (node (lf 10551960982613844549658) (lf 7527082316872943042590) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 8412670172895966150788) (lf 7305577262904345001996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136905372803241) (lf 1044943972181000242) (lf 136905372803241) (lf 136905372803241)) (lf 819744752580083736)) (node (node (lf 11812577420) (lf 137449759055994) (lf 11812577420) (lf 11812577420)) (node (lf 61028197556295) (lf 945833992576614414) (lf 61028197556295) (lf 61028197556295)) (lf 9298276040563618513108) (lf 1080956280485314600))) (node (node (node (lf 112710479093893) (lf 138549404860494) (lf 112710479093893) (lf 112710479093893)) (node (lf 3825655833) (lf 693631310173929480) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 84665751093274) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3440913)) (node (node (lf 1253401) (lf 8043492070646436053020) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 134148203528200) (lf 4228341791) (lf 4228341791)) (node (lf 6376087583) (lf 1108013059601661988) (lf 6376087583) (lf 6376087583)) (lf 3408241)) (node (node (lf 1319071) (lf 8855274911780210950174) (lf 1319071) (lf 1319071)) (node (lf 99135164195684672269221896) (lf 1044912086343516172) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8322416684) (lf 7748524331441874059332) (lf 8322416684) (lf 8322416684)) (lf 783715955829489692)) (node (node (lf 130854635831471) (lf 693632416597884942) (lf 130854635831471) (lf 130854635831471)) (node (lf 5436416017) (lf 7748524301755060109326) (lf 5436416017) (lf 5436416017)) (lf 2039929) (lf 810743601377476654))) (node (node (node (lf 43433863667727) (lf 5829855753602429288464) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622825) (lf 882783596853706760) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 7305793443383040573466) (lf 14564368585) (lf 14564368585)) (lf 3440927)) (node (node (lf 49481915793435) (lf 837755297832845340) (lf 49481915793435) (lf 49481915793435)) (node (lf 516145) (lf 1071964470836232200) (lf 516145) (lf 516145)) (node (lf 761945) (lf 1071964470836232230) (lf 761945) (lf 761945)) (lf 3441021)) (node (node (lf 57727112241189) (lf 9298239963929923944478) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 7748515293456293724172) (lf 1663051) (lf 1663051)) (lf 111225898279995991730552880) (lf 774708756708950046)) (node (node (lf 11879702697) (lf 1098959680723755028) (lf 11879702697) (lf 11879702697)) (node (lf 981902380739748034) (lf 693635709831168020) (lf 981902380739748034) (lf 981902380739748034)) (lf 136905641238713) (lf 98966985883700)))) (node (node (node (node (lf 581671) (lf 954865386523361338) (lf 581671) (lf 581671)) (node (lf 31339638464533) (lf 107756703219745) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 1107966880112754708) (lf 119311307415701) (lf 119311307415701)) (lf 8389615709)) (node (node (lf 936845490254913678) (lf 7822194185559232315408) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 104466222637210) (lf 84664945688584) (lf 104466222637210) (lf 104466222637210)) (node (lf 122610245066955) (lf 108856349179940) (lf 122610245066955) (lf 122610245066955)) (lf 3375433)) (node (node (lf 103914386186389) (lf 7527046288075924013086) (lf 103914386186389) (lf 103914386186389)) (node (lf 1613893) (lf 639588115450806284) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1071984262045827110) (lf 15638241477) (lf 15638241477)) (lf 981874338628845584)) (node (node (lf 1417261) (lf 8043699252721969889338) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 78068681310222) (lf 114912724082829) (lf 114912724082829)) (lf 68727329169461) (lf 774711505823563816))) (node (node (node (lf 24740957921293) (lf 112161125417036) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508519) (lf 130850541649958) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415315) (lf 9003056024455457079316) (lf 135804250415315) (lf 135804250415315)) (lf 137455464202462)) (node (node (lf 954862087519273109) (lf 7527046284777389129752) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107373) (lf 127550328438792) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 1071965570347876388) (lf 6241869901) (lf 6241869901)) (lf 3359067)) (node (node (lf 12819095707) (lf 8855247890182446678046) (lf 12819095707) (lf 12819095707)) (node (lf 5839069255) (lf 693631310845132812) (lf 5839069255) (lf 5839069255)) (node (lf 1117024664621449384) (lf 945866977925742642) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 918823944382414872)) (node (node (lf 1433647) (lf 10804838408) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 1107963581577871374) (lf 61028197556239) (lf 61028197556239)) (lf 9298262528114529304756) (lf 810742501865848876))) (node (node (node (lf 7526974222789667537028) (lf 1117009266760155220) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120639541) (lf 909804095508938760) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 945840589646381082) (lf 8120901719) (lf 8120901719)) (lf 3375385)) (node (node (lf 10330573028833030774804) (lf 6346436651858344083484) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819325111) (lf 108856349179912) (lf 12819325111) (lf 12819325111)) (node (lf 427891448395448350) (lf 108856349179942) (lf 427891448395448350) (lf 427891448395448350)) (lf 3506545)) (node (node (lf 29140078370853) (lf 8043699237328807100446) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125765) (lf 76969169698828) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129856700463) (lf 9224281872839343685702) (lf 62129856700463) (lf 62129856700463)) (lf 878304192388087836)) (node (node (lf 1450033) (lf 1098956383061966862) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 9076689875064563744782) (lf 14027432081) (lf 14027432081)) (lf 66528440295513) (lf 918829992434565166))) (node (node (node (lf 95667176464522) (lf 6862891436130552741904) (lf 95667176464522) (lf 95667176464522)) (node (lf 4094124083) (lf 1044913185854963720) (lf 4094124083) (lf 4094124083)) (node (lf 14564270233) (lf 9002902905366661087258) (lf 14564270233) (lf 14564270233)) (lf 3424553)) (node (node (lf 120407060603019) (lf 8855274910680699322396) (lf 120407060603019) (lf 120407060603019)) (node (lf 96718788214909369626001440) (lf 1044943972181000200) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 909835981346619430) (lf 1827033) (lf 1827033)) (lf 3383707)) (node (node (lf 57727112224777) (lf 900812289685913640) (lf 57727112224777) (lf 57727112224777)) (node (lf 6040436811) (lf 9224317869750525509644) (lf 6040436811) (lf 6040436811)) (lf 132506789224625) (lf 819744752982736926)) (node (node (lf 11879686289) (lf 88521021112346) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 882786895388770324) (lf 1744981) (lf 1744981)) (lf 1121531562716496056) (lf 1080962877555081268))))) (node (node (node (node (node (lf 1597579) (lf 918834390481076278) (lf 1597579) (lf 1597579)) (node (lf 8855234388183685070992) (lf 945844442769276954) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 64327672045637) (lf 1071938082556903444) (lf 64327672045637) (lf 64327672045637)) (lf 16980599019)) (node (node (lf 44531361898509) (lf 6641539514444890226704) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638576115739) (lf 693635708220506120) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133398278171) (lf 8781695098869074690074) (lf 51133398278171) (lf 51133398278171)) (lf 3506487)) (node (node (lf 981886983952629915) (lf 8043699236229295472668) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548473) (lf 1044946171204288520) (lf 1548473) (lf 1548473)) (node (lf 1712289) (lf 1107994367903711270) (lf 1712289) (lf 1712289)) (lf 756694357259911184)) (node (node (lf 12349472937) (lf 7527109346167288709164) (lf 12349472937) (lf 12349472937)) (node (lf 8634058123378647646346) (lf 9002677718788222386190) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 132506722107568) (lf 89620801503262))) (node (node (node (lf 22541666230281) (lf 1116994973108994106) (lf 22541666230281) (lf 22541666230281)) (node (lf 134702591025301) (lf 127550328438817) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098997070630109332) (lf 945837291111596052) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16980590836)) (node (node (lf 46732801155093) (lf 5829873772398985314328) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124085) (lf 945840589646282760) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356763) (lf 137447141163044) (lf 138003676356763) (lf 138003676356763)) (lf 3359055)) (node (node (lf 846764701413179532) (lf 6862972508620426952734) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5637767237) (lf 9002650696090946486284) (lf 5637767237) (lf 5637767237)) (node (lf 66528037642281) (lf 1108019656671526950) (lf 66528037642281) (lf 66528037642281)) (lf 734173610880778264)) (node (node (lf 3020201997) (lf 9298140900131284402234) (lf 3020201997) (lf 3020201997)) (node (lf 114362968260748) (lf 1071934784022020110) (lf 114362968260748) (lf 114362968260748)) (lf 139104933028069) (lf 837761900606865448))) (node (node (node (lf 41784394776589) (lf 1117004868713644108) (lf 41784394776589) (lf 41784394776589)) (node (lf 11437512784544570728498) (lf 945863679390810145) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 135804653068499) (lf 882790193923653658) (lf 135804653068499) (lf 135804653068499)) (lf 1056889)) (node (node (lf 14429905049) (lf 6641539521041959993372) (lf 14429905049) (lf 14429905049)) (node (lf 16980091061) (lf 3355754504) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 1044946171204288548) (lf 6241820701) (lf 6241820701)) (lf 3408225)) (node (node (lf 14966579343) (lf 9297978755151535980574) (lf 14966579343) (lf 14966579343)) (node (lf 14362927298) (lf 9224065668171392303116) (lf 14362927298) (lf 14362927298)) (node (lf 16846250187) (lf 1044950569250865202) (lf 16846250187) (lf 16846250187)) (lf 1080953530968047640)) (node (node (lf 3154436111) (lf 135248588226568) (lf 3154436111) (lf 3154436111)) (node (lf 1712209) (lf 1071934784022134798) (lf 1712209) (lf 1712209)) (lf 8054038582) (lf 94568939372588))) (node (node (node (lf 1171471) (lf 1135024764781297750) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 1107962482066030600) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 1125984577425555482) (lf 8120901705) (lf 8120901705)) (lf 3522841)) (node (node (lf 14564139161) (lf 8043555121041219354652) (lf 14564139161) (lf 14564139161)) (node (lf 12819292319) (lf 134148203626504) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 134148203626534) (lf 14967038111) (lf 14967038111)) (lf 3449251)) (node (node (lf 3154452519) (lf 1134993975838097438) (lf 3154452519) (lf 3154452519)) (node (lf 128107668906181) (lf 1044912086343532556) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194287) (lf 9224444002425929318470) (lf 16175194287) (lf 16175194287)) (lf 963859940924637212)) (node (node (lf 3288703017) (lf 88520618442772) (lf 3288703017) (lf 3288703017)) (node (lf 1728595) (lf 8781695092272004923406) (lf 1728595) (lf 1728595)) (lf 113643749955257345633878072) (lf 1080959579020197934)))) (node (node (node (node (lf 13221666949) (lf 981884785264377910) (lf 13221666949) (lf 13221666949)) (node (lf 3892756531) (lf 1107974029354909722) (lf 3892756531) (lf 3892756531)) (node (lf 119311307530437) (lf 882786895388786708) (lf 119311307530437) (lf 119311307530437)) (lf 16846315739)) (node (node (lf 97316511015053) (lf 8855148803294062952464) (lf 97316511015053) (lf 97316511015053)) (node (lf 3959840795) (lf 945837291111350280) (lf 3959840795) (lf 3959840795)) (node (lf 67626341195803) (lf 111055640772644) (lf 67626341195803) (lf 67626341195803)) (lf 3375425)) (node (node (lf 15944730714125) (lf 9298113862040845713436) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515681) (lf 1071984262045827080) (lf 1515681) (lf 1515681)) (node (lf 1876131) (lf 1071967769371164710) (lf 1876131) (lf 1876131)) (lf 819744752043212816)) (node (node (lf 127555698294953) (lf 8043699245025388494892) (lf 127555698294953) (lf 127555698294953)) (node (lf 5167996997) (lf 7231817309306648477710) (lf 5167996997) (lf 5167996997)) (lf 16846348531) (lf 981874339568369694))) (node (node (node (lf 9597722763) (lf 109962102161480) (lf 9597722763) (lf 9597722763)) (node (lf 1098981675520925844) (lf 107756703236129) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 65426915254355) (lf 8560172037099036901396) (lf 65426915254355) (lf 65426915254355)) (lf 16846348527)) (node (node (lf 117108525703317) (lf 6862900447727854010392) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074925) (lf 1125984577425457160) (lf 4094074925) (lf 4094074925)) (node (lf 138003407790235) (lf 1044942872669356068) (lf 138003407790235) (lf 138003407790235)) (lf 3391829)) (node (node (lf 52231030431771) (lf 9150368773764572102686) (lf 52231030431771) (lf 52231030431771)) (node (lf 7822338331541218279556) (lf 666609713215078412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 65978214719528) (lf 1044942872669356082) (lf 65978214719528) (lf 65978214719528)) (lf 783715955561054232)) (node (node (lf 3020201997) (lf 88520216551438) (lf 3020201997) (lf 3020201997)) (node (lf 61028331806795) (lf 882783596853903374) (lf 61028331806795) (lf 61028331806795)) (lf 139104664461525) (lf 954855490918711336))) (node (node (node (lf 95118293082253) (lf 119857706909774) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515577) (lf 1108013059601661985) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 1044919782924910618) (lf 135804653068487) (lf 135804653068487)) (lf 3514795)) (node (node (lf 14362787992) (lf 711654508266242076) (lf 14362787992) (lf 14362787992)) (node (lf 9298010295745849426076) (lf 115454224154632) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1826911) (lf 1126015363751493668) (lf 1826911) (lf 1826911)) (lf 3514795)) (node (node (lf 270365) (lf 7822257243650597011486) (lf 270365) (lf 270365)) (node (lf 40136939708425) (lf 891789696731217932) (lf 40136939708425) (lf 40136939708425)) (node (lf 7583932461) (lf 1099005860212703282) (lf 7583932461) (lf 7583932461)) (lf 878288799225069596)) (node (node (lf 91277957943850287122137102) (lf 76968230133772) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465169) (lf 8781532962685419290638) (lf 5436465169) (lf 5436465169)) (lf 136905775308983) (lf 1080958479508570156))) (node (node (node (lf 43432789811215) (lf 1117024659922944112) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622745) (lf 78067741605896) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 945840589646479386) (lf 14564384969) (lf 14564384969)) (lf 3490077)) (node (node (lf 50029859676187) (lf 8043591149838238384156) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564831) (lf 909834881834975240) (lf 1564831) (lf 1564831)) (node (lf 778321) (lf 909834881834975270) (lf 778321) (lf 778321)) (lf 3375485)) (node (node (lf 1384489) (lf 9150566932148176764958) (lf 1384489) (lf 1384489)) (node (lf 1044953874296258756) (lf 891789696731332620) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7584211049) (lf 1116982328255512604)) (node (node (lf 7583703081) (lf 945837291111456788) (lf 7583703081) (lf 7583703081)) (node (lf 6040485971) (lf 9224443971639603740686) (lf 6040485971) (lf 6040485971)) (lf 136905775456473) (lf 837768497676632116)))) (node (node (node (node (lf 581641) (lf 900822190994817082) (lf 581641) (lf 581641)) (node (lf 29140480991253) (lf 8657354788) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 1044916484390043668) (lf 117112149942421) (lf 117112149942421)) (lf 2072701)) (node (node (lf 792721505079378060) (lf 6715389541134645952528) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 94905178124558541550665754) (lf 1107966880112607240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072629275) (lf 134148203528228) (lf 67626072629275) (lf 67626072629275)) (lf 3506497)) (node (node (lf 85837127663781805736280076) (lf 6862945487022662680606) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 1099009158747635720) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 1071972167417741350) (lf 1597603) (lf 1597603)) (lf 89619861979152)) (node (node (lf 376876) (lf 9297996781644673400884) (lf 376876) (lf 376876)) (node (lf 5167947789) (lf 8781343811501069385742) (lf 5167947789) (lf 5167947789)) (lf 68727597867093) (lf 1116982328389730334))) (node (node (node (lf 13624270987) (lf 1080973872671359048) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 127550328455201) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713788998) (lf 9002902902068126203924) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 16577847519)) (node (node (lf 117110136348821) (lf 9150296712871999160344) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107757) (lf 108856349065224) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967331803290) (lf 909835981346619428) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3424599)) (node (node (lf 86441664369572614550798350) (lf 810734799580200990) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630279) (lf 7453151215494289850380) (lf 1630279) (lf 1630279)) (node (lf 132506789159081) (lf 1071965570347876402) (lf 132506789159081) (lf 132506789159081)) (lf 837759151089598488)) (node (node (lf 103365905588364) (lf 76974471086088) (lf 103365905588364) (lf 103365905588364)) (node (lf 43435743043599) (lf 1044913185855160334) (lf 43435743043599) (lf 43435743043599)) (lf 9298276040563618513076) (lf 1116985077504344104))) (node (node (node (lf 112711552835717) (lf 963886879429279828) (lf 112711552835717) (lf 112711552835717)) (node (lf 8120639543) (lf 76968229961736) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 882790193923670042) (lf 1777753) (lf 1777753)) (lf 3457297)) (node (node (lf 31337759285257) (lf 8855148809891132719132) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309039) (lf 135247849373704) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 1099009158747635748) (lf 6376054863) (lf 6376054863)) (lf 3441009)) (node (node (lf 1319069) (lf 9150422816960100646942) (lf 1319069) (lf 1319069)) (node (lf 99135754527527676485877768) (lf 1071933684510392332) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7516815404) (lf 8781541999571487998020) (lf 7516815404) (lf 7516815404)) (lf 810737553593761820)) (node (node (lf 130853696299150) (lf 78073982910478) (lf 130853696299150) (lf 130853696299150)) (node (lf 7583965201) (lf 8560181040999756775438) (lf 7583965201) (lf 7583965201)) (lf 66528440393833) (lf 819750800632234030))) (node (node (node (lf 96217938927759) (lf 6346364587667236257808) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622809) (lf 891790796242665480) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 7748515301152875118618) (lf 16711885013) (lf 16711885013)) (lf 3473695)) (node (node (lf 49481915809819) (lf 7822257242551085383708) (lf 49481915809819) (lf 49481915809819)) (node (lf 1056831) (lf 1107993268392067080) (lf 1056831) (lf 1056831)) (node (lf 1056857) (lf 1098986069003108390) (lf 1056857) (lf 1056857)) (lf 3473789)) (node (node (lf 57727112241161) (lf 9298275992726942973982) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 9002902897670079692812) (lf 50033081294923) (lf 50033081294923)) (lf 132507192074449) (lf 783715955963707422)) (node (node (lf 11879702673) (lf 1098966829697499156) (lf 11879702673) (lf 11879702673)) (node (lf 1089988771796639938) (lf 9002704743684521541652) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 136905641107641) (lf 954862087988478004)))) (node (node (node (node (lf 1677860873) (lf 963872585778118714) (lf 1677860873) (lf 1677860873)) (node (lf 64324987297813) (lf 107760797122596) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 1125981278890672148) (lf 134704738771093) (lf 134704738771093)) (lf 8389566557)) (node (node (lf 936845490254913676) (lf 8043555114444149587984) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 137451705696443) (lf 84665750994952) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003676356819) (lf 111055640870948) (lf 138003676356819) (lf 138003676356819)) (lf 3424585)) (node (node (lf 103914386137229) (lf 8043555122140730982430) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 639588116256112652) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 1099005860212703270) (lf 16443547845) (lf 16443547845)) (lf 1080953530431176720)) (node (node (lf 3288703013) (lf 981886979388588090) (lf 3288703013) (lf 3288703013)) (node (lf 112713566560397) (lf 882783596853886990) (lf 112713566560397) (lf 112713566560397)) (lf 65978550091828) (lf 783718705078321192))) (node (node (node (lf 42333143965709) (lf 954875282128011340) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638307680295) (lf 134148203528225) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384979) (lf 9003083046053221351444) (lf 14564384979) (lf 14564384979)) (lf 137455464071358)) (node (node (lf 954862087250813060) (lf 8043618169236979400728) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685107357) (lf 130849265975304) (lf 12685107357) (lf 12685107357)) (node (lf 8389369947) (lf 1098987168514752548) (lf 8389369947) (lf 8389369947)) (lf 3391835)) (node (node (lf 14966579355) (lf 9150395795362336374814) (lf 14966579355) (lf 14966579355)) (node (lf 5839118407) (lf 693631310979350540) (lf 5839118407) (lf 5839118407)) (node (lf 1080992018976014504) (lf 1044946171204288562) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 89620398850072)) (node (node (lf 3288719399) (lf 8657354760) (lf 3288719399) (lf 3288719399)) (node (lf 61028197523471) (lf 1125977980355788814) (lf 61028197523471) (lf 61028197523471)) (lf 9298276040562678857908) (lf 819749701120606252))) (node (node (node (lf 7527046280383705464964) (lf 1135023665269669972) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3825541145) (lf 945832893064773640) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 1044919782924927002) (lf 5973401625) (lf 5973401625)) (lf 3408153)) (node (node (lf 10330573028833030774792) (lf 8043537106642709839900) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325103) (lf 111055640870920) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 111055640870950) (lf 14967070935) (lf 14967070935)) (lf 3539313)) (node (node (lf 2953117733) (lf 8855355976573503766558) (lf 2953117733) (lf 2953117733)) (node (lf 128106595147973) (lf 882782497342275596) (lf 128106595147973) (lf 128106595147973)) (node (lf 7517102158) (lf 9224317901636362715206) (lf 7517102158) (lf 7517102158)) (lf 900809546141335580)) (node (node (lf 3288719405) (lf 1107974028549603342) (lf 3288719405) (lf 3288719405)) (node (lf 16174948553) (lf 9224263827654508593166) (lf 16174948553) (lf 16174948553)) (lf 66528440295481) (lf 95668451000366))) (node (node (node (lf 95668115996815) (lf 8043483056850111528976) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094124059) (lf 1071934784021839880) (lf 4094124059) (lf 4094124059)) (node (lf 16711884953) (lf 9224263834251578359834) (lf 16711884953) (lf 16711884953)) (lf 3522857)) (node (node (lf 120409073885339) (lf 9150422815860589019164) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564861) (lf 1071965570347876360) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 945864778902454310) (lf 1827025) (lf 1827025)) (lf 734170311808974864)) (node (node (lf 57728185999369) (lf 9150485872852442087464) (lf 57728185999369) (lf 57728185999369)) (node (lf 129207314784459) (lf 9003056020057410568204) (lf 129207314784459) (lf 129207314784459)) (lf 132507124957392) (lf 837759151492251678)) (node (node (lf 16174686381) (lf 88521021210650) (lf 16174686381) (lf 16174686381)) (node (lf 48933972369429) (lf 891794094777729044) (lf 48933972369429) (lf 48933972369429)) (lf 1121530463204868280) (lf 1116991674574110772))))))
set_option maxRecDepth 524288 in
private def p31848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x284c64486810336065c13d827d050a0a3c0d181ad18862d2401886a707da0fc425d8483091a172411d82fd14321a640848b9b0d36046c3688bf907fe0ec427d46819426285c35682410476286c0d181ab05fa1a3c34c86fd0d361a0436881cf0d4e0fb41f884bb091a171472183b187620e341bc4a1b847609045098a17033209ec13e828f188628645cd81c105fa1a6434d86d10df61a9c1f683f1097612342e285d71c86188c1c6855894331a9c73f46ad8b921a9e2168433068e3232345c68b0d4e34fc7398c9e8d4f090c3568e890d5a090c6628cc71b0e09ec147816d003a05dc00c86a714320fc2356c6ad048633142e48a19885a10cc1a38cb68d1739ec3458d471ce63282345ce8b0d161a760d481968d17328c50c8a1b032e066c0d181ab0d3a091411e82fd0d1e1a6437e869b0d161b4414b849307e20fbc1bd8431085e130c1c684fa8d3b066c13d8197003a006400a869d09261a9a745c6ad1d153a460b2815e8d5b06a43564e8b838e06f45ce8e8b07e2124c747ce5b18893a3634782fc9d1710b4219834719393a260b6819702ba082a743c2fd0d361a6273fce8707e139ee73b8e7b1cfe2aee00a8aba9d0b04ec03d4e7f848639dc6c3827b051e39fc00e8019002a1a74353ce850b911a761f883ef06f60df4218842f071a0e4c1c7854f078a1aa435386db0dfa1b2c34e83550a5a26e47214e7f9b0e0a3c13d82431cee065c0de81c71cfe2e9c72d8c509d0f120c6f34e7f832e071c2a18e7f0b9210cc00a8e85890610b45378e83868e3a066f38c489cff071c1f8837b06fa10c4219842f07920e3c1e286a70dfa1a740de801502ce0d542988e7d8ada15aa73dce771cf3005455e4e77835239d60cb86ad82ce057a206c37b07e20df420683c9086210cc1e28d9b0d5910361bd83f107de0e4c1c7842f081939ce0ba8e718352057a72dc0351cb5076e248837c83af075c18181da9cdf1b4c736c6fd0d0139ae1f985b49bcf04ec6f346b98d521b6c35c40b1801202c40664e6983520662733c21702c5399624183f09cc712541f84e61834e066272fc4250b69397609d80d29cb704ec0404e5984f6066a72bc295033539564c388e3007e22624d5c34d064526a60378071125526364d5898d0a9a26a2729c14f014a097c07045af805207a401e8e128b47168c2d785189ca313843214e4f89ca11521b7c3e3040a02721b6c36d0a060dba726c2cd0c55392e1ec85088aeb19242ba4e4987c2026a093c157024d391e27f83a69c8b05341e480751c0f13ec70381389c87191c23184fa9c83053c15580f1022938fe22f80dc9c7b053c15a803d023138ee185830907ba014404f4c238432087c6114e398b1a0c6c20c83f89c6f098c235865789f6195c06e4e3580660e0a719c00b1b85061613081848d47061c29e465b8cb61a6c3514e318dba196636786589c5f07c41eb8088873312f41cc4e2d8b1238ae28d85189c530544131846b01ba382c2f34e278df219be367866e9c4b147c28c4e23862e146233dc32907551946328867a9c430a540cc4e1f88c6053c13180a501c219ac08a4deb857213343118deb0bc538760a884cd0146382270dc1b300c938660f68e128cc31b9c3304e178d260bf26ebcdd705f93856194842a9c270544070808d1c23198437386548d1319443444e0f9b52045a706c2630bc60384705c6eb0ccb1b3c3324e0985720462703c6730d89195e33086e70d91193632686569c0b1b4c339c6fd0ce537a66f486b09c07003c19a4dd3801e374a700c42d07d937fe29d81889bfb0cf41924dfb89220fc26fcc0b70b691a162cc82b3044a179c34286f30dc537de328865a9beb08fc6cf466b8cd61bcc32f46d98c9a1b62350c6e90b7f1b6c35045b98b7e14342dc4df3814210aa33fc6510cfd37c601980089bdf00e40044ded809600226f5c6e30de31bcc3784de98dce1bd2333c6510ccd379e01a810a9bcb04ec0824de387220dea6f0c44b068d377e01a80089bbb087c0b140fd81fa04926edcddb055a0aa44744ddb91c60adc4804dd98c8e117426884fa9baf192c3494347862e0d1a6e2c3d91b8937566d481189ba7147419a4dd18062017a6e7c157057e373616e831287eb0fd42594dcb861a372618081d29b8f07cc0db4dc586520daa6e1c0310011370623a84269b7f0f7c2c346918d220bf21fac3f507ee164c25b4333862a0cca6dec317001136ee018805a8dcb1944368464b8c961b926d4c4fb0cd61bcc36346cd9b52044a110c2d104411abe37986ae8c9f193c36684fa9b6f333c2498cc884430a9c128820905fa36dc1104db98de61a126dbc6850de61a426dac47b0bf936ce29c85fe9b630ca42114daf8b1e14626d6c2c3045936ae1ec832906e536a633782fd0c9e1a5a6d3c28f19b5369637e868a9b47150c28c439986ee0e621a1c31706853686379866a9b3f19242ba82fd0db21b6c34a4d9d8c8a19242aa46b38dfa1aca6cdc6fd0d4d36660e3819a9b2f08640b14d95863200341cf83349b2706cc0314d91801e002207ac10f01e9363e2ce83ee9b1b07240cb4d8b88020c9a6c4c39506f502ae08780aa9b0f090c1074d85843208326c1c02f00f936061c5837a9aff0ed41be4d7d801a35ca6bdc38f06f535e6147820e9aef06bc1ca8d75821e01226b9c02f001135c60e4819a9adf0f4c0f785290ae9) (ReplayFast.packedGroup 6 0x84e218842f086606a46a38213148734047248aca9443317c50fce4915390fae5db8e4914e105ee75383eb18ea3a547478a210356068c5218601198e066c13d801902f600746548ba1071e3a84740417b998e0d141a485c90486091411e82971b4a05ec50eca1f143a3a3274ace8f148610cc216819b04f600641a38ca917420e3c1bd848309263a02748c67905f93a3e5218e91038e06f46638e8e9d2310b421983471445288600e8a430a8628840cb81c7037a150c6638e2f071e2e7c72d8c46944310b42178431068e288263acea707d63a0c63a8a43003a32741218c9d041e09ec14780191d213a3e2e482431d1e2e72748cba11cca3a02741c35f068931d62168a3f0866290c511c015156d28865108a230ab606640cb8e2f04f6071c1c9838d17421a5c6cd83c506fa120c2498e82948706a40cb8a43166b3a442e44a438a8606a4717838d0726065c0e3819904f636742ad842d086610bc2188dd5166a351c5e58a430d2e366c1e2837d0906124c6f38c74966b150c0d48e2f072a0e2c28e8a3f1d2a0cc4001800d001e058c7048b77043e2cd274ac36706ca18cc74a4ead8d521b2274ace9b0a1128fe1af83429457376462143eb9d4e28ac51f83eb1c3f323400b8ab087d7150c0d483eb198e066413d8eb70d1f387c1be8ced18ae120c00d8eac87d71a3c0d485430a3a3a54717838b06ee0fac196468f8352150c1a4868f1d623ade7178eb586ee0fc2758c3411c3e33b2347c1a906ea331c0cc868f002e058c2e48209158d1a3e62c868f19b928ae51f8ea714560d141a4835f02f6322a515c1a9198e06640cb8d9d0b92171412b82d30c02058c0af82a70412078414b8a2b1d613ace23885fa9d2b0de41c58e9506593ac634686909d5f103431186f10da93ab66f38bae947f3a9c2a18433085e10c46a38c8d0352375467682138426162c519ccdd1b2e3412109c51d035206641ba8e3500063374519868f06660cc41fe838b07de120c109468f947e1a3a71ac3150a3a1462347ce351822003c1b2820b0422086468284210d1e030408d83a69d5709a40664ea982ae1422753c55b00e6156c1ba83e70d1718043454ea5835a0e54751c2131d43120c1bd4e9f8352058a1f5c3fd07d5084e0cc855904f6084a74ec345069205ea74dc15902aa033274cc29b1cfd3a5e09d80789b170e3c6c54e9587fa0fb2749c6d90ae93a2e1c78e8989260dea14dc299053539fe2c585430c2a18d431283129cf70f7404e429b85360c4a72cc2cd024d394e37186f10c4539260d48e409c8b0e3c721c403064d39060be815e9bab0e3c6ea83269c7f351c6634e37859618b271ac217041538be0cb8557037a39f2714c40307d9389610c820a9c3f0e3c1bc4e0d8062003418a80089c130c542c58e24946731645198493051e0dec1be80f703360e4c701c2db1c8937ae1a483448aa7185c2b685529bb3396c6f381bd1cb137561f4837a9ba70e3c193423b835a0e542ac407380e60f9c300823a9b8b0d041bc834907160cc26bec031023604226b7c3171b8505ee1c7832280e701cc30081a91afa065c0cc8d9d1ade331c6718a2b02c60b5c12882a7052e3694746817b02bd35f603985c91adf10cc66e8d47885a0d1a69fc21102c5331e24983f080e701cc0d48199147f08240b14073835218040398196947b108428f86929463053c6ea46cd829e1b322d7c3d50b5d1bf63228dea8de7054471b46858c8a1a12373c6471c191b6e2638e1e8da3119472946cf8c8e38a2365c1511c7d1a6e0a78e088bcf191c2f345e58c8e17922f0c6470bc1045e0a78116822b053c08a4113829e044a08cc14f0231178e32385e2811b054c046408982a60222070c15101c103760a880dc81bf054406f46238c8a188a338c69b0ce11b0636786c08cf31b3c33c46a98db61aa235bc6e70d6d1ac637386b08d3f1b9c34f46bf8de61afa346c6f30d191af637e86bc89f71b4427d46c98d9613ea363c6c909f51b1636384fa8d2f1b1427d42fd8d2e0bf234ac69505f9286e18a8d7c826705340994135829a04d209bc14d026d04c60a681308117054c0454139829a04e250cc15b1c9127a618c8e348dcb0af46e346a782a638ba34cc4c11c811a4e18a8e028d1f0c546e9468188ea371207ec15701f919f61368dac813f056c04f409982b6026204bc15b012d02760ad809c8247055c0914331862a0cc204dc15b013504860ab8120824b055c092438586320e12197c315065d0cd618a833487ef0c6c1fb440d8c9235ba196c31506590d1618b834487f30c6c1fc43fb86360fea1c0c31907010e2618c838881d30564074438386320e0a1c3c319070d05260aa814886df056c1b743b183060bf434986e70cf9084e30b861480e706a4107827d050a0a3c10582130432085c039820f051e0a1413e827b18c2172451e8a3b086210cc2178d03062e0ec424184851bce2ee40e082fd0d4e1a642ac869b0df6188a1d8c3ef06f6103426181c10d4d01ce13d81bd0352150c2e4842d086210cc21783b100e612142e386470d02070434783170d4e39f42ab46a787160e341c786a70d5b0bf427d86e50d311a9e5178a3f13d2147c2108e028d1f191c2418d051462162c17e86150d32185c34d85590da20e346ec4681868e2ec2039c37d00e610321d8c067081a120c6f3834718b108ee50b8c931922)) (q (ReplayFast.packedGroup 6 0xd066f0834093a3112c1a1442f802a2afa1a0c073068232b21f5c51d06be0cc21d6c171075a3a7464543ad80e6324450a8345068e0d741ad84450a110e3628f8415066909f62c9841707ee0fe4197843b06b6127a0b8c601035205c41c7837b0ab2155c191832702c6057c25d82b30b3a3aba0dfcd1f02c60864671417180e628741d68af10352170413e8199032e0b4c0df8171071a06a40cc8197075e28ac2568d5715410e360d483af0b2614741c6842f07d60e2c1bd8557090615b41fc8329081e10542e4c53f0a7609d42fd43eb8a3a0cd420b84151526377458b438d8a3a06a41d785930636150c63a85190716000c198833506ca0d9c20b841514ca32c424f83ea84fb01cc50e83ad15e2164c29181a913a233d451785430332065c63a827b05a60e3451085df0c2a10b430b85c50b92155412b81e51b3e09f466d4a21835206642568da718ad27462c981a90a3a274451083f909060dec1c583951d1e0cd2519c51d066a105451949d18a3a164c18d85430a32000c63a8ea507160cc41b283670c66142465889d095e339dc67f8431802e2b3a1d6ca1d03522bc41d683af18a210c20b8c1a9072a0124023823b02be0de42ab814f05720f3c0ba81711b3d31460d48197038e164c2a18c751d4a0e2c62881a9075e39cc5794d57851e2b6a628c543037a0ebc5158c510ad529ae5358a1b14c931466288d57065e0cb4007851f18f9355e20b841518fb29ac532800d1436143c1984a6594a637745324a6b950237745354c518b2636fc1ef831118a2127a515c5df085a05ac2e443ad875a28aa510c417082a288224fc49f0a110fae2ef84e50a110eb650e8af1075a33cc7248ac8875b06a42a185931d4a345463a838b032e06f40cc827b18fa0cc428783ad0c2a185c73e8554875b120c1be8a43076e0fac50d83ac9a2b00340af8b6702fa2962658c3110616055c0ad8e1a98fb150c2c981a9032e06f42b58dbf07be18cc188850918a3103c59ac46f07ed2bc60d48073142e0ebc7398b0c94c7023c6c14a1d868e01cc50e8a631d0639dc67a4a638896150c0d48e2f07160e5451d83af068a0d7c5784a3b99e22d9428e835f001a0cc250eca1d147628aa51fc2ff0c8528ee0d483af1ce62c3a515cd1d1c922b4a510cd251bba306250ec347068a11bc2a181a9032e06f42b58dbf07be18cc1888508942f34547248ace93f3147c19849e5882a0fda2efc59307f51776047805a8a5f089c2dd4485835a2d2a1ffc54303450ee6654801715690e4e108820a86ab004c5d04321876a0de2122ccbd002e2afa11ec5431c11072e2b7853083870b3430a41ab9d5204120d1c58b1c5505fe24983ee82f731ac7128c7c80e70c840bf8073038618040bd81cb03920d54663837b032e066c24181a3035a06ac13d85610c9217241218245047a0a5c6d28a1d1d1a38a44fc89cf1afa27921aac42d068e2882190c07302fe070c1c7821d802a2ad20e5ccb1071e0dec2418493003a314465e81cb1c52301c10e8197033606b413d8d7d16ad08760e38dd9174d072e1c7837b085a0fa41a183490641070e03981a9032e2cd403981a9032e07240bf817b085a10cc6ea83471aad01ce0bf817b00e63254645838f0bbd01ce0bf817b035201cc0cb8ea30352066413d838f038633b41da8433198e1a3a0e1c1a9032e0e3c517839516be0e341c9819904f6070c0e58d9d0772351c6638c57043a303c7328d7c843b0fb40b183ff043a0a9c3564073835201cc51d8cf50a460e3c734819705a6058c0af83230aae0a9c12c81e107a6367a0bfc17b02fe0d54242852f142e1774510c1c906f20ed45104a178a5e285a510c37906f6066c1de8483092609ec7408ba0942f10cc511468b86b60d12297c52f0392331c0cd827b0bba0de41bd83bd090615842b78e83189e379c5d245dd8392065c2a78eb50ac514be21681c9147e15842b78e78890b0d54242801d197912161f383419d060d021aac1a9032e07241aa83af0863007457f442f801a298a1d7c17302bd0d561f38e830352065c0e4834186ea1a2a109c1cd032d05fe0bd8213192a05fc6468433076a3ac41bc8cc706920e5462183411692143c706434187160e54198800d169105fe0bd8213192a10bc19b831d02fe3a0c649417f82f632541dc8a17142615bc297843106aa0d040d181ab06f20dec1d7848502fd0ee624683b906f910c62ee852d08c20fb2217c337142e284c18e842d085e10c451f8c930bbe0d062b783550a5e068c0d583408bbf0de41bd83bd0906124c5158b9a86830e4c1a0452f839615821aac56f0332065c2aa855705a6070c26482ad06830e340bfc6ad0d92177c2df852d0a5e05fc1aa42138352084c2858513144206640cb82d31cde148c75b8341039a3a8c1ca8ea71762286c5b04eb7832e10cc68181cd1762286c5b083951d4539be0d4819700e639bc751839514863a9e1da8dc5001a3a5600b8a589cdf10cc5214a219d06351c51043ad96ce392452c4213842606a47538199032e0b4c51085230a3a0d04751838b072a0fb41fe8335065a00341a48eb116c10d0668183f106820de42ab801b075a07942ba8e6f039d0d0674a837706920d02758c3b506813a9e1098e8314413a8e1bc855d0aad28860d4819700e607340de8cc71442396c1f54e9587160e541988e8f801a2da263ac1a91d45) (ReplayFast.packedGroup 6 0x3b42668970916705540ab8159116603b44554ee78c8e098c2358ee70bc93e6e0ad81550296055c0ac8953114a269c47d88bf134a1914266826308d61794375899f09b60f3c3274f998a0e0c4429a85869f2f022c7cac64d0d293e4e12a8f919d2204e2782cf0512b13e3e5028395139932ce7c78c09080632ca7c7c401080a2ff27c6c26f016628de23c80e8938b28dc4e28175137528de0b9817d146d3e2e16680af024d3e2607d81249f0f18fc1ff86429f0b01640934f8384e216b42ff4f8183fa027a7bfc41b0a113df6161822a9b8f0b2c6e34f7b836a1f126f2c0011bc93de620183249eef13a431f4f7588060fba7b9c54507113bae1878155060a05640658eeb01993dc60ad815500f53dbe30c8409043e16827b6c21704193dae30c85589ed304547b3c1350ce619a27b2c6611c2d3bfe15c86228373137c77f41b5836a0c240dc4f6383e20f5c2ba4f6185d613a42b386429ebf098c2358e1181be38440454f5d88de11527adc06d05b604e27acc2671eaf07d40c44f5584c6178a7a9c01904f93d4624a83ee9e9f0ba427285d10c853d3601b83849e9736fc1a24d418a8a0e1269bc3e101392f065e08d37077a0efc6994d379a820edc69b4f4985de13a40a44bc387b20eaa5e0cbc717820ed45e14f4789c2184c31f4f4585d218fa7a1c1f90b0d3d061a283471e5b137c7964f3f87220c8a79ec4e71d6d3cee30c85a09e7312441f74f3786a60c8a69ac3df0b0934be69a834f1a5d3cd61a783229e6709cc06541918a720642798c34d06493cbe25485de9e5b11bc725435d86ba1422795c017003a2b32794c3df0afd3c9e16481229e4b00dc2a383869e47173c5154f2188e217f278fc44d0b220fda6d9c2751b65060633f8e87047e060278ec0a30d953c6e16882510d213c6612e85990bc53c5e27282e90ba218fa78ac47f04ee03a2789c205013d3c46237847d019d3c3e31585430347068c3164f0d801602e2335c66b01b93c2e23f85fe8b4b169416385190a8618aa784c3670a813c1e287853c8547018c02e81fd01390a86148829517e908ce15082ff054508c6119830704613c160778900933b0a44106495d8f721ed42a6879c920f241c4ae80ed13393c0e4c388e501da2472780c8c3123e03c448d4eff87e612ca77ec0ff05393bee03783789df3133408c4ef7822e1a9c77ac64d0cd93bce131846b0bca3bc62ba8eef8db21ba2302c1990aa21812776c5751c62022a742c0351d093bae229824c9dd3269c07689148cb7196c1ab4ee78c961b1a772c55102c537ae6f583249dc700c408d80629dc3002c08d80c09dbf00dc0404edd8366018276dc0291c253b6631086ac9daf10cc1f64ed5857200fc7074ed3801e0cc2768c14f056a010c7074ecf826a194427d4ecd8522066a765c5d70b89112e22583fa9d930e2c1914ec787e6108a342c25d0d093b1636c866c9d87114c1a34ec18522361a75fc1a702bd3af6148820e9d77048409282c5017d3ae615f81249d6f0bac0a44eb588ea11b41a14eb18ade155a757c593095a0fe2754cd051d4f005c56a4ea585ca09a41264e8f80f607dc04f4e81802a2bb2550cc57002a2a8273ecea3032d39e61a483429ce7316400b8a9c9cdf3374732c017158d38be00e83b89c570ab431186f10d210cbe1de81cd065e065a70dc04700420c8a6eec071011537660d681989bab007400a8afe9b8b0b8414e4da7895a177a6cec2bb0539355e18d8dc29a2b00545804cb1858607cc1894a07940e0c4a63ec58b15e316cc30a4a6b802a2b72521c243041528fe121816c94770f6c2c34a39835a065a519c455019926f62008c1a8d1f0e541c78b5e8ac707fc2c1443b802e2b221dcc01515450cae2b5820500f909f60098aca837f06b4023417187da0d24216834280e70cac0b8827d00e6164c0df83b906f20dec1da84831952374c1fe83f887730cac13e81bf071e0ee2197c3790a9e158a195c17104fa01cc0df855b0b820cbc0cb819b035a09ec21d837906f60ed41de848317422d3c50d8513065510ee2a78563076a0d565118c8c865f05c413e81bf0392387a13ecde100e706fc0398c91037e01cc55d41bf82e228ec0df8de10352065c751838f0392066413d8ced076a369c34741bf947605c413e81be8657164c1fc85df0c2a105431684e5147d06fe0d4819703523a8c1ca838b039a07240df85930a3a0cac1da837d09060fe42ef8417082a10b46e28003002e29aa195cb61001a28ca0dfc1a91d460e541c581cd039206a468a859314860ed41be848307f2177c20b8415085a06fc6e28e49065631f213eca3b02e206a40cb8ea3072a0e2c0e48e830352345413e8e49065e105c20a8a8b1bba2b52197c59307ee0cbc21d89bd06b62bc213eca3906aa09f420a8c171bba347a51dc1710352065c0e681c9033201cc51d827b176a33fc1da837d19c2120c1478de718b928ee0b881a9032e3a8c1c78395071607240398a3b142d31d61c783ac98a30ff46e943558d163142032c01706a90186032800100c131462c983f907ee10ec24f4af1893e142422285de94cb18541748e50945f0b1c3164a2b84d617ea1a0c34100b928861b08344943b08dc1054171943a00740b84341859206ca0b8ca1d068205c45114a1d868205c470f43ad86f6120c1fc83fd064d0d0674e83ad02e20d0250ac4150665))) (q (q (ReplayFast.packedGroup 6 0x2ac45f8191134a11ac13181a302ae23ec0ad88a502aa254c0a5830b062207c41eb812f1dd218ac316812d02220ad40d98988825b20844118159117e056c452815512a604ac16d82d91ebe264c4cc81cf004e3d644bd4111825a0f5c0f886ad05fa044433280dc825b07c4096412f83e211ac13182b90d2204b6097812d05fa1964332828c8d230ae426683d703e211ac13186ad09f604ac6fb86a7021e1bca0c8c1a3015620844118159117e064412a890a834702ac410882302aa254c14181570616141c18886490c8a26d44d18ee90c0e068c2c3419181562434483819102b222fc0ab88fb02b622940aa895305061414187814b06160c4417e86910cb2199445986f11336240c4bd80270da22684355862d0bfe3ba429989a307ae15340468989122300ec0dd49038156243448381910506240a486c821104605544a982d912170a244cc490782ae02ac47d815512a60c2c15882b9132a23bc774490382b222fc0ab88fb02b622940aa89530a0a052c17e86910cca1bc4459899b1b661aac4d08465014a0372459c6650cb211a443f46ab8b2a16a477484cd0c4506460ad88a503da07c44bd8f99134502ae0aa88b3015603b43c8878f0322117c235896b12de123e2828501061e0c142e585fd1f0e17ea0c8c155015603b43c7815b111a1e4415588b3061e052c18581911232009c0f6825f120625b432483d7091e0b444a1828912de149c3558e13011a028405186551276192c2f3859504691aae0aa815706160c4401d803d03763c02247c25f03da009c17e848f0cb21aaa481c15b02aa22340a5848b12c201fc49583cf13520b4c4d78f968323055405580ed0f1e1e44459819104aa098c4a1828912dd23be2d5862c85131414280830f060a17342fe8f8714550646144819091cf0c3c182824c8917141c188848a832302ac076815b02aa223428383110322078c0f8892b12da122e2b38582832302ac0768155032224ec459815b111a052c24582ab1c2e198417e865910fe256c454896d0616239c31685b311da25a20c8c14b015603b424582ab1c2e198445980a303220382476c0a5003e0382473c0ab01da05540ab830b062225c446fc54d03663c02454c507062214dc2c3487f80520f543b5c0e10d57043c046448b82aa1924323896d1f3225ba0c8c0ab02aa03b4459815b003e2232055c8b3061e056c0aa814b02ae0c2c188815911aa21fc16a80ab122a18b424585ab0b5223bc05e890d054e096c05384651362123c46f8f99122207c470b866101c200a40c88902891f009c0f68f6501c1122e185815701562454315862d0b16055446a82d50ed61da445985070622244c131846b0916161c4888607091e0a9c47785b10a31187e01d808c891f055c0ad887f03e2098c323814b1d1a0bf43398659091e055c0aa8fa311a9123e0ab815b10fe055446a8f5b032e06b4485806f0d4d122e0ab89130c8e0c2c315862d0b2a055446a82d502b621fc3b587690296141c188852307fe179c2c186ed122207c474382a90366239a0e7c501060a181c7168f86815705540ab88d505aa056c43f88b30a0e0ab424589130156148c247846b04c619140ab815b10fe055446a850102960c147438e8d0dda1aac73685e50b82190c2ad8f9d1b3e24442b3890b11da136c03783c5003a073a055c26308d619140ab815b10fe14040a5850706220c142c3891103e20f5c74382fd0dda196433280ab0bca367c2e0855b0c8502ae0ab83110a0e161c488852512061bec376815b10fe0f5c23582630c8a055446a82830296152c483861f0c4613ec2cb8599025a1a9c05580dc8c3f11ac28081570a0e0c1430f84c51eaa24342e083290c860e8c1d580331ee5123e0f481e303e2239c47689110ace158a245c6170a0a140418783050916190c31f85fb0a86162c30a448b82aa056424542838a02055418281590c0218fc141848b8b9a172c06842f38d8e1adc21a428386161804315815502ae0a0c17980f301e2180c46d42f38c021404182863f0b82056c0ab88ff05e6122c45480ef10fa0f3c47a448b85ee11ac131830b0c0218ac4d38645091e122c0ad814b02ae141c1888ee70c9e148c37585870bc6186c35688ab01de21f40f888fc9157056c0aa888903e22552179c30b0c0218ac4d382f70a020c14320863f0b8222ac17948ff82aa055c4ab80ef11fd269e0aa81571e0922ae0ad8157115203bc16d887d11d60f5c2b388fc9153056c0aa88890c3b0f3c4a642f782aa055c0ac88a901de22ba179c2f305ee123c245814b08d6193c3758f9a8507180428083050c7e1704185862b02b605540a585070622056430e858711560a0c4a988a5134e22fc4d289a30c8a0ae4131846b03e23e7c6fb86671d0e04ac146c6a7021e0372141c15b02aa052c141828d116603b44b78971111a3e844b648ab82b6052c0ab815911f62454489887f11562444141828d1f431914131846b03e23a1c7cfc6ed1f3718642f1461d8c021404182863f0b821904185862b02aa055c2918f9b05060a3430e8f9f122603b44b74f9f916617040a581570c8e098c23585e50dd21bb436c8e871f3e3b9c7d080ed1f47136c4854fa18ab6056c0aa888d1ec6078c4b6856712553e7e0ad81551f3a03b444683cf12c13e760ad815710fe0f3c485461d86161804315815502ae3e7430e89149f3b) (ReplayFast.packedGroup 6 0x122c11a404b82aa055c46a88c9020e007c2808507060a0444505812b11b6180c2a5854d1422233446186430b1e18542a38a05074e012c1bc83bd1ee2274a141c1bd00f104ae0aa8157020e007c0888a0b0ade28243a7874d061614cc315411182ae055400f8107022204ac46d4235918a01fc467819180e2274a095c30b0c56150c316815702aa1d3c0ac88a70e9a06ec2d188c711a202f405389e2822315b40aa815711aa2324083801f0a0a0c3c30b86030a9a2844461862f0a861854507850d0b1617ec50688d90b32175c46380ab941219f429e401f846a156c0c8815701560444079815b02aa03c443c812b11ae0f5c324874f0e9a052c18582f5003e3d8c36e864f097e12ec46d88d10c5618b430385a2803f02ac08880f301e20bd411a819102ae056c0aa88790256235c1eb864905061414187814b06160c44291801f0c5e18ac46d84bf055a1b1437886230b2a17fc46c85270312230200fc52305ea055c0ad815510f20f5c0f8864902b2229c282830f0bfa2364131852511960bdc0ab815b02aa21e40ac801f114d0bde0ab815b02aa21e40ac88a70296141c06f86630cc21934363808d097a12ec01d88cd0cf6234211ac23502ae02ac08880f302aa03c4185862d11b604ac46b831111bd0bd60ab81550e9e0564453874d05e908d60c8815701560444079815b02aa03c443c812b11ae0f5c324874f02b2229c3a682830296165411a88db097e0ab431186f90c9e0bd622f846b11a6123c46c423582ae02ac08880f302aa03c43a7874d061618ac2c582350b62181c28c42358322055c055811101e60554078812b11ae055c0aa88c7061618ac2c5815b10f20f5c3a78159114e1d34280814b060a190c30385c10a32168c2d388d1017a236425d80a71dce15bc4f9419181560444079815702aa03c40c841bb8b621692095c0ab022203c4079815502ae04ac0c8c4d3119d04ae055811101e603c411a812b02aa055c3a7874d0a0e0c442c18587025a236c15684bf0c8a148c0ad887902b2229c1418505061e052c32784fb0d8e1be4333869f0c4616540c888cb00520d6418e81bb11b217ec31789c8837716540aa815902ae229c28282630b2e03846f988d08323165411a815502ae1d3c3a685070622160c2c3812d11b6056c43c8159114e0c3c18581911152236446082630b32009c46381bb01c108d60aa815902ae229c234846b1196064446c412b8222055405580f301e2055c0ad8879079e233a088c15b02aa0444444861d01560bdc09588ff08d6098c2b4815502ae044446484c102b622240a5850706220bd427d82350b0616aa11ac56901560bdc09588ff08d605540ab8111119213040a582f509f6199c6fb864f0dd6098c3bf815b11121e042838311129a17642c3848b0a4604b449385e7134e078c038859710fe02244a78235129117660aa81110ad202ac17b812b11fe11ac0ab88c90982052c17a84fb04c6056c44485ab9156007c3338df70ed50bd605581550222134c4a6428d9c5a068e3168614825715a40aa81110efe1e0405581a305ea04ac268828c8ad30554088877f0f020a0c18585070622192432289b512aa25642c38533839e18b217ac15502221dfc3c080ab05ee117c146c48f12a108d60aa815b1112055c4648507007600fc33d894a8323141c1888190834705540ad88890a0e0c441eb83d512aa25240c8c5330b0d04ae055815502ae044446484c102b6222417b814b0a0e0c4432786c509f61be46d08df70cce04ac4aa85871f3214cc48b894903da097c43f412b815605540ab8111119213040ad888905ee0a0c185850703e204ac2ca862d134e152c2a6894b1e0206444a781a31266096c70e887f007619ec4a441a382aa055c46482b9061e0c2c0d1803b1df206ee050823483470c2c18881ba832305540ab88c906160c4405289110d3504ae0aa815b1112055c464830b1dfe256431685a90b56253c499825b11d90446088815b02ae02ac077887d0eba1d6c26a82830a0a0c3c0aa814b0a0e0c4409588fd0b06161c2458565025a23ac47a807f0322269c0f1806d079e2784322862f07fe277c2fd89db11fe17642ed8ed88257055c05580ef0eba1d6c0aa815902560a340d188fe851b056c0ab80ef10fa23ac1eb864909aa0bdc0a5846b051a1a5c3398f5a851b055c18584bf120215a4315412b822202ac077850102ae0c1409586430c82170414688ff05ea12fc48085698c0e064217ac0ab05ee11ac131815b02ae03bc43e83d703e2192408884d502960c2c18886ad0c9e1bac2f185950c5a06cc6ed428d82ae03bc3ae875b02aa05640d1c289091e0342095c15b02ae03bc43e83d70c921d743ad84d505ee052c2ad856911ea01bc0c8812b11fe123c47c845f1c0d04ae235812a8323055c3ae875b061612fc25d890111ee168c316412b82b6055c43e83d703e21924282814b0a0e193c34b86dd1b3615d41e285230a4a0cdc1b888f28223056c0ab80ab01de21f43ae875b05ee0bd409582db05b223ac478848b051223f447f83d7003e3d7a055c1550156254c08889a303220b6c24589928323055c05588fb02aa254c41188210a0e0c4408889a30b06161c0968ee9057213340ac88bf0322269423582630346056c452815512a6052c2458993133e078c26d83cf0d5904be72985e6825b0c2c787411182b2)) (q (ReplayFast.packedGroup 6 0x55c083815b0616141c18889cd036e06b403483a71f1e226a034c15502ae041c00f806106220c2c0db89cd035a056c44c889f00d2180443d82ab0982012c26a815910ee0c3c1ba854709361b0c33881150142028c0528895113a31f4117406982b60c2c3158a110c06228a030c01f02aa055c083804b010a01845028087006e01a2043c38b070501861c5815b02ae0dd41c78f8f14020184006819d00ba00bc04389d2810b05540ab8107003e06ec00f815502ae041c0258507010a036c50283a71df604ac4e941119dea0232034c06913a5036e0aa8157020e007c06d89d3032e00dc0ad81550505036e025808780da065a042c01f02aa055c083804b1366052c185831102b206444e681b711ca22f44c789870982135416a82ab022228140e086011e4a126c4e986c30d7e021404386711d0e1b1406d811483830c2c3158a110c062642088c3790222065a0c8c15b02ae0c2c1888edc825b146c2f4853a8157146c2f4853c80ff12441bd404b803e05540ab8107009601fc0c880ab03820c640e78607061618b409681bb0a0a18bc18785fd03b228240ad815506160c440d988831242149414689cd007e38241918a0083b30554185831103b104b618581550622076409641cf861618b40aa8311141615bc50481cf03b327ec0d981a90ee907060aa8157020e007c0c880ab037607047c782f483830c2c18881b3061618b40dd860702b605540ab85070eea08d403041bb835227ea055c04b01560aac0c8807f02aa055c083801f0a020c140dd8a0b0c86163c30a8547140a07040ec854b0512274c09582f582aa0c2c2838311074e06dc48e4289877a0de20ecc15b02aa0c2c18889711126248c26081b700763bdc1de896683830aac0ad815506220c142a68193035a25c4449893109823bdc03381d88377012c05582ab032201fc0aa8157020e007c4d98505061e052c0ac855b0c5e150c50786150a1a164c2c585fb141a06ec50485d70ae615c44b788b70982171c76582d104aa134422f86ac83772834155856d02b605540ac85230a7607040dd896f116e24fc44884c101463d8c762811483830c3c185822c8377056c0aa8159037625c444988b912823d8c05186dd0cde1a620ddc50502aa152c2cc8597126a36c449c40ab832201fc2b6815502ae041c00f8505061e06ec3178543141e07044ac86150a9a14342c5891b0bf628344ab85990bae02ac49941c1838206440dd854302aa056c444804b003e055c083830b0c5a0a344e6803f0512252a146c03307110a260aa877f0a0e00ec70483aa838306440dd815502ae041c00f830b140a0704316828d0512252a146c54302aa1dfc1c78e0914010a262a181550efe141c11ace090745070600f815502ae041c50281910376150c317807f02b622241eb804b12a613040ac88af13661414187814b0616141c188830512b2185415c854b0b26162c4a58a070bf60e9c2468957007611ac70741bb809605544a984c10efe056c4448781032201fc0ab8107003e140428383051416190c2b78a090376151c3038a0512b20ae42a5894b06f20e9c1de803b1ded06ee2c7830b051906460aa8157020e007c508819100fe153418583110376180c0d9891e837705540c8807f0a9a0c2c18881b3123506460aa8157020e007c508830b0c5601fc02589b312e2256426082ab03220a2c0aa815b112607c40a582fd0cde045c01e803f0ab106460ac815511721e643cd825504c6251c1448976822306f40ad8155032101fe00f815502ae041c0ad830b0a0e0c4403f862b142204442c181bb1126122c11a8191126106ee188850702aa0c2c03f862b003e055c0838a110222161c2c18501060a186450681c10f021dfc0dd41c18a02055418286030f221e3c0ddc63f0aca38b2088c95512da180c4ba407f82aa01fc088848b12c5044603f8155125201fc025801f02aa055c083830b02b204442a181c1046a22d43c9879512ea06ec316423582aa141c18885870f121e1c09689668383150c317815502ae041c4d98505061e056c0a5830b02b2185c26682b90c2a162c2fd8a0d129a22c4445896505a6078c131859905fa24dc33781c0822301fc00f815502ae041c2af8a0a80ff012c00f815502ae041c088815b02aa141c18882350b06161c245807f13a60bd4449807112610bd60ad8155061618b417a80710e061c1409642f58ef21ddc1ff423582b6055444789750c0e08d4496819180fe064211ac30b02aa25d431687950f26056445a8157037a158450581bb8376168c49e80bd0146278a088c01f02aa055c08385010a0e0c4418286170222160c505864312da163c30a8547140a0ddc1de895f13a60e9c095c02f1ee1044630b801f02aa055c0838505061e056c3178543141e18542c589ff0bf604444e9807f091627f44738243128904460aa8157020e007c506804b1366056c095811111122554038848b124d04ae0ad8155111a25b424589a882230ae4266830f02aa052c185815909a6044409583cf05ea122c456892f08d61664362823512490bd615c84cd061e05540a5830b02b222d44b9846b0b321b1449e82359b42070611780a1022904ae0ad8155110a122c447411185720c3c0ad815502960c2c0ac82d300e2224443a82630b32221c11780a10d3219bc0e082fc8097007c0aa8157020e056c43c804b11ae) (ReplayFast.packedGroup 6 0x11cc23c83f693672ecc5dc83b5176126c614a8291188926be0188033096d26a618082ff0455269e17380ce934b174c31f49a38c160a22112c251041208924d0c42513f2109a32dc467005614ac32d808a9227268463c89131ab526864d08d5f092e31ea4d0c493092231fa4cfc3191bdd1afe1bb84bd0d8a1afc24d435786720d5a1e2c33907891cc639c872d8e5a1cc40044183830619fe33f86ec8e631cac0c9872e8e5b1cb40c987308e731cdc39c800893370b240d8488985ca22224ccc3dd074926560fe81b08d831b043114993835206b44e747818efe1e04004498f944e27c410b8a4081370f8c04d49899312291c4f78409149926264c489eb080a29224c4c401080627d24c3c2c5024d25ee16d813692ef09946e64975824a02e24b9c4e10a1125c64b88c53189a124462549719b6e125c24a8cc492df33bc1cb8b6291f323e468d8c5d092e342a47cc8f9092a124462d48f991f2319a4b6c96d19e233dc2028c0e92db25b44de8c1492db10242018d1892d709bc065496987c6161204dc2050135259e2c683f892cb0b940fc831292c7110407480ca92c3152c400495f88da137c28443b184a60ec24adc5b5058e08aa4a2c945066525664248f7b0a9a21124abc265019d253e23885eb129d25562a089538a7625461018186929f17dc23f80cf019a2536173824c929716dc2da85d3058a099405b822a929308cc4a3c29f05c204124a2c3351e5a0fe24a1c26504de033a4a0c50f04da09c42a0493f8fe21fd419c87f8927b0b1c116493b866624e62368508926f06bc3e145c98a1e172249ac54d109124ce08184e3021124c60e381cd1a2d24be3f387bb0a9a1faa496c291155d24ae0198039167915ce16c85729253136c70146078a8e181a48ac51b1229052e1e6814a870f00e41c348a78072229a348c5450d21169e23e85a6924f046c081492584de08b2491c3171ae5248601985aa923f0af414e491d802a2bea146c03705190e1e2a38386914f151c453491b88da174a48cc541122f080c2c149158b1217a42da4913892a3572488c4e50c7924361f083729217099c126490785de190a481cbab00262b12463c5050846231a480c46b0abd23fe359843891fb351c6fd48fb80262b6247cc4931a2523de10d85ae91eb07f443c48f39bae178a478c4e50c8123b61488ac491d7004c56948e78b12239a1c1c345068e0d2421683f109063b241c148e78bd216ea472c4250b75237e1488c6691b7086c79d48d985c6190a46bc5bd0b6a23561388f20910b151c44245ab8a8a16aa469c21b197d23460d48d8c8d131a2437648cf80322ea2350c5e50d420d5a466c3030365232e1de837c889f113c1a34387895e0e1a464c4b30c29231e0ac830b02ae0c3c11680bc918b2f642b78bd6910b0e24251888491830a3c6b848bf83a615aa30ecc1b00322e1a146c28d0c3905c620181711ef115560ae85d50aaa185c2dc41cb86a605f40e548bd872e06bc758461d8c3a3d3245cc4d705e522de0428e0b01bd1ac6358840a8b3f10242cf48b5851e3762459c397064d22c62018dfd07d922be00e8c928d831b0437c48ad83fe161a455c217167122a620681830cfe1b7a302c2950c091aae20486aa914f12bc1c448a5842e0582218c01d0861227e2418d8e913b020427184b4913706a4710489984323a7a44ac28f0331224e1a68ae28b4310042d04891869a2af2447cca302ee3222446c4031511168e20185a31ee9222e0d48e6685270a4c6c245319c8214c4191488983ee0c4a443c34d02be26ac298c54f0a6122160198795070921fe0ff820500bd21f61c484df096921ee02d8e7b00c521e616181b290ef08b416280ba90eb124c663833f06f9208e15d822c8f370a3c7344795873a14220d5c77903551e4615f81228f130a3c6c247798a0610aa3b5cb93172e0ed45c8475d80ba0b2402f474f88560fda379c6f3170e085c5e4470585da19022d0c2190b411bce10c821f1705167e0b083250a56167a373c2d107611a7e00e869e8da32ee400e8bd88d87005453746ab843e16821b1c36308820d0a34fc01514ed1a6e00580be8d3311cc05f4691806619f61ce83848cf7005c53845d99c02176230ecf410711181e25483888bb70d2419245d99cf20c922d0c3271dca16822e3c2911cd116c61488d848b5f0a4c10645ab868a0d1c1c28f2d0711169e23983428b4b07e40e945a3864e120c1c583868303094c0c0457382a23e4a2b8c4cb1da106ae01881aa82b70b440ad406982a601a22b4c2a71e350d761ad835c803f007c73f456588d216ba2b0c6470de5157e0a886e68a6716344f2414b83ca052a286c5431b5d141e12d8f1c891f1474784439987920e62042c46b010912362668efe831b147c00784210665062e0c6830d0315122e00d8f5286b311ac7aa431180163b8a17bc2c91f090bd623b8f82851b00dc7b8428985de3dda141c47b1b6508d613b8f0a845f11c479141d987c63c4a0e7c2e31e8d070623385250bc906ee1638628832307cc0e9415b854e094434a414b8aba15d2095c1f5020f0b940e940db861a0c24115408789c21902042c2630bc901a615481e91d0d01860d381628097164422683fa803f05540ab8107003e06ec1858311036601a401d8061003e055c025815b1132227c43d82d509aa13041558f67022d01a6030801f02aa)))) (q (q (q (ReplayFast.packedGroup 6 0x16a476c85091dba082439c829d053e13946d34edd9d9634ac4764ed98e960f8c1ee87470a961cf2768cec50e76368c3a0850907c60f743a3873d0a520c7c6798af302e632ba356c307061a06cc3564dfd92be033a356ce4b0bee17d47628a15068a17b4289827504e209ac13b83070602224c356829d1b4e1394284864307c6032c09d8dcb0ad51ab6180830704d609c413a85f50bda17dc7258ec5068a285444985150a261ab42568eaf0b521852449c29f11261fb43d187ef0fe200b43ad88ed1a5e05d4589c243162534be1488ad8912737f43d287a90f4e08246958adb11262b72695cd2f06a20d4c6954ecb956632741a88ca29bfb37f43e08803102e05740168ab31d932b0c1218ab09bfb37f474d802d04121f0c0ae888e9bfb1d6c0ae87bf1a2f0824476cac702ea2b8a3adc8ed15651ab62fb85f51c963b1413a827104d60c1c09186ad0ebe1d5c3a887590eb61d4c016820902ba2aca356c1510bee17d47258ec504ea09c41358277049e37f468b80a3014a1fb43d187f50fde1fc43de87f703ce0b4423483cb0b52200432284cd0d593b161f08371088a142268bca151a2e3b143d187ef0fe200b4543828f15192856001850f14293b167628ea51b9601dc0654ec59d8a05743df87c10f860594104802d158d3b163ce81930f4d3a963cf815d0f753a6e3d2802d100937ce6f985089c9717b42fb826b04ee392c1a280cb019e3a6627384549cff1f1c19c87ca9cf31f0c053815d1a2d1d9e3af876706721d8a736c0a701461d92725c5f50bee0f84720c50906e2389e27283469c3b00ec0d881270e56010c39243698a120da422284249c1f1ca40b2872e9c0703e40654e019bee14226fec2ab056a0ac44c14df7819e37ce27380ca9b63099c6d84def840611cc13985090aee06226f6c64903de3a326edc59b04ba178a6ebc0ad045527d6002823305be27d26e6c37707dd2cd628a8b349b6f145420983f69353036c4d481d49b6709a46d8c2e904992cd623a8b349b5f033475280d29b4714541fb84df07f1111622283469ae700a401387f10f46357e29c818a9abb062c3d14d5b8152029c392467d800a144c33e4ba997521ef24adc87310be166c400426f8a2a143c118826f12b5353e0018005104203bc3c04d478a1e0f641ed853a92a7062c287847d04e6254a68bcbf917fa2a24602835302ee1ea2689c36d1962344c55a8ab7069a32ca689ccb102ee322c1a98cb39072149c41b4cb18f6a1edc29287a8995b000c28a850f10f206cc05c83070596061c391883b0b6e20043dc802b13dd321642983391071269e4d3814898f70b0414f49ff93fe1d4a63cc44d05112cf60d68b3c989706b45964c3d936230f2620ccb3195a33342048c02987b329c1478c52985b15443de4c299c4e04525fbc21f16612eae0d783951ef52e4e24b8b9297531f24054875297270a544104b9197ee085c6394b7383f6061a5a3c0a101d12d065a08217043e353a5a0cc3d043230a259cc52303152bee1658ae783fe06ca560cc2d04323102526c003000a0af40da805d03fa06ca524c05d0369291e1e48377078529160f981d4948308643f741d983b215aa51ace270919252600282bb129128ce5198b73051e2d1a519c29505222d02516c1a9169a0e3c5a84a2b81da0bf43378114945320a42a88818943b04ec0814a13803a244a508c829104e165c40e4a0f8eca0c7c3b04a0d8a9e21a2505c83f014a1cf2504c03d007e1f12503c1ff10f11ac626883e908b21ac43634a05853e1ce2500c4d307921afa47ac003000a017447a806293ff1dc42a8876093fb0b846ce49fb95a22c4c1218ae29373148c4e28a1302ee26e24fcc2610a4e17924fbc1f10115105e00784170179001e00380051b450e4e06680d308f20e4a4fac105057e0a7a4f9c2cd024527be4f78ab31582086c54449f1954a2ae4584878915bd27be4f78ae7043e2a324f7c219042e2a524f6cb11157a086457149eb86ca0cc24f3c58d082a02f24f2c149060602724f1cc85052231ba396c72d0e721b3c413472d93c21cb40c986cf0fa1278639786cf0fd125162a3828c817b02f41fb482d905620b428c40bd817a2512444c0bd111124ee05e893a937b02f44de4939817a24e24b2c0bd12c925ce05e897292bf02f44af4977817a25da442c0bd11091e5605e8794924302f449045ab817a16aa4efc0bd1efd276e05e8f2c86bb02f41ae49c3817a32c24e0c0bd1d31127e05e849e853702f414d48c7817a392a284c0bd0a110c4e05e83128b9f00dc7b9458980a63e02282c13b1cba1406066839384d203a2187c2310fdd0c1601b8d4082b3071c3dd41578b1a0fda05ec0bd138202f400a8a2c82ab06a42ac40bd817a0c3c0aa830502b23a6c065844d049902f605e833702ae05540ac80cb0ba20332185c5270d9d02f60aa8159019602f477589ed118e270c1878155061605640ab8589019a173c11589db07fa100c2dd851f1489055e282850102aa056451940bd938605540ac80cb046e277c0ab8159072602f24e9c1050539231e4e1815702b2274c463800f0176277e1fe89db82aa056470080cc93a7274c4fb815502b2032c11b8e2513cd274e4e9815502b2287406549d38436085c51449c39386005451a49cf872a06b47b549cd830e14fa02bc0571bd92726072841f017526f620e8508936b) (ReplayFast.packedGroup 6 0x15ac3da85c91b96032c32483e102761c1c14e81f11ec61e9c36c815a899f09dc13580cf093209dc1358df2893309dc1358471019d0eee01487a886d31ed42a7879c839f085c55e417995862ac44488243100903862f685f50bee165428a850f04ea09c41358277049e0c0424c84cf09d613b4284817901c21e8c3d684d709a61ec43d9863f039e182430087a70b7a1ee415383f30c46115437a868b0cc2109405080dc81c317dc24c84cf0a1213cc27884eb0bda165428a850f04e209ac127830101c21fb43fa84d709a61fe43fd863f039e182430087ef0b7a200416882ad07e6188c22a86fb068a3a1c1f081ed0e190386180824f04ee09ac13882750b2a17d42f6849902f217dc2678509060e36ac07086c1000620241048e19103602e414e80ff01f2213c26a878681c317d413582750bda12642fb84cf0a120c04127827704e216540bc8dab0d8213bc27680050a260c1c18684d31b7e0f841ec8a3106d20e140f680a11c26038401d8663036219340458067077601c46e58ea5157136fe24c84d309ae09ac13a85f50bda17dc26785090602093c13b82710b2a05e46d583451b7e3b1470c4dbf8a2a143c407880d0c7e115430483f30b7936ae01680270d5a223c2698a3107c23a6c41a8209039e205a518c70f0e3a08240e78710911f20bc1f087168d5b223c0b9817d19c505e627984f109d6133c00180050e6a1ccc394873f09a61d1431f81cf0c12180439c874b04120b4415386c10c46223c37d81791d0d126613b8307061a12643568a3095d300ac39d46ad84ee126435686ff15d21cf413a872904e21ccc13587350bda17d42fb85150a1e05746df85bd1b560d1439d802b1d923b2a6dfc27504ee126439482710e661ab437f8ae90e7a09ac39a85ed0bea17dc00185a9017e36fc70cca970d8136fe015873b07b23802602cbf902ee3012574c27704ea1ca4138873300060014183830d07162ba42d480bf0e8238740d9872b00be05740938d5b16592ba6183830d0e961544518c1b30e55126635685f50bee09d41388277060e0c3424c8ae90f461eb438383cf1b7e06c43ce82af1c321eac0208a310b5215443dc4a318f46000c05f87af024e119405384c30ea2272c5184e1987b239026dfc27515d21ab413584990bea17dc13b8dbf1c321eaa6dfc003000a0c1c186838b1cf12ba657484990d5a17d42fb8003000a09c41358277060e0c3418080270e1e36fc70c8e798366017a70cc3d906e237cc1a34dbf8e1a06c4384815d111e0824388829d053e229c6df871507b20e9a6dfc7091b7e37362a7871e95d3126435685ed0bea17dc28a8003000a144c138826b04ee0c1c186830106d202fc05c84210b520dcc27f83d9019606cc02f89751f1203e430a863e95bb203c3fd82091041187e0ba8ab886d317b42fa85f704ea09c4135824f060e0c341b485a90c3e1e943d187af152e029c546461f8d82187c54b8ae91016029c54881751511187e360870d0fea2c4c3fb83cf03da2a2c23280a501be1d5c33181270c9a187a1b4c5150006143c00285130b7a2b7420a836907b20f7c1c281b300be2b843608dcd16261fcc3478acc9b9b2a5c4038d17902a152c4084ae18f721eac2a587b495bb0ff40028513084a0ca41c28add0f4a1e8c3d687ab152e2b846e68ade952f2ba41218a9715852ba6558821715152b7621286c115ba0dc468b84ff15ae2b2c5588a8b159e115410b84330ff12b761a3868b0eb7114428444998d5a17b42fa80030a1e09d4138826b068a12641998421142a0ff456e88050f5224343ad89fb1a2e05d45594add95ba00b4014870695bb0d143ad8d1715d22b7476b8ae09a2f2c4c68b8a97042e1e940ba8a909a2f007455b4b138fda1e8c4fd824302ea2b0a3adc34515ae2b2c76b8ace89330d1435685ed0bea09d4138826b0eb612645898d170f4a1c1c014889113f6380c10b8a971515380e56d834d15b92a5e10b8243152d2c4e3f687a3121a3b744488dfd16262b426fec17515920d345654d17921a3b7444882171522224e0ba8a8a91232adc4488ab4893317d413a827104d620143d487f1121a126440b82090d8323b4559449984e21fc413a87a90bea17dc183830d06020a7414f84990b5220c40d98e788933180407587f10b2a145428785bd1076109415983e7095a20d425f86c109311d6e0a886ad0bda17d42fb8595000609d4138826b04ee093c183830d0602028405f80b90b523b14768890d0eb620143f8883b0e2619140f688931c06205a449cd1704411d6e4868509000602e405f80a1068a145428984691dba3b644498125007637f430a875b0e22206c1e78e188eb734bc147875b02ea2aa2449c5150a26046c0d88893094e185276cc0030172380e701829c9da305443d287a30f5a1ea43dc870708d20f2c32282b30052038432f86611b721b1c11284bf0f4e3bf43d94ec5800602fc20c83451da1392e3d687a906721ec2486c027005a1c4a356c5ed0bea17dc001827504e209ac13b8307061a0c0435680bf0172106421085a9121a0d147258ec51da313fc22a80ce9d8b243428a8513013e046c027829d112625cc30a4e4b800602e439a87330e52000c00283450e763b7476c8209013e1ce408d829c8d5b17d42fb8003000a09d4138826b04ee0c1c1808e4b1d8a0d1450a86ad0e761cd439987291da2)) (q (ReplayFast.packedGroup 6 0x1b12482c90f120a13142638908920b243c48284cd1359243e26184c90996243a7b3c5a908453d9678489ee91df0b1c4774f5990621f247aac15d1e593d4e2e680ce9e8f028c05287f69e8303540654f3b84060622796ca9111220d4c1a78cba9303079c0f089809bbb07840138ddc995f2adc61cc01d15612a4655a8caf02ee322a449ca9111262a22615ca5714c205d452c48bb88c211a445d4c03992e2b540be8d1e96e32c5c2fa8ad2962f05cc0ba8b0e92fb2f0469586ad12f92a4e57a8a9308122c5a5accc27185610046104b55980630e410c8c26946b05744f78b5502ee2d22455cb5911562dc24bfc1a916a108860ae82208c1b1834315406b946a045a010c02103c601ac04545f993b6137c00683a11275175e29185d702ea17e40c5897e9e4f138c0404f258702257c1a34967882a259a786c11b1e193c8e01b8606822307a40884f1d80ba3c9c02f4f1b81b625da285c50b0a2216ea789c3e100f53bde56e8ef71bcd19fe2508446830b14ac2338de50cfe0612787c4df096d1bee37d82eb0205177601785dc9e1707cc0d94d4989c63ada698c2171a92100c698468d854e08242b4868d052d3c264b6817318813c1612a80dc81df03bc08a4de98c4637a42054ed583d213340884885806622124bbc2bb12ed0f2632283c91da93c0623d85fa9dff00cc303491b88ee246a704c5471c112bde57b807315dd3bf617f830903a517de1cb81ad0ab114be2c585f7083e14ba77dc59107ee10f42844ef98216041477bc2bf024d3bd659781af17f13bb61cb8f349b9307d46e48186831f07d40e98301031d3bae0d381969dd3099412682ff04593b9e10080969dcb008c12485d290ef21dc05f4ee386120c341164ed984ca032a76bc39706453b4620c8eae9d973aec05d4ec988e602ea763c4a907f13b160fb8d369d67080c13383128cd70294263866a822338f401e81109c57191416a8e2a9d3703b408a43c587960f1232bc151098e029432b41838a4e060c4fc4e7984e6061a070c14b00ea0b6c0704117899a0ae408b4e4185da18fa718c3030c7d387600a8b0313de290a003c0070b55386623785089c230f54234802904b6028c7094e0f9ec638c44fb4e058b1a10641fb4df3840614dc69a4de584ba179a6edc5a90bfd36fe0f885251b3d19ae33581149ae716a42fd4b3d83522cf26a6c06d03c6022a5edc4631bb52f560a683cf00de1752574c3e909a20bca2eac4db1c0d16e610885d507fa166c2dc831f015230c20abcb851796100c2048bd502ae2f6a56ecde51bbd0f1626b83c49463172c75949f787ae27da486c1a9035a2d3a398c3d504b63b6a223c591088e0fea37dc2bb05be0c4a11dc1ad0476180c0cc45f182ca1f522f6c7330e8e1cec29489ec8b93243457486fe89df13bc0ba8d6d04323532277cd2504323392267c1ef03ce1f3a24cc513000a0e244278add17810dc600180050e6109d640481650fbd008e01184ce84e3113c1b8426b854e0acc41441a38ace0752070ce050271008e24c827104ee038401187331ae600b438683e10fe1038613a850309320384001850f000a144c13881a30fea13bc1a287f104d60f8c1ee87fd0a7e0e1419887f30a522bcc57e8b07063e24fc1bb87f71d8e1fea135c27704e2068c39984ef0fe211a413587ed078e1264127870d0bda07b46e580671c2113be13b8271034609ac3f68503078e126407083e107be1c343fe81ed0bda172429184ef0bf117b638687f5000a1f5403e816500e229c22e4c30d0602372c0ea80670ab63bb2011c499000a09d41358277060e0c042f680230b9206f46e586fb06920f841ec807b1b7e17c45108365146205cc0cd8209003a3272518ca31041232240ae81969463144c00283851be6009c44787110e2a28c414e810119be0ddc38e4df38a2600141c280030e7e1ce439e829d020203e46f987449463144c00283850006223c388871514620a7407c8df386ee01744b74dbf87c209dc1358275093217b428180e10006001418383010bf21ab43178209053e1c4401387388df7008c13b826b04ea12642f6850301c20c1c1808a050bf21ab410486fa940b143c2bb853e8df7281401686fb102d281600180050e721bee317829e8b93008c13b826b04ea12642f6850301c2000c0028513060e0c04278856b0bf21ab41f183df0c5e08244868a04804709dc1358275093217b4070830d060207542e480230d5a08242fa86fb15ca36ac397873b0aba00ac3a383e30dfd36ae016890d0fb60f8c2ae883695cb1cfc016882e8df717d4356800507c201f437d872f004e1c2a37dc1cd0deb2e6c6c28bba8beb34740be8c94804709dc13a8499061a0c040ea826b0bda172400285130dea0f841ec836100fa0e142fa80230dfd17d6013873f0bea1cba37ac50f000a144c29f834507c60f6c486807d070a1cfc39786ff0beb01c44d945ed8e6a3a6c01383e10e1d17267078165005a009c3ed83e10e15068e1358277019e03844f7827104ee000c05f850309fe038428a851304d60c1c18085cb0bf2190c31f8a2109e211546e580cb02760fcc14e81a289e3144c2bb856a89db2b1c56a821915611266070827504e209ac13b83010f4613c424c85f9099e13fc27644f3957e2b9410c8b1689e309ac13b84ef8b96033a276c6430a461ca40a887a50a260c1c180855b0aee) (ReplayFast.packedGroup 6 0x10960a68425103620f407982d5097a3b3a212c14d084a1f643ee80f30d7d1d36002808110d61e5c3f4842510a5121e289800507120f1c1ec83db07ba351c3c684870d6f117422d8838890f283c00280810ca2042c35b886b0f2e121c42946b7800a0204328810b05f61adc3c187870f261c0c3bb8525067201c45eb46b7890e206c38b87df10a220bc079806d0a4a2e52243c4250fb21c2c079806f0ed510960a682db00ea381c3b58489090e2f8217dc78f109e20d443482fb0fc90bc63b18750855721b443984d10c8e117415583d907b61e343a642ab8f32212425e878d10aa24a43f540e181a60ba40668269049a17343178d310c6213fc0c180050a26180430486130556109407082f1021a040c7cd40e18d6e140c27f83c7118e0f6c1ee878d0ca2283c3a6883f029a20a4070885d0ee2214a41fc78b0e0613140a988fe81c3053441480e110b61dc4428482990621f6c4178713098a3012070c14d0a4a03843f087df0ee3131434b40e1829a0b6c070884b0e2e13140368e068e9b1e64439883b10aa21c43f582fb8a4a0382178c6b701a6033413483c705e21e6442f877110e621240a684d9098637e432386c71002192c5ed42f18d6e194406980cd04d213fc1e380050a260bc40758f9a85e3145428785b5000600141788df91b5a040c0318b3d0ea50bc627a82f1029a0bec3cb878b0ef63c642cb8e528d6f117422c885c8ca3136469a42f18c8a13d427d86c70c9e194432586f905e21e5c78c877a85e304d417882d51422188a27ac4c5099220fa212c50309fe14542878005084a12cc08180af1296109a212c5030a2a143c0028513084a02cc2db84f50845109628180050a26109427ac39b07090aae309860901a60ba40668269049a1734698863103060f9c6d38f1f055613d435b874d0ee213643b784350d661b8478c8f8d0ead1ade06680af072513d6001800508ba116c3b78839015e0f841ec8f1d02410aae1e388290556353426c80ed05aa04d433a86b7086a13d47b480a1072535360a783c70f2e1e64323845d099a0bcc69ac4d70f0d20a60a7877f104e20a426c864708ba13341794d318b8230c60698db301992c3e0fb81d28c6318c4069484d8b2e04ba3c6c00503aa075c0fb807a893f177c59a849e8c633aac17485150006143c12680cd0c62173428480e508fa26d423c834304de0ccc4a985bb0a8217d43db87a30f5e1ea44f78c410b362d046988353186117d628785150b76000c19985f518823cb441845f59126143c28a85bb00060ccc2fa87f1130627ba2fac50f0a2a16ec76e8f93042e1fdc3ff8409080614ac6b541838a2a034c06682e904d2093431881830a1226d47d8418381a60ba40668269049a18bc3c682e9049a17042e6886503061f8c16d83c70c8e0534002884d0626061c15287b104c2068c34a8e870c9a1bb47598d3510c62c3c0e085f51e2620ca69ac9691a6a1c6c419802b1a993ace287854107be3c1a426c7e3109a3acc3d88fc10bea15f478345f59f7a071c0e685f49f7b3ef40bb817d17353f06002809300f13efe0e381cd1a393ef65d28173176d3ace1848eb303f6062c43187cb1a8e153c420484d8fc60d1c3c68005109a080438d807900da29c400e8a76909b1f8c1a3878d0006143c00287b1161e15f479483db106621340408331112201d453e4b0f8f62219428788630a7a149c58781c915a1060e1e3800503ae305c0ea81f703f2019c78987b103ba1c6c431883304c2196c233802b003a060a7ddcfbd1f762eb27dec1c7039a33927ddc1c9178d37e628a850f058a08ac6fc822c834707840f787e30346218a4e9c0050576375c4e94fb98b7618b27dbc82703261fa2469c8d3042e086461b48d391a62ffa7dacb55130a085c5aa4fb387260fda535ca6b19b93ec628a80030a1e0334072847908fa11fc13788570666254c3fc85bb1eca1ec27d7c0af02093eb60fa81869f57116425d864915d13ea605784269f4f0c7c7c94fa580b206d25dcc173177123fe3c687870f061a5e22d8339079623fc34b4fa38a9e15444384fa19f421f727aac7b5106e1f3c7aa87fc9f431eec2a887ea9f3f2c941cb8bce9f3b154441d4f9b870a12ca230c46108b6215a7ccc2bf0539132e26484cb0ee13e5e01587089a9f353c07880ed0f1d3dee42487c51daa1d82507c6490c8e21ba1e8c0030a1e0cd47c98a0f09960f4418f87c91ef61c627c9cf2d1f2633ce0be817319e53e4e4488af2929f253c28448919bfa224246cc4e511b13e3e2ae80711c1e2ee40b98ba69f0f05942ae8bb89f0b138430a4881829a054c4404f8385ba09326b0c2ef0101301616d8bd4821f29840878aa8932f29c456983bf1595224e449899718091d8e3b687670ebe1d543b1855d0a5235827c0c06d17cd3dfe25d86b08d8b054c22d86c49ef700ac0884f7789be14227b9c4df01a537a62628de89ee300b4705ca9115e605d45644085810a11ac48ace0b01b9154e48a855302592dde2a384a907012dbe0d68b1a96872d0c5bb8b6f0f122d3a596c8ab043608645964f6b8b9a3d12758c0370b5536ee1ca8eb0999b07347664ca18b220fea454c5291151305e0fa82e503a9279e08d8dba935b147c4f3499782e605f460b4985999a086c650498382fa2d02487c6b30cb9242615b89850552265a15bc2b705660ab44c146c587aa))) (q (q (ReplayFast.packedGroup 6 0x1adc2ca81a11e92033c31883130a6a189441483051e2a08a470285bd096602bc00f805d123e0a5c2a887150e021c5c38e870906ee010c4bf45518aa23d8c36a86f1091a152c3b04551908a15443e748298a1e0f644e646b18e0201ac39141a189fe038448381a305de15dc287851303420f642b5853f03ea04ec0e941a189fe038448381a305de15dc3418003000a0684358831305922922358c1f309e106861c38da701d613fc070890703461adc17785770d06000c3008dd1034203ec07c89c109fe241c2bb86b70b2a0bbc341824d03ba0c2431880cf0dfa375c35847e5808228b2358cf15014202bc35887038e1e1c343888225854e0892358c347078e054c2b883d10d620104381897f06ee2182358c6b10f950f46403884510320f443f946b18f9e1f343e287c90c9212f43584703921a25fc1db8b2908662c8a0d0c4ff01c2241c0d186b70b2a0bbc27c81a08dfb15dc287853d03ea13c235bc5770a06143c28985fb0a7a14d40fa856a834315dc07580e10d06148c2ad83c70c020a5c0d089ff05f301ac2468a090dee3a4c38f41a181d615dc291855b0a0618040ee82f906260a6c29a82cf0bf616b448286230dee1be436c866f0d6e045c50481a10e111ade3b68f630e011a0e28986a300ee15aa27cc00513461824084429790e221242a787d2844b0b4411282090d06369414b44f789ee13e40fb4671900230b43f945719012214440d87f507a319240fbc2d10d19068e07082ef049a13fc4838503000600142fe81a31e9203ac06781f707b60f8c1ef857b1e760c4c14d80e9023a0424050805d0c1206d41678f8d120a0f44432872110a6211c3b788730d6e054c1e4c4d707910f461a383c70c8e19c423385710dfa0f4438a45718f621eb43d587510ae21e72338c8330d6e19c237ec02b07a23dea338c82f10561d7c3e1857189ae15c20fbc0e105de09340d18f491b4e03ac28185fd09fe241c1a383c70c02283c0fb86a30ce22044437871f04ae170c22e81530dae074c0c8885103ea1f3c26b87b50dfa20dc1ec8845140215c443480fb0ed91bf622e8339005614ac35046d78a2615aa338c6a30a0617f428986710dae15aa179c1f102ca094c17946d78e42074c0c881f50f6e1b5c1ec8839190a14a40158afc8daf1f442a788468d47144c587856a8ce3140c2fe86710a4e1a8c0c58cb08d47144c1ec856b03a606440fa879d0a9e1eaa338c24d0ab60f1c28986710e1e3d8c36b864b0ad611740e98efd032207d43df87a504c227e42f38595045a1fb40ae8ccb086632ea338c45d04ae170c5f58d210bca071c37486d91ec615d438581dd03a507de507880d10ca07dc0c587b083ef095c431855b078e144c29381ef0aea07dc2b542f3805622a20fbc6df01c20bbc0e9819103ee1f2c38d82f3103e01a6168806885e7182c2a688668347140c2fe80e105de093427f89070ab60d1c1e380670c62062418982a50ca206f47b080770ce20bcc40688650f62218c38d82570346149c381815310510bce50783c70d460bcc409885310de1c8412984d703de054c37e87e51053367c70782410d591f960a981ef04a6214c1e3852910720f6442387710d2a0b440cd47718c9a1aa4044839507851bf637e877119d231943c1c28f03351dc60a981ef04a605d40bb8ca513ee1dae11f8f9485e70f1c3b882f310121dac428477184c21c3c38f85c30a4e07bc5278d211bea3542179c3c705e60f643b888050ed620da3b8c1ed0672196a179c0050a260e1417988070ed62112179c15309ae117427f83c70d8e1dc430484b307ce0bcc2e18d1685e71174179843509921acc43886e113f11dc640788690ed7170c381c5270dfb348466a81731c1d1a8e50783c70f4a1edc3d687b50e0e11742e184d702a61a8c1ec87ab0a961ee436386090f651b1e52384bd1d591a8e3d48cb106723592338c13b01c11946002851300fa0f8c2b54631800a0744049807c8a6b15dc28786a289f712342668c28898707d40ea42fb85f61ddc038870285f701d4037870a85573d04394425d804614d479d41838aba0f12077c005010103866988631068e140c1e381830a2a143c289860101a603341748269049a18bc2e680e107f60bec30a82ab13a619142db80ef0f1e21ac3fd814d09b2117478c825d0b321bac37e864f0ed213147d4885881df140c1e3800509a212fc26180ef08ba116435b86511e260f8433481d70e4219cc7ad87e881df053425f84d10c8a13ec3638ae90ce2192c3288f190fee109c05080af0eae0ae40774651897e21743ff84270566028405780ef0edd130e3cb877b08ba0acc78c85991ca50bee17486010c160bea243c02b1855109626084bd0ec10bee24380050216144c1c483c700061e3404082fb07c60f7c57d805f084a1e3c42788350e3a210c3e6833900de01045904425800a020432884250f2e1e143c187870e06191c25e81530d2d109635b84250c8e209c64280f314050bee32880050216144c1c483c705f60f84261845d10d61e5c41387e910a6211c43780f306ee157464044c3941e0014040810b0ed61e3c410884f10d21c743f2884305aa15740378bd517ca130c1f7476b800a020421287850f0e1e4c381877706ee1d362ae807117c50bee50780050102194408586b70e9a0bec21287850f061e1c3c98777097a0ddc2ae8a4b0d2d) (ReplayFast.packedGroup 6 0x160415b845b10d21d4a2c0c8670fa6088c41d445b899a0454336864d0db224bc038814b011200f43e742978046143c29f87510f7217fc15c82968793008c2878309054a061c29f87510f7217fc14bc59509f50446034862f01c20bbc2818515000a0f6c1f183df034201f47a480eb0afa1184189829b052e174c067825d01d20474084860902221ec438387ab0f5a1ea43a887b908b6054c26583c88223001407083e305de01a431781a100fa3d242be846106260a5c28180cf01d2047400183db00ba06d408842978c5e173414b44618a2a3b92088c00307b600141f1805f02de01a431780e105de06842be807d1e92369c075850f07be0cc41a38503078e16041538eb302a6008c2e685e906260a6c067842301d2028408e81090c122414341802b08c23dec08887cb0f8e1f4c1e4875282230f7c1a383c7121a04443b346838a2a143c28987c31f3a20b22bec00507c6000c1ed850f07be0cc42898385068e145443f81ff040615f4153856906421f0c3f2882c864300ac7c98f2d1bfa30ac5b88afd160e0e5c190465b83523cb22b4c7b10f3a1eb411187a8852f061c7598580834307e40ea406981c20bbc1a384ff0006001448381a1060e008c2e1806907b60f7c2bb8f6115ce062c03e805f054e15a4432884110661ec43e588ff0a56010453040698342008c0348307061a0a5c0d987d0852f0684011806910de1a0c07084ff120e156c2a7884710520f646a38f631072062c2068cb080d31a0c0a981a10046283c07082ef09fe241c2e18307061a0f1c00180050cb61b7436c865911e60e2c4d1806713a601a422e8da70bbe18240d9805f024a132c4fb406983421a0c32d86dd0cb223cc4d1806713a613fc070890707161b640118a0f05de170c0348307061a140c1e38003000a270414b803b00be1a9c0ce883e852f0e2c0a981b10c5a0a5c26489f78d92135c3e3885100821a9a4e9c307061a218c353803b008206c43e549c188ba11ac23188630e86215c3538427007600fc02080af03621d4a4d1c0e105de13fc48381a1061a144c45f49438006038c0678265017d23ce32d86830342038427f8907060e0c3441488f303661f12479c6dd0cb21b4c6cd80230ab60f1c28983d91a8e15ac6e580671286062c47987b092870c1c18681ed0112022c01d802b03621f0a414c6dd0cb21a0c07082ef09fe241c2e180690342008c18383c70a2607a441483d91a8e15ac6e580670112022c01d803d031604ec092875100561d7a47fc83300561ec2479c7ad078a1ea2434c0e10a2a144c316890d0ece04947c4886181f21852414c8450c5a24d232dc68301c20bbc27f89070b8601a40d08307061a156c32d88631ec6149441981b30c5a0f643e58fa31081196e34180e105de13fc48385c300d20684183830d0ab620a432d81b30f9e1f147b183d90a4a1f0a32dc3070ab607a432d8f630a9a1494316884907b220ea32dc023078e144c42283d91a8e15ac42888371b960ce4033865b03161ed2414c1a101c20bbc27f89070b8601a41838829060e0c3441f854b036618b43e9483f860e0c340d987ce905318b47d147238f9e152c3e946838342038417784ff120e170c0348307061a1a0c0d987088d071c7c183854d0c5a1c8a2e1c3e30d0501a60d0830701c20d1c001850f000a144c03483db07be3d84573838500be0cc403e82a70ad21f2c3f288408ad3144c00283850ad21f0c3e387bb1cfe01c45ee807317a515a6001850f0662144c00283850a2a24343f2882d067220f2153c71b0e121c5c389822386722432034c5950342008c1278307061a13fc07089070ab60f1c0d980690e361c7c390870908ba07ac0d185270e0e099c43441a39de2179a034c1a1060e0c340d181b30a2a18241fd80e11346008c5078595049e13fc483855b0a06143c03485230a7a14ec133827304da0d9443088e501420a9c431881f0f96203411187f8854f11742f386e90dd61b643328f6310223c143a34069834213fc070890705de250c2ad8307061a06cc2b481530046283c12783471052218422e883f00d2204441287cf0ffa170c15382d103d223ca034c569049e008c430845d141e0f1c0f888ff0b86178c37486ed0db215d429289c10f7a01a43f749c183e2054c49487c1054e0b4474349298446153c48fc81907b2205a47fc7a510d309cc0674861941e204c43788270fa2088c3ff483f8daa204441287cf0ffa08242e1815d194920a6183830d0366144c002838904ce09a441487b50f9e1ff43a3815d004e20fa414c26904ce0c1c18681b30046093c2ad81f110c21b543ff87d102ba20a236ac45d0a4e1b542f3486180460c341e385130f6e1ecc394845d09a221847af8067117d21860a98023141e156c1e3851310c120a6133826902a6144c00283890046283c2ad83c710521edc3d9872908ba134441f8861805215ac3d687a91b960f6403386c70f5520fe5618073157120a64148749004e32ba414c45d0a4e379436aceef1ec515a60a98023141e093c1e3886510c6207c3e581f105521b543fc8223101a099c13487b10e86149c0ae80271579088e15481f102a608242b48db90352088a36ac02310ca093c132826d101a1ec416885518a4e367a0d1c1a10046145428789430b6d068627f80e1120e156c17785150006143c0028601049a068c29185770d06)) (q (ReplayFast.packedGroup 6 0xcc429d874d0c12060c2db815700c602445228f490186062c1788da71e1a108c2fa87b70f521e8c3d785b90f55055e28a850f00d204642e6874d0c12180407085c10222060c2db83dd0c260f8429d80030662140c0da82cf02ae369c3a780c312e9060e289800507ba0e14287834700060f84198853b141e08dc27f83c70422099447a8581036a116c0a784cd031615a40c184b307ce21a44198839105e117445c486984163b720c1c3dd07c204ec04b8ee30306036a3a6c1110a1e01a408c85cd07c214ec00183dd0662038417783470a2a0014289860107f61d3430a8a4d00c6116c2c082b902ae3c6c4bb8ee3057602842ca829d01d613ea0abc3470a061454001850f0b6e108c060818b02ad1d3628a83fb0222143c03481190b9a0f8429d800307ba0cc407082ef068e140c002860b02123d2406184610122024c18981890c4a0b2c163842310ee055e2fa8568823301a428185150006143c2e980230232182447783fb02ae033c3a683e107ba0cc40748f6701811a363e787bf0ea61f0438487bd0f9a19240f882d1029e03c43464861800a000c02d8109167a1be44bf87630926215e0d48b528ec72834421474d81c20bbc00281190c12182c0ab8109019e3d2428a80690ba623bc011862f0a06000c03e81d50612145c06080e88df31d3401e86f88e9b1c040208760844306a462541578a26001408c86090712145403485d311de182c01181110c5e038417783470c020b3418981dd0442075c7a480eb09321a5c324815703fa145c2b88bc11f4a1d8c406815307a228041bb874d0fc611643f0480d8e1e082438847638ff21c343f987f708b2132e0a98a0082af0d1c034862f0222046430585150ba623bc28980050c120e241108697093203847a480eb05de033c0eb8023059a0c4c0ee83fb0006143c30084cb0402357c28b83e5066615c431683a90bd2279c0ab870d127e1f5403888c48ae31c5c0a9857082af000c287833303ae2f043b18209101a1c3c40287d702ae202a3b1c0030a1e0ccc388881f0fb2205c40e815780e20ce40ab469790a2204441287fd04122f02265c02305de0b3418988ef068e140c1e380030a1e081c1f083dd012a14fc19889a3024e3e2c2ff8f55099602842ca86490d2e3d643fb46979efe0fa44e28a24844301a407081190c12182c088862f027608822eecaff0ade2bf228bc5a90c59088628a85d300460bbc16683130126001409280cf13e602840578221148a01f2265c0030a1e0cd442088331f4e215a110c09303ba001428a85d311de0d1c1e3800300be0f641d0807d0c5a07d42ca85e91eaa192411087070f621ebc3d981531efd088632482211f263cb429482b707eb0d3c0b98d00856f2b4400e8afc84431c4c40287c3102e1fc40a982208233145403485d3004618bc07082ef0a26046414b8f49019e0adc1fa8f990c290fd627f8517000a144c26583dd01220e141fa81208997000c00284cb00be049418481d500f9132e27f8517000a01f40ea8309024a048c1ce83f5815e0fd215bc0e1052e3d24034862f05de001452282c9062607f403e42978a2a144c07d88608233145403485d30046044431785c101c20bbc1a385030006143c0028601052e05bc15b85dd148a06d401d805d07c214fc3b185ff029e165408c886710e2212442a883b0c92132c34b46f980861c52243c16f0a1e14fc391898d090e1c522eec60101c201a431781110a2a174c14b82b70bba0f84377c0051382000c03188688087282402187088bbb1804070851500d2174c011862f02220a5c15b834700060014031858108b6140c0b7850f0a7e17fc2ee8183899a165415c86230dde366c0b7850f0a7e000c19883e505de0d1c05084fb01d63d24033809300ee0c4c1148f550a9a1f2c3e387c303061eea08cc4cd0572188c37c866f0a06046405085dd81d2033a15bc16f00460d1c28183c70006143c00283d907ba14fc2ff8595056e133c02d82a708b6160432284cd091a1bdc37c86f10c9a19bc179803d1c7a023405080e90b910bce3e585dd0f8d0ade0b7850f0a7e0bbc0028a45036a01f43b1803b1e9203ac03586b110e2215441d88150fd6157417942978a26001415b86130712145403485d30046044431785c101c20bbc1a38503000618044e983d907ba0f2403e8f49019e03ac14d81dd13ee016c0fd8b47052d27de1a383c7036a116c153814f0b02191426689f70f961f1c3e1869789ae1a5a4fbc90d007a27dc4bf4581836a160442a49f7807a045c336864d01120edc2a6885093a7000c0028a4d00c625664ac87239f461c8a4d1c34707c21d9c7738568856f04440018005056e0f841ec89a29383000c002805d12b1268e02e88ff92b223ce001800500ba21a60da88691f461f4a434c1b51f46152c3e7483f8e1200a439542b78a2a01a42e980230222170415b83dd10521ed43d887ab0f5a1ea43a8864909ae132c0a78696905308040c34767868e024c0488187036a15a215bc34701c20bbc034862f0792001403e8f4901d603841a382ef00d218bc1e482b68d8b02340f881e30fcd17763e184d70d89116e3a9876712190f2600181d503ae29140fa85dd0ad10ade28a80690ba6008c08880e105de0d1c28183c700060014300807d1e92033c07480a107920c4c0ee8297031607ec29185e913ce3b8c15381530ae2) (q (ReplayFast.packedGroup 6 0x145428785bb131e25d408c84cf0046093c0d18997030a179c431883710a21d1c374802d079616fc1ab499788ba119c41941a3868e219441c8749190a00b457e4185834620bc3fa87c715ca05740c241a3849e179c37486d90b7e0c3418083cd0296068c2ad81d50fb61f8c397802d06ad25d6011824f0e521eb43ce87b70f6a32c41e681eb08d625d40d1498f80d2038423a84e90a1125d618683010ab615740ea879e8e5b3c1c2e4872d12130c9c579472d9e0e344c6fe8cb28dab1d1c395854d0e9515a652e807314cd127e00180cf04ca02e43b38307061a06cc011824f060201a407085150a1e001428983470e5a127c2ca85b70b7613a4284814913be11d423085410b0e3d5430486430712156c2b583a300ee017c1b482a70ad2211c36a8840893f0384183872d1b8a000c067826501721d9c18681b30046093c03485150a1e144c300862d1f0a3d24284846108ae29944ba85870a4615041b3849f08ea263c426c7ff0eae200448487f7098e21324c7c3070c5a0c340d9826b13de1d947848c41131b06a43ce47658046093c3b2885f10ba13342cc812e92eb000c05c85130ad63c1c03b88cd13de25742e4889308ea23ce6ad8e6d0e8123363de87fd0a9a2002396c0cf04921cb2455c7f50faa1e8c3fe855d16e11cb603480e10046033c09f8509114e000c13280b90ece0c1c18681b30602145428780050a2604ec0e9864309f215ac2db85870a820d9c04e887b0746010c39686708ecf099c067472d965a22ac5fb8b4a8afb15ec2be471b96e213cc64a817719a11be617f88cc8d8b06a45ab46558a9e20f2021c6f900861f12261c8530a4e214222fc86510a61ffc64288d31781088e5b88d1319a1055e17584c282330444437852910710446293852b106d01a61a380e10006001417780690b8218bc08881190b9a055c22f8f490186118438d8f070d8a088c03e81d5148a0c24092812300be02841ec839d0c3e1edc3948cb1010b098c042461f8b9213cc2ee83b515962bf40ba8ab68bbb2c1c30f8acc89e72afc58b8ad284473c1c1a383c70a2a000c28780050a260f841ee8091012601dc1988385024a266c16282cd1eaa16dc3b3822303de19542ee893f13e20ed4279471b8a1e305c38d83e1040237fa38dc00500f91b161a380050e3601f40ea83090d8a0284091471b8122024c4cd86be88bf038409d845e8d7f3c1c001850f01060f841ee888f06621eb432d87c68cab00b46d588390997149c77942238e861cec111872a88bf055c0708297059a03ec07c8da701d6044403481190b9a283c31785c105de0d1c28183c70006143c30081d701861184189872d03fa3e940fd83e51e0e0db419a8655084e028436288c508be1d0c3a486ff0e8a1cf422e84ca88bf283c0a8871b10ca211c435845f09ae1afa38dc25f08d6021406e85270cc61c7c3f3864d1bb91b16429873f10a21eb4130852701091956001850f066a144c3008595084231f40da803b0d8a1cfc38b86550f591b167838a0f118a1b1439087150e361c7c38e870d0dfe11ac26b8527131e1afa362c6550e861d243a3872f04c2157436a465584be009c36286550c9619841ac80df08be2192462c7b70e0e1ca43d587b308d6132a396c15701c20a5c16682ef00d211841898da70232173428185150006143c39680951ba2046c1d0862d04562392396c15701c20a5c16682ef00d211841898119018603e407d80eb0b9a044431785c10c02049c0508513000a0e241a381d7141e000c287862d0b2a22e40c188690a46081c1f083311962344c4dc817502fa1cb44cb873e91730f640c683a890d32ce40c1472d92022194429884710d6117c500418380060014396415780d204642e681110c5e038400281570306351c7598267182e2dcc03e8f490b731bbc1e4c00510d1060e0c181b50792060c0ab8119046e044403480e1068e16e41ec839b0186062c2b484cf0b921b0445c8d79167a2a8c73f87c2917301a40ab81830222170400280eb13ee21a6304860b021116e62e6862f05de0f1c00282490b72075403e8f490536042430488fe8b73030c0c5850f00060cd40ee8309040e075c03386ef0c1218b42d9842106d2211c38a87ab0e7a009c7af43698316010c1b488930b721d363a987bd01461caa2dcc513000a0e143b1897f0a9e0ddc42843c9868e0db41e440438df2010c3a943c98306055c03481110c5e0f2479785df0c12062c1a383a911e61c543d5832110550f260ab80690232173407083470a06000c1e484230b72099411880c310ed16e600180c10186062c2fa87070f521e8c394802913dd0f2603481190b9a038428185150006143c1e488e5018602e21e4c5950306055c088806902321734507862f01c20bbc1a38503078e000c30082650186062c2dc874d062608ac10380a1017616cc1e482a708b616042e48ed5099a123437882f28e9b145428786250452397a2dcc1b50307055c03481190b9a044431780e105de0d1c2818003000a180401d805b00ba29141ec8d470742360c1248f49018603ac6d3818b05e2060c2ca806b0b723df405d85b30d6221c443988550fd61ee42938f8e8b7314542878f0d11c9060e0c580eb007636b471b84231e1a17d43db87b90f461664035415780d204642e681110c5e170407082ef068e140c28a80030a1e001430083e107ba) (ReplayFast.packedGroup 6 0x48c09089f3057e1c64333c0511f3618522f2c25b08ae037433286eb0cce2f6c2f287af0a46224a333c2110a1e14542dd885d0f6e3d9424788928cbf096c22b818703162dcc18482010a46048c47980dd010a197c6d0885d0ede1c843e884c71c79141e28a8509120e1ba42e980c308ae11d428385bf8a1e061c0c582030a75141e2e085150006143c2a0850710721ea42df88930b92028c3af812313e638ec4a589c08a0f084428a850f0a0e00b444989ef0b7e028c2db89f30edd141e3db87b10f5a0ce426b84390d761acc33386e10a0e3c643a889f30f7116fe12d89ef01be165433286eb06b10b4e070851501ce268c0348509120e1ba42e980c30b82115c2df86ef08ea0b4c3ff87330fe2098c1d380df0cca1bac2f285230a5635721d3c02d00521e8c414870c85a701a44d1850908ea038428a80e7120e1ba42e980c30b82115c2878f7d04563c6c11880db13520a941638595030e15041d38a0f0daa0b4c3e8886f0a9a21ca169c15106b2098c37586ed0cca037c4ae892f005a260440b82d31d0d1bbe2f087f68b7f0384032851501ce268c0348509120e1ba42e980c30b820ff42f087ff0e6616fc0c58523010a061c7a3830902461d5a2dfc0e701c2268c0348509120e1ba42f082ef0a2a174c06187330902143c2dd87a30dde123c78381a10b7d1bbe03289a30a2a000c287851306da224c19a8f470eae048c09089f3057e0e7c46446e988fe3d4a32bc8770462062c1a887f10fee1e8c399896d1882224c7b88175080610246b54351831608c4001850f066627bc4a188d306a220c44c787ae86a331047848b4106a21ea22f3c62f0499127e317849e8bc314542878231045618942da45838e4a1cac01e86fe8ac7054c0a886fe893f2534067406581c204ec032432b859a0a5a0a5c00503fa07cc03e4117800a144c0e8832a80cb0d1c6d380eb00d2268c28480e701c21454001850f0c020bbc032847f08fa11e407280c30666254c13789b90a8216ec07c82970bea0b343d287b70f461ebc3d383130c8e26240ee81f680cb0384177806901ce033c126862f00ca045c1d385230296028406d8582885321cc035876e874f01a42bf414b80d2039c4d180e105de033c12685c10c5e17340328117074e075c1a38509029610a4432849f0902321420f8c35039a2e1224fc0e1019e039c177824d0b9a01a44d1862f00ca045c1d381d70b2a142428a850f08ea16d42b1860b030510a62ca85c100d2268c28484570a2a143c2f080850dc21d0c39f86b309ae10d421c83390e7611d42da87410c120fa43a243a79dc6160a0a5c7e9010a1cba08bc06501ce229c03489a30006045c771822d04620b141638877137a0e8c47a809f11fd045e07080cf01ce0bbc12685cd00ca18bc0eb88a7068e01a44d185090a2a000c2878595022e12042da83c90c12182c166822b014235f41d381b5066a21a429e836c822f0bbc12685cd0a12000c00285b313be107c6fc80db1efa027443d83a50ddd019607380e105de033c126862f03ae1734453834700d2268c28485150006143c00281170b2a16ec4ef841f0b6e189423a83a307923964189887f0a76062c0a580650852085c455442983162f044be88ed0f5901960c58d1300ca2af20a5c50f0a76062c44987290f6e32c4367411781ce038417780cf049a18bc0eb85cd0b82229c1a38da700d2268c28484570006045c23a80bf029610a422f884b0fc2216c5e0855d10c6086410d8c0688bf075c22f88530e7e1f7c2cd80a710c607345c3445f97823ed4469845f10c6101410c8c0688bf0efc1da86f3174510a650787f90ffe1ccc3fb87f50ffa098c0a884d7079a195c3ab80fb0ff60bc625d8ae8829737cc0018475017e075c1b78f2906ce179a08bc0e10006045c05c8297023a18b208bc0e1019e039c177824d0b9a18bc45383470a1e117c4a8853b0316045c1ab85c90222127a08bc0e1019e039c177824d0b9a143c4a8853b0316000c6d3806913461424240842906620d1c453862f08be075c2e080eb08ae027404c81fd00a200ec1e482f112ba098408885e5093e1b8c3748ae51b421b6408b887102961faa4a8c0e712a2143c07080cf01ce0bbc12685cd00d218bc2a0857e93a723cc7a3873293830cc421449b9868e1454001850f019e3c4423f847901ca0ccc4a9826f0a8216ec2fa87b10f461ea43d687510f5e0ce405488d316b1268e27480e0830b04fc28440e7830a01a407084e901ce14224cbc9570777172438383bb0e51263e0168f2d13061cca4abc50f0a8227bc3ff87a30fe21fbc360852b051e2aa24a1cd2b0d5a1ea22f3c5bf0bce27bc38cc7410f5e009c38c4863987e354c3b3c21719ad179e4b68f650e521edc3cf80a70b36072461f45bf88ea1e8c3ea87f71e1225b40e48a92893f0d0c57e89ed127d0d5e28785410e521e8c3d48cb10e0e00a44f641858ece06120d1c813101e201c3238a011011061603480230a1e0c340c285870a82127c18380e10a2a13a4284847503460a5c31689570b75068e18389430245061624f8307061a06cc011830100d2038428a8513030a18b414b84e91b8a048c09281490a12033c30a80a11b6e00ec230894308ae3ad423a841d1b6209942598e5107fa0c141c580510e5a1c1c394879d0f461ea40f48730830b1d9c4ab80231e0e1654183830d0366)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c16486f9036607cc2b58342804f081c1848303036a008c03280c50a260014273846f0a120f641c283df0c02172c51883430bfa16542b5863106ca288429c8eb7093e3d740758eaf1da235cc093804315c215a401386b0840f06d4011811100ca144c00284e708de14241ec838507be145428785cb05de28c41a185fd062615ac51086251dfa3d742de813b0832048402182070ad105660da8b250d8a05645b442078046019427380c5030e06d4289800508de14241ec838507be172c1778a310bfa0c4c1b2862505d5044603280c50a260014273846f0a120f641c283df0006143c103802311de120402f81110462036c4c385ad00860cd42e581870ad20bae24f895d0e460baa088c003000a0194273846f0a120f6410380230a26120402f80c5070a102c088863509a1102e0118065081628c2240c6f9036a21e47be814b09020522103c20700ca139c237850907b2000c00285b900be1be443c814b029116e61038065018a144c00284e708de14241ec83850a2a143c17784d1046216e42da81b91b3a31f22dcc1b500ca139c237850907b2081c2898005070a031408882ef09a2048402182310c5e1454001850f0b6618241fc83350bc23a641368361093e0d442b48719014a1d44013870089a3019428a80030a263b2c28381b918fa28bc30a411180ca0314289800509ce11bc28483d9070a14540018f4900fa051408889a91dc63b2c28381b915e10c2e2d980ba840f081c18544c98a2615ac26487e88617019400284e708de14241ec83df0006036c43c805f130e16e2103c06509ce11bc28483df040e0f642408a2f052e23fa103c0a1027a01940628513000a139c237850907b20e141ef8595044e08a47688313090206d41038f5d06b60d840c5849f09a216143f287210e0e0c2c38f45858fa21e7418587ce89a3211c422830b0f55127e0da872b0e7a1f9437f4207836a04ec03280c50a260014273846f0a120f641c283df0b8218bc0eb82070316148c4f0849f01f61324042873f0e561d1439e86ff00820ddc4bf44c9836a214c3e8886f108e1c84020855d0d89127e075860100860f24214808500d5120608d88f4886f158c001800500be144c1c282ad090210dc3f287210dfe1c7438b846b140110de3e8872b086e1c22240c8470e7a1c5421bc0271201102e00185ad11de0a5c05d43c191e6274c3ab4351912608843ce43438b96190a175c0270e290ab646287ac80d71d2c035872482230bac0ea40e781920192070c003000a0f7402d83a880d317d41a887a280cb000c28780e100d2039c4d18509055a019423f847b08ee033c1a1833305ce09342f785eb0cad019608880691346142407380e10c5e253403280e5019d019607080e7022218bc4a68069134614241e08f1100c90f0607080e7022218bc4a680691346142428a850f0816189411583c10b75102e28a850f078216d2032c0e101ce0444317894d055a019403489a30a1226e409189f3057e08c41a180e101ce0444317894d055a019403489a30a12145428785130c2a3d2425980cf1372045c182847912a6048402c85410bea161c4ae43c188f2033a156c11100d2268c28480e701c214544da849e822301a44d1850908ae039c07085150c02241c2e0811107ce3cbc2ef83f7136a2cd42088db7081e11dc75a82310c12184c16982ad10ca1ffc642835991a60f0469c42ad84620d6443387f9103e3c6415685990dc61bc431184c9074621021acc26304620d6420587f1074e24fc06f890f086d102e2cc883b10aa0ce446983c1984632721acc3590dc21b8c35986f1086e10d449f84eb09ae09ac311885485a708c43a187490e661cec3a5873f0b320ce44698d3882230d1c07080e7134601a428489070b82019422b851505de3d2437485d301860b4c0508481081611d420f83c10222134441c4111810a148c0c5857f022232c21e0c06501c20bbc28a80e7134601a428489070dd2174c06182d30a0e1204205841f08ea02847a485c108ae144c30a84b306ea0f04131808501ba148c332818b0dd6179441d87a91e3204443f88ee30b09179629185250a561ed43dc85851e323b8c3d143c18142019c43285e501ba19746cd883910a632141e584d70781179612f85bf0f6d141e001829d057e0aec05c44d1800612ec49e80b88977028416680b7062604943ff81dd011e00ec398872088170284070851501ce268c0348509120e1ba42e980c30b82115c001850f10ee16542da8609091e21ac42e84bb10ca13441f4840a891f098c48a835889030284070851501ce268c0348509120e1ba42e980c30b82115c001850f0e86120423a88770e8216542da86090e8a13441f484bb081710d420586af0d6912060618509090226f420f85bf0e761d2428785410e5214ac76e8f931e5a123c399822d1b5a3b8c16385850da9123e4f68219069e358a169c0e10a2a039c4d180690a12241c37485d30186143c16985070e92123c240873b0b7e150439488930a56073c356821704363cb44ef8cd2839f073c360448f8e92084428a850f08ea1d042dd859b10c6123c60b8df30e5e1d1c2ae873e891f1d2423a87410b36084428785150b761ca47b2848f13de300c4c1817719a5141e07380691346142403280e1120e170437485150ba6030c283865f0422143c2dd80050a2627bc2f288f3014e) (ReplayFast.packedGroup 6 0x1d820f6c06509ce00a40ad89fd004e06dc07385150a1e0014289861505de3d240f681f90b6a257c0dc820787b60e120fcc471068614242b3865083db143c29f81110b962352087c50f03ca14ec087818b04f10796287802308e227342ff415b80ca07940ad802701ce143c0888023030e14fc2e58f2083cb000c05c8029004e0194273800503ca11b428483db13423d242268f6100f907961e0800301720884046415b805201942738005060605240ad81f900f9056e014806509ce0c0c0a4802701ce044423885090c620d0a087c50f0b7e15044498356811b06d40468029004e000c073806509ce143c3df87c30e121d4c41f825508d20f540ad81b70f3a07b408780a11d96384c23680430a120f6c088853f05e9043e3ce87c30a1e08c40f280a50f9216b42a087d10a56043a0f2ca87151a1e6c544415b800602e43a687bd151a08240cc408d8052009c073806509ce1cd40f2873b0dfe0f543928563007a056c0db87290b92094c04641b7800609b42df81871dc6036c2d68eca82b71bfc392803d03d2067439d83d50006158c05c8733040e172439481b7030e0c041838023029237143a480670e6e191c044864d02b506de18481f51b8a0dc2014c0270006039c07581b70046070c05c80290e6a1bfc392873304a20ac412d819d03d200f410385c90e5209740c381f50e8e0c24397864905ae1b341e085170da9096e01481e5836a1caa014c027036e070c03280e70052019427384710a120f1c01180eb004e145428780050c02172c1778a3106860f242fe85950ab60d142de8523140a15dc74c8b73030e181c20a87530fa607741d482f88387019423884e7081608c42d68eaf0b960d1422a402989ce11c428483c70046158c01487f10fda1d5c38683a704aa00f4046c9b7011900a601180eb038600a43af803d0e2500a627384710a12067402183db04b6000c05c83c70ac6117c23481e500520da42e58a9683cb0abc07587010e3e1c5c051864909322034080871d0982134c6d4811483870abc12d80030172079422f8207005a00a43838701030e028c0ee81c2840f0da452b821714a50796157825b100a1d7c38980a303d2070e4e58499165e08fc36641b7804e000c07381c303ca0ad42df818b04060c1c1368523036e02e4175820710721cec402875f0e261fc401e80a309321204597420781ce009c0e181e5056a16fc136818b0a46080c18381b705d60f443a487210ede081c3ff81e91c210f4607380270006180407581c303ca0ad42df824f04da062c2918203060e06dc175845f01720f4424f85830e660f2403585990e95127e01487010e1a028c24c84811de9126659881a717f51206121808488bf1cd438787590fda028c2b243d187320da423386470ac60d4437f872507aa02321cccab1034e29621b4cab3034e296a1a8c243116d0bae00180b90fa21f0c3a687bd0e5620fc5448a8d04321b3a15ac5630f6e1e943d487290e0e1d44323826300520f5404681b50f39023615a81e9007a023452c876b14b50796013850f02de17242a08c2b03ca081c295875f0e2600f40da87c2840f1c843b7803d036a1f420f2c0270a1e05bc2a085c91856039c55e81a703ca06d43df41e5804e143c0b785410b9205a456841c3804e039c088c50f0a76062c0da81110f521ca43ce870719621d44014803d14c104460da850f0a76172426786c11856160c08c8ad1035a1f443e187cf0f7e0f4c1218ef301e306b46c6402781e204ec09e80030222019406281c30172081c0138513000a139c237850907b20e141ef85150a1e06d402181e50ad60f2432185b70ce21134229845f165a109c5e0884a83cb070c03284e708de14241ec8207036a010c078813b027a03ac0018111018a02e424083df004e283c28a850f0c02075c0e9862f0dfa07d427c8351055a16dc4668a350e9903c60e18481040e0194273846f0a120f7c0138a0f02220314289800507b20e141e3834901ce1454287860101e2371430a82ef1e92019c03e8dc70c5a010c34685950b7625fc4308763089a105417589070ab6045c1cc8313145a093c40389290fe503c600180b909ce11bc28483d907be14542878309060e061c75981b500860d443a680f1058216dc4668a3512b903c659e81b5000602e41b487630ec203c440c41c38902081c28a851303ca049475c81c283cb01940628111040e126c24084e708de14241ef80270ac6144c00283d9070a039c30080eb027a04ec19580f9052e049c05081b50c5a1654210870303ca15ac0e981f503ba127c1e887e50b09079650785630a2600141c2864303ae114c26484990d2e07941e88571140211ac39a873309ee1cda24dc0031d7602fc19581268903081c013811100ca0314289800509ce11bc28483d9070a1454001850f0c1216dc24080fb03723aea240c1b50a2600141c280030a1e010c05c8481066a0f041108b3716660e3c3e2448187e637021ccc5630e421bfc38b871508d6134c36342eb90a20ddc42241e583ca07c438542078006001403284e708de14241ec805f00ba0b2401d8027022203142b183df01ce145428785130c021be40d981dd029607cc0a4856b01d6046c07d80f9052e190c1e885711c6e113422988e509320c742698377097a0e6424d86bd0d49009e289800500ca139c237850907b20f7c001802700ba)) (q (ReplayFast.packedGroup 6 0xe8a049cf4900b3019427380030a1e001428980590a0611bc49d80e70c120e241d18065004e0164049846f011e039c08780030a1e11c4002815b0a76150457d85bf00c60c1c08f415b8a26001407386090712182c032805908e611bc27380030a1e140c49d847108da115c300818b02b61edc3d487ad0e521ebc3d387ab0f66191c0a8831f06ee28041478d2c82b7019402c846f0126009c04780e7021e10fc1a2847108da17d416388f5023f04ec091410f85de11cc2368003017602fc08f8313044e28ba073c09300ca139c02c843f08e611b401385150006001428980e701760a5c087866681cf019402c846d0a2a11c428785b508e611bc21f83450462039c2df854100d1039e032805908da1454238850f0b6a08c40ad847308de139c177843f0006140c49d8457004e01dc0738601060e093c13c818b0a4604ec091829d07822134135876518822d6410c818282b7009c049808f0366019402c80270a2600142818589070a139c21f8515057a185409d84b282970b2c4ca4093804e144c03284e700b20bbc03b844303b2190a02cc513000a009c03284e70a120f741c2800307c2143c19880770ca20d14048809307c614541778343120e14ec0c580c5089a04ec259805900d627f430a82c706262654316859512ea06e41118ae51b560dc2035c18b0006143c1988515017223944d0806880b3000c013806509ce14241f0850f07ba0cc428a8125058a126c16685b7084500b61f0850f07c614ec0c583dd0daa2574391892f0d7e00b4279855d108900a6002831305360cac084402780ca0314013806509ce00a403582c50296016401184710386142417783431e9218c4189414b858a02dc09182310b660a5a02cc2ef0006143c013833300d6068c0c583bb00520b14073806509ce14540a5843f1d5e0fe42848345024a0524304815b1e3e190c0bc86510ace0f9402c895d02321e6c554414b8006143c013833300d6068c0c583bb00ca139c0028513029614240db834508aa18bc0dc83db03420e1430f882e8373046415b41a180ca139c284802703160eec07380050a260f6c1c2834508aa22443178ad10c3e068413a41b78006143c199806509ce14240ad818b01ce001428987a90f5e22ec0dc83db070a1eac1a287ad063e11545778aed0c5e0ed457a415b83161b0457187a9068a380a0a5c0030a1e009c199806b0346062c1dd82110a2a056c2da860902963a7c55941a38a1e25044aa414b82b6115c281802900d60b1410880270ac6039c03284e7000a144c300818b036e08ac18981cf03da15fc3178345022e0e240bc8149074603ac08d81a302962b24566868f13562b2a0f6c1190371073e55e80610f36298408d8aa88373062c39487a50f6e32c413181b8836f062c22b850300ca10b4287830d049e14bc2c381b70e521e943db8cb103730d4456841b7912604645798e291619056e281802900d60b1401380651dc628bc116887904da25042c3844112ba1c8c2e481190e5a2c4457984011619052e1218175138e0ab2090cb1d163e090c594406b8052009c03285150a1e01ac166812102963abc7dc815788e2172c1a28e98829700a403582cd0c5a019400285130052048407d838909ce01ac49c846d05de03e407582cd004e039c30085950b52052c09381b501423b440c688b90e060d1422a813b0b8218bc0eb8869068a06d42878541086e023419086471071052e07582cd0006158c00286010236055c02f83db1a8e283c1a2818b04f20c4c0ee85710296172444986c10c3e046431781cf16262b420abc5630a1e2bec0d981f3141e14ec0ee81fb029617244498119039e2b442f887ec82971e943d181f70f4d0486177806b00520b34316806509ce01ac01482cd024a27cc34d802702920d14236810f01ce00142ca84190b5211542e0862f0242055c03e4121859a04944f9869b0142143c13c8541011a172436081210e6a1cdc1048732824327cc0508901107211a425d408d8e5206e43db406b8052009c03284e70a2a143c14b806b08da142404685b700460bbc7a483430b9618c42fe81871409043e17085070f21023603284e708da142414b85150006143c289808d021e18541778506821f11b40db408d80ca11b428a80030a1e144c0908791085618542fc833080d7000c03285150a1e02fc2de81230f220c2418381871462265a014c0270006039c03284e70a2a143c00280290076017402d806b0172052c0ad85bd011a07fc1ed81b314761424183847116e61502046c3c1000602e408781dd03f602320adc0650a2a143c236850907420f6c3bc85b700462dcc2e5853f0bf9052e00280030052016c03284e705961be40d9814b07920522046c50f0a7e000c05c83c111261ca43d287b50f521c1c45d825507a63b6a035c005000600a402d802700d6185c4778cad1c6e0c2c06d406b940e00ec03284e70a2618040ad80eb03860bbc046887903223b8c06d856b0b2a0284483806b085217040dcc46b091d044628a80030a1e04420adc08d1e91044605d85b5046102360a588788053009c03284e70a2a000c28785130052056c4fe808d04623b2c2368509022218540dbc3f30372108c1cd83308223056c517808d8052056c0138003036e02340ce80e70a1e001428981ed11de16cc0888541066602ec06d8a3b008608841c28a2d1416) (ReplayFast.packedGroup 6 0x2c9c58d8789163107fe0018005057e1e4414e81250602017c41183e30a1211b434c41b7800a020400180630136047c0218120812705e4036802700ca09e41ee83d907b60b8c1a1829d1a8e06dc1848307031101b600280270102019428981ff00da0e241358f7707ba047c5cb8093178d01b60ff806d068a0014013808100ca0234113811f07ba0a5e0bc82798a1209ae23980ca84bb1f543fa80750ef5089e0498b9683ff0014013808103fe0b8c14e41ff809e000c0028309057e018c0ac80970085056e6b68c870f123342036c04f004e07fc18482bf02b601b20ffc06508de009c027829d06020c0c41181ff044e097419488c708461114340425d804e013c03680af0195089e00280270102013c00180c1024a056c69b805e83ff11bc0028081085a144c091806d07b2276c70a85090712368c0ff809d023d07fe5cb8be3198e2f92036c0050102000c0318a19023e010c592404f80ca01b402781f988de0f840a5417781020272052c77d101201d43eb408d97823eec3ef404f809e2dcc0468226809f06d4036817703fe0244032850f009e1504238805382f21422027c1b500da05dc0ff80910006014c2878331009e01940fc87510f521eac12e84e50a1211b4238847301761ebc08c8729014a0c7c617425d836a01b40bb81ff012207f42c341f983fe06d40368091009e014c032800309ca14242368473017609720bbc003036a01b4029850f0662009c289826b06de05dc113853f068a15ac13a87db0fce1e7c79685291f260fd40fc4275839a1c6c3d680750ee509ae01380ee84bb224c47a83c082ef000c029850f066207f4289836f013a19f41a2856b0da206e43ed87df1366089c3cf853f00b205dc44842278a1e062c5b980230a7506e61a28079037207cc1a781c9175d07ce0e48bb0837320dc2ae882e80f30724538406d804e00140f981bd00f20194036846f08e6143c2818471037215041dd822704b622b408c425b838e29f2113c06500da11cc23781b90776143c238854115a20464032806d08de143c23881b90a82140c45641f380ca01b4237847308e2009c287800503e606e42a083bb044e2b4208cc119196107ce032806d08de11c40138005037207cc113c1fb00f607fa0f9c06500da11cc23781b908e2009c002822700f607cc032806d08e6009c08380ca844f143c2a083bb000a01e4111c01914f907fe176819083f71f6c3f4852b0f3d06e623784710a1e062c5b9853b011b0c1c573406d811a2bec16581b900d907de0e48b9a836707245dd406d811a01b41658afb036601942728b731e0e1be41a141b3861a06ca036c02700da07ec0c482671e6501b60fb806d004e02520fcc1d900b107de0468afb004e001428986f900f606442b541d980322b42036c08d05962bec0da803b0e0e3c2c3da83d703e2009c3b9879f00da022432986730c1618243d387b309aa03cc4bd41c3976e07245f3408d836a000c00281790a1202341ed887f06810256002807b03ae1c6c04a8fbd00b229bc0ba8a70811b05e4284802700ca001428986f9011a056c03d81910ad60d0c289856b1a8e062c016408d836a05e437c8509078e00ec01380650006001402e82c90366077418681fb03e6070c1a18df915c2001403c85150a1e3c1c2db808d03b207e40fb88470fe6149c0f641f9941e1e4c437871f0ffa21c40a682db04c202241598f9483ef145428785b712c207b4293854b10e507b65e28ba504322fa2046c5150a1e16dc17d808d039a07663f387eb0a961f72046cf070119070e00281b50006017416481b9836607cc36b415b80ca11bc0ad402d805a06de783800500f202540c1879f0f6a15743d641a192760e920c1c11900b105e6272806482b701940abc3d90297139428441498a1e14ec0c5835707761b0408c85ed13de2c4455e8ad104be1fc43ff8e2508d20d4208fc2fb0f0e1c5c03687de821f29cc540828f1481039e5c58a6d02e62e2204ac2fb039a1f7a049cbed0f122e9a046c7f5098613bc668406b977229fa02ccfbd14f900b6287853f005a04645b88cd0805b143c29f800500f21dcc383879f19623e02014c027000a182c304810a804f01ac0da802700ca139c02c806b01320f741f083450a0600a47a484ad01f61154062813d0c5e2c3c1e48157005901ae02c8029004e01942738003000a023428483dd00d6018c07d8f4880d70194273805900d61be40a4406b804e013c032808d09ce009c28483e1068a00a425680c507c60f74287815711ea14ec035408d8052016400180050a06023407d82a3011a0194001850f08de11b419988a701cd0236032850300b2009c27389e48053024c02c802700ca139c28a851300520a5c30a82ef018a2c3c046850907c20f742e1834506862934016c02d0d050236013805905de2c3c03284e70a26110c321836f0ad500a628980050712024c013806509ce000c28783c900520f74028850912722664237833280530164013836f01260f241958059004e0bbc5878065018a182c28984e70006143c2b5890706861704221850907c20cc4014814b024e02843168595012a080404681190305025602c8097004d00a603284e705de009c02c8b0f0a2615ac1a1850f120e110c28483e10a76114c04983c9065603143058095009e00a40c5862d06e2165435f8975037236ac11140e78a06))) (q (q (ReplayFast.packedGroup 6 0x1ec0e9811f02b60fcc25686091f4207dc0738fbd021e29ba0fbc7a50f521dcc3db87ad0f721c1c16b84670c8e13d45ea415b8a2a00141fc810b015e07fa031c50f0a2a00f4032813308e60d140a48179018e142450282350c5e115418382ff01d2105c0028607054a013c013800305820a6c15f80c107e6056c1a28003000a038403181f50086121c57041f58232283c50283c70ab61a8c03381f503d307a41298261102507d63d287a90ee61edc3d987ad08ce053416c84250ba907a67aa84cf03d2367c0fc81f513f6250c11f82411a4107d63df815d0fd907a64e28a2682930524189863500790526099803d00ca11cc1a280270a2a000c28780050a260c04127802301c618bc272850908aa0524215862d07e60cc430a83a11df20a720a4c0050c0e00f42ad804f004e14541fc8eaf02460a74304814902b70f8c1ed856703fd0526001850f066615044ab8943078e001450781191eaa03844ae80631126133c5d48575132628a459e86df05520a1c743413382b6031e01e863500ca000c0a480c7017e01942368149007a009c0028513018e07a4211860707e607d41268307089214240fb856b0266372c1ee807a83ef019411780c7068a143c2a08027000a0f8c1dd807b15ee372c08f8a7d14de29c45408a7715060d342eb4133809e019411783c70292028401e83450a1e15042ad80270a2a144c1f281191eaa18b4351861500ce0a74075895d099e15d4369867303f207dc3fa877b09b604ca0fbc9ed03ee1ab20fcc8af197507de0ae82190b0a1caa0fac62f007907a603283450a2a143c20b85d11c9e01920a4c065045e000c28780c703d211b421584270662112428483dd07b605220f4c065018e00f41a2850f045e15040f487a30f6e1ca43d780a70b3607b660d801d186d07a603280c7068a224c2fa83c11d5e048c18385e6807b01947a7803c83cb086c3b341df800a144c1c241b380ca1744774415b804e032a052c1cd03922c72049c1f5030e0c040ea408d838e325201ec027007a01b6176878c807b013c0138005010201b40758093011a056c3dd87770fbe1f5c385814d05b2136c1e781e9026e19dc339864d011200f43aa80cb014a1f5415782511d1a27744ec821913ad056e049806d004e013c0ad827b000a02040d981ea82b7001404081eb03be040c0ad80a50195056e3f781930f7902961628924811b024c03688a7000a009c040804f00ca0294085810302f2120c04d8345011a07940ad81ea83cb026c3eb87d904121f5477182c5045a09b44a080230f3e25a40c1415b81360d140ef815b054626cc1be8bb282cb07245e7415b8f7e064c40140a5804e01b404980eb05320294127802302b607940b241b3836600140408d851f75056e13d8005004e0204049815b03d6066a0adc0a50046024c00280270102013c0ef87bb0eee1f7c3eb815b0fd23a9415784db0c8e09cc2b9872e83bf3eec10c81b282cb00140138081009e1f543fa877b0fda1ef43ff81eb029a0b6426d81df0c8e25ec33981a51d190296049806d01d600140138081009e208c14d8201040a02940b281b303d608643fe87f50fda3e1c3d141eb83ee2e9a0d9c1b317d905963dd87770fbe1f5c3ea879f0fce053416c84db04a20abc6f68673026d02965ce8fbb1d4a1f52049c06d114e0014013808100ca047c049808d068a05e404d4093804e029408f806d000a0204049827b0412040c12e82311dc6046c04b40938126066a0adc04f0f7607ac1b787e68127009c052811f00da229c0278065039a0b5c049815b0f0e1dd40ef81ed0ee6059468783b71a0607e41a241ed809e009c3ba811f00ca080414d824f004609cc13687970e4e0974323815108d60abc70b864b11b2182c2e08f190f31056e0e68027014a047c03680050102013c28780750f8e0dbc0ad829b004607b404e818b07c214ea0f6c50f0f5a14f40b284c31a39056e0e6811f04023b8c3d6825d02ca057464a409382b61dfa036c005004e0204049806d06de047a0adc075103501b600280270102013c0f6806d000a009c040804f044e056c15687bb0eee1f7c3eb84db05b20534154828f17162e244ea81370472067c74842ad851e07245c542a382ca05820adc7d903921bd2049c09302b600140138081009e07b65ce8fbb03521eea0adc06d0126056c00280270102013c11381ed05461f1c0c987de8547283c151879310de1f3c40887e7029a136c16c82570552077c7c842a38aba1eec3bb87e90fae0aa40f5814d09b60b6412b820905fa15cc3ea86790e5e08c409b80ad01da1d520f6c8250fb2157440d415b82b60192049c0650126056e0118a308127056c032806d02f2009c08f809b009e143c29d818b0a1e14ec0528119012609740f2c9250195056e0328179004e047c04d8345000a0204027850f05fe0c2418381e5058a0d0c29d8189023239ec00180050a260e14031808d02b607343dd87df077e24320f2c30900ca01b40bc8027023e026c052804f04ba079418383090a1e14ec0c481190125026e23783e10a11024e7df87d91d4a0824651406d800a009c040804f00ca000c287806d012605e404d82e30c160d0c14e8309060e0aec15f806303fe286429d8189023207b40e6892e83db07b40e187d483ff000c002806301020a8a04dc0050102000c0ff806301360a8e08f8043163e) (ReplayFast.packedGroup 6 0x1b4317801f00ce009c0498dcb0c6a09343518efd007a013c02080650a2a143c00283450a7e0f9422a81b30c0e285406580e101d202366eb80af0b7500a600d890c803f019400f802909ca01b60468041009e009c28780050a1201b41ec83dd0a7e01ec04a81d70f3d01b600280f300da0202079c1d702661eea014c01f011a013c01380030a1e001428981790a120f8c1ef83db00f60cc41c281d7024d007e032801f00520f6c0a54029803e010401380650a1e0014272862f0a120f641ee83450a7e01ec0d9811914fa005c5eb401f8ab60104027802700ca000c28780050242045c03d815909ca18bc284809b078e0d1404883310a7e11540ad81b3036e1824014801f0f8a1e14421881901e62cf20dbc03d00ca145428785131cd618520d9c0231e41007e287853f0ab600f402780270a2a144c00f861507f2008c2d98a0f1eaa153c3ba87c70f861f343e8814d09b6119c363415b809e009c30586130e46143c29f80030662145428987c50f5620f44228785105a210c424890d1326192420684db1f2612fc36e834b0c9d056600280270242159c040412180820484029412f85be1692090c04f0a2600142ad802700060f1c097862f0ad618d46e58efd161e074c126805f03ba04d43ba87c70e121f143df84db0ee2048416c8677008604dc0758124826b06a45b7412f800a000c28783df07c615dc1a2833100be04b609681a900b31e743e180591f7a2242093c003000a017c3dd87dd0fca1c2a046c041009e009c03280030a1e001428981bd011a020409784e50ad6142431783df07c60f6c1a2833100be0e14093412f80ca052c0028027037a020404681eb0082013c287812f07b60f641ee853f012a2632097c0030a1e00142898385025e017c1f083e3068a0cc40dc86d0825f07ac0de80030a1e029409a833106ca01e472481c2824f04b402781a9024e1e7453c8173176504b65cf8b6f174229bc1a787c2824f013c0d48bab0f3a2c740b98568811b06f40138065011a139428480938a2615ac1f1811e811b0234027802703521dd403a87c6808305e404981bd024e009c032842d000a144c07780410c0e0e24241812d025e07241f88bb4825f0fc45f2412d800a181c032842d07e224c2046c1cd011902960de81eb026a02940d787c5072a0e5c5e64041825a009c04981bd0a1203bc027812700ca000c002812f0692026c1ec811f00be07ac09a80a50aba1f1c4478041107904d65f18bab02b104be0968027012606f428480ef007a013c0938065085a04d40ad854f025e06f408f807507ba1e120adc065085a009c027803d024e024c284812d026a06f40ad811f07ba19520adc127004e024c0de850901de07ac032803d009e04b421681a9026b0d140de80ef0006143c3ba87c30f8e01d42ae8be317b204d41ee870902922f3c1998a1507fa0fb45f24149869e0d3470741358006143c19887c5071e2f3a096c027012606f428480ef009e049c001850f000a04b409a81491be60f8c1988345023e017c0f581a90f8a1f1c7cf81c9136505260de80ef0f261f3c4288075025d04d60de80ef07b60f743e7811f025f06a40f5412d807a142403280050c0e077c1ed812c812700f403280050a26024c09786070712128c2848135040e1f9a09ac56d0a1200142898385025b0f641a28455025a062a097c06509ca013c04987bb024e009c284812f07ba0f8c099c7dd0a9e1f9a097c0ef0f7604bc1ec87df023e0d140d48ba717460ed45d0412f8e161eec001850f000a017c3ee87e506620d940c540938126049e013862f1b62049c7998fac824f0194272850909e2062a087c1271da20492076c7bd0e56029c3e440c7818e256c2cb87fe80c711b4764403d804e05e4031803d00ca18d4317890b04f203b418686b7031503b64858f330d6e0622031c03d009e009c032860100c608c477181b3014205e4087822d10460bfc15282c5058e18bc51880cb08e602cc28480ed0f161dcc3cb877d0f32118c262859704a6056c09785270f2503b61e3855b0266056c4ae82d9029a04d4129814901da133c2a887ce81db05340f386951d1a0bf436c86730cde03b4293857481db1db4076882482b7159c1ed81b68293053409a876f0fa22174413887303ce131451541358c8a191c43940ed81da04d409884eb00ce064c74d81d30ea904ce0a687bf10261e9440187591016079c323826105aa131c515410f80c606cc013896a81bb11ac06e406382f20194031846f007a013c01380050a2614241ec8f1307be15ac77e862d0e461f1449a884481cf0e5c0df40c78b3a256a031c02700ca031c14b8063061a0c0c063803d0ab6013c01380650a2a143c1e384ff0a0628142bd8631068a17fc08c86a3019618bc0748455082e039c08781330fda1fc4386802b13f504ce15789ed1f2e1f0a087c7a3055e1e72073cf5503d21e943d187a90ee61edc383888104a20b646df4063818e00f42ad804f004e019428a850f026611cc1a2814905fe0a9418381790a120f1c50282350c5e115407480a1082e018c0738119021e056c30481e90f4a1e8c3d487b70f721e9c10484670d0907a608c81e882b70f742878515082e0fe405781f4821f009c002851300f622fa073c06302660524183806508e600f417f81790a1203a41a280c7140a08d43178455009e009c00283e307b6)) (q (ReplayFast.packedGroup 6 0x31145c98c9e85e30b7c00f823317262fd2175c515136a10fc4d380cc85bf007c675801515d5075616f81d485c30f7c28442d78b223bec24e83f885ab0b8c32042cb86ca0cb215bc1cd03922eca15ac449028e0e4a157c50101a50ab653c81c715990aa6207818e85330a6414782951a750a66635829118fd0a5e0d6885684ef0034102424d806a3a3c72d4125824a2d72110c38b00fd04965b58b49039e2962032c44d1d423282000ceb1000201941a285ab1d860d1c2288921069200e4110842d049a3a0c09282771cc63b5c595801314d109de49083451d860884000834708a209342d58039167a3ac40328e83024a0d241ba82771dae0a6213bced7167e0ebc52a4125824a0d1c2168e6317a2006467d424d9c623d2a0bcce0b19e62a42032c0010b5600e40328de1068a0d2401981791dae2df444d8b44844300042a2856b1c4e3902032cde100c9063e24e850880cb0d1c00083450b56248403280391ab22dd463b80fd835a3882059c295052231a2032c4e506b9001e720863f0ad60c0c51d4001800224841a28347000e03f4032818f044202ca0c7c5db08060d240bc81a9016505e676b8b528167007c704846f0a8a065c0de856b07be02ca032c92100ca09dc5bb40fd868a007c18c800707fe15144908e09068e11bc1b983df01fa15aa003c54512420d1c0038e83068a11bc51080b2824b04945c740fd837a0ab2059c5090756137c1c04007868a0d1c23780070d160ad2003c521068a1514003860f070202cc319835c81670d144908bc2807f087c4c24001855e3ac42a28385068a0e04251834708de14241ef86350ad6000431788a71e7a18240e9830d00663bf407e80a1049a032c05989051d6215141c283450702128c1a3846f0a120f7c31a856b03a60c34317824d03ba00cc77e80fd06c2063c30481910c26229c79e88d506b6026c1a482110c0208b42ca82a9056e058c14b8e5502f200fc781810f13210a5e14b8b4882f3228444188971146095c0bc42a9826a006400982a91dae296215bc8e311c2230c47488dd04a605e2158ca73038e2b1a157c34708820aca092c01918ad0006000812505fe0c2415880bf0b4e0abc1a283d9056b18cc28442b3868a0d1c22888c6855f169c2a28eb10702128c1a282af0a110ac618482ff0a8a3ac475a8885068a09dc79282af87be22fa13bc345065209da092c001024a15141a282af0d160ca479242af8002049475a8885068a0d241fe854504ee3c941ef856b037a0c94156c197055306b40d48b4c84ef2f0c1a24001800216aa092c8a7017e03042d388850249016669f805881c30e3c2ac405f8a0609dc07085a900be0d94213851d1da50a8e01b85cf1cb6227214eccdb002a2b6a14cc92b16a10a5e00c8b1a850f06f472d4279885a397213ac0390c0d09b600f850c84d711cc7bb426188e209761ee8f7684831e843cf8008847300d4040422784ce3eb2103c031124d081618c8df08407360402e4201802e30e20ffcc9b002a2b120fcc39f060907de0fb8d4b092e34f20fbc493092a35120fac1ad1b7507a648c853a82cb07a40b28bae83d3071c0e68cf483cf0e3c6e9832307fa0d242a940878bd2174c1748086839f08640d941c38af214f20dbc47512e502ae2f4851b015615041ef836a836705f40b04179829a38aa0adc3030df5056622c82f08267119433540c787fa031a090c6fd0a69043e15c84fa81e70f3c6ee40e188ee3d9a010c3d5004101b600589e680cb164c763405f88ee376a02cc51b11cd014e160860c809f11d44634041862a364201ec4710a11009e0d783ae803f00f428a8065003e11c4287846d0b6a18942dd804f09fa11bc00185031276009c28983450082014c033805900be15041b7806d0ad609d2036c50f0a821eec3ed865b0f3d017e0328027009e007c01e84710a1e145423685bb0b6a1894020846f0a0609b41008189062614ec31a891680b3019400f8027009e00f4238850f0a2a11b42dd85b50c4a010402980671b962224135405380ca009c027801f007a13f4238850f0a2a11b42dd85b50c4a0104237850300a614ec2a089410406245c31a831280a70844001850f12760d14002818b00a602047a1811903160d1402c879d0f86058c7964059868a06a40fc405383160dbc02c811903522e92020c46f068a13f4001850f0a0624ec2398471000a01ec0d1818b0776010408f8059035229ba020c46f08e2068c0c582110006140c7a18dcb023208ac57181cf00c5007e02780270006001400f804100da014c1f183df00be0d14014c02901271dd43e3806f0e1102362898005070a2434516897f076e20f2036c04107b6014a020c0650296000c027800509fe01b400f80670a2618d4351804107b2017c1c2862f004e024c6e5824d1dfa00f4032808d14423d7407980cb008603a471c86090e461f1441e890d076e25fa046c04107b213fc036862f003e019c01380931b9618d41268efd007a019428a80030a1e36d407089630196023408784ff00da000c032803d0c5e01041ec80e10d16007c03386350d46009c0498efd009e001409081030c260412090c0430006001402f8513070a12cc14e812102661dd403787c682672cf45168d4f0ec1048638a8dcd0e11043e27f806d0006019401e862f00820f646f080e081e7043c01e40e186da0e347ae404189fe) (q (ReplayFast.packedGroup 6 0xb400281bd0152032404040a9837a00b400f823301521cdc06280ee8153007c01680d501960514478406f809e007c46f402d809e00b4147806e80eb3bf46e5822a80df00b400f804f05222e6400c8c66805b037400f8233000a144c40d802d070a0e2403787d9015206ec06b839d00ea02ca0ddc02d033b001428984e10711035e00f8515096a26d42844075833a0d1c0028513070a0e741ee83d900ea0a9a054c26b073a0f740da87110f8201d6038813480df144c002802d07120e1400f82331036037477e8f0b0f82001400f8233000635243c0851509c20bb425a8b0f136a1c443ca806f026900b600f80d7000a007c11980031e921e0440d80dd104202a423984e50a1206ec3ec807503ee18f432085cb06020c0c12383771032351c1ed83dd07b206240164247856e2f8a0fbc4730a12000c28785130ad637bc27883db07be1e9c7de8331068a205c4488a7c8377139400280030f02206c00f81d71b96159c72082ed0ab620942e58b0f1f5a209c75981f70e2102a60dd801f0466206c40f851507f620841a389130672205c06e8f4901a609a400280030f02143c2e688270152075c77e8ec5020e2594095855b0e22070c41281f78f4e01bc7de85271c1d02a60dd80dd003e08cc40d881f0a2a0fec410834712260ce440b847d0146144c3ec81c9015215ac31b82e0837703747a48db301a502a600f8233038e02a2091c01f09c612da06ec01f1e9202f60668f17019502a65cb8be317262fba051c01f0972013c11988f910420a3c46f405186061902027c01f000a144c05180a900a206f40278fbb070a15ac1ed84e10a120bac25a404f817a1454054801f00a206f406e84b507ee028c289828d046600141c2807d03ee013c1ee88171036207c28483391b6e104417c40dd800a3c9a05ec051037a02a400f800509be12d406e80bd00fa10fc12e40bd814602a406e8051003e137c25a80bd07e606f428a80030a1e144c7dd856b07b609ac7bb82d70c7e0bfc1808123045a08ac2da8e4d00c5048e0288003017e048c1e081ba81db03b40de819306e2077e40e80a70fdd06ee60681c7170503760ef80a2817b001428980bd1a823d347dd40bd89be11c428481bd000a144c13083db00fa15ac7dd40518152028c00f8233000a144c02880bd09be0e140dd84710f2a03720ddc051003e08cc05480bd000a028c289838513b6205c26f882703763ddc3ca83db1a8e06d441287c10a4a06a465141bb815202f400f84df087e12d205ec01f0466014440f881b067e02f206ec1b50f8206a424240bd868e0b7c72b8c6a816706d43e04051865202a405182df003e1454001850f000a144c27084b5048e0fcc05e80b3070a276c1a2829900a2390416b843d0b9606ec6a3834d01b9014616f85150152007c27084b50a1e000c12383f3017a02cc00280a30a260e144ed834505321f6c1a78c791dbe1f8414a8281171a047c1ee809904c2014413587e90eaa1b6c3974247803e0b7c1a38299052a091a0fbc01f015212d428a83f7068e0a6419480a3009e07dc3ca81bb146606d40d78e7e83ef007c28a83f7068e0a646db841104620a8449f41bb803e1e5451981b5126d055e3ef87e306721f6a054c0a30a2600141c440a3803e028c25c815705a200740544157803e12e41198c6d037607dc41040a985be007c119832510420a641a2834708de1d6c1b0818b01521b043d940a381460b7c00f82330a2a055c1fc825104e60b2440d8821092e0ddc6358819088a013c1a242d185be007c1198b9318a90b2628a83f907fa007c6f5829884e714542258d3284a3055c16f801f0466091c5c9801d19bd091e00e8c5483770b7c14a8c6c82af007c06b40dd85be0a5463840d9803e189a051c0a305be007c1198c691a5a2e4c06bc4e1096d028e00f85150a1e028c64f82fb097212dc20b84fd05f9028e18782df003e08cc18584b9064a0bd441080a3068e005c14c40a983161ab43d940a385be0c9405180a901b21fec27280d7083a028416f8325109e007c1198821137a1a2c14c845507660edc2e0801f1e2e172c407886b04a20b4412386870cca19e409c878f018a03743a240d98142213c00f8233104206ec43684e501ae10744de8f8d016e0f1c34587450ed20a6472784cd0766172c2b0886a81af000c2878333066a11bc46340a98006143c21080d90319028e16f832506420bc406b87fb0152028c3b4812306120c1c16481870f9a05743d940a3803e08cc0518745018a28dc6a7827318aa05cc3d940a98ff6145428788590b7616f405380a91e2a27cc39240d7803e08cc41080030a1e035c19980d9866a11bc0ab40d78b2a007c20d8f8d0b5a1d1443580d901ae3c5c272880f0a120b443458e4f0b82178c344824686170b7c00f85150006143c20b80bd081e105411882fd05ea0bc418f830b0ff6180c313880085fb007c25b84e309be0aba150c32905be0a5417e82a08653007c61e430f85be007c11985150a1e2a7c56f8b93052a12e425b84df082e14cc4f7830e864b124424b8c6e86430bc416f801f04620c7c18587fb0922125c4f1431f85e20b7c00f8233043e2e4c5c8430b85be007c11988210fde125c17ec21f18e50bee16f801f046614542878c6d052a20840fb841712ce30941188d43043e1fba17cc231003e08cc14c83590fdd0bd616f801f0466) (ReplayFast.packedGroup 6 0x9242e0802d00d204fc284845701920d1c09d82e700c6036428a850f0b6e0b4c06f8efd161e259409583bb023227bc0a140df814e01a4064834700c6036428785150b6e0b4c00f82e7005a04fc320850908ae04ec289856b02a2019c1b7825f0b92037c4f786630fea1f54386864d01e5054608880a6828724fc3fa87ff0fe2098c1e586a0827301a4065c01f0511029e034802d003e04fc067850908860a22034c02d003e001403481050216021615f808480d3018c06c802d003e145428780050a26033426f895f027214242da8345046202cc0658143078203fc221843f09620e1417b80a705ca242c03440a78462029a0a1c34503d9048e1488ce6817f077c39b406784620d1c3d18e4b06b1018e06c802d0a2a000c287806300ce03ec09185b5017e3b6443b413989be3862091c02d00c6019c07d811792be0332051c01f14a229cc5378a85013f069c04cc2910331019e091802d00c6036400f85150006143c002810b051213a428484431296033c230887708ea04440168123000a042c00f828905de13a40338ec30a12110c28a80d900c6143c4a5800308c221dc23a811b023a144c1c489bd074a06d42c0831308ae19042e080a1038602641dd89591e863e840518619150a071c56c4067803e00b40918005021613a417786410a120a24289838900c6046c08e80d90a2a000c2878117062606c403385d3123611bc05f81a11282161c4ac4067805a018c08d811d003e048c002810b09d20bbc320811703620c4c033855b0a12000c2878f1704ce09941a380bf137a11d42a0809f0776161c15381191c1e3d52091c02d00c6047400f80f9010b0a7c16e80ca80c700b400f80030172018c284806f01ae25240a1812280df00b4002893280c7000c05d80b90142018c20f841300de3ba44dc406f9dc613f4016801f0a2a001428985c112360ba44bb82650c82040c1168dad02763bf42b585870a460dc4042806e80ef01dc11540d9803e04e40c0802d000a0364726810881b304e40c4802d027606ec1638309003e144c09c81510c820364284863f0a2a143c0e984430ad6174c31385870b7606dc08885408377007c3154189830200b400f80051c9a040a0a8c4e909c205420c0c01f18f50546016801f000a041408582cd053d053616e8df68273007c17f862a826f00b400280ad020604144bb8f7281b3007c06c862a8247137c06640d981b200b400282cd0582040c08484e3129d014e0298958818f1ecc3d787070f6a1ec40a98faa8167031c05987f68223099c2df40698a1e150428a80030b7602fc03440ef84462b42076c30306120a7a06bc01f01ab0aec14f40b3818e256c2cc885c81530a446cc40a781da0dc43f080a70fa9028e1b8855f00df3edc3e8404f803e0c04183829e805b01bc00a802d009e007c147892c80ef0b1c162811080df00b4027828f00dd00b6016801f0a2a02a406a80ef0c6e18e403b86510a12110c37489a480ef035405486390c6e007c11980ef100600b40278515000a144c2b381d1104a192406b89a500460c4c15281370dd2054403b85090e22054c09c81870f4e094c34a823f016614a440b83d9070a048c1fd80a28167013c00f823301de200c054802d03a2035431c86370a2a035c4d2802306260a942b388250c9204dc0a880770e22054c033855b030e1e9c7b186dd0dbe19640c086a70076069c0594139803e08cc016813700ee1c4406a80a90c6e1454077863901ae2694374850902a2206c40f84d70ace20941e6855b00ce1aa43b883c5123d04de00f82330152206c06b881f09ae035431b851501de18e44d288030ab600b40338003000a1e0416c81390cee1aa41e2881708f63c4c28440d7803e08cc054881b0ace20941e6864901aa18dc07788030b82156c0168067000600142e5882704ae035c3c0807b029a136c16c809b102e070423386e10dd6366c339864f078604dc1ba8489096e208206bc01f046603540548637000a144c63c8ec3096a21f406b40ef803e08cc0c488271e2e03ba0c4c5cd01a903be00f8233103603540548637103e117407785c10ab600b40338005049206ec40b818902a20334789847d0a1106260ee85130fb215ac0f087a70a6e06220a8c0a9005a007c119856700ee20940f8871081df03542e080a90ab6007c1198003000a3c5c2e6881f104e03bc0618739049205442b3881b104a0f3477985230a4e3d5c3d3415184c60544323845d01aa02a431c86370b82156c0168067003e08cc3ec86510a12206c08b84d706260a940dd8817166a11d425a82a3103a208405183e9086a071474386ba8377135c19c83c50d7210e2077c01f046603542e688271e2e207c22e802d000a03bc04080d50b8202a42ad802d003e08cc0028567103601ec4128829079a1e9c4fc85271de103be002801f0466000c3c080d50b9a209c3238f17103e1704054855b005a019c027824f04d2099413387390fde1e9c07782db0fb2159c40d8825079a132a077c4d9029a04e433a86730cc23a3410a86ca81ab007c144801f01aa39042728dae81ab0014040802c8153007c077863d005a051c05480d501a503be016800501de13a431d878d01010356016814701a903be016801f000a19043828d6081bb11e4072826e81af028c509882081ab001404082e50f1902a6272801f046602a438287d88153))))) (q (q (q (ReplayFast.packedGroup 6 0x105c258405180460f7c1ec83e1000a3c4c27f801f00a6014473c405383ae008c27f801f00a602547b58f0680a7047c01183c7005a03ac001800504821eac38387b50f5a1dcc3d881e30aba135c3b8867712f500fe01e80d3007e09a41a380230006143c00285130afa0f8c1ed8e7900f60e141988107023e014c037806b0f3e1c2c0ab87db005629da035c34702ca091c0348e4b00d601e41da834f105d01a60f98bd880a7041c287800300460f6c19883e3000a13c417483130eba06d4096403f807a034c13480230a060abc1a384ff005a007c28a80030a1e0014289803f00d215ac1258f6b044e048402981071dfa0644587806700b601b40498103015a02bc2dd83330c523d542a6858080a7144c2b58023005a00143188e8506260f74048811d02060414372805280cf04641a381831c962f5a01fc03d01a6008c27f801f007e017e1258640807f008c27f801f1e8900f60118503005a007c09d80c3027a031401e8309061a016c2be80e90512008c27f802d003e145428985c10ba619042e1856b1b920644036803f07b2010e3158958807f00b403680a1068e008c1e3850f0a7e08d42ca818d007e02b405780fb1eaa031c324805f02a6010c3e687c91efe1f2a02fc02d01d61c4c388870f0e1a3b74148822480870d1c0a9804300563cb40d38c2a8087008c1e38833106a0564418403f8a1e14fc1a3802d01d6007c315845b054e160415c8645099a257408a8da105e606a42a68f2d106d00f60628347005a04f4061813b004613fc1e380eb003e145400180050a26074c06585d308c2190478a83130b8615ac27880a1054a04741ef83db046a06341c2875d1c0a08a40da82a70182116c021812703c6017c08985810cda368432284cd0c9a0bcc0468088804700b4002803d0046142403f803e8047019c28a808507ee0d1c01180d90a1e11fc23e8076807b019c28a808507ee0d1c01180d90a1e016c73c80750a1211fc23e80dd01ca00f203ac05b010a019c03a84610046000c27e807f01d2034c09b8dcf01810216033807508c2008c016800508f228dc28480af00fe1384082407781ba03944a9803d8a8216d401e407580ce032c6184069803e144c2b582891b5d019e01184730295018e4fa810a807f1384085403d8bea019a011c03d00b6018c0118187007d016e00f80ec807f00f401f806301b201a402d850908e211dc066802d003e03e40808949014d016e01e8063004602dc01e8063005a007c03f805b047201d44fa405b80c601fc03b819d000601a401e803f005a007c002805b025e0dbc1dd811f150229e45428a6f14e229ec2f4849114fa028c0ba820301fe1eca02dc063004601fc03b819d09fa000c034803d01b2007c28a850f000a14fc31b85ff010a0a7c06b8309057e0af42de809d0172016c72389a0810b00f418182dd013a02541554069807a018c00f847b0a12021405f80bb0bd201a4064c2bf05c60a7a034c063004600f4411803f000602e430e8069078102fe016801f028208e427089f48177018c23d8509007a008c05bcf831bed021623d8509004609c42fe403d805a001401e810b030a018c23884fd003e3dac067403d807e018c01180d9005a000c01e808501f6138c284847b08ee02fc05d89b9129a17ac2f782310316029e00180bb0a2a143c2de83c1014e019c60d81731811029e00180bb0a2a143c2de83c1152902160318075819a00f626f803c80df2e9c0f58ba317420ed43ef403f80c600b4002803f08ee142403f80750b2a007c0318023007e11dc2848069005a000c03780b9023a053414f407f827e00b2037c0b7104601ba03bc67f005901d608b810a807f00fc2ca80630046036401680eb003e000c43b80bf046201dc40087330fee1194262807f1876309c30d82910fde02143ab81150cd21acc053807504aa04ca053c7f5004608bc7c187f90b82135c21a4085805a007c07c808480ff165411880d9100201fc3fb84010c3208c400f80030a1e30cc60f833305061e8c0b98a9880ff007c605899d17f501de03180bf004616540018877007e036400f850f16aa01dc03f8bfd18160ccc23d8f010a12113c0ce8359180218dc2488d7f180d01fe2ca801f017e2d54001850f04322b046108333066a11ec1c58509033a01fc61240778b2a007c5aa80050a26100442f807704322b04193838b070a029c612849110b1029e24185951b1e2d5203bc89f003e302c0028513071221642488c00807f165403180d9003e02841188069007e217c3fb821b043e1864653403f80c616540508069017e08c403b8409080a00fc03180a7017f00b428a83f9094200f41fb40a780c63804001850f08f611c41a28333127e355203bc59500c6008c11780cd0b9a253203ac7ed102a16744054069804611dc0348509084e111c2fd4069805a11dc28484a1084d018e053806900c6036401685150a1e0014289813b01920d1c09c824900ea16d403b80b30c3a0f0407d80f9071202fc06d801f024634a206dc61d01b6233c10b80150fea2a0458083b71611036e69c801b179101d600f8069014e0b9c016813f0272190412485090276018c06c80050a260ff423a80df0462036c4bb80751bf23df44ef84110ad604242588385071625dc00f8003000a04440d1836f10f60eec051890903f60ac40e383991a5e1f0206fc0a70272) (ReplayFast.packedGroup 6 0x82c016817d046e049c5db82791bf5035e03980b101ae009447e8375062e2efc60f800f00fe02d206bc013019701cc01288fd15b102c673b8e9d15920c5c0588cfb0522004c5d780cb014e39845af40cb9eda303a058c07319f100966f08025157637846488025804a036c06580b1002a04d2058cde116ca069c5678013176a00d40208e671829009606d80b1019600546f08cf116ca3afc0128f3e8197036c0588de10196222c00a8c148197032c06d40b19bc20c5c56780b114be016c06b40db9bc2036c6488de1157504d66f08e77159d036e1ba80da821f043c0244133834e084a097cecd02d63af2092c125173904b625b813b072504ae2d781279936348c0d98ad88247125c6c440f5892e0a5407a4081833606f404041218242085c091412580323222091c21b192d04865fc82191835047e0f28c06823b08dc75e4119843e167a08bc1ef1151044e180815a822323ec5df410b9af6322a083ce3f020d042600e80ba820f39dc55d4101817a39dc07fc015157103ee0ba8d871cea064c51f40f9895a3abc051c097014503ce78980de81df3a2401640b59c7e00b204bc07f016a025a075c01d123903a602880a281bf04ec12640d781ae2a3a06ec035094e050408240db8f3600b2014c58b0051036600e8e80819b033410540d7842e22940b4820a8163069c05840cd82d20582065c00b00dd0236005808c8193150c04440c7803a288a062c319095e0e1c061c07f00aa025a060c041014502f600e80bc817f005455940bd8172151c14680bb9cee288a05cce77002a02de00c8a6e8167002c05240b182be059c51c40ad802a2bf2053c02f0079013e1de81da805b029c0168c671886171c62a403d80160022016c0a71886287c0538c5f007a310c0168c55009e315c18a851d04da31840d4888b0d3a2fcc751800f07160fac739404f805a02b402781e7005902b62c78c7518b9029e01e8ec31c5d021e2c8844d010e0fea049c00b0125000e0018276814b000c102404180060102051c0031ded0286001823c812f000c56e40578006015a04ac003133d024e0018922811b000c6ab4089800638d2042c0031c1901fe0018dde80ef000c058406f800635ba034c0031c59018e0018dc280b7000c7194059800636f2028c0031435002600180088087000c28c403f98a2016201ec03d007e317c50f8c42807f00f454e803d18ca00fc016804318ba01446338e8300de3162028c07318c9010e01e8043007e0d7c4e84043802e316201ec07700a200fc02d803d008600b4031851f005a00545548aaf153e05d424883ef114a0ff454382210d25018e034835f031a005454f8a87042e290a01ec05b007a018c6f0801500fe00740bd407f84862a7a01ec03d00a201e401f40639906018c63740798a663c3c4b3405180a201da021c043002a018c54f403f807e2a8203bc015155901a6034806f077101d60e48ecc80df10cc6fd403f80de00b41c7803f18b23cd454e406f805a3a74717406b8b1a31d2034c01d18fd019e1c883ac80c70864521405b802a2a6a029c19302d90146039802c809f362c6314043802a2aaa01fce9d005900f600a8aa68053000c014402d98b6005455240298a36388a011c41105ad007e0928b66800b006c5384003804600b4001850f005200f41ef83e307b60d141988e85003e15dc0c583bb008600fc02780050f521c1c3d6807114ee0d3453a4005809e008c01e83e30052000c1ef802d1d0a001428983db070a007c2bb818b0776010c01f82ad0a1e0cc41a2817911220e3c415404f808600fc011803d07c600a41ef801f0aee062c1dd802d1d0a096c5684043803e159c01e403f804600f41f1802907be000c00f857703160eec002851307b60e1428783310e5e1e7c3ee87db1ee20e3c2ee403d807e007e01184ff003e1904177803c807f008c016801f0006144c2b582ed007a00fc09d85c31dfa06446e88042807f007c01184ff0a2615ac014802d0a1e0f641ee8e851b9214fc1dd803f019e3dac08c81d900cd00fe01183dd00520f640168e850a2615ac6e483bb0a1e14fc00f84ff1c82172c08c80ee807b00a400f80bc805300f401184ff005a007c0028513007e013c1ed838500521134258810b01920412014c00500460f6c1f1807b0a1e000c1ef8331068a13fc016801f00a215dc6f7863f0df2374401483450259014600f8910809f00f4011802d0006143c002804f07b20144199839b0742018c7d78ef880a3014402981d7007a008c02783dd023e140c15983d909fe00b4002805b0216018c3ca81b5026a1eec3e187090f9e06e4034814902c9016e01184ff003e0b52027c05100a6075c01e80230a0600b4001850f000a144c1c2806302160414027805b01d2046c057809713360cd408f80a5024d018e0288023007e13fc00f84b1089a2442029c03d004600b400f8e5b1d0a1e341ee809105fe06d40214051807e00f401184ff005a007c00285130ad60bb431f844d00a23a141ee83850962018a028c513003e15ac176802309fe18fc2e58503005a14542878005161e372c0e98dc9032203a4090805b00da042c08184b1015a02bc1c285bb07b2393408c80b316fe2fa466981a7012500fe01e80230a0613fc016801f0a2a143c0028513068e034c1578269007e3c4c1ec83df070a01442b58f6b020e048402d836d0216)) (q (ReplayFast.packedGroup 6 0x2ecc1c7837906460d2419d8345176106860d08baf02eb29c40278bad11162e040ba8e83176e29c4027817d03463afc58e41a3862a05ec5da800300b62ecc71f8b8a8343068453880b3163a0e5c0d68e1a83432e040bd8bb50cf605c45d8417b9bc205ea0cecde1017205ea0c8c01502e903a60fe8e96812f0c6c2568eaf014603a404b807a830f09944b54175802e061a0b9c039192905be6f0848a82b300d403e412f802a2b1400a800116162bac048cec30161009e741831d0122056401388a5017d009e05b831d012204bc0018027167505660ba8173162904be57c80b7153102ae09780be80c702ac03180c5891601445d840638156003418a8063002e1e6c54e40ab815606a42458bb1018a33fc09e889518b103160d4848b17622b2c676879b18b204ec0628cfd071e3cdc7218d01182200fc10381591a09031606285c71a1102ae055801711161e6c545808d153902ae00b8ad3159e2b240d4888b0f3639c42d08a8b153a05bc56a81630016046c4e4819101562b420c9c79b11162fca0c4c18915990646108856f069a3cc4443852d07fa15520c6cf2b19f906260098bb2824b2d8c6778acd1bc2342c4b785a102a606bc75f8ed71a220494686418784fa2ec2002c0170009060e00b8ad68303122c0bdc67b176105e6684816d802e2b6206bc00d01ad03de0e88a62817f39dc05f40d7873e0faa048ccb5016e03da003c023000d010e01980d6800f163418d85450b9e0c14021849d000d01ee017858d02763ecc224843f0a12024403d40438a36010a06bc54501ad05a673b80b70c5e04fa096cf1f089a012c15a812c81e700d40794101872a040206ccde101b103ce09d80f30689055e09c80de81af1a4406b4107823600c44a38d7c820308ec1bd40298a8e00a205bce77010202dc73b80bd009e0c54007810900fe00b40808107017a39dc64f4101816e39dc05e804f062a003c084807f005a009471f8100816f055c02880b7001e055c09a8de1062a01fc00e82991bb22d0a0abc0b70297378400c40c782ae2f7a05bce77016d006600c869e816f031c0278009009e0c54007807f005a25c402880b702d20a540a541698c0a0dea05bc0b7199d052e0a58198811f140c0474167863a1a3a060c315018100966f08024812b12d404a84b0818300d40604165921a363206dc31b0b1a036a06bc0d70711010e2a2804282b706bc1cb804682b309ec6c2415780262c120a9c17d06a614c20a8c00d1359053610c806082873b8423c8f0c827f080401c8cbc81d30c6c6d38eaf095a04ec0518449087e025c07481aa826f080465b41298a3e10542c689670a660dfc46b832d0c560b1c23783070bfa142a093c37f0596063a092c55702de0d2428d856d0a7d04760398ac281ef00e466c40c39cc60a5424a80f7085a04a408e80d2816f38fc664408f8a36049a040cde1018d01d676180ca8073156c01c8de1019500e602780750072032c061808f010202dc1ba802d11820492061c025017a324205bc945026d020604780cb00722514016802501863a0c249828f01ee04a40408d711561020600a8c93016e00bc040408f80ea00e4065808f114e009409f8a8902e22ad209fc945004a251409b8015024b322c0a68dd2811f032c01c8945011e2ae47418abd010a07d452b408f819600e47418945011e021409280b783ea02da09bcc0102e232aa092c0731d86335201cc201007237841aa4039807201d2012c025198900e609b8039024a26c46b88c90824b049409f81370072050c623817117e104fe0928039027e00946628c4d00060a5c44a413f807208cc09b8125027e23f4061414b835a2d4209fc68b00063a0c2bf813f02870d1c2168e62827f06d459e8c4f136215bc4c54137994e333c01c8c53024a08041478e3f1992050c0018dd916b504961008cb9007231246618bff092a04947ba8ca8824b080464e8bff197200e462481370402330c65b8f3907fa23dc65f851f024a003419a838b1d1104de1008cc3007231240928201193a2ffc6618cb90072312447b8cbf0a3e04da092c90d1c41013e0278013002a2e6a05bc0151691013e05b8ab0807300e409f814b024a00940ff849111961b0c027414b827e00e40a58075004a07fc79c814d002a223455a414d97f2100c645414b827e1a2c02880de827f00e41008c9d0402330c1488cb90922232c5d08287033500e601c812512060a446668d71173500e609f8039018501d65598015191100e603a803500b200e400840758402327466180751919050e6618ccf196a05c4605413f818608041aa8003027d05064868198827f1a2c06f413d8636113478f813b014e0e4a081c3a113d503e6124831281872ae4047c015191d0136026808e81470c6c07c404d863612ac026408f806e0c6c25580a307f214441c4404d818627a201cc31900fe04ec01c8edf1d0a013404781d5020504e61ee8e84809f2e6c0278c9a826f36541fe8f50813306b404c41358a3e163420b4009801e0c54004412b8a3e140c1b381278be607a2004c0370011036e28f80428047151401986910712008c0c740d7831e104c16b40cb818e387a058ce7701623a0c06b80cb1a4205f4058802506ea0c5c0e788a51a4e004c60e851f08422ef40078693071601fc07740d795ae032e0588e8300e6032c01280d70026085c1ba812b114a) (ReplayFast.packedGroup 6 0x14241ce89af0016190417782ff0606092c06880af1b25017e27e805f123501860748de100c2041c73b806280c3378402584a900c2120c2c88065013a39dc0338e8080cb37846c48b608093012c002831b010e18440344005800a012400c80e900ca226473b801280cb012418e80051bc201ec09f4049809200140744049809200146f080651a02340c6768c8d1bc20c6c44581cb117a028c5b04065809200146f080651e4639dc0568061048a041c0fa8b4e80cb3784024800500ca032408640659bc2113401a8299041e08dc0698145028e1902030c0eb024901260028049017201840ce80b91bc207343c18c59065e09d40924061800a37846814049800a37840248d6717b202a46814049800a01246f08ccd17962f5c53b8153009d01266f080c6800b00740028061003a01e41004021835a0e5c045806511660c8c2ac8407081218840df8049022a19b4326802081170e5c0d68049116601942fb839701160c8c24686f70c9a039c010c0211471022e0d68397037e155c6ec860305160e5c191834b1dda0f5c0f88645098e053c51c801b01160524329864d0aba19cc3648131067a1372032c397064e019407680fd07ce0e5c0d681990ab20c8c13f834b1aea37a2076c397035a22cc2ac83230b2e0cf42e24065803a03f4076839100ca22d467440c9815635a406480ac80cf37840338b4e821b32346618ec11981041e6f0831b009e029c09f410581562c12072c0e91bc20c6c00a819100db00ec053806c819f0c6c00b899d0036085c04f817514b2028e0538a8a80ef10fc6f08299041e08dc10680cf01ca234a030c201003a007e0818de1002e007c1ba804d1e4601fc11982911b0a004c00c899d03320db4564818b15a205741a68978803f007c00e843b003a0184009806b02490186081801d003e005c18d821900c201dc053843b15a204645454077803a3a5200fc01d020600640288013029a007a01ac44d1e3e0c6c09e8035009a04ec05180770259040e00e8201002e040c0028523020a26ec4df831b020e085c54580a71c7229642418de3013e01fa083c16302c2082c10681a5033e094c3734105937626fc00984ed1b2e36147128161034a067c14283b082070804081801d002e2b2400c805109da018452c4103803a001207dc0a30075019e033813681db001403fc1251e4600ea03dcde107ce01c405b8ca88023006418d807f00f60042036c06d133903a66f08a6a81c7138422340e196d200c460c40d581aa296206ecc0f00622d7a06dcac71e6e338a06bc01301ae2fcc606829317f1035e06b81af1ede322206bcc5711ee336a06ac0311515024e0498c5c8137026c070409396ca00c460a403b82da024c5b6803b1935024e06a8cfb012605e206ac051022100ee6848ceb0076069c06a889518cd035607980d48127378468d85d91bc2346c2018c1f01260352013c001004d035605c8110815302a405f40c981f602fa04ecde102d10036006810280b300d402c409b807e0c9c0b1859d002500960008024812b00040b9409181220492046c79b19b501e65638e4919c501c66488de11919011e0238197010601c40de815902e901767618c1d1af6378460a849100e6307a02dcce30192339200cc15100f20174299805b0c0237842248967096e055c00c808c80f314cc4b384df082a147c196805d00b6180403c809b1d0a052c20a896700b6180402e80790a66147c19684df1bc2026c742808d891605ea02ec05b0c02105406d854512ce017478f812880bb04ac046405b80ba016c6f08178811b147c20a812701b5017602d805d00df05bc0ce405d80a20172036cc11042e337202ecde11e461054757802d026a049402e8b61182235dc646405d9e461054757802d026a0804092801714b235dc545405b803a39dc6f08a22808b004c6c28e1e80630254022831100da0234018811b00de041402d805d040e03b404e8509094a01441d14095811a0174022805b00da046c01880d70a12138c10380d50606044c0bb408d811a002c02e84fd0286025406bc05d1afa0aec083405d810a0172037c04500b6050c0c2405d808a016c18888a70745011637c8045001601bc05c8180808b00c402282c30276061c18989c301d101160a18f0d023600c450e80e3057a0a7c14d80dd008a04e4284405b80da0f741884045823600c4005805d03fa0c42009cc97002634947538d05000204940228e9d19ed01167538d0515aa3a0c7248d1e8027325c02d8ad50342062468c8ea71a0a0434092801316d6035c18b8347014e10b44b683ec80273a9c682810d024a2b540228c97034e004c0ba89451c4234a2086cea71a0a01140c48d19092604340998b6b1bc63a0c67b41339d4e3414086804515aa062468c801302ea0c5c74180a712da05fa086cc9700b7300c738404598c6325c0998ea71a0a016c5b581a7008a06c202dcde11a320c5c67b805b12da1762022c035031a06f474b8083192e069c0cc827b008a043450e418d9dd6325a099c18d02ea325c042813316d5063664b805116d63a9c6828e8318063afa0c4cde11d5104960d18125035633ba092c18d0366323c66f831d1e5633f40928f2b19fa024c0c441b382e2304a0d8c21302e906ae0d58e83031906ae64781ab1a1906be20488da8357392456641a39a1637840c641a1802605d60ba8baf0342))) (q (q (ReplayFast.packedGroup 5 0x3473281a706ea0e543cd8379008e00b2006c00d004202ec64681a7003e33b40118011072233741478379008e3162008c0bb024a29ac01180bb191a0034010809f051e004401d4023801a050200fc0bb191a007c01d85c714d5007e05d801f002602ec646800d00420534535401f8c0202ec646800d0042069c2ca801f182228f41c58cdd0f36043c0aa401f94d602ec4458c8c801b00345118e77001b001400f837519fe03146768e45001a304200fc01f024a008c0018cec8047007c0928033004600ec01780b3182100be00285470b4633fa011c005003e008c6768cff191a2b2c092803302a60644680889b18b200c460886ab0806168c7bc801307da15141a4842d011e1412011c01f0006049200fc01f01d500865b08e77169d007e00a80bd020900660978cd88023229c62c400d800a33fc09280311d163162002c00500dd001e148829518a900160028e77010200166f08e1f001a00640098005000e049403f83050c320e2c0aa4007800e003400c801306ea00440168789000a156c5ae8ebf024600ec2c9805b02fa2b1a008c00d000e004404b803a8023006400985b1139e2d72006c007001a001c6f0801116c2007c5a440119bb2001c147829101f6378459f8c5700423162006ccdb16ba00840744007804600bc732802f004600340c180230022001c4ce803a800f001c011800a80230c6c02880a7005e001c011812502420044016803500e600ea01ac497019e042a017c007004604940068de106360f9c66e8d0700e201cc0364023801a378418d80230b2a02fc053801d1c39008e02880d9000e378400e8d151cee01ac65b4007805e0c6c01e80050b9e1a440c7802f0956181c0038023017e007403b4023805e00142e784ab0c0e001c0fc837501ae01fa006c005001a010c0118231001a00142e784ab0c5e08cc2c880230d220b5c31c818f1236189c182831b014a015c07b8055059e03e2006c0050636029c317812c801701cc0924005800a002c0818e65003a002e6f0800b1baa340a005c00d00162344083400b806a00346f0800b07ce04946838acb00e201cc0724035801a002c77f8035007603a46f085c7191900d677f8de1017e00545828ec116050036005800d006a02f46f080bf008a090c0788b78808b378405f80f11d7a2dea01acde116c206b41ba821302ea01fc0268e2118b100360068de1024a2d840d683951cf900366f0816480173784005800d006a24346c68180801b3784030829901d201246b880448017018478f804b0b220014005851d001a02241548548801701842c8844d1e3e017c024874f01c6012c01880611e3e12dc2c8844d00be) (ReplayFast.packedGroup 4 0x340038125000206a4001801f111600840ba821311d5008600d800d0012251459780990075007e00d800d1d0601e2003c01b001a06a40588ce900e600ec0cc8101000e02145ae401b866e008a009c0210352007c008801b0b42222c7388013005600bc02e81251126000401480e10076084c1488175050e0652017c02b0036222c00881a9003e00c452c815316ce00bc0928167013602c2017c00101c2084c07981748057006c3cd801f167e064c059802c803706a400d803b0056001c0cc402b8022007c5ae8021006205c4606401b8022007c5ae8021063a00ac0098d8b024a22141b1801a8057004400f8b5d03520c740158125071e01cc06d803f19d100ae014801a8043001400f8ce1000a008200fc1ad003e0e5c0b183230aae057c12c8117005606fa00fc397035a007c0928ea30d39007e0d4821302ea00dc51c81bd00fa020c0ad401b816602f4019801b0a8e01e44458c0f1ce2168c449401b800a02f450b4017811a315a008c00d003e39bc011843b002e22c4008803b013e03540618e72802300340088e6f003605d4092879b1cd239cc13d84af1bcd008e0068e6500220494445800d0036005c0ba803700822a2a010c88b0f36024a008c00d0022007e002843080230dd40068011002e21d40168a59010a03544588ac88023)) (q (ReplayFast.packedGroup 3 0x2841a3842d017e00647318024800f002c0088007016e00e405f8201001a02f40138001023e2672005c011000e02dc01c8201001a03fc0558019002a0472003c007009e0804006801100120252003c0050022002c100800d009e324409280070169002e64c8201001a013c4a2800a802300446458013024a080474e800c802700140278c910026032a008c011000a2aea008c21d0212013c00980ff06ea005c01688750021005e10e8015009e007400680f3006239145444013806e0e0a008ce3f0019001e002805101be13fc25880c08007000c009801700220a7444580dd013200ec45380908007006c0068ec30036) (q (ReplayFast.packedGroup 2 0x14066816b0412066a003c0031cea0002002c0bf0007000c000c075000200140038201001a013c00880b7001e28f40048c91024a01641c580ee800300e4000842f1929000601c8011000e0804006804f00a2000405080f3005a002c5a48bf9024a03d464d400b84020034000804f0022001c02880f3005a) (ReplayFast.packedGroup 0 0x40028003000e0334004815d00a6083a004c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31848 : (runProg 6 (evenMask 217) (s31848,get4 s31848 0) p31848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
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
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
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
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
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
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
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
  have u138 := (R Z3412 u194 194)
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
  have good : Claims4 f s31848 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4462,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1244 96),Z6310,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2144,(R Z7207 u82 82),Z2144,Z2144⟩,Z3105⟩,⟨⟨(R (R Z352 u67 67) u103 103),Z4768,(R (R Z352 u67 67) u103 103),(R (R Z352 u67 67) u103 103)⟩,⟨(R u21 Z1475 21),(R Z6745 u68 68),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2292,Z7464,Z2292,Z2292⟩,Z3536⟩,⟨⟨Z660,Z5146,Z660,Z660⟩,⟨(R u96 Z1644 96),(R Z6853 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2476 112),(R Z7599 u83 83),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3978⟩,⟨⟨Z1011,Z5421,Z1011,Z1011⟩,⟨(R Z1918 u103 103),(R Z7040 u83 83),(R Z1918 u103 103),(R Z1918 u103 103)⟩,(R (R Z2888 u118 118) u128 128),Z4212⟩⟩,⟨⟨⟨(R u3 Z148 3),Z4534,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1328,(R Z6365 u82 82),Z1328,Z1328⟩,⟨Z2182,(R Z7238 u89 89),Z2182,Z2182⟩,(R u54 Z3176 54)⟩,⟨⟨Z459,Z4810,Z459,Z459⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6783 u68 68),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2334,(R (R Z7515 u82 82) u89 89),Z2334,Z2334⟩,Z3656⟩,⟨⟨(R Z719 u110 110),Z5219,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6892,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z7621 u83 83),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,Z4038⟩,⟨⟨(R u21 Z1098 21),Z5733,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1963,(R Z7086 u82 82),Z1963,Z1963⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z4260⟩⟩,⟨⟨⟨Z263,Z4598,Z263,Z263⟩,⟨Z1373,(R Z6509 u89 89),Z1373,Z1373⟩,⟨(R u75 Z2224 75),Z7291,(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨(R Z510 u73 73),Z5057,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1549 96),(R (R Z6803 u68 68) u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2352 48),(R Z7537 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3739⟩,⟨⟨Z765,Z5245,Z765,Z765⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6935 u89 89),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R Z2678 u115 115),(R Z7708 u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z4094⟩,⟨⟨(R u21 Z1151 21),(R (R Z5986 u68 68) u89 89),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1999,(R Z7119 u89 89),Z1999,Z1999⟩,Z2999,Z4326⟩⟩,⟨⟨⟨Z297,Z4674,Z297,Z297⟩,⟨(R u32 Z1431 32),(R Z6725 u68 68),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),(R Z7419 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3434⟩,⟨⟨Z591,Z5090,Z591,Z591⟩,⟨(R u96 Z1601 96),(R (R Z6832 u68 68) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R (R Z7581 u83 83) u89 89),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3858⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z5287 u103 103),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1850,(R Z6962 u83 83),Z1850,Z1850⟩,⟨(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183),Z7783,(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183),(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183)⟩,Z4154⟩,⟨⟨(R u32 Z1206 32),Z6166,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2074 112),Z7145,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3073,Z4394⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),(R Z4482 u103 103),(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1255,Z6326,Z1255,Z1255⟩,⟨Z2156,(R Z7212 u82 82),Z2156,Z2156⟩,(R u127 Z3134 127)⟩,⟨⟨Z377,Z4773,Z377,Z377⟩,⟨(R u21 Z1480 21),(R (R Z6750 u68 68) u82 82),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2304,(R (R (R Z7490 u82 82) u83 83) u89 89),Z2304,Z2304⟩,Z3579⟩,⟨⟨(R Z669 u73 73),Z5163,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1649 96),(R Z6860 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R u112 (R Z2487 u110 110) 112) u128 128),(R Z7604 u83 83),(R (R u112 (R Z2487 u110 110) 112) u128 128),(R (R u112 (R Z2487 u110 110) 112) u128 128)⟩,Z3990⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5459,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R Z1923 u103 103),(R Z7068 u82 82),(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R u113 Z2921 113),(R Z4224 u103 103)⟩⟩,⟨⟨⟨Z159,Z4546,Z159,Z159⟩,⟨Z1352,(R Z6390 u82 82),Z1352,Z1352⟩,⟨(R Z2187 u110 110),(R Z7242 u89 89),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨Z478,Z4910,Z478,Z478⟩,⟨(R u32 Z1521 32),(R Z6787 u68 68),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2338,(R Z7522 u82 82),Z2338,Z2338⟩,Z3684⟩,⟨⟨Z724,(R Z5227 u103 103),Z724,Z724⟩,⟨Z1749,Z6899,Z1749,Z1749⟩,⟨Z2647,(R Z7631 u83 83),Z2647,Z2647⟩,Z4058⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z5757,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7092 u82 82),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2984,Z4274⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4614,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u75 Z1396 75),Z6557,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u75 Z2228 75),(R Z7402 u82 82),(R u75 Z2228 75),(R u75 Z2228 75)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u75 Z557 75),Z5062,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1559 96),(R (R Z6808 u68 68) u83 83),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2362 48),(R Z7545 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3760⟩,⟨⟨Z774,Z5258,Z774,Z774⟩,⟨Z1818,(R (R Z6946 u82 82) u83 83),Z1818,Z1818⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7715 u89 89),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z4110⟩,⟨⟨(R u21 Z1161 21),(R Z6026 u68 68),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2032 48),(R Z7125 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187),Z4342⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4694,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u96 Z1445 96),(R Z6730 u68 68),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),(R Z7434 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3451⟩,⟨⟨(R Z617 u68 68),Z5100,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u127 (R u96 Z1605 96) 127),(R (R Z6837 u68 68) u89 89),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R (R Z7586 u83 83) u89 89),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3862⟩,⟨⟨(R u3 Z944 3),Z5293,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1865,(R Z6967 u83 83),Z1865,Z1865⟩,⟨(R u127 Z2828 127),Z7796,(R u127 Z2828 127),(R u127 Z2828 127)⟩,Z4170⟩,⟨⟨(R u32 Z1215 32),(R Z6181 u83 83),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2084,Z7160,Z2084,Z2084⟩,Z3080,Z4410⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4498,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1307,Z6346,Z1307,Z1307⟩,⟨Z2165,(R Z7218 u83 83),Z2165,Z2165⟩,(R u127 Z3145 127)⟩,⟨⟨Z383,Z4781,Z383,Z383⟩,⟨(R u21 Z1484 21),(R Z6758 u68 68),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2312,(R (R Z7494 u82 82) u83 83),Z2312,Z2312⟩,Z3615⟩,⟨⟨Z678,Z5183,Z678,Z678⟩,⟨(R u96 Z1655 96),(R Z6871 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2515 113),(R Z7609 u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4006⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5479,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨Z1931,Z7073,Z1931,Z1931⟩,(R u113 Z2933 113),Z4236⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4562,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1357 u82 82) u89 89),(R Z6413 u83 83),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2201,Z7254,Z2201,Z2201⟩,(R u127 Z3249 127)⟩,⟨⟨Z500,(R Z4929 u103 103),Z500,Z500⟩,⟨(R u32 Z1531 32),(R (R (R Z6793 u68 68) u82 82) u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2342 u110 110),(R Z7527 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3710⟩,⟨⟨(R Z745 u11 11),Z5233,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1761,(R Z6906 u89 89),Z1761,Z1761⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7694 u89 89),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4068⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5887,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1981,(R Z7098 u83 83),Z1981,Z1981⟩,Z2990,Z4290⟩⟩,⟨⟨⟨Z288,(R Z4634 u103 103),Z288,Z288⟩,⟨(R u32 Z1414 32),(R Z6713 u68 68),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2233 75),(R Z7407 u82 82),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3339⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5066,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1573 32),(R (R Z6812 u68 68) u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),(R Z7553 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3764⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5262,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1828,(R Z6951 u82 82),Z1828,Z1828⟩,⟨(R u54 Z2754 54),(R Z7721 u89 89),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z4126⟩,⟨⟨Z1184,(R Z6050 u83 83),Z1184,Z1184⟩,⟨(R u48 Z2041 48),Z7136,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u127 Z3044 127),Z4358⟩⟩,⟨⟨⟨Z310,Z4714,Z310,Z310⟩,⟨(R u96 Z1452 96),(R (R Z6735 u68 68) u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),(R Z7438 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3458⟩,⟨⟨Z628,Z5127,Z628,Z628⟩,⟨(R u32 Z1627 32),(R Z6841 u68 68),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2459 48),(R Z7590 u83 83),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3874⟩,⟨⟨Z991,Z5305,Z991,Z991⟩,⟨(R Z1869 u68 68),(R Z6989 u89 89),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u54 Z2852 54),Z4182⟩,⟨⟨(R u32 Z1221 32),Z6209,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7188 u82 82),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3087,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4518,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1316,(R (R Z6357 u82 82) u89 89),Z1316,Z1316⟩,⟨Z2172,(R Z7223 u83 83),Z2172,Z2172⟩,(R u54 Z3163 54)⟩,⟨⟨(R Z401 u68 68),Z4802,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1502,(R Z6763 u68 68),Z1502,Z1502⟩,⟨Z2318,(R (R Z7499 u82 82) u83 83),Z2318,Z2318⟩,Z3619⟩,⟨⟨Z697,Z5203,Z697,Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6886,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z7615 u83 83),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,Z4022⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5658,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1946,Z7081,Z1946,Z1946⟩,Z2959,Z4246⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4578,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1362,(R Z6426 u83 83),Z1362,Z1362⟩,⟨(R Z2214 u11 11),Z7275,(R Z2214 u11 11),(R Z2214 u11 11)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z506 u73 73),Z4935,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u32 Z1535 32),(R (R Z6798 u68 68) u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2346 u110 110),(R Z7532 u82 82),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3721⟩,⟨⟨(R Z749 u11 11),Z5240,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1770,Z6914,Z1770,Z1770⟩,⟨Z2674,(R Z7702 u89 89),Z2674,Z2674⟩,Z4080⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R Z5973 u68 68) u82 82),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1991,(R Z7103 u83 83),Z1991,Z1991⟩,Z2995,Z4306⟩⟩,⟨⟨⟨Z293,Z4654,Z293,Z293⟩,⟨(R u32 Z1424 32),(R (R Z6718 u68 68) u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2243 48),(R Z7414 u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3397⟩,⟨⟨Z580,Z5070,Z580,Z580⟩,⟨(R u32 Z1578 32),(R (R Z6817 u68 68) u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2408 48),(R Z7563 u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3829⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5266,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1844,(R Z6956 u82 82),Z1844,Z1844⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z7753,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z4142⟩,⟨⟨(R Z1198 u85 85),(R Z6127 u89 89),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2067 112),Z7141,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3055,Z4378⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4751,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1463,(R Z6740 u68 68),Z1463,Z1463⟩,⟨(R u112 Z2281 112),Z7453,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3465⟩,⟨⟨Z647,Z5142,Z647,Z647⟩,⟨(R u32 Z1633 32),(R Z6847 u68 68),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2467 48),(R Z7595 u83 83),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3878⟩,⟨⟨Z1001,Z5363,Z1001,Z1001⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z7007,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z2873,Z4200⟩,⟨⟨(R u96 Z1236 96),(R Z6293 u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2134 u73 73),(R (R Z7202 u82 82) u83 83),(R Z2134 u73 73),(R Z2134 u73 73)⟩,(R Z3099 u128 128),Z4446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4470,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1245 96),Z6315,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2145,(R Z7208 u82 82),Z2145,Z2145⟩,Z3115⟩,⟨⟨Z353,Z4769,Z353,Z353⟩,⟨Z1476,(R Z6746 u68 68),Z1476,Z1476⟩,⟨Z2295,Z7471,Z2295,Z2295⟩,Z3563⟩,⟨⟨(R Z665 u73 73),Z5152,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1645 96),(R Z6854 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2481 112),(R Z7601 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3982⟩,⟨⟨Z1014,Z5432,Z1014,Z1014⟩,⟨(R Z1919 u103 103),(R Z7042 u89 89),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R (R Z2890 u118 118) u128 128),Z4214⟩⟩,⟨⟨⟨(R u3 Z149 3),Z4536,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨Z1329,(R Z6367 u82 82),Z1329,Z1329⟩,⟨(R Z2183 u110 110),(R Z7239 u89 89),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3181⟩,⟨⟨Z471,Z4811,Z471,Z471⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6784 u68 68),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2335,(R (R Z7516 u82 82) u89 89),Z2335,Z2335⟩,Z3660⟩,⟨⟨(R Z720 u110 110),Z5220,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6894,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2628,(R Z7622 u83 83),Z2628,Z2628⟩,Z4042⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5743,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7087 u82 82),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2978,Z4262⟩⟩,⟨⟨⟨Z267,Z4602,Z267,Z267⟩,⟨Z1375,Z6533,Z1375,Z1375⟩,⟨(R u75 Z2225 75),(R (R Z7398 u82 82) u83 83),(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨(R u75 Z544 75),Z5058,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1556 96),(R (R Z6804 u68 68) u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2359 48),(R Z7538 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3741⟩,⟨⟨Z766,Z5253,Z766,Z766⟩,⟨(R (R Z1812 u103 103) u115 115),Z6937,(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,⟨(R u113 Z2718 113),(R Z7709 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4098⟩,⟨⟨(R u21 Z1152 21),(R Z6002 u68 68),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2001,(R Z7120 u89 89),Z2001,Z2001⟩,Z3009,Z4330⟩⟩,⟨⟨⟨Z298,Z4678,Z298,Z298⟩,⟨(R u32 Z1432 32),(R Z6727 u68 68),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),(R Z7420 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3436⟩,⟨⟨(R u75 Z594 75),Z5091,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u127 (R u96 Z1602 96) 127),(R (R Z6833 u68 68) u89 89),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u112 Z2431 112),(R (R Z7582 u83 83) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3859⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R Z5288 u103 103),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1852,(R Z6963 u83 83),Z1852,Z1852⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7784,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,(R Z4158 u103 103)⟩,⟨⟨(R u32 Z1209 32),Z6174,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2076 112),Z7148,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3075,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4486,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6334,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2159,(R Z7214 u82 82),Z2159,Z2159⟩,(R u127 Z3135 127)⟩,⟨⟨Z378,(R Z4776 u103 103),Z378,Z378⟩,⟨(R u21 Z1481 21),(R (R Z6751 u68 68) u83 83),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2305,(R (R Z7491 u82 82) u83 83),Z2305,Z2305⟩,Z3589⟩,⟨⟨(R Z670 u73 73),(R Z5167 u103 103),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1650 96),(R Z6862 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2507 113),(R Z7605 u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3994⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),Z5460,(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,⟨Z1924,(R Z7069 u83 83),Z1924,Z1924⟩,(R u113 Z2924 113),Z4226⟩⟩,⟨⟨⟨Z160,Z4554,Z160,Z160⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z6405 u83 83) u89 89),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R Z2188 u110 110),(R Z7245 u89 89),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R (R (R Z3208 u110 110) u118 118) u128 128)⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4916,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1522 32),(R Z6790 u68 68),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2339,(R Z7523 u82 82),Z2339,Z2339⟩,Z3688⟩,⟨⟨Z738,Z5230,Z738,Z738⟩,⟨Z1752,Z6900,Z1752,Z1752⟩,⟨Z2648,(R Z7688 u89 89),Z2648,Z2648⟩,Z4062⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5759,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7094 u82 82),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2985,Z4278⟩⟩,⟨⟨⟨Z283,(R Z4622 u103 103),Z283,Z283⟩,⟨(R u75 Z1405 75),Z6613,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u75 Z2230 75),(R Z7403 u82 82),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3333⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5063,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1560 96),(R (R Z6809 u68 68) u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2363 48),(R Z7546 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3761⟩,⟨⟨Z777,Z5259,Z777,Z777⟩,⟨Z1820,(R (R Z6948 u82 82) u89 89),Z1820,Z1820⟩,⟨(R u54 Z2748 54),(R Z7717 u89 89),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z4114⟩,⟨⟨(R u21 Z1163 21),Z6035,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2035 48),Z7128,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u127 Z3031 127),Z4346⟩⟩,⟨⟨⟨(R u3 Z306 3),Z4698,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R u96 Z1446 96),(R Z6731 u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),(R Z7435 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3452⟩,⟨⟨Z618,Z5104,Z618,Z618⟩,⟨(R u96 Z1606 96),(R (R Z6838 u68 68) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2456 48),(R (R Z7587 u83 83) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3863⟩,⟨⟨(R u3 Z953 3),Z5298,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R Z1866 u68 68),(R Z6968 u83 83),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2836 u103 103) u115 115),Z7820,(R (R Z2836 u103 103) u115 115),(R (R Z2836 u103 103) u115 115)⟩,Z4172⟩,⟨⟨(R u32 Z1216 32),Z6193,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7161,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,Z3081,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4502,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1309,(R (R Z6349 u82 82) u83 83),Z1309,Z1309⟩,⟨Z2166,(R Z7219 u83 83),Z2166,Z2166⟩,(R u127 Z3147 127)⟩,⟨⟨Z389,Z4782,Z389,Z389⟩,⟨Z1485,(R Z6760 u68 68),Z1485,Z1485⟩,⟨Z2313,(R (R Z7495 u82 82) u83 83),Z2313,Z2313⟩,Z3616⟩,⟨⟨Z692,Z5184,Z692,Z692⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6872 u68 68),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u113 Z2517 113),(R Z7611 u83 83),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z4010⟩,⟨⟨(R u21 Z1044 21),Z5537,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u54 Z1932 54),Z7074,(R u54 Z1932 54),(R u54 Z1932 54)⟩,(R u113 Z2936 113),Z4238⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4566,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1358 u82 82) u89 89),(R Z6415 u83 83),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2203,Z7256,Z2203,Z2203⟩,(R u127 Z3251 127)⟩,⟨⟨Z501,Z4932,Z501,Z501⟩,⟨(R u32 Z1532 32),(R (R (R Z6795 u68 68) u82 82) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2343 u110 110),(R Z7528 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3716⟩,⟨⟨(R Z746 u11 11),Z5236,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1762,Z6907,Z1762,Z1762⟩,⟨Z2671,(R Z7697 u89 89),Z2671,Z2671⟩,Z4070⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5895,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1988,(R Z7099 u83 83),Z1988,Z1988⟩,Z2991,Z4294⟩⟩,⟨⟨⟨Z289,(R Z4638 u103 103),Z289,Z289⟩,⟨(R u32 Z1418 32),(R Z6714 u68 68),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u75 Z2235 75),(R Z7410 u82 82),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3392⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5067,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1574 32),(R (R Z6814 u68 68) u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2403 48),(R Z7554 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3826⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5263,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1834,(R Z6952 u82 82),Z1834,Z1834⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z7727 u89 89),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z4130⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z6110,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2047 48),Z7137,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3049 u115 115),Z4362⟩⟩,⟨⟨⟨(R u3 Z319 3),Z4722,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u96 Z1456 96),(R (R Z6737 u68 68) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),(R Z7441 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3460⟩,⟨⟨Z634,Z5138,Z634,Z634⟩,⟨(R u32 Z1628 32),(R Z6842 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2460 48),(R Z7591 u83 83),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3875⟩,⟨⟨Z992,Z5307,Z992,Z992⟩,⟨(R Z1870 u68 68),(R Z6991 u89 89),(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R u54 Z2853 54),Z4190⟩,⟨⟨(R u96 Z1229 96),Z6218,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2110,(R Z7189 u83 83),Z2110,Z2110⟩,Z3092,Z4434⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z4522 u103 103),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1317,(R (R Z6359 u82 82) u89 89),Z1317,Z1317⟩,⟨Z2176,(R Z7224 u83 83),Z2176,Z2176⟩,Z3165⟩,⟨⟨Z403,Z4804,Z403,Z403⟩,⟨Z1508,(R (R Z6779 u68 68) u82 82),Z1508,Z1508⟩,⟨Z2319,(R (R Z7500 u82 82) u83 83),Z2319,Z2319⟩,Z3620⟩,⟨⟨Z702,Z5211,Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6887 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7617 u83 83),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4026⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5712,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1951,(R (R Z7082 u82 82) u83 83),Z1951,Z1951⟩,Z2962,Z4248⟩⟩,⟨⟨⟨Z247,Z4582,Z247,Z247⟩,⟨Z1364,(R Z6433 u83 83),Z1364,Z1364⟩,⟨Z2217,Z7277,Z2217,Z2217⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z507 u73 73),Z4945,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1546 96),(R (R Z6799 u68 68) u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2349 48),(R Z7533 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3724⟩,⟨⟨(R u75 Z761 75),Z5242,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u3 Z1772 3),Z6916,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R Z2675 u115 115),(R Z7704 u89 89),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z4082⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R (R Z5977 u68 68) u83 83),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1992,(R Z7104 u83 83),Z1992,Z1992⟩,Z2996,Z4314⟩⟩,⟨⟨⟨Z294,Z4658,Z294,Z294⟩,⟨(R u32 Z1425 32),(R (R Z6720 u68 68) u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),(R Z7415 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3399⟩,⟨⟨Z581,Z5071,Z581,Z581⟩,⟨(R u32 Z1580 32),(R (R Z6829 u68 68) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2410 48),(R (R Z7578 u83 83) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3830⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5272,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1845,(R Z6958 u82 82),Z1845,Z1845⟩,⟨Z2787,Z7769,Z2787,Z2787⟩,Z4146⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z6158,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u112 Z2070 112),Z7142,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3056,Z4382⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u103 103),Z4753,(R (R Z348 u67 67) u103 103),(R (R Z348 u67 67) u103 103)⟩,⟨Z1466,(R Z6741 u68 68),Z1466,Z1466⟩,⟨(R u112 Z2285 112),Z7454,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3467⟩,⟨⟨Z648,Z5143,Z648,Z648⟩,⟨(R u32 Z1634 32),(R Z6848 u68 68),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2471 48),(R Z7596 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3879⟩,⟨⟨Z1002,Z5368,Z1002,Z1002⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7008,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z2876,Z4202⟩,⟨⟨(R u96 Z1238 96),(R Z6294 u82 82),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2135 u73 73),(R (R Z7204 u82 82) u89 89),(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R Z3101 u128 128),Z4450⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4474,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1247 96),Z6318,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2146,(R Z7209 u82 82),Z2146,Z2146⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨Z356,Z4770,Z356,Z356⟩,⟨(R u21 Z1477 21),(R Z6747 u68 68),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2300,Z7473,Z2300,Z2300⟩,Z3564⟩,⟨⟨(R Z666 u73 73),Z5158,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1646 96),(R Z6855 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2483 112),(R Z7602 u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3984⟩,⟨⟨Z1015,Z5441,Z1015,Z1015⟩,⟨(R Z1920 u103 103),Z7044,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z2891 u128 128),Z4218⟩⟩,⟨⟨⟨(R u3 Z151 3),Z4538,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1330,(R Z6373 u82 82),Z1330,Z1330⟩,⟨(R Z2184 u110 110),(R Z7240 u89 89),(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3191⟩,⟨⟨Z472,Z4854,Z472,Z472⟩,⟨Z1519,(R Z6785 u68 68),Z1519,Z1519⟩,⟨Z2336,(R (R Z7520 u82 82) u89 89),Z2336,Z2336⟩,Z3671⟩,⟨⟨(R Z721 u110 110),Z5222,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6897,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2645,(R Z7627 u83 83),Z2645,Z2645⟩,Z4050⟩,⟨⟨(R u21 Z1100 21),Z5744,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1972 u110 110),(R Z7089 u82 82),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2979,Z4266⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4606,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1378,Z6534,Z1378,Z1378⟩,⟨Z2226,(R (R Z7400 u82 82) u89 89),Z2226,Z2226⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u75 Z545 75),Z5059,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1557 96),(R (R Z6805 u68 68) u82 82),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2360 48),(R Z7539 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3758⟩,⟨⟨(R u75 Z767 75),Z5254,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R (R Z1814 u67 67) u103 103) u115 115),Z6939,(R (R (R Z1814 u67 67) u103 103) u115 115),(R (R (R Z1814 u67 67) u103 103) u115 115)⟩,⟨(R u113 Z2719 113),(R Z7711 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4102⟩,⟨⟨(R u21 Z1159 21),(R Z6005 u68 68),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2002,(R Z7122 u89 89),Z2002,Z2002⟩,(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187),Z4334⟩⟩,⟨⟨⟨Z299,Z4682,Z299,Z299⟩,⟨(R u96 Z1440 96),(R Z6728 u68 68),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2255 48),(R Z7421 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3437⟩,⟨⟨(R u75 Z595 75),Z5093,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1603 96),(R (R Z6835 u68 68) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R (R Z7584 u83 83) u89 89),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3860⟩,⟨⟨Z941,(R Z5289 u103 103),Z941,Z941⟩,⟨Z1856,(R Z6964 u83 83),Z1856,Z1856⟩,⟨(R u127 Z2815 127),Z7785,(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z4162⟩,⟨⟨(R u32 Z1210 32),(R Z6177 u82 82),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2079 u103 103),Z7154,(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z3077,Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4490,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6338,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2162,(R (R Z7216 u83 83) u89 89),Z2162,Z2162⟩,Z3141⟩,⟨⟨Z379,Z4779,Z379,Z379⟩,⟨Z1482,(R (R Z6753 u68 68) u89 89),Z1482,Z1482⟩,⟨Z2306,(R (R Z7492 u82 82) u83 83),Z2306,Z2306⟩,Z3591⟩,⟨⟨Z671,Z5173,Z671,Z671⟩,⟨(R u96 Z1652 96),(R Z6863 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2508 113),(R Z7606 u83 83),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3998⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),Z5464,(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,⟨(R u54 Z1927 54),(R Z7071 u89 89),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u113 Z2927 113),Z4230⟩⟩,⟨⟨⟨Z161,Z4556,Z161,Z161⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z6406 u83 83) u89 89),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2189,(R Z7247 u89 89),Z2189,Z2189⟩,(R (R (R Z3210 u110 110) u118 118) u128 128)⟩,⟨⟨Z497,Z4923,Z497,Z497⟩,⟨(R u32 Z1523 32),(R Z6791 u68 68),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2340,(R Z7524 u82 82),Z2340,Z2340⟩,Z3707⟩,⟨⟨Z739,Z5231,Z739,Z739⟩,⟨Z1759,(R Z6903 u82 82),Z1759,Z1759⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7689 u89 89),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4064⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5800,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1978,(R (R Z7096 u83 83) u89 89),Z1978,Z1978⟩,Z2988,(R Z4282 u103 103)⟩⟩,⟨⟨⟨Z284,(R Z4626 u103 103),Z284,Z284⟩,⟨(R (R Z1408 u83 83) u89 89),Z6641,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u75 Z2231 75),(R Z7404 u82 82),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3335⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5064,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1561 96),(R (R Z6810 u68 68) u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2364 48),(R Z7549 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3762⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5260 u103 103),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1821,(R Z6949 u82 82),Z1821,Z1821⟩,⟨(R u54 Z2749 54),(R Z7719 u89 89),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z4122⟩,⟨⟨(R u21 Z1164 21),Z6042,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2038 48),Z7129,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u127 Z3032 127),Z4350⟩⟩,⟨⟨⟨Z308,Z4702,Z308,Z308⟩,⟨(R u96 Z1450 96),(R Z6733 u68 68),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),(R Z7436 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3455⟩,⟨⟨Z621,Z5110,Z621,Z621⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z6839 u68 68),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u48 Z2457 48),(R Z7588 u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3864⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5303,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R Z1867 u68 68),(R Z6970 u83 83),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2840,Z7837,Z2840,Z2840⟩,Z4174⟩,⟨⟨(R u32 Z1218 32),Z6198,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7167,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3082,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4506,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1313,(R (R Z6350 u82 82) u83 83),Z1313,Z1313⟩,⟨Z2170,(R Z7220 u83 83),Z2170,Z2170⟩,Z3156⟩,⟨⟨Z395,Z4800,Z395,Z395⟩,⟨(R u21 Z1486 21),(R Z6761 u68 68),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2314,(R (R Z7497 u82 82) u83 83),Z2314,Z2314⟩,Z3617⟩,⟨⟨Z694,Z5185,Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6873 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),(R Z7612 u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z4014⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5603,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1934 54),Z7076,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2946,Z4240⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4570,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1359 u82 82),(R Z6422 u83 83),(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R Z2212 u11 11),Z7261,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R u127 Z3252 127)⟩,⟨⟨Z503,Z4933,Z503,Z503⟩,⟨(R u32 Z1533 32),(R (R Z6796 u68 68) u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2344 u110 110),(R Z7530 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3718⟩,⟨⟨(R Z747 u11 11),Z5238,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1763,Z6908,Z1763,Z1763⟩,⟨Z2672,(R Z7699 u89 89),Z2672,Z2672⟩,Z4074⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5951,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1989,(R Z7100 u83 83),Z1989,Z1989⟩,Z2993,Z4298⟩⟩,⟨⟨⟨Z291,(R Z4642 u103 103),Z291,Z291⟩,⟨(R u32 Z1419 32),(R Z6716 u68 68),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2236,(R (R Z7412 u83 83) u89 89),Z2236,Z2236⟩,Z3394⟩,⟨⟨Z565,Z5068,Z565,Z565⟩,⟨(R u32 Z1575 32),(R (R Z6815 u68 68) u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2405 48),(R Z7555 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3827⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5264,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1840,(R Z6953 u82 82),Z1840,Z1840⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z7734,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z4134⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z6111,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2048 48),Z7138,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3052,Z4370⟩⟩,⟨⟨⟨Z320,Z4734,Z320,Z320⟩,⟨(R u96 Z1457 96),(R Z6738 u68 68),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),Z7444,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3463⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z5140 u103 103),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1629 32),(R Z6844 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2461 48),(R Z7593 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3876⟩,⟨⟨Z993,Z5308,Z993,Z993⟩,⟨Z1871,Z6994,Z1871,Z1871⟩,Z2865,Z4194⟩,⟨⟨(R u96 Z1232 96),Z6221,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2131 u73 73),(R Z7191 u89 89),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3093,(R Z4438 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4526,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1321,(R Z6361 u82 82),Z1321,Z1321⟩,⟨Z2177,(R Z7225 u83 83),Z2177,Z2177⟩,(R u54 Z3166 54)⟩,⟨⟨(R Z404 u68 68),Z4806,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z6780 u68 68) u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2332,(R (R Z7513 u82 82) u89 89),Z2332,Z2332⟩,Z3652⟩,⟨⟨Z703,Z5213,Z703,Z703⟩,⟨Z1712,(R Z6888 u83 83),Z1712,Z1712⟩,⟨(R u113 Z2551 113),(R Z7619 u83 83),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4030⟩,⟨⟨Z1095,Z5720,Z1095,Z1095⟩,⟨Z1954,(R (R Z7084 u82 82) u89 89),Z1954,Z1954⟩,Z2965,Z4254⟩⟩,⟨⟨⟨Z261,(R Z4590 u103 103),Z261,Z261⟩,⟨Z1369,(R Z6435 u83 83),Z1369,Z1369⟩,⟨Z2218,Z7280,Z2218,Z2218⟩,(R (R u127 Z3258 127) u128 128)⟩,⟨⟨(R Z508 u73 73),Z4957,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1547 96),(R (R Z6800 u68 68) u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2350 48),(R Z7535 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3733⟩,⟨⟨(R u75 Z762 75),Z5243,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u3 Z1774 3),(R Z6932 u82 82),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R Z2676 u115 115),(R Z7705 u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z4086⟩,⟨⟨Z1148,(R (R Z5978 u68 68) u83 83),Z1148,Z1148⟩,⟨Z1993,(R Z7105 u83 83),Z1993,Z1993⟩,Z2997,Z4318⟩⟩,⟨⟨⟨Z295,Z4662,Z295,Z295⟩,⟨(R u32 Z1426 32),(R Z6723 u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),(R Z7416 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3432⟩,⟨⟨(R Z588 u11 11),Z5073,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1599 96),(R (R Z6830 u68 68) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2427 u63 63) u175 175),(R (R Z7579 u83 83) u89 89),(R (R Z2427 u63 63) u175 175),(R (R Z2427 u63 63) u175 175)⟩,Z3831⟩,⟨⟨Z894,Z5280,Z894,Z894⟩,⟨Z1846,(R (R Z6960 u83 83) u89 89),Z1846,Z1846⟩,⟨Z2797,Z7775,Z2797,Z2797⟩,Z4148⟩,⟨⟨Z1201,Z6159,Z1201,Z1201⟩,⟨(R u112 Z2071 112),Z7143,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3060,Z4386⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u103 103),Z4757,(R (R Z349 u67 67) u103 103),(R (R Z349 u67 67) u103 103)⟩,⟨(R u21 Z1471 21),(R Z6742 u68 68),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u112 Z2286 112),Z7458,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3510⟩,⟨⟨Z653,Z5144,Z653,Z653⟩,⟨(R u32 Z1642 32),(R Z6850 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),(R Z7597 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3881⟩,⟨⟨Z1005,(R Z5374 u103 103),Z1005,Z1005⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z7021,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z2885,Z4206⟩,⟨⟨(R u96 Z1241 96),(R Z6298 u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,(R Z7205 u82 82),Z2136,Z2136⟩,(R Z3103 u128 128),Z4454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4478,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1250,Z6322,Z1250,Z1250⟩,⟨Z2153,(R Z7211 u82 82),Z2153,Z2153⟩,(R u127 Z3133 127)⟩,⟨⟨Z357,Z4771,Z357,Z357⟩,⟨Z1478,(R Z6749 u68 68),Z1478,Z1478⟩,⟨Z2302,Z7475,Z2302,Z2302⟩,Z3578⟩,⟨⟨(R Z667 u73 73),Z5160,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1648 96),(R Z6857 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2485 112),(R Z7603 u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3986⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),Z5455,(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨Z1922,Z7050,Z1922,Z1922⟩,(R (R Z2892 u118 118) u128 128),(R Z4222 u103 103)⟩⟩,⟨⟨⟨Z158,Z4542,Z158,Z158⟩,⟨Z1349,(R Z6377 u82 82),Z1349,Z1349⟩,⟨(R Z2185 u110 110),(R Z7241 u89 89),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R (R (R Z3205 u110 110) u118 118) u128 128)⟩,⟨⟨Z475,Z4904,Z475,Z475⟩,⟨(R u32 Z1520 32),(R Z6786 u68 68),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2337,(R (R Z7521 u82 82) u89 89),Z2337,Z2337⟩,Z3680⟩,⟨⟨(R Z723 u110 110),Z5224,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6898,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2646,(R Z7630 u83 83),Z2646,Z2646⟩,Z4054⟩,⟨⟨(R u21 Z1101 21),Z5745,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7091 u82 82),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2983,Z4270⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4610,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R Z1383 u11 11),Z6541,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2227,(R Z7401 u82 82),Z2227,Z2227⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u75 Z548 75),Z5060,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1558 96),(R (R (R Z6807 u68 68) u83 83) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2361 48),(R Z7540 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3759⟩,⟨⟨(R u75 Z768 75),Z5256,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),Z6945,(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,⟨(R u113 Z2724 113),(R Z7712 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4106⟩,⟨⟨(R u21 Z1160 21),(R Z6023 u68 68),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2030,(R Z7124 u89 89),Z2030,Z2030⟩,(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187),(R Z4338 u103 103)⟩⟩,⟨⟨⟨Z300,Z4686,Z300,Z300⟩,⟨(R u96 Z1444 96),(R Z6729 u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),(R Z7422 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3439⟩,⟨⟨(R u75 Z601 75),Z5097,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1604 96),(R (R Z6836 u68 68) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2434 112),(R (R Z7585 u83 83) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3861⟩,⟨⟨(R u3 Z942 3),(R Z5290 u103 103),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1858,(R Z6965 u83 83),Z1858,Z1858⟩,⟨(R u127 Z2822 127),Z7793,(R u127 Z2822 127),(R u127 Z2822 127)⟩,Z4166⟩,⟨⟨(R u32 Z1212 32),(R Z6178 u82 82),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2083,Z7159,Z2083,Z2083⟩,Z3078,Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4494,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6342,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2164,(R Z7217 u83 83),Z2164,Z2164⟩,(R u127 Z3143 127)⟩,⟨⟨Z382,Z4780,Z382,Z382⟩,⟨(R u21 Z1483 21),(R Z6757 u68 68),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2311,(R (R Z7493 u82 82) u83 83),Z2311,Z2311⟩,Z3614⟩,⟨⟨Z676,Z5176,Z676,Z676⟩,⟨(R u96 Z1653 96),(R Z6870 u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2510 113),(R Z7608 u83 83),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z4002⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z5476,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R u54 Z1930 54),Z7072,(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u113 Z2930 113),Z4234⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4558 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1356 u89 89),(R Z6409 u83 83),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2192,Z7251,Z2192,Z2192⟩,(R u127 Z3248 127)⟩,⟨⟨Z498,Z4926,Z498,Z498⟩,⟨(R u32 Z1530 32),(R Z6792 u68 68),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2341,(R Z7525 u82 82),Z2341,Z2341⟩,Z3708⟩,⟨⟨Z740,Z5232,Z740,Z740⟩,⟨Z1760,(R Z6904 u83 83),Z1760,Z1760⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7691 u89 89),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z4066⟩,⟨⟨(R u54 Z1114 54),Z5883,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1980,(R Z7097 u83 83),Z1980,Z1980⟩,Z2989,Z4286⟩⟩,⟨⟨⟨Z287,(R Z4630 u103 103),Z287,Z287⟩,⟨Z1413,Z6665,Z1413,Z1413⟩,⟨Z2232,(R Z7405 u82 82),Z2232,Z2232⟩,Z3337⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z5065 u103 103),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1570,(R (R Z6811 u68 68) u83 83),Z1570,Z1570⟩,⟨Z2401,(R Z7551 u82 82),Z2401,Z2401⟩,Z3763⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5261,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1822,(R Z6950 u82 82),Z1822,Z1822⟩,⟨(R u54 Z2750 54),(R Z7720 u89 89),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z4124⟩,⟨⟨Z1173,(R Z6045 u82 82),Z1173,Z1173⟩,⟨(R u48 Z2039 48),Z7133,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3035,Z4354⟩⟩,⟨⟨⟨Z309,Z4710,Z309,Z309⟩,⟨(R u96 Z1451 96),(R (R Z6734 u68 68) u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),(R Z7437 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3456⟩,⟨⟨Z622,Z5122,Z622,Z622⟩,⟨(R u127 (R u96 Z1608 96) 127),(R Z6840 u68 68),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u48 Z2458 48),(R Z7589 u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3873⟩,⟨⟨Z989,Z5304,Z989,Z989⟩,⟨(R Z1868 u68 68),(R Z6983 u89 89),(R Z1868 u68 68),(R Z1868 u68 68)⟩,(R u54 Z2841 54),Z4178⟩,⟨⟨(R u32 Z1219 32),Z6205,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7169,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3086,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4514,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1315,(R (R Z6351 u82 82) u83 83),Z1315,Z1315⟩,⟨Z2171,(R Z7221 u83 83),Z2171,Z2171⟩,Z3158⟩,⟨⟨(R Z400 u68 68),Z4801,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1489,(R Z6762 u68 68),Z1489,Z1489⟩,⟨Z2315,(R (R Z7498 u82 82) u83 83),Z2315,Z2315⟩,Z3618⟩,⟨⟨Z695,Z5197,Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6878 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2520 113),(R Z7614 u83 83),(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R Z4018 u103 103)⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5606,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1943 54),Z7078,(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z2958,Z4242⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4574,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1360,(R Z6425 u83 83),Z1360,Z1360⟩,⟨(R Z2213 u11 11),Z7262,(R Z2213 u11 11),(R Z2213 u11 11)⟩,(R u127 Z3254 127)⟩,⟨⟨Z504,Z4934,Z504,Z504⟩,⟨(R u32 Z1534 32),(R (R Z6797 u68 68) u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2345 u110 110),(R Z7531 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3719⟩,⟨⟨Z748,(R Z5239 u103 103),Z748,Z748⟩,⟨Z1765,Z6909,Z1765,Z1765⟩,⟨Z2673,(R Z7701 u89 89),Z2673,Z2673⟩,Z4078⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z5955 u68 68),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1990,(R Z7101 u83 83),Z1990,Z1990⟩,Z2994,Z4302⟩⟩,⟨⟨⟨Z292,Z4650,Z292,Z292⟩,⟨(R u32 Z1420 32),(R (R Z6717 u68 68) u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2242,(R Z7413 u83 83),Z2242,Z2242⟩,Z3395⟩,⟨⟨Z579,Z5069,Z579,Z579⟩,⟨(R u32 Z1577 32),(R (R Z6816 u68 68) u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2406 48),(R Z7561 u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3828⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5265,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1843,(R Z6955 u82 82),Z1843,Z1843⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z7737,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z4138⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z6115 u82 82),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2050 48),Z7139,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3054,Z4374⟩⟩,⟨⟨⟨Z334,Z4736,Z334,Z334⟩,⟨(R u96 Z1458 96),(R Z6739 u68 68),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),Z7446,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3464⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5141,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1631 32),(R Z6846 u68 68),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2466 48),(R Z7594 u83 83),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3877⟩,⟨⟨Z999,Z5310,Z999,Z999⟩,⟨Z1873,Z7006,Z1873,Z1873⟩,Z2872,Z4198⟩,⟨⟨(R u96 Z1235 96),Z6222,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2133 u73 73),Z7199,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3094,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z4530,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1327,(R Z6363 u82 82),Z1327,Z1327⟩,⟨Z2178,(R Z7226 u83 83),Z2178,Z2178⟩,(R u54 Z3175 54)⟩,⟨⟨(R Z405 u68 68),Z4808,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6782 u68 68) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2333,(R (R Z7514 u82 82) u89 89),Z2333,Z2333⟩,Z3654⟩,⟨⟨Z714,Z5217,Z714,Z714⟩,⟨Z1723,(R Z6890 u89 89),Z1723,Z1723⟩,⟨(R u113 Z2556 113),(R Z7620 u83 83),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4034⟩,⟨⟨(R u21 Z1096 21),(R Z5727 u103 103),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1957,(R Z7085 u82 82),Z1957,Z1957⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z4258⟩⟩,⟨⟨⟨Z262,Z4594,Z262,Z262⟩,⟨Z1371,(R Z6437 u83 83),Z1371,Z1371⟩,⟨(R u75 Z2219 75),Z7287,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨(R Z509 u73 73),Z5007,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1548 96),(R (R Z6802 u68 68) u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2351 48),(R Z7536 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3735⟩,⟨⟨(R u75 Z763 75),Z5244,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u3 Z1783 3),(R Z6933 u83 83),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R Z2677 u115 115),(R Z7706 u89 89),(R Z2677 u115 115),(R Z2677 u115 115)⟩,(R Z4090 u103 103)⟩,⟨⟨(R u21 Z1149 21),(R (R Z5979 u68 68) u83 83),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1996,(R Z7106 u83 83),Z1996,Z1996⟩,Z2998,Z4322⟩⟩,⟨⟨⟨Z296,Z4666,Z296,Z296⟩,⟨(R u32 Z1430 32),(R Z6724 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),(R Z7417 u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3433⟩,⟨⟨(R Z590 u11 11),Z5083,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1600 96),(R (R Z6831 u68 68) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2428 112),(R (R Z7580 u83 83) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3832⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5281,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1847,(R Z6961 u83 83),Z1847,Z1847⟩,⟨(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183),Z7781,(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183),(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183)⟩,Z4150⟩,⟨⟨(R u32 Z1203 32),Z6162,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2073 112),Z7144,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3061,(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R (R Z351 u67 67) u103 103),Z4763,(R (R Z351 u67 67) u103 103),(R (R Z351 u67 67) u103 103)⟩,⟨(R u21 Z1474 21),(R Z6744 u68 68),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2287 112),Z7460,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3515⟩,⟨⟨Z654,Z5145,Z654,Z654⟩,⟨(R u96 Z1643 96),(R Z6852 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),(R Z7598 u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3974⟩,⟨⟨Z1009,Z5379,Z1009,Z1009⟩,⟨Z1905,Z7024,Z1905,Z1905⟩,(R (R Z2887 u118 118) u128 128),Z4210⟩,⟨⟨(R u96 Z1242 96),(R Z6306 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2140,(R Z7206 u82 82),Z2140,Z2140⟩,(R Z3104 u128 128),Z4458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31848 ok31848)
