import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s26253 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 954857684640227372) (lf 548875) (lf 548875)) (node (lf 3825541145) (lf 8043708259921224646714) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 107761535320076) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672121417788) (lf 1098987168515063878) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 43433863553039) (lf 5829873768000938803216) (lf 43433863553039) (lf 43433863553039)) (node (lf 1548473) (lf 1157552656979132428) (lf 1548473) (lf 1548473)) (node (lf 16980353243) (lf 882783596854001678) (lf 16980353243) (lf 16980353243)) (lf 3473689)) (node (node (lf 31337759301653) (lf 9371720694350722990108) (lf 31337759301653) (lf 31337759301653)) (node (lf 128107668906183) (lf 17247387684) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500509225) (lf 1099005860212703252) (lf 66527500509225) (lf 66527500509225)) (lf 3457359)) (node (node (lf 163831125229612) (lf 7896107278036934131756) (lf 163831125229612) (lf 163831125229612)) (node (lf 16174948557) (lf 1157562559563251828) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040563618513108) (lf 115454224252964) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3391869))) (node (node (node (lf 1188989886728962057) (lf 1135002771931029550) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8254873651) (lf 9298276018015710412876) (lf 8254873651) (lf 8254873651)) (node (lf 9076798002144061472918) (lf 7748515293456293724172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445881521099733975230)) (node (node (lf 9346855575561) (lf 7895981161854204739600) (lf 9346855575561) (lf 9346855575561)) (node (lf 11953868503918762827842) (lf 1318932) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 8523604047) (lf 8560235084195285319694) (lf 8523604047) (lf 8523604047)) (lf 3195173)) (node (node (lf 85837127663781805736230924) (lf 9297978755151535980574) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15772377295) (lf 141302814277682) (lf 15772377295) (lf 15772377295)) (node (lf 1080992018976014504) (lf 945838390623223830) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3539291)) (node (node (lf 385039) (lf 9150666019036560490540) (lf 385039) (lf 385039)) (node (lf 120410953375891) (lf 1098953083653881864) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204444672183) (lf 1126008766681628708) (lf 140204444672183) (lf 140204444672183)) (lf 918813493921603600))) (node (node (node (lf 106507) (lf 963872580610580538) (lf 106507) (lf 106507)) (node (lf 16980091067) (lf 9372063014101892137072) (lf 16980091067) (lf 16980091067)) (node (lf 14564368585) (lf 882783596853755918) (lf 14564368585) (lf 14564368585)) (lf 3260675)) (node (node (lf 7674638256168252833928) (lf 9372080975723843518480) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 954875284611965060) (lf 10805755926) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 761937) (lf 15570108436) (lf 761937) (lf 761937)) (lf 3326259)) (node (node (lf 999903581619609750) (lf 8855247895680004816936) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 13758931085) (lf 1107993271278157892) (lf 13758931085) (lf 13758931085)) (node (lf 201219084517454) (lf 13153894450) (lf 201219084517454) (lf 201219084517454)) (lf 3211625)) (node (node (lf 11879686289) (lf 9150422829054728552500) (lf 11879686289) (lf 11879686289)) (node (lf 102762089264516544363790356) (lf 1044909887320375304) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775554777) (lf 1098987168514752562) (lf 136905775554777) (lf 136905775554777)) (lf 1134990677303123992))) (node (node (node (lf 112709673787525) (lf 1135020364117164099) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819325087) (lf 1044923633363648520) (lf 12819325087) (lf 12819325087)) (node (lf 16846151899) (lf 9529868302) (lf 16846151899) (lf 16846151899)) (lf 3211535)) (node (node (lf 1252047979033067543) (lf 9372026936926361485336) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 44535120453701) (lf 13288611910) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105553) (lf 945863679390810132) (lf 2105553) (lf 2105553)) (lf 3293509)) (node (node (lf 160532187676709) (lf 8043591158634331406380) (lf 160532187676709) (lf 160532187676709)) (node (lf 1712209) (lf 141301337915474) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 127556637229126) (lf 16577880275) (lf 16577880275)) (lf 3309941)) (node (node (lf 16376070325) (lf 9297996782744185028662) (lf 16376070325) (lf 16376070325)) (node (lf 48934106587207) (lf 9224317867551502254088) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204713140459) (lf 9076743947946906239044) (lf 140204713140459) (lf 140204713140459)) (lf 1134993975838007326)))) (node (node (node (node (lf 1204363) (lf 1116987273641484332) (lf 1204363) (lf 1204363)) (node (lf 12416639145) (lf 8855392020763685584954) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 137448349712396) (lf 135804653068499) (lf 135804653068499)) (node (lf 139105067049149) (lf 9076843034835289964626) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 96217938927759) (lf 7600761199080276983824) (lf 96217938927759) (lf 96217938927759)) (node (lf 1515697) (lf 725162012908371982) (lf 1515697) (lf 1515697)) (node (lf 14832803997) (lf 78072573739022) (lf 14832803997) (lf 14832803997)) (lf 3391773)) (node (node (lf 84628054252200188107210760) (lf 7379508363183486566428) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 128107668906181) (lf 141302814277668) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361843598065704) (lf 10066624534) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3227987)) (node (node (lf 1417261) (lf 9150503889449974857772) (lf 1417261) (lf 1417261)) (node (lf 16174948497) (lf 639585915219591176) (lf 16174948497) (lf 16174948497)) (node (lf 9298262528114529304756) (lf 891820483057057828) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3383707))) (node (node (node (lf 110511187370117) (lf 954862082686738484) (lf 110511187370117) (lf 110511187370117)) (node (lf 137451705696443) (lf 9372026966613175435342) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901719) (lf 891789699281633292) (lf 8120901719) (lf 8120901719)) (lf 1056895)) (node (node (lf 26939175837705) (lf 9297933711458680799248) (lf 26939175837705) (lf 26939175837705)) (node (lf 1459212463857246274) (lf 17247272980) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 14967070927) (lf 9224317870850037137422) (lf 14967070927) (lf 14967070927)) (lf 3326245)) (node (node (lf 120958896832669) (lf 9297996769550045495326) (lf 120958896832669) (lf 120958896832669)) (node (lf 128656686547082) (lf 141303619682354) (lf 128656686547082) (lf 128656686547082)) (node (lf 68727060930637) (lf 9224263832052555104278) (lf 68727060930637) (lf 68727060930637)) (lf 3440993)) (node (node (lf 3288719401) (lf 7822230230848925761582) (lf 3288719401) (lf 3288719401)) (node (lf 1089988771796639890) (lf 9127100424) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1144050661371822294) (lf 1126015363751493668) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 1080943082922860560))) (node (node (node (lf 1171595) (lf 1135009369000796218) (lf 1171595) (lf 1171595)) (node (lf 12684992669) (lf 17247862817) (lf 12684992669) (lf 12684992669)) (node (lf 14564270233) (lf 78072573493262) (lf 14564270233) (lf 14564270233)) (lf 3326211)) (node (node (lf 46731190542357) (lf 6641584554839210524696) (lf 46731190542357) (lf 46731190542357)) (node (lf 1630279) (lf 1157559254720086038) (lf 1630279) (lf 1630279)) (node (lf 1827037) (lf 16778215444) (lf 1827037) (lf 1827037)) (lf 3350935)) (node (node (lf 270367) (lf 9298239969427482083368) (lf 270367) (lf 270367)) (node (lf 990906280989720716) (lf 945864782056669254) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1974385) (lf 884786) (lf 1974385) (lf 1974385)) (lf 3342701)) (node (node (lf 16174686353) (lf 7822347327737772490804) (lf 16174686353) (lf 16174686353)) (node (lf 121510330785989) (lf 7748515291257270468616) (lf 121510330785989) (lf 121510330785989)) (node (lf 9445854497302812229816) (lf 1098993765584617522) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 783712101566103580))) (node (node (node (lf 112710479093893) (lf 1080981565829988419) (lf 112710479093893) (lf 112710479093893)) (node (lf 17114325175) (lf 1098966828892192776) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 9530343438) (lf 6241869909) (lf 6241869909)) (lf 3490065)) (node (node (lf 100615985504407) (lf 7379409283991684235292) (lf 100615985504407) (lf 100615985504407)) (node (lf 57729259986953) (lf 15570575464) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925349) (lf 1107993268392067092) (lf 1925349) (lf 1925349)) (lf 3260743)) (node (node (lf 1491112) (lf 9371756731943835041836) (lf 1491112) (lf 1491112)) (node (lf 5436465169) (lf 127554154233960) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 137452242026566) (lf 68727597867061) (lf 68727597867061)) (lf 3408249)) (node (node (lf 65424633258007) (lf 9371900852629469298742) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003847) (lf 78074720927756) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067032763) (lf 9076843027138708570180) (lf 139105067032763) (lf 139105067032763)) (lf 837761894164414504)))) (node (node (node (node (lf 13221601413) (lf 837765192699297838) (lf 13221601413) (lf 13221601413)) (node (lf 16711622837) (lf 9298239979323086733370) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164759) (lf 945832893064970252) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153060609204125884) (lf 1126015363751706706) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 113810124955787) (lf 8855148803294062952464) (lf 113810124955787) (lf 113810124955787)) (node (lf 2105521) (lf 1157540562485264398) (lf 2105521) (lf 2105521)) (node (lf 1826911) (lf 7748515294555805351950) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 972865490711134344) (lf 9371783744745506291740) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 7969930299079227113608) (lf 141303619682340) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899561) (lf 10067214358) (lf 136904835899561) (lf 136904835899561)) (lf 3391829)) (node (node (lf 59926403915789) (lf 9371873825534146887724) (lf 59926403915789) (lf 59926403915789)) (node (lf 1522263958689046594) (lf 9002650693891923230728) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 69827109511223) (lf 1098986069003108388) (lf 69827109511223) (lf 69827109511223)) (lf 3539327))) (node (node (node (lf 110512261243017) (lf 1144013269854871604) (lf 110512261243017) (lf 110512261243017)) (node (lf 1548349) (lf 9372026969911710318676) (lf 1548349) (lf 1548349)) (node (lf 5973385241) (lf 945832894810177548) (lf 5973385241) (lf 5973385241)) (lf 2105599)) (node (node (lf 82209907429036952849055752) (lf 7822230214356251344912) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 125908377215173) (lf 141301337702420) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587351) (lf 891795194289242132) (lf 17114587351) (lf 17114587351)) (lf 3244331)) (node (node (lf 52231030431767) (lf 9298140884738121613342) (lf 52231030431767) (lf 52231030431767)) (node (lf 59928551661581) (lf 1157533969039278148) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639378441600868428) (lf 13153894436) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3539297)) (node (node (lf 3288670225) (lf 9371783754641110941742) (lf 3288670225) (lf 3288670225)) (node (lf 64327403610195) (lf 134149546344456) (lf 64327403610195) (lf 64327403610195)) (node (lf 1144050111280234678) (lf 891820483057057842) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 774702703288090648))) (node (node (node (lf 42333143965709) (lf 1144024264971190339) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228341815) (lf 141296371138568) (lf 4228341815) (lf 4228341815)) (node (lf 1558297154291458130) (lf 82472901722126) (lf 1558297154291458130) (lf 1558297154291458130)) (lf 3482023)) (node (node (lf 1243039680132481045) (lf 7822194189957278826520) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1468220762355195970) (lf 2105380) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1826977) (lf 115454224138260) (lf 1826977) (lf 1826977)) (lf 3473729)) (node (node (lf 1319071) (lf 7527055302971760164908) (lf 1319071) (lf 1319071)) (node (lf 14027448519) (lf 108862456561734) (lf 14027448519) (lf 14027448519)) (node (lf 140753663492304) (lf 108864805060676) (lf 140753663492304) (lf 140753663492304)) (lf 3285391)) (node (node (lf 1482805) (lf 9298113875234985246772) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 9224254817156718952456) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827377979483) (lf 8560181070686570725444) (lf 69827377979483) (lf 69827377979483)) (lf 1144000075715338268))) (node (node (node (lf 7526974222789667537028) (lf 1144034160575987779) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1056825) (lf 10805673996) (lf 1056825) (lf 1056825)) (node (lf 6241820749) (lf 882783596853886990) (lf 6241820749) (lf 6241820749)) (lf 3293461)) (node (node (lf 118209782145171) (lf 9297870667660967264284) (lf 118209782145171) (lf 118209782145171)) (node (lf 99135754491495030974873608) (lf 2105452) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443580645) (lf 108858899480596) (lf 16443580645) (lf 16443580645)) (lf 3424585)) (node (node (lf 31338833158153) (lf 7600896322462261133356) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583965257) (lf 1157560359734657128) (lf 7583965257) (lf 7583965257)) (node (lf 1675405039931916340) (lf 137453047332946) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3506553)) (node (node (lf 12819292311) (lf 9372062982216054931510) (lf 12819292311) (lf 12819292311)) (node (lf 65426780905495) (lf 639588120148426764) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372081034554964132026) (lf 1126007667170312260) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 1116985074618228776)))) (node (node (node (node (lf 40134926016521) (lf 963865983540813870) (lf 40134926016521) (lf 40134926016521)) (node (lf 1531963) (lf 9372026963314640552008) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 1125976880844144652) (lf 135804116066455) (lf 135804116066455)) (lf 8523833407)) (node (node (lf 927837190414786698) (lf 6862963493724590800912) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 581699) (lf 1157559254183215118) (lf 581699) (lf 581699)) (node (lf 6376087583) (lf 9224254820455253835790) (lf 6376087583) (lf 6376087583)) (lf 3473695)) (node (node (lf 1286173) (lf 6641602572536254922782) (lf 1286173) (lf 1286173)) (node (lf 15772278989) (lf 141300398063666) (lf 15772278989) (lf 15772278989)) (node (lf 132506789159081) (lf 945838390623109142) (lf 132506789159081) (lf 132506789159081)) (lf 3424599)) (node (node (lf 103365905588364) (lf 9371909854331165917228) (lf 103365905588364) (lf 103365905588364)) (node (lf 118211795902611) (lf 891787497707831304) (lf 118211795902611) (lf 118211795902611)) (node (lf 1684412239320891446) (lf 1044943972181000228) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 774698305241579536))) (node (node (node (lf 900812294652502148) (lf 900822184887869498) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4094009373) (lf 9372081014206750490710) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 675618010907705358) (lf 14564384981) (lf 14564384981)) (lf 3162371)) (node (node (lf 6493974569610265067656) (lf 9150485859658302554128) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 117111747289221) (lf 141303619682324) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587295) (lf 409620) (lf 17114587295) (lf 17114587295)) (lf 3162419)) (node (node (lf 10551960982613844549646) (lf 9298275992726942973982) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 100344827939109294114897932) (lf 1157552660737228868) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523751503) (lf 884772) (lf 8523751503) (lf 8523751503)) (lf 3260771)) (node (node (lf 11879702697) (lf 9371765743541136310324) (lf 11879702697) (lf 11879702697)) (node (lf 64327403610133) (lf 1044909887320260616) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445950812216) (lf 1107993268392067122) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 927825091357073432))) (node (node (node (lf 112709673787531) (lf 1144026463994478659) (lf 112709673787531) (lf 112709673787531)) (node (lf 4228309039) (lf 882794046778015752) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139091) (lf 675618016679084046) (lf 138003542139091) (lf 138003542139091)) (lf 3211529)) (node (node (lf 47830836387863) (lf 9371765728147973521432) (lf 47830836387863) (lf 47830836387863)) (node (lf 13826064583) (lf 2105394) (lf 13826064583) (lf 13826064583)) (node (lf 1810593) (lf 108856349179924) (lf 1810593) (lf 1810593)) (lf 3178821)) (node (node (lf 29140078370853) (lf 7527082324569524437036) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893165199) (lf 1157562556476244038) (lf 13893165199) (lf 13893165199)) (node (lf 16577896691) (lf 134153572876356) (lf 16577896691) (lf 16577896691)) (lf 3482023)) (node (node (lf 64324987297813) (lf 9298239976024551850036) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098997070630109380) (lf 8560235080896750436360) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1702429936701104186) (lf 9224263857341322543172) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 837756396606275614))) (node (node (node (lf 7527046286980976582788) (lf 1144050653250650179) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1564857) (lf 141296639819788) (lf 1564857) (lf 1564857)) (node (lf 6241755165) (lf 78072573624334) (lf 6241755165) (lf 6241755165)) (lf 3326231)) (node (node (lf 963870386017198226) (lf 6862963500321660567580) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 119310502125765) (lf 17248993398) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 1044950569250865172) (lf 1908841) (lf 1908841)) (lf 3391821)) (node (node (lf 15637749897) (lf 8855274919476792344620) (lf 15637749897) (lf 15637749897)) (node (lf 14027448521) (lf 141303753916524) (lf 14027448521) (lf 14027448521)) (node (lf 136905641074869) (lf 16509747308) (lf 136905641074869) (lf 136905641074869)) (lf 3244411)) (node (node (lf 3825655833) (lf 9298059835337991585850) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215052822) (lf 76973061865484) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084845) (lf 9224317901636362715206) (lf 68727732084845) (lf 68727732084845)) (lf 837764093187670060))))) (node (node (node (node (node (lf 17314627594) (lf 963864884029186092) (lf 17314627594) (lf 17314627594)) (node (lf 8120639529) (lf 8855364999165921312826) (lf 8120639529) (lf 8120639529)) (node (lf 119311441649815) (lf 108861046964236) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792886373586534460) (lf 1126008766681940038) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 43433863667727) (lf 6346382602065745772560) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548465) (lf 141296640294924) (lf 1548465) (lf 1548465)) (node (lf 14832853149) (lf 891790796242960398) (lf 14832853149) (lf 14832853149)) (lf 3490073)) (node (node (lf 31337759301641) (lf 7379481341585722294300) (lf 31337759301641) (lf 31337759301641)) (node (lf 119310502125705) (lf 108862456250404) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361844068098120) (lf 134148204101652) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3539279)) (node (node (lf 163830319906826) (lf 8043681230626878980140) (lf 163830319906826) (lf 163830319906826)) (node (lf 14027432081) (lf 1157562559697469558) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618513076) (lf 7248166948) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 1144009971319988270) (lf 92918464454789) (lf 92918464454789)) (node (lf 11585104751533025091634) (lf 9372081008709192351820) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1777753) (lf 882782500026875916) (lf 1777753) (lf 1777753)) (lf 1153061709118423230)) (node (node (lf 26939175854093) (lf 8043555114444149587984) (lf 26939175854093) (lf 26939175854093)) (node (lf 11953868503918762827842) (lf 1056788) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6375989279) (lf 945833994321805326) (lf 6375989279) (lf 6375989279)) (lf 3227941)) (node (node (lf 121508719730829) (lf 9371765731446508404766) (lf 121508719730829) (lf 121508719730829)) (node (lf 14698537099) (lf 10805411890) (lf 14698537099) (lf 14698537099)) (node (lf 1117020815994978472) (lf 1044917583901769750) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3318163)) (node (node (lf 11879702671) (lf 9372026947921477763116) (lf 11879702671) (lf 11879702671)) (node (lf 133605361344659) (lf 675614713312362504) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775308983) (lf 1044950569250865188) (lf 136905775308983) (lf 136905775308983)) (lf 954842291477438480))) (node (node (node (lf 122891) (lf 981886979388497978) (lf 122891) (lf 122891)) (node (lf 12685058221) (lf 9372081028500401651824) (lf 12685058221) (lf 12685058221)) (node (lf 16711885013) (lf 891790796242714638) (lf 16711885013) (lf 16711885013)) (lf 3285391)) (node (node (lf 14161207443) (lf 6346382606463792283672) (lf 14161207443) (lf 14161207443)) (node (lf 1026932878649892996) (lf 88520752775190) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1056861) (lf 884756) (lf 1056861) (lf 1056861)) (lf 3506487)) (node (node (lf 999903581619609742) (lf 9371765736944066543656) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14832738445) (lf 1157560357318737988) (lf 14832738445) (lf 14832738445)) (node (lf 201219084517422) (lf 13288128562) (lf 201219084517422) (lf 201219084517422)) (lf 3342697)) (node (node (lf 16174686381) (lf 9371783757939645825076) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400518164) (lf 74774038855688) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775456473) (lf 1126008766681628722) (lf 136905775456473) (lf 136905775456473)) (lf 1143997876692082712))) (node (node (node (lf 95118293082253) (lf 1144027563506122819) (lf 95118293082253) (lf 95118293082253)) (node (lf 17114325179) (lf 1157552656710696968) (lf 17114325179) (lf 17114325179)) (node (lf 16846119123) (lf 107761669537806) (lf 16846119123) (lf 16846119123)) (lf 3408145)) (node (node (lf 87421443301523) (lf 9372080980121890029592) (lf 87421443301523) (lf 87421443301523)) (node (lf 48933166964805) (lf 17248600134) (lf 48933166964805) (lf 48933166964805)) (node (lf 1712289) (lf 1044942872669356052) (lf 1712289) (lf 1712289)) (lf 3342661)) (node (node (lf 12282355881) (lf 8855247897879028072492) (lf 12282355881) (lf 12282355881)) (node (lf 5436465229) (lf 1157559258746617938) (lf 5436465229) (lf 5436465229)) (node (lf 16846315731) (lf 13288439878) (lf 16846315731) (lf 16846315731)) (lf 3211639)) (node (node (lf 16376103093) (lf 9371846809433940754486) (lf 16376103093) (lf 16376103093)) (node (lf 65426915254355) (lf 1044909887589253128) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204713140443) (lf 9224317900536851087428) (lf 140204713140443) (lf 140204713140443)) (lf 1144001175226966046)))) (node (node (node (node (lf 9799024772) (lf 1135001672419401772) (lf 9799024772) (lf 9799024772)) (node (lf 12416639129) (lf 9298122885732774887482) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631447) (lf 76969169682444) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153060609606975708) (lf 9224416987425234813010) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 113810124972175) (lf 9371648630159615164432) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515681) (lf 10805690382) (lf 1515681) (lf 1515681)) (node (lf 16980353229) (lf 1098956382189010958) (lf 16980353229) (lf 16980353229)) (lf 3440925)) (node (node (lf 84628054252200188107194376) (lf 7379517370382741323804) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 119310502109321) (lf 10805411876) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803301) (lf 10066739222) (lf 136905372803301) (lf 136905372803301)) (lf 3277139)) (node (node (lf 3020201997) (lf 9371864818334892130348) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 639585916293333000) (lf 1728595) (lf 1728595)) (node (lf 9298276040562678857908) (lf 945863679390810148) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3408255))) (node (node (node (lf 92919001391241) (lf 981883680853614644) (lf 92919001391241) (lf 92919001391241)) (node (lf 137451705696443) (lf 9372081009808703979598) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401625) (lf 9002902897670079692812) (lf 5973401625) (lf 5973401625)) (lf 1056893)) (node (node (lf 44531361882121) (lf 9371720687753653223440) (lf 44531361882121) (lf 44531361882121)) (node (lf 117111747322053) (lf 10804936724) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587355) (lf 1125977980356362254) (lf 17114587355) (lf 17114587355)) (lf 3506473)) (node (node (lf 990895282853224588) (lf 9371783745845017919518) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 128657491853450) (lf 141303753916466) (lf 128657491853450) (lf 128657491853450)) (node (lf 68727060930605) (lf 8560235088593331830806) (lf 68727060930605) (lf 68727060930605)) (lf 3473761)) (node (node (lf 7583703087) (lf 7600896323561772761134) (lf 7583703087) (lf 7583703087)) (node (lf 1089990970819895442) (lf 9127215112) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1144050661371822262) (lf 1126027458379579428) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 1116971880478695440))) (node (node (node (lf 1155085) (lf 1144016568389754938) (lf 1155085) (lf 1155085)) (node (lf 16980091053) (lf 725156514947497992) (lf 16980091053) (lf 16980091053)) (node (lf 16711884953) (lf 1098956382188765198) (lf 16711884953) (lf 16711884953)) (lf 3350935)) (node (node (lf 46732801155093) (lf 8855193843688383250456) (lf 46732801155093) (lf 46732801155093)) (node (lf 47834058006599) (lf 1157560354231730198) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827033) (lf 3355738132) (lf 1827033) (lf 1827033)) (lf 3375425)) (node (node (lf 270365) (lf 9372026945722454507560) (lf 270365) (lf 270365)) (node (lf 1695823) (lf 1157540566243360838) (lf 1695823) (lf 1695823)) (node (lf 7584194665) (lf 16375513138) (lf 7584194665) (lf 7584194665)) (lf 3162479)) (node (node (lf 168228903354419) (lf 7896161325630509187124) (lf 168228903354419) (lf 168228903354419)) (node (lf 134705007206611) (lf 8560172030501967134728) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445854497302006923448) (lf 1099005860212703282) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 837755297094647836))) (node (node (node (lf 112711552835717) (lf 1144031961552699459) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226783) (lf 1157559253780561928) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 134149948997646) (lf 6241869901) (lf 6241869901)) (lf 3522833)) (node (node (lf 118208171548823) (lf 7600770212876601507868) (lf 118208171548823) (lf 118208171548823)) (node (lf 57729259970569) (lf 17248878696) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990885) (lf 1126007667169984532) (lf 1990885) (lf 1990885)) (lf 3293511)) (node (node (lf 1491118) (lf 9371765739143089799212) (lf 1491118) (lf 1491118)) (node (lf 5436448841) (lf 141302814310504) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 127557442535506) (lf 66528305913909) (lf 66528305913909)) (lf 3424633)) (node (node (lf 11437512784544570728470) (lf 9371909859828724056118) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 47834326425623) (lf 639588115316588556) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372081034555501134042) (lf 9224416979728653418564) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 900812289283219496)))) (node (node (node (node (lf 1122313) (lf 900815587818102830) (lf 1122313) (lf 1122313)) (node (lf 12416524441) (lf 9372026955618059157562) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068487) (lf 1044912086343516172) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089087) (lf 1099005860212736104) (lf 2089087) (lf 2089087))) (node (node (lf 113811198828687) (lf 9297870661063897497616) (lf 113811198828687) (lf 113811198828687)) (node (lf 2105505) (lf 1157552657113350158) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 8560172033800502018062) (lf 6376087639) (lf 6376087639)) (lf 3359007)) (node (node (lf 972878685320454294) (lf 9372026939125384740892) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8560262142083443769480) (lf 141303753916452) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108474212521) (lf 134150485868566) (lf 128108474212521) (lf 128108474212521)) (lf 3424597)) (node (node (lf 103365905588364) (lf 9150539918246993887276) (lf 103365905588364) (lf 103365905588364)) (node (lf 1522266157712302146) (lf 9126969352) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 66528440148023) (lf 1107993268392067108) (lf 66528440148023) (lf 66528440148023)) (lf 684626312694005776))) (node (node (node (lf 756688309946753156) (lf 927841584031490102) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 4094124061) (lf 9372081013107238862932) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 9076743917160580661260) (lf 8120901705) (lf 8120901705)) (lf 2105597)) (node (node (lf 79724190736521) (lf 9371765723749927010320) (lf 79724190736521) (lf 79724190736521)) (node (lf 117111478853765) (lf 141302814277652) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038111) (lf 1044917583901540372) (lf 14967038111) (lf 14967038111)) (lf 3260715)) (node (node (lf 10551816850933027094542) (lf 9371927861033094037534) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 12249124504285802504260) (lf 945863684692525124) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1639378441600868396) (lf 13288128548) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3162467)) (node (node (lf 7583703081) (lf 9298239972726016966702) (lf 7583703081) (lf 7583703081)) (node (lf 64327135158341) (lf 74770146426888) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 945863679390810162) (lf 2039929) (lf 2039929)) (lf 783709902542848024))) (node (node (node (lf 42334217707533) (lf 1080976068271767619) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228341807) (lf 10805641224) (lf 4228341807) (lf 4228341807)) (node (lf 12765696389844770185298) (lf 675618011847245838) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3514795)) (node (node (lf 1243039680132513813) (lf 7379508360984463310872) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1468220762757849154) (lf 409633) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1810649) (lf 7248052244) (lf 1810649) (lf 1810649)) (lf 3506497)) (node (node (lf 1319069) (lf 6715425585324827770924) (lf 1319069) (lf 1319069)) (node (lf 14027448463) (lf 141300532609094) (lf 14027448463) (lf 14027448463)) (node (lf 140753663492272) (lf 115461874925636) (lf 140753663492272) (lf 140753663492272)) (lf 3342703)) (node (node (lf 29140480991253) (lf 9371900851529957670964) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 891787500258377736) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827377979451) (lf 891820485607211076) (lf 69827377979451) (lf 69827377979451)) (lf 774706001822973982))) (node (node (node (lf 7527046280383705464964) (lf 1117024657037197379) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1056817) (lf 88520081571852) (lf 1056817) (lf 1056817)) (node (lf 8389369941) (lf 891790796242845710) (lf 8389369941) (lf 8389369941)) (lf 3326229)) (node (node (lf 118209782210711) (lf 7379454319987958022172) (lf 118209782210711) (lf 118209782210711)) (node (lf 99135754527527676485877768) (lf 16375881844) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 1098987168514752532) (lf 15638241477) (lf 15638241477)) (lf 3457353)) (node (node (lf 57727112224777) (lf 7822257251347178405932) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436416017) (lf 1157562558757945448) (lf 5436416017) (lf 5436416017)) (node (lf 1675407238955171892) (lf 15570141288) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3539321)) (node (node (lf 16577454263) (lf 9372080996614564446262) (lf 16577454263) (lf 16577454263)) (node (lf 103367511432038939215151174) (lf 9395404812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9298289549712696230074) (lf 9076897070334237114436) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1144006672785104936)))) (node (node (node (node (lf 40134926082057) (lf 981880382318731310) (lf 40134926082057) (lf 40134926082057)) (node (lf 8254890043) (lf 9372081006510169096264) (lf 8254890043) (lf 8254890043)) (node (lf 9076798002144061571270) (lf 891789696731332620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 115457138711704186634616894)) (node (node (lf 927837191354318991) (lf 7379472327789397770256) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 680003) (lf 1107974028549603342) (lf 680003) (lf 680003)) (node (lf 6376054863) (lf 7748524301755060109326) (lf 6376054863) (lf 6376054863)) (lf 3490079)) (node (node (lf 10478020867438799912972) (lf 8043555122140730982430) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13893214347) (lf 108862456250418) (lf 13893214347) (lf 13893214347)) (node (lf 136904835670185) (lf 1044917583901655062) (lf 136904835670185) (lf 136904835670185)) (lf 3359067)) (node (node (lf 12617883788) (lf 8855419034664868462636) (lf 12617883788) (lf 12617883788)) (node (lf 120410819158163) (lf 945830694041583624) (lf 120410819158163) (lf 120410819158163)) (node (lf 1684415537855774774) (lf 108858899480612) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 783705504496336912))) (node (node (node (lf 900812294652559497) (lf 918836583665786938) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8389107757) (lf 9372026973210245202010) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 9529622542) (lf 14564384969) (lf 14564384969)) (lf 3187075)) (node (node (lf 7674566190327676371080) (lf 9298059812248247402512) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 125907840311429) (lf 135250735710228) (lf 125907840311429) (lf 125907840311429)) (node (lf 778333) (lf 13153894420) (lf 778333) (lf 778333)) (lf 3195187)) (node (node (lf 86441664369572614550765582) (lf 9372080983420424912926) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14027432133) (lf 141300398391364) (lf 14027432133) (lf 14027432133)) (node (lf 8523751471) (lf 16375513124) (lf 8523751471) (lf 8523751471)) (lf 3309923)) (node (node (lf 11879702673) (lf 7379535397975390371892) (lf 11879702673) (lf 11879702673)) (node (lf 64327672045589) (lf 1098953083654012936) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445145505848) (lf 945864778902454322) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 981868287690825752))) (node (node (node (lf 112711552835723) (lf 981897974504865859) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228309023) (lf 1157532865501102088) (lf 4228309023) (lf 4228309023)) (node (lf 16846135515) (lf 9002686725987477143566) (lf 16846135515) (lf 16846135515)) (lf 3326217)) (node (node (lf 47832447000599) (lf 7379535382582227583000) (lf 47832447000599) (lf 47832447000599)) (node (lf 14362935495) (lf 13154656324) (lf 14362935495) (lf 14362935495)) (node (lf 1777873) (lf 115454224252948) (lf 1777873) (lf 1777873)) (lf 3195205)) (node (node (lf 1315079681447624741) (lf 7600869300864496861228) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14966972559) (lf 1044950573076250706) (lf 14966972559) (lf 14966972559)) (node (lf 16846332147) (lf 135253084520516) (lf 16846332147) (lf 16846332147)) (lf 3506545)) (node (node (lf 12617973941) (lf 9372026952319524274228) (lf 12617973941) (lf 12617973941)) (node (lf 1098999269653364932) (lf 945830695786921992) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1702428837122097210) (lf 8560235113882099269700) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 918821190502998046))) (node (node (node (lf 1171471) (lf 1144052852273938499) (lf 1171471) (lf 1171471)) (node (lf 1564849) (lf 882782501436162060) (lf 1564849) (lf 1564849)) (node (lf 8389369885) (lf 1098956382188896270) (lf 8389369885) (lf 8389369885)) (lf 3375385)) (node (node (lf 963870386419859607) (lf 7822194192156302082076) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 128106595147973) (lf 16778535034) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 115455969345556) (lf 66528037642313) (lf 66528037642313)) (lf 3457357)) (node (node (lf 1044936280432255112) (lf 9150422824656682041388) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 16174948559) (lf 141304022384748) (lf 16174948559) (lf 16174948559)) (node (lf 139104664461525) (lf 16778215532) (lf 139104664461525) (lf 139104664461525)) (lf 3277179)) (node (node (lf 8120639543) (lf 9371846811632964010042) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 1125976880844013580) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732019293) (lf 1044943972449714246) (lf 68727732019293) (lf 68727732019293)) (lf 900814488306475052))))) (node (node (node (node (node (lf 1138821) (lf 981879282807103532) (lf 1138821) (lf 1138821)) (node (lf 8120639513) (lf 9298086856935755857978) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415255) (lf 115458116829196) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067245789) (lf 1044950569519480914) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9961593105863934074890) (lf 6420169578360718196752) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1548449) (lf 88520215658510) (lf 1548449) (lf 1548449)) (node (lf 14832804045) (lf 945833992576712718) (lf 14832804045) (lf 14832804045)) (lf 3522841)) (node (node (lf 48929945346057) (lf 7527055294175667142684) (lf 48929945346057) (lf 48929945346057)) (node (lf 128106595147913) (lf 141301337702436) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621361844068098088) (lf 135247849947156) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3162451)) (node (node (lf 163831125213194) (lf 8855337969871575646252) (lf 163831125213194) (lf 163831125213194)) (node (lf 16174948553) (lf 630578717038575624) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618382004) (lf 134148203626532) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3506557))) (node (node (node (lf 110510650499205) (lf 837768491234181172) (lf 110510650499205) (lf 110510650499205)) (node (lf 12752224443) (lf 9298140911126400680014) (lf 12752224443) (lf 12752224443)) (node (lf 5973401685) (lf 7748524300655548481548) (lf 5973401685) (lf 5973401685)) (lf 1153061708849987774)) (node (node (lf 44531361898509) (lf 8855211853688846254096) (lf 44531361898509) (lf 44531361898509)) (node (lf 1459208065542299714) (lf 2105364) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 8523603999) (lf 9002956941965119864846) (lf 8523603999) (lf 8523603999)) (lf 3260709)) (node (node (lf 103364831715468) (lf 8043618172535514284062) (lf 103364831715468) (lf 103364831715468)) (node (lf 128657491869900) (lf 17247862834) (lf 128657491869900) (lf 128657491869900)) (node (lf 1117024664621220008) (lf 8560172038198548529174) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3375457)) (node (node (lf 12819226767) (lf 9298276000423524368428) (lf 12819226767) (lf 12819226767)) (node (lf 1089990970954121427) (lf 7748308125674411048968) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 135805995245751) (lf 115455969345572) (lf 135805995245751) (lf 135805995245751)) (lf 963849490866397200))) (node (node (node (lf 9597722763) (lf 1080966172667043898) (lf 9597722763) (lf 9597722763)) (node (lf 12685058205) (lf 9372081032898448162936) (lf 12685058205) (lf 12685058205)) (node (lf 14564368537) (lf 945833992576466958) (lf 14564368537) (lf 14564368537)) (lf 3293443)) (node (node (lf 14094090387) (lf 7379400274593406222360) (lf 14094090387) (lf 14094090387)) (node (lf 1026937276696404100) (lf 1157552657650221078) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 729169) (lf 16375513108) (lf 729169) (lf 729169)) (lf 3522871)) (node (node (lf 8191210140627843072142) (lf 9371846801737359360040) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912724033677) (lf 1157562556342026308) (lf 114912724033677) (lf 114912724033677)) (node (lf 201218144714798) (lf 14093533234) (lf 201218144714798) (lf 201218144714798)) (lf 3178861)) (node (node (lf 11879653521) (lf 7822338320538517733428) (lf 11879653521) (lf 11879653521)) (node (lf 119311307530437) (lf 1098953083654127624) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641238745) (lf 1044950569250865202) (lf 136905641238745) (lf 136905641238745)) (lf 711654507528044572))) (node (node (node (lf 112710479126669) (lf 1080980466318344259) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819292335) (lf 88519813726216) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967399051474) (lf 108861181181966) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3440913)) (node (node (lf 100615582834835) (lf 6346391615862070296604) (lf 100615582834835) (lf 100615582834835)) (node (lf 57729259987013) (lf 14094180434) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445732885817342951584) (lf 107759387836436) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162439)) (node (node (lf 12215238824) (lf 9150395803058917769260) (lf 12215238824) (lf 12215238824)) (node (lf 5436465225) (lf 1157560358258262098) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 134153707094086) (lf 2007157) (lf 2007157)) (lf 3252619)) (node (node (lf 134153036562613) (lf 9371864823832450269238) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426915254295) (lf 9076842994153359736840) (lf 65426915254295) (lf 65426915254295)) (node (lf 139105067229403) (lf 1044942872938086468) (lf 139105067229403) (lf 139105067229403)) (lf 774711499381112872)))) (node (node (node (node (lf 9463472261) (lf 1144008871808360492) (lf 9463472261) (lf 9463472261)) (node (lf 16711622839) (lf 8855419042361449857082) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 882782497342259212) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606975676) (lf 1098993765584830546) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 113811198713999) (lf 6346391609265000529936) (lf 113811198713999) (lf 113811198713999)) (node (lf 2105529) (lf 17248141326) (lf 2105529) (lf 2105529)) (node (lf 14832738461) (lf 1107963581577969678) (lf 14832738461) (lf 14832738461)) (lf 3473693)) (node (node (lf 119307280507017) (lf 9371765730346996776988) (lf 119307280507017) (lf 119307280507017)) (node (lf 128106595131529) (lf 17247862820) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 107762206408726) (lf 132506789388489) (lf 132506789388489)) (lf 3293523)) (node (node (lf 7315234853) (lf 8043708252224643252268) (lf 7315234853) (lf 7315234853)) (node (lf 50033618231379) (lf 639585917232857096) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 1044942872669356068) (lf 2023543) (lf 2023543)) (lf 3441023))) (node (node (node (lf 110511187435657) (lf 1080962874132160564) (lf 110511187435657) (lf 110511187435657)) (node (lf 16778756283) (lf 9150666041026793046100) (lf 16778756283) (lf 16778756283)) (node (lf 5973385289) (lf 9224263826554996965388) (lf 5973385289) (lf 5973385289)) (lf 1056889)) (node (node (lf 82209907429036952849072140) (lf 7527055287578597376016) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 125907840344261) (lf 17247387668) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070879) (lf 9076897040647423164430) (lf 14967070879) (lf 14967070879)) (lf 3162411)) (node (node (lf 990895282853224588) (lf 7600977379558972555294) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 128657491869834) (lf 141304022384690) (lf 128657491869834) (lf 128657491869834)) (node (lf 62129722466349) (lf 945838392368316438) (lf 62129722466349) (lf 62129722466349)) (lf 3490145)) (node (node (lf 3288702993) (lf 8855274920576303972398) (lf 3288702993) (lf 3288702993)) (node (lf 1089990970954113170) (lf 107761266884616) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1117028513516011702) (lf 137447141638180) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 1134986279256612880))) (node (node (node (lf 15944059559947) (lf 1080973869248479299) (lf 15944059559947) (lf 15944059559947)) (node (lf 16980091037) (lf 1157502079175065608) (lf 16980091037) (lf 16980091037)) (node (lf 1794139) (lf 1107963581577723918) (lf 1794139) (lf 1794139)) (lf 3416479)) (node (node (lf 46732801187861) (lf 6641602569237720039448) (lf 46732801187861) (lf 46732801187861)) (node (lf 12027664488512367419458) (lf 1157562553255018518) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1827025) (lf 107756703219732) (lf 1827025) (lf 1827025)) (lf 3408193)) (node (node (lf 270361) (lf 9372080988917983051816) (lf 270361) (lf 270361)) (node (lf 5302181903) (lf 1044943976006484038) (lf 5302181903) (lf 5302181903)) (node (lf 7584161873) (lf 16509747250) (lf 7584161873) (lf 7584161873)) (lf 3211631)) (node (node (lf 168229171789875) (lf 8855392017465150701620) (lf 168229171789875) (lf 168229171789875)) (node (lf 134704470319301) (lf 882780301003620360) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445854496202495295672) (lf 134148204101682) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 918820090991370268))) (node (node (node (lf 112711552966797) (lf 1080983764853276739) (lf 112711552966797) (lf 112711552966797)) (node (lf 17114325167) (lf 141296639574028) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 137448483930126) (lf 8389369947) (lf 8389369947)) (lf 3178773)) (node (node (lf 118209782161559) (lf 8043492070646436053020) (lf 118209782161559) (lf 118209782161559)) (node (lf 99135754527527676485877828) (lf 884769) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990891) (lf 945864778902454292) (lf 1990891) (lf 1990891)) (lf 3342663)) (node (node (lf 1384489) (lf 7379535393577343860780) (lf 1384489) (lf 1384489)) (node (lf 7583965261) (lf 1099005863232700520) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 14093746258) (lf 68727329169461) (lf 68727329169461)) (lf 3449251)) (node (node (lf 12416639127) (lf 9298140897932261146678) (lf 12416639127) (lf 12416639127)) (node (lf 65426781003799) (lf 639588116256112652) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372081034555501134010) (lf 1098986069003436100) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 918826688061136936)))) (node (node (node (node (lf 22541666230281) (lf 918829986596020270) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622825) (lf 9298276008120105762874) (lf 16711622825) (lf 16711622825)) (node (lf 122609976533143) (lf 1098955282677268492) (lf 122609976533143) (lf 122609976533143)) (lf 8523833463)) (node (node (lf 783713206245908618) (lf 6420241635954756255760) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9445588753034933305504) (lf 141296774512654) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 882783599538503694) (lf 6376087631) (lf 6376087631)) (lf 3408159)) (node (node (lf 7969822190145161576584) (lf 9372080982320913285148) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8560262142083443753096) (lf 137449758998564) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803273) (lf 135249997512726) (lf 136905372803273) (lf 136905372803273)) (lf 3473749)) (node (node (lf 12617908397) (lf 9298113870836938735660) (lf 12617908397) (lf 12617908397)) (node (lf 1522266157846519874) (lf 74769206771720) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 69826975031351) (lf 1126007667169984548) (lf 69826975031351) (lf 69826975031351)) (lf 702640711203520528))) (node (node (node (lf 900803498022609028) (lf 1080963973643788342) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 4094074909) (lf 9150666042126304673878) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 9224317869750525509644) (lf 5973286937) (lf 5973286937)) (lf 2105593)) (node (node (lf 97316511015053) (lf 9371783738148436525072) (lf 97316511015053) (lf 97316511015053)) (node (lf 125907571875973) (lf 17247862804) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114587343) (lf 82470620020756) (lf 17114587343) (lf 17114587343)) (lf 3309867)) (node (node (lf 10551960966121102950414) (lf 9298239963929923944478) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 12249052440094493409292) (lf 1157540566109143108) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1639371844329504812) (lf 14093533220) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3195235)) (node (node (lf 7583703057) (lf 9372026949020989390894) (lf 7583703057) (lf 7583703057)) (node (lf 46734814781461) (lf 882780298319003656) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393833) (lf 1044942872669356082) (lf 66528440393833) (lf 66528440393833)) (lf 810731500307120152))) (node (node (node (lf 42334217805837) (lf 1117004865827602499) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228341791) (lf 88519813136392) (lf 4228341791) (lf 4228341791)) (node (lf 1558312547588472923) (lf 7231799294908138962958) (lf 1558312547588472923) (lf 1558312547588472923)) (lf 3547567)) (node (node (lf 1237015) (lf 7822230218754297856024) (lf 1237015) (lf 1237015)) (node (lf 118211393167559) (lf 1318962) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810641) (lf 134148203511828) (lf 1810641) (lf 1810641)) (lf 3522881)) (node (node (lf 1319065) (lf 6862999537914772619308) (lf 1319065) (lf 1319065)) (node (lf 114912858267791) (lf 1098987171535028294) (lf 114912858267791) (lf 114912858267791)) (node (lf 140753663295664) (lf 127556503011396) (lf 140753663295664) (lf 140753663295664)) (lf 3408241)) (node (node (lf 64324987412517) (lf 9298122882434240004148) (lf 64324987412517) (lf 64324987412517)) (node (lf 990910679573217476) (lf 9002902895471056437256) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 68727731871803) (lf 9002902928456405270596) (lf 68727731871803) (lf 68727731871803)) (lf 783713201077731358))) (node (node (node (lf 7527046286980976582794) (lf 1135039055815114819) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 96718788214909369626001440) (lf 141296639705100) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 945833992576598030) (lf 6241820701) (lf 6241820701)) (lf 3162391)) (node (node (lf 819742003801809042) (lf 8855193845887406506012) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 99135754527527676485861384) (lf 17248977012) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 1107994367903711252) (lf 16443547845) (lf 16443547845)) (lf 3490121)) (node (node (lf 10920940896786848227336) (lf 7896044227642150830124) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 7583965201) (lf 134151224066156) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576213) (lf 137454523727976) (lf 139104664576213) (lf 139104664576213)) (lf 3187075)) (node (node (lf 16577388695) (lf 7600959380553625829434) (lf 16577388695) (lf 16577388695)) (node (lf 103366625961301253300994070) (lf 76968230027276) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9372076526007534436538) (lf 8560235114981610897478) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 783720897659125804)))) (node (node (node (node (lf 1188989885655154697) (lf 1080959575597277230) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 4228341811) (lf 9150666036628746534988) (lf 4228341811) (lf 4228341811)) (node (lf 8191327264458147414166) (lf 945832893065084940) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204578889919)) (node (node (lf 927837191354310794) (lf 7600833256674315042832) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1613893) (lf 1157560353694859278) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 891790798793261070) (lf 8523604055) (lf 8523604055)) (lf 3522847)) (node (node (lf 10478164998020239958036) (lf 8855220868584682405918) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 15772377293) (lf 141301337702450) (lf 15772377293) (lf 15772377293)) (node (lf 1117024664621449416) (lf 882787994900512790) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3391835)) (node (node (lf 103365905588364) (lf 9298140892434703007788) (lf 103365905588364) (lf 103365905588364)) (node (lf 133604958691475) (lf 1044909887320129544) (lf 133604958691475) (lf 133604958691475)) (node (lf 140204444672243) (lf 1098987168514752548) (lf 140204444672243) (lf 140204444672243)) (lf 810727102260609040))) (node (node (node (lf 1138699) (lf 927843783054745658) (lf 1138699) (lf 1138699)) (node (lf 8389107741) (lf 9372081016405773746266) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 78067741655054) (lf 16711885015) (lf 16711885015)) (lf 3195139)) (node (node (lf 7674638256168252850316) (lf 7600977371862391160848) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 125908377182341) (lf 141303753916436) (lf 125908377182341) (lf 125908377182341)) (node (lf 778329) (lf 13288128532) (lf 778329) (lf 778329)) (lf 3277107)) (node (node (lf 855771900802154638) (lf 6641602578033813061672) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14027432077) (lf 1098986072023400516) (lf 14027432077) (lf 14027432077)) (node (lf 7583948847) (lf 16509747236) (lf 7583948847) (lf 7583948847)) (lf 3342691)) (node (node (lf 16174686383) (lf 7822257255745224917044) (lf 16174686383) (lf 16174686383)) (node (lf 64327135043605) (lf 891787497708077064) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955257345633878072) (lf 1044943972181000242) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1080947480969371672))) (node (node (node (lf 86321394720901) (lf 1080977167783411779) (lf 86321394720901) (lf 86321394720901)) (node (lf 8523341855) (lf 891801246032773128) (lf 8523341855) (lf 8523341855)) (node (lf 14967070931) (lf 9224047654872394416142) (lf 14967070931) (lf 14967070931)) (lf 3178765)) (node (node (lf 47832447049751) (lf 8855274908481676066840) (lf 47832447049751) (lf 47832447049751)) (node (lf 14362984647) (lf 13154394180) (lf 14362984647) (lf 14362984647)) (node (lf 2105561) (lf 127550328553492) (lf 2105561) (lf 2105561)) (lf 3227973)) (node (node (lf 160531650773029) (lf 7822230229749414133804) (lf 160531650773029) (lf 160531650773029)) (node (lf 122609439662223) (lf 1157552661676752978) (lf 122609439662223) (lf 122609439662223)) (node (lf 16443662547) (lf 137452107808836) (lf 16443662547) (lf 16443662547)) (lf 3178869)) (node (node (lf 134153036562613) (lf 9372080995515052818484) (lf 134153036562613) (lf 134153036562613)) (node (lf 1098999269854716100) (lf 9002956938666584981512) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1702429936633724986) (lf 945863681135755332) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 927828389891956766))) (node (node (node (lf 25840603766799) (lf 6346364587667236257808) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564833) (lf 945844441829752844) (lf 1564833) (lf 1564833)) (node (lf 14832853205) (lf 1107963581577854990) (lf 14832853205) (lf 14832853205)) (lf 3408153)) (node (node (lf 963870386419851410) (lf 8043555121041219354652) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 110514274869385) (lf 17249026170) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 1098993765584617492) (lf 66528037642281) (lf 66528037642281)) (lf 3539277)) (node (node (lf 3959808045) (lf 9297996777246626889772) (lf 3959808045) (lf 3959808045)) (node (lf 14027448465) (lf 1108019659557224564) (lf 14027448465) (lf 14027448465)) (node (lf 139104664330421) (lf 107756703334436) (lf 139104664330421) (lf 139104664330421)) (lf 3342715)) (node (node (lf 3825639449) (lf 8855355991966666555450) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 9395535884) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732019261) (lf 9003056051943247773766) (lf 68727732019261) (lf 68727732019261)) (lf 918828887084392492))))) (node (node (node (node (node (lf 1204357) (lf 1080958476085649452) (lf 1204357) (lf 1204357)) (node (lf 12416639157) (lf 9371873833230728282170) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 9396125708) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067245757) (lf 9003056058540317540434) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 96216999387275) (lf 7379400270195359711248) (lf 96216999387275) (lf 96216999387275)) (node (lf 2105533) (lf 141296773791758) (lf 2105533) (lf 2105533)) (node (lf 16980353237) (lf 1044913185855258638) (lf 16980353237) (lf 16980353237)) (lf 3375389)) (node (node (lf 84628054252200188107210772) (lf 7600842270470639566876) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 128107132035269) (lf 127554154201124) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621357445551554600) (lf 1126034055449444372) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3195219)) (node (node (lf 163831125229578) (lf 9150485875051465343020) (lf 163831125229578) (lf 163831125229578)) (node (lf 14027399313) (lf 7748263089678137262088) (lf 14027399313) (lf 14027399313)) (node (lf 9150688575524852891828) (lf 137447141163044) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3359103))) (node (node (node (lf 92919001325701) (lf 918833285130903604) (lf 92919001325701) (lf 92919001325701)) (node (lf 137451705696443) (lf 9371927887421373104206) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401673) (lf 8560181039900245147660) (lf 5973401673) (lf 5973401673)) (lf 2105473)) (node (node (lf 26939175854089) (lf 9150359758868735950864) (lf 26939175854089) (lf 26939175854089)) (node (lf 1459212463588810818) (lf 10804822036) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 14967070935) (lf 9076743918260092289038) (lf 14967070935) (lf 14967070935)) (lf 3309861)) (node (node (lf 120957017759884) (lf 8855274911780210950174) (lf 120957017759884) (lf 120957017759884)) (node (lf 119860593524874) (lf 134151224066098) (lf 119860593524874) (lf 119860593524874)) (node (lf 2056427) (lf 9076689879462610255894) (lf 2056427) (lf 2056427)) (lf 3408225)) (node (node (lf 104465417232526) (lf 9372080991117006307372) (lf 104465417232526) (lf 104465417232526)) (node (lf 981902380739747986) (lf 8559964864919107715080) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204310192311) (lf 1098993765584617508) (lf 140204310192311) (lf 140204310192311)) (lf 981863889644314640))) (node (node (node (lf 1155211) (lf 1116994970222878778) (lf 1155211) (lf 1155211)) (node (lf 16980091061) (lf 1319041) (lf 16980091061) (lf 16980091061)) (node (lf 16711885001) (lf 1044913185855012878) (lf 16711885001) (lf 16711885001)) (lf 3318163)) (node (node (lf 29139004497941) (lf 9297870665461944008728) (lf 29139004497941) (lf 29139004497941)) (node (lf 1026937276964839556) (lf 141297311383574) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 106390194915959185433296928) (lf 16509747220) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522875)) (node (node (lf 1318945) (lf 9150666016837537234984) (lf 1318945) (lf 1318945)) (node (lf 121509793800333) (lf 945864778902454305) (lf 121509793800333) (lf 121509793800333)) (node (lf 201219084238894) (lf 15570108466) (lf 201219084238894) (lf 201219084238894)) (lf 3244397)) (node (node (lf 16174686377) (lf 9371864822732938641460) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771155) (lf 1125974681821003784) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445854497302812360920) (lf 115455969345586) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 774704902311346204))) (node (node (node (lf 112711552868493) (lf 1144030862041055299) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819292319) (lf 141296371859464) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 127552879132686) (lf 1810525) (lf 1810525)) (lf 3457297)) (node (node (lf 118207768879251) (lf 6862900449926877265948) (lf 118207768879251) (lf 118207768879251)) (node (lf 40136939708425) (lf 17248698450) (lf 40136939708425) (lf 40136939708425)) (node (lf 2900034) (lf 1098986069003108372) (lf 2900034) (lf 2900034)) (lf 3211591)) (node (node (lf 1425576) (lf 9297969755648862617644) (lf 1425576) (lf 1425576)) (node (lf 7583965263) (lf 1157562557281550418) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 135253218738246) (lf 68727597867093) (lf 68727597867093)) (lf 3277175)) (node (node (lf 1499191) (lf 9371873831031705026614) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 1098953083654602760) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067163867) (lf 9003056050843736145988) (lf 139105067163867) (lf 139105067163867)) (lf 783718698635870248)))) (node (node (node (node (lf 13221568645) (lf 810743594935025710) (lf 13221568645) (lf 13221568645)) (node (lf 12416622761) (lf 9150666026733141884986) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 891789696731217932) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606779068) (lf 1108000964973789266) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 96217938911371) (lf 7526983229984559317008) (lf 96217938911371) (lf 96217938911371)) (node (lf 1450145) (lf 88520215904270) (lf 1450145) (lf 1450145)) (node (lf 16980353181) (lf 7305793436785970806798) (lf 16980353181) (lf 16980353181)) (lf 3490077)) (node (node (lf 828750302635278472) (lf 7379535384781250838556) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8560262142083443769540) (lf 134151224066084) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899593) (lf 127553416003606) (lf 136904835899593) (lf 136904835899593)) (lf 3342675)) (node (node (lf 7315234829) (lf 8855364991469339918380) (lf 7315234829) (lf 7315234829)) (node (lf 12470404365078758056002) (lf 7231763262812585050120) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 69827109511255) (lf 107759387836452) (lf 69827109511255) (lf 69827109511255)) (lf 3506559))) (node (node (node (lf 110512261177481) (lf 1135006070465912884) (lf 110512261177481) (lf 110512261177481)) (node (lf 16778772667) (lf 9298239993616737894484) (lf 16778772667) (lf 16778772667)) (node (lf 8120901717) (lf 8560235083095773691916) (lf 8120901717) (lf 8120901717)) (lf 1056881)) (node (node (lf 82209907429036952849072136) (lf 7379508356586416799760) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 112713432342661) (lf 107762944606228) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967038159) (lf 10066509844) (lf 14967038159) (lf 14967038159)) (lf 3195179)) (node (node (lf 52228882882575) (lf 8855419026968287068190) (lf 52228882882575) (lf 52228882882575)) (node (lf 1679437) (lf 891820489163980868) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 409636) (lf 68726792233005) (lf 68726792233005)) (lf 3514795)) (node (node (lf 7583703085) (lf 9297996778346138517550) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 127552476479496) (lf 1744981) (lf 1744981)) (node (lf 1144050661371592886) (lf 1126034055449444388) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 1143993478645571600))) (node (node (node (lf 24740957921293) (lf 1117002666804314179) (lf 24740957921293) (lf 24740957921293)) (node (lf 9298010295745849426076) (lf 74775447896072) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 12765696389844770185298) (lf 1125977980355641358) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3449251)) (node (node (lf 1243039678521868309) (lf 6862963498122637312024) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1468216364308684866) (lf 1318948) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 2105567) (lf 108856349065236) (lf 2105567) (lf 2105567)) (lf 3440961)) (node (node (lf 270353) (lf 6641611587432091074604) (lf 270353) (lf 270353)) (node (lf 12322848423588720590862) (lf 1157552660871446598) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 111225898279994892218925104) (lf 16778215474) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3244399)) (node (node (lf 168229171806259) (lf 9150539922645040398388) (lf 168229171806259) (lf 168229171806259)) (node (lf 134704738771141) (lf 9002893888271801679880) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056315) (lf 7748524331441874059332) (lf 2056315) (lf 2056315)) (lf 1080949679992627228))) (node (node (node (lf 6346382602072256233604) (lf 1135026961187029059) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 516145) (lf 1157507577001721868) (lf 516145) (lf 516145)) (node (lf 6241869853) (lf 78068681310222) (lf 6241869853) (lf 6241869853)) (lf 3277077)) (node (node (lf 118208171532435) (lf 8855148809891132719132) (lf 118208171532435) (lf 118208171532435)) (node (lf 99135164195684672269221896) (lf 1319020) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16242262244) (lf 1044943972181000212) (lf 16242262244) (lf 16242262244)) (lf 3408201)) (node (node (lf 26940786647049) (lf 7527109346167288709164) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436448785) (lf 1157559260223012968) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768852) (lf 134154512400466) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3473785)) (node (node (lf 16577405111) (lf 9372026953419035902006) (lf 16577405111) (lf 16577405111)) (node (lf 52232641372183) (lf 7231763265011608305676) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372081034555501002938) (lf 1107993268392394820) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 1080956277062393896)))) (node (node (node (node (lf 40133852274697) (lf 927837185984978990) (lf 40133852274697) (lf 40133852274697)) (node (lf 16711622809) (lf 9372062984415078187066) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068439) (lf 1107962482066227212) (lf 135804653068439) (lf 135804653068439)) (lf 8523833439)) (node (node (lf 927828394321764490) (lf 6641602564839673528336) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 565315) (lf 1098966829294845966) (lf 565315) (lf 565315)) (node (lf 8523604059) (lf 9076680867865308987406) (lf 8523604059) (lf 8523604059)) (lf 3440927)) (node (node (lf 972878685320454280) (lf 6641584558137745408030) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 14698537165) (lf 141304022384676) (lf 14698537165) (lf 14698537165)) (node (lf 136905372803241) (lf 137449020801046) (lf 136905372803241) (lf 136905372803241)) (lf 3359063)) (node (node (lf 11812577420) (lf 9150548925446248644652) (lf 11812577420) (lf 11812577420)) (node (lf 120410953392339) (lf 74770146295816) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684415537923154006) (lf 945864778902454308) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 756683906732064784))) (node (node (node (lf 900812294115631236) (lf 1144014369366499382) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8389107765) (lf 9372026971011221946454) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 1098955282677858316) (lf 8120901657) (lf 8120901657)) (lf 2105585)) (node (node (lf 114908697059469) (lf 7822320286348798918672) (lf 114908697059469) (lf 114908697059469)) (node (lf 125908377247941) (lf 134151224066068) (lf 125908377247941) (lf 125908377247941)) (node (lf 14966972575) (lf 294932) (lf 14966972575) (lf 14966972575)) (lf 3326251)) (node (node (lf 10551960982613844549654) (lf 9372026940224896368670) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12249124504285802504204) (lf 1044942876494856260) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1639378441399271468) (lf 15570108452) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3228003)) (node (node (lf 11879702701) (lf 7822239241346715402292) (lf 11879702701) (lf 11879702701)) (node (lf 64327135158293) (lf 945830694041714696) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943320) (lf 107759387836466) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 837753098071392280))) (node (node (node (lf 9887797121270329483274) (lf 1135019264605519939) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8523341883) (lf 88519813251080) (lf 8523341883) (lf 8523341883)) (node (lf 14832853203) (lf 7748308128972945932302) (lf 14832853203) (lf 14832853203)) (lf 3178761)) (node (node (lf 30238650343447) (lf 8855247886883911794712) (lf 30238650343447) (lf 30238650343447)) (node (lf 117661570236615) (lf 1056818) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105565) (lf 137447141048340) (lf 2105565) (lf 2105565)) (lf 3547567)) (node (node (lf 1319057) (lf 7379508371979579588652) (lf 1319057) (lf 1319057)) (node (lf 14966972615) (lf 1157559257941311558) (lf 14966972615) (lf 14966972615)) (node (lf 1153054011328954544) (lf 13154222148) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3441009)) (node (node (lf 64324987412501) (lf 9150666023434607001652) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269854716114) (lf 9076689871766028861448) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827243499579) (lf 9076689904751377694788) (lf 69827243499579) (lf 69827243499579)) (lf 810734798842003486))) (node (node (node (lf 7527046286980775231620) (lf 1144046255204073539) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564861) (lf 88520081686540) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 1044913185855143950) (lf 8389369933) (lf 8389369933)) (lf 3211543)) (node (node (lf 963857191877664914) (lf 6641602571436743295004) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 114912455614661) (lf 16510099574) (lf 114912455614661) (lf 114912455614661)) (node (lf 134155989721284) (lf 1126008766681628692) (lf 134155989721284) (lf 134155989721284)) (lf 3539273)) (node (node (lf 15637881001) (lf 8043618180232095678508) (lf 15637881001) (lf 15637881001)) (node (lf 14027448525) (lf 141303619682412) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028053) (lf 16375513196) (lf 139104933028053) (lf 139104933028053)) (lf 3219847)) (node (node (lf 1107989974287310998) (lf 8855337977568157040698) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 103367511432038939215151126) (lf 882782497342128140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 945864780647383110) (lf 2072701) (lf 2072701)) (lf 810742495423397932)))) (node (node (node (node (lf 1188989886728896521) (lf 1116988373153112110) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8254906427) (lf 9372026965513663807564) (lf 8254906427) (lf 8254906427)) (node (lf 9076798002144061571222) (lf 76973062111244) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153061709118619870)) (node (node (lf 1187857) (lf 7822194185559232315408) (lf 1187857) (lf 1187857)) (node (lf 46734412161093) (lf 1157562552718147598) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 9224263827654508593166) (lf 6376054815) (lf 6376054815)) (lf 3178789)) (node (node (lf 10478164998020239958028) (lf 7822230222052832739358) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14698520715) (lf 127554154201138) (lf 14698520715) (lf 14698520715)) (node (lf 1117024664621449384) (lf 891795194289471510) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3490139)) (node (node (lf 1433647) (lf 9371927868729675431980) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 74774038609928) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204444672215) (lf 1107994367903711268) (lf 140204444672215) (lf 140204444672215)) (lf 837748700024881168))) (node (node (node (lf 1006739467) (lf 954865381221621818) (lf 1006739467) (lf 1006739467)) (node (lf 12685107373) (lf 9298276037806919712880) (lf 12685107373) (lf 12685107373)) (node (lf 14564384921) (lf 78068681179150) (lf 14564384921) (lf 14564384921)) (lf 3252619)) (node (node (lf 7674638256168252850312) (lf 9372026932528314974224) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1026937276964864197) (lf 141304022384660) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1056863) (lf 14093533204) (lf 1056863) (lf 1056863)) (lf 3309875)) (node (node (lf 999887088878010510) (lf 6862963506918730334248) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 14832738501) (lf 1157559257807093828) (lf 14832738501) (lf 14832738501)) (node (lf 8523472943) (lf 16778215460) (lf 8523472943) (lf 8523472943)) (lf 3178857)) (node (node (lf 11879686313) (lf 8855274923874838855732) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632900) (lf 945830694041829384) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775554793) (lf 108858899480626) (lf 136905775554793) (lf 136905775554793)) (lf 1116976278525206552))) (node (node (node (lf 95117487743109) (lf 1117005965339246659) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819325103) (lf 1157533965012746248) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356819) (lf 9529753614) (lf 138003676356819) (lf 138003676356819)) (lf 3293453)) (node (node (lf 1252030385236410391) (lf 9371783742546483036184) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1646665) (lf 13288874054) (lf 1646665) (lf 1646665)) (node (lf 1777825) (lf 7248166932) (lf 1777825) (lf 1777825)) (lf 3260741)) (node (node (lf 160532187643941) (lf 7896017206044386557996) (lf 160532187643941) (lf 160532187643941)) (node (lf 999913480378695822) (lf 115459526328402) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16846348531) (lf 115462009143366) (lf 16846348531) (lf 16846348531)) (lf 3277173)) (node (node (lf 134153036562613) (lf 8043618185729653817398) (lf 134153036562613) (lf 134153036562613)) (node (lf 1761367) (lf 9076743914961557405704) (lf 1761367) (lf 1761367)) (node (lf 140204713140467) (lf 9002956971651933814852) (lf 140204713140467) (lf 140204713140467)) (lf 1080950779504255006))) (node (node (node (lf 43432789811215) (lf 7379382255796850196496) (lf 43432789811215) (lf 43432789811215)) (node (lf 2105535) (lf 1044923633632083980) (lf 2105535) (lf 2105535)) (node (lf 14832853197) (lf 1125977980355772430) (lf 14832853197) (lf 14832853197)) (lf 3424537)) (node (node (lf 13745439023113) (lf 9297933718055750565916) (lf 13745439023113) (lf 13745439023113)) (node (lf 128107132035271) (lf 10804936740) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 127550597431316) (lf 62129453998121) (lf 62129453998121)) (lf 3440975)) (node (node (lf 3959791627) (lf 9371783753541599313964) (lf 3959791627) (lf 3959791627)) (node (lf 14027432137) (lf 1157560360539963508) (lf 14027432137) (lf 14027432137)) (node (lf 134705544077493) (lf 108856349179940) (lf 134705544077493) (lf 134705544077493)) (lf 3375485)) (node (node (lf 8120639541) (lf 9298077849736501100602) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 9395650572) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792889672658288700) (lf 9224416980828165046342) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 927836086473351212))))))
set_option maxRecDepth 524288 in
private def p26253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d8459281cb0d7218ec36c82a516760bec5a9841b07d227aa3abc47316d6144c3888b770262004c31884dd09ae0a4c14682ab1d5e2ad408b83d511b2157407f84ef158e0c6476247118c6218d44f8863313e6137426b85650ace27a415583dc88e704c400986310c6e27bc31989f309c2137426b852b1de625ac76f88b308e60d2418a804b00da13e4486875713d2279c778871093cf04c400986310c6a27c426e8293051a10dc77047118c6618c44f9823d08f6053c31a89f10c4e1c423abc6330c6227cc11e847b029e18d44f886270ace10bc388c5bd1df21da2239c6310c6e27bc31989f30a5625ac7798131002618d44f8862709ba135c149828d050e0a7415589e90ace10bc239875709f216f43b4864d0e220f0c08b88d901923a623abc13100260a44146817a826318c431a89f10c6e27bc148828d0eae13e427e8943026205ea19bc64d0df20cda327c6310c6e27bc31989f30a522a0c02889e6826318c431b89ef0c6a27c43ab84fd128600bc459803111b23bd477781310c9e1b444b5804f13cf3b2448646d185220a1c0ce464f8c6618c44f9863713de0a441438a830a56064c4b541318c6218dc4f783750c6a27c421b814d09ae0a4c143804b01621994333864f0ca219fc368872b021204c4491c129121904c606a86330c6227cc31384cf052609fc23d823d098e09d4098814112451d5e318863713de18cc4f984e109ae1d5c295852912d627947798ee91dda0d24025806700da22cc486814f036a11ec11e89e70cc63be63268689023d3bce318863513e21374149828d040a3bd47704ee98c6218d44f889e9085e18cc4f985670c6e27bc3ab852913ca14ac4b5862705220a1c2de876b0c9e19947798edf116606d47744ef38c6218d44f889e9085e18cc4f985670c4e16f43b5864f0cca18dc4f787570a522794295896b05220a1c7778ee9833a279e02580671166053c77447578c6218d44f8863713de18cc4f9862714ce2dac182830d1dde279c3ab864f0ed63bd477989e90ace10bc2de4ef38c6218d44f88a671dea2dac182830d16762d4c16f8837075e3bcc21482d1054e3bde71a86e49deb080c102894300622362779ca6716d60c1418686310c6e27bc77789e70eae193c3b5863513e2189c26e84d70b7a3bc62b283dc93cf18c431b89ef0c4e138426b84cf0a9e0db41b3837513ca279c459834901660d7a777c1b3036a250c01788b29ddb18c431b89ef0c6627cc15589e50a52299c1868b6a9dd706d4774c37501613b9e0da83750a9d08de11b86029d333a644864ee58ed21e0c3c04ee39dbe22cc00a8ee1822e236276fc4e105260a4403380c085430a8437186a902c13b7635386e18e461b824dcc1e513713b6e03d81a69db319543424ed7964208845b94ed593ce128c4914ed3970208845944ed1854a3b3e27386d91d9b1dd43994ecb9506062c5864ec989ae0a4c143812c9cb3088472c470b872a1906001870b0ea21902763c4e109ba004400683148caf1dd432b4ec5881e0b72761c1d902c13b0631884b509c9098613081429d7f11bc2498eb89d7b18b42148493098d3aee13a85bb1d361b3a757c37f1d5d3ae674681209d6f133c1af4eb584fe133c0a14eb382a604a2756c15309063ab2758c1b703313abe15583109d5b12a42724eab88820f5a754c37909523a8c272831708820b1a2abc637070a155a753c55f03ed3a9631b85569d4711f423f82c69d432aa455382949c2f139c70b81829d3f152c2a24e9d88523a3272ac6550e6119de72a86769d37193c3b54e8d898e1a243c1872682373a3408d4e9980da04aa396c7830e21194e329872d098d1e1e3c487869d2f1ddc33b4e95888e172a749c4f3058929ce53a8a730529090e0df824303252c5658a8b1705293a4628d85809d1f157c277410f82aa043a09ec15102793a3634782750ca61b4a745c48b0c213a263a886b2822b055422481149d0f055408a4e858f061a22741c7650ef13a06263871b0f121c9238bc7890e2d39fe35687458eea1d1273ec6ad0c761d1429b47358e6a139a73dc4e109ae002c007800d069139e614882871ca700440ce46eb8e461baa35bc0451ca5192e32586b69cef191435a46618eee198273ac641000539ce37387770e0d1ac615486398db218ec31c80028c7f1ac40ae863f0d4539c614d83b31cb91aa632586a89cdf38640c04e6d80220d041634e6b85220a1c02380110682065403b439385360e4a734ce350e0938b60018e2d02c119b63ba866c9ccf0a6c2b48567039a395c1c94e658e461c32731c29b0ada3972730c7510e15397e17d851c9cbb0e4c321c70b0c861ce272dc5270c6618c4143827f044a17b272cc29b072a073c72bc70d0e461afa72ac7770d7538fe2738e3f039d394e008800a8e731ce42734e518d72393e3ba869e9c9b3914725ce3f09cd392631a8e478c660a3414381db0b0539160ea81cc8cbb1dd432e4e4383ae390627381cd1c7f1ce471ec7510d7938ee0c48e399c32061271bc045013138d63ba86d89c6718d4318840d0b5138c602280b30131191e273873b0c8b191c32280029c5f000c716c69f0eea18e2715c045001518f631e80029c53139c1698e278e6a38963bb86e69c47139c70b81869c431d943584e1f8c7e387639b84e69c37103c1d64e1989ce385e3588e158eca1cda1c7c29b071d) (q (ReplayFast.packedGroup 6 0xa3408987690ee618c431a86371482189c2708293052204cc51b842901ce22fc0608ef9005600b44a5852504062a0409a85ba81cf18c431a8637148204cc51b80a713b6064c0738203035a252a073c6310c6e029c4ed8133146e1b340a586330c6218dc521823d0c4e1da431a8a410852064c13a872709ba0a4c1468287022e039c77981e50aca16f2073c28d0c6218d431b8a410852189c14382590016039c0ef85650b71096631886350c6e29042148633148611ec0a587730c4e096449b849f121a131a12cc6370c62133c14980e90262094412c8a13136a023c13041ad85260a3426e8117002618c431a8637148210a439386630c66290c23d814b0c4e00c450c8373098e02bc24f807b1d6a24da099c6310c6e1b343198a43047a052c31a8a410c4e03ac0768937026207ec12d82750c6218dc05389db0d2a052c3b984e105260a440c988bf017a01ec09941938ee618dc31881b1035a252c12189a2814f1b3434a867d0c6618c431b8a43047a052c3b986351482189c2708293052207fc77488e1032612f42148433146e286474680eb01da24dc098825b04ea04ec03d80bd117e029c31b863109ba0a3413781b10146252c09d8031126e03ac74340a78c6218dc31a8a41032610cc50c8429146e12f433e8ee911c207fc36686950c66290c11e814b0ee6189c53780eb01da24dc098825b04ea04ec0d880a7129600c452641938c6218dc31a8a410cfa3ba447081ff0c66290c2b487690cc6052c31384dd05260a342dc85bd022e044c0098ef301ce002c77a8ef9117e28a40c980b094531dcc486c36f145224320c9c7730c6e18c41488287035a064c4d14ef9805600b44a24ef585260a3431886370c6a290433e8ee911c2137408981ff0c66290c2b486270ed216e43668695047a052c3b984e1052204d451b80eb01da24dc098825b026609d403d80a31de904d639386950c6618c431b8a4308f6052c3b986351482189c27082930522164c09880e9126e127c263813500f6029477ac0bd117d039e31886350c6e290407380e5146e164c0984ef38052009c4a24ee983fe052c21b80c7020d1dce31b86310ee623844f289db09ae0a4c1438ee9018e2a92563c14d158d3bc631a8633079a15742c0467f8eda19fa777c1db11653bb61ea85848d9f1b3c13a4ee98252244a771c4f30a393b860a6810b016219fc3b686648ee73a3477086370c6218d452080e701ca28dc09885af0b262be2362c77303d619543624ee192d63b7e26e8293051a003408b4e8d85260a3426e8112951b3a3408f4a298c6e18c427082930522012418d80bd1d6a28a445f893700fe2a3276dc2050b72042c76ac7710e5e1a0a764c049001527c627f89f09d3303b47434a1f847a048211bc569046d27a60ff85bc8db327a436c8b3105d22ce24a2c6370c62251427d8a1e928b18dc318894514312c3634987248ca3194433346938f121a4a563c10b0d120482531c59b0d761d8e3bb876294bf18d431986310ab216a42d5858307be079c0e8839114b7395c0e54a49958e2c94146827f03ee2de40f4813093d70ce44e349e98db20bac4f449c78c6e18cc31889c713d6290a50fc5011295279e4a684fb13cd251627e894493e3006453149ef8c6a18cc3188a450b2628e24f5c52d134d271e31b8631138d27a61738b4e93cf006c53149c78a5214bc4d149238c6218dc50f86331446271c2958922938f2c94586863113ca271c0e98ab493cb0a3414381da93c70c3416149b98552262e76e815e92d7011c00549438caa19aa491c3391315243614886310c66288c31b8a1f050e06744c5852b1d95236671384e6916718d431984dd09ae160c2c2855d07a91dbe14984d7050e04a23abc4e105260a4401780c08eab3b3c15447338e66139a344c6890f0619f2388c28d050e15940f246f38c6e18d428f80310a391b6652f8a5b05ca298a327c5bd05ea1dbc2c5c7590de516162c584eb0b0918ee006800a88e7003c0bd41af851a0a1c0f2413182622bd409886310c6a27c431989f3051a0a1c31d41318c6218dc4f7863513e204c44f184fb06e218cc4f9862709ae0a4c1438565067225ac0d7852b0476153c3aa864d0f02180c23d892286730a441438194826318c431a89f10c6e27bc31989f309c21374098801308e62794294833913d2159c5bb864f062a2cec27885810aba2d841da8ab48c9f18d4319828d050e13d40ed858a8c7715a44dc43398c760a74318863713de18cc4f9847313ca14a4524836d08ee04c40098627052209fc0b5864f00960ce44f386f90c9a198c39384c70db222cc0da8edb01591b6631884e105260a4405f808d01123b52327c63108e62794098801309c20a4c14880c10c9e22ca31dc1310026137427083110c6218dc4f7863313e611cc4f2852909ae0a4c1468ab5022e0f5446c80ff158e030c20780f888e704c400986370c6a138426e84d708e618ec15583150a3e13c41ee463b8c6218dc4f78473128604c4009863313e61374149828d0c7614ac771896a8c7718cc31889f30c6a27c44f485670c6e27bc239894309fa0cbc5b58b7709e218ea239c131002618c427084dd09ae0a4c146828708e61b6427c8315055627a455a811711b2032449146d988e61c445bb832f16d6144c3ab863b85be18c441b86350c661374267858b0b0207442ac855d16f2) (ReplayFast.packedGroup 6 0x27740ea8aac833b04cc31986310526135c1468287025a05d60f28915018e2772031c6d10df21a0c18684c10c6218cc03188c1029e004c0ba872f0cd202c402586330c62138426b8291050e0d240ce8a2300a6269a0bac6310c661b4434186f9002618d452286ab02f22534101817480c71b44341830d002604cc31986310c6a291414984e1052202f4017802d009625344718203086e19943b58a331166269c0318915098a08d40d789dc916718c43198a230266029c2968b7716761bcc55a476b82661d5e26e84d707b9199631986310c6a291421b804b0266137426b806700ca269c48a82390cca13160648475158d130600981330c6618c431a8a45014e0a4c27084dd09ae0a4426284c106ea0db44608a23017a00bc016806700ca012c4a688e3134e24541018239158e03243324711956607940ec89dc8df3029c3198631036606d44a6802f11811b46368868395262d3c319863109c2133c1a686828de704cc319863109ba135c14e83bd0cc91b4631a863702f2149234ec1330c6618c431a8a4509ba135c146828703ca0f744ee856b14651a0e1af8a2a8ccb0f7451942438eb606b6397866882b306d41ba80ac826704cc27c81590aca18cc3188635148a18dc313829309ae0a1c12186d10de604b448a81ad11c6081421b85bd0ed61db433286830eae147a341c14b0026029c319863105220a1c46081b506ea1a720d6c6330c620a1c26b82930de604b448a813304861b441868291005a230434184e109ae0a44143819d069206b2379c1330486056431986310df21bcc47146f98096090c009813309f2159431986310c6a29140538627029a081421b85bd0ed61db433286f91dd6230237cc635048604cc36881590c6e00bc28f46638c6a198a34ec0b10d07013c0ce89a68487056414682871dde18cc3188635148a0a4c14684dd022e238c21b82050aca04cc27c86270b7a1dc43978683029a1c4406a81090da21da43c186f909c2135c1488287053a1a741558a23116604b4060891511823ba400a805113ba253412181ac9167029c1b686330c620a4c26b8287009604a448a847906691a7631986310c4e159409984f905260a3426e811711c618d4522871101aa1a7426b8287115628ca388c6d102661c4417d815913ca22ca388c6d10c6618c4149828d09ba045c47184e106221b3438848e18c6a18c42d4471189ba133c20e86350c62036c2ac85a881b718cc318828d04fe036a368c63502660564331c6370a3904ce14984d7050e04a4099464f969e2b141f58b5c826718c4319813313ca27720ffc6310c6618d452280a7143613ec57541338c6618c448a81590aca18d452280a70c4e0a4c26e828d03a207fc459829d0266238c08b80130c9e198c50d464f86e213ec219864e8cc705644598293051a137408b800f0c6618d42c28631122a0aac0168a231182014419c8079035904ce0ac86350c6607442c1855911661b342c282350c6229140ff814b014e10dc0638ab309f6286c1558a2308f2198c06a8133020d0566319863102b20ce44d340db83ee036a0acc6310c6623842bf89dd09e213d414984d7050e1b4409481588da318cc3188635148a138426e8291051a05ec18a894d128a1c420acc6d109e224040c4804700de18cc318891511c215fc4ee8635148a029c4868a1b09f62c245598159018e253401588e2921b13c431986310c6a2914053802f11c225342bf84fd13ba1c460ac8b088da313d431986310526135c14386d10e2204b44d38a23035a015448a49018c6618c431a8a45014e0a441468ec71dbe003450d88e302f6279a470c287051a18cc31a81db0b0922fe584818d16d522ae06481291229222e2ae8e4881b7036c4f947858ab21a3e27884ee8c0711ec50f868f0c051e0620780f6835b06b44914773801e0bf4161471189c2135c1a446cd89ea3bc206dc6330c6227bc06d8a388d3b05341028437020e3b542de468f8f0a1a26397868e8cfb0bf401c4663814e18cc31884dd099e0a4c146827f083e292408981f70a5204c44f78a3911c6036e06d8aca8cab0ae41a4464d89ea13ba150c297054117fe15583488b73195434e44bd95fa088456c42619246271c130426f85fa00da130c63105220a1c541819904b3096444580551155096602880531201029e31b863109ae0a4c1438773014e04b4489423785fa00d20d6c9c7150504d60a58134832710bc0a58205019204d608581338d120472053c0a701aa18dc3198631099e0a4c146827f028224dc0998a3b0326238406b8131026a2bf42938ea70bd504d631986310c6e290c143827f0b9e17541148a128267029c06a86310c6e1374149828d026a18c431b8133146203245524193814e0354746413582262382099c6310c6e09fc26780a701aa0a4c0a089370c66290c31a8a410c4e137426b8437040a036451b8397083e11942c685cf01ce15a44f289da81cf08f423d85ff1dca16e2053c7730c6e18c4148828d050e09fc0ce89a3014e039c0c68a7281cf029c31886370ee60a1c148819d01cd029e3188637014e19343c08633148608f423d86351482189c11b86030e22276a073c18f1345029e318863702961dcc31a8a4109c20a4c148867d0ed2029c4ed80e711c210dc10281090026030445f80151296189c148828d050e07940bd856509f216f2073c4dd0526))) (q (q (ReplayFast.packedGroup 6 0xe324800287230a6c1c8439585360e5209bc149026d04e60a48138815f053c05742d385320b4a09dc149027506ce1b881b28cd712cc33549e98c6a3a52368c6330da11bce0ab86f28cd3055c33444c180221302094c1550251279e11f8eb082b3053c0ac41ff88de07fa4f2c62f1dcd278e2208eae93bf18cc74540c182ae030205dc157017502e60ab80b8817f055c05f40bd82ae02f2093c153024d04960a98124828b05440a2414182a205022aac6370aa9154e31b85528aa318dc2a8411782aa045a088c1550221044e0aa81128c2318cc30845cd8c6a1732312c6310c49172e31a85ca8b9318d42e445c78c6a171a09fc151027d050e0a881428c4718c431146218c62188230fc6310c3d183e319860e8c1b18cc306460b8c66182a076c15501d927762fb85f28dab09d42638e550da91b2e36582748d7b073c0c38e890d79276e02280b300e51d3e2738e150e9d271e71286a08e1b18d431885ab03ce1c324dac0c303ed0c4e187800f06251c36273873b1c7e1c8c45e870c936718543bc48b381ea169407b40db8c6618c406d48ad915a22f445949b18bf22dba459c6330c6222ca4d6c615014d26ae0eb8abe82b707540ad49a787e20b4a4d1c6370c6a138426e85250a3e13cc73d8310928b0a6414d8b4a92272514489456f8bf215ba4a5c6330c62252a3b3c7510ecd1dee3a8877a933b2d645c183e916cd1b9e3bb86e7059f0a6416748c185320a5c598469f82c2139c766869e8263230445e8633026223042e989ec8e6f17e427385db1d061cda4bbc7650e9d195627084d70ca9253616f816d0a491de62ee8e1f0ef1252e23185ea928b1c4431b8631140614ec503493783ce38fa48ac3df1c51244e31b8631135626c429c89ac921b190c1ca470d8e1a0e52480c9ad0ba626ca471c6150a8d1d363bb874c91c32dfc5b286cd16851cf639e84e6918318cc09889df0ba2278245ec5d70baa018a459c8ad144e174c51248ad8c6618c45008a070ba22812455c96f11f2014444c488f8ba225f23b5c9770ba62672388c53f0a7a029a37cc8ad117a020c44746f789ce389c167468582960324100810a82eb042c17981750d0915d62ba854f8af613ba0d9c62f036613fc2a746f3838202f2368c24d0c1d1aae1bf847f09c919ae0aa80eb028919a61c380bc825b054c0964667801e13cc4f140ed81da082c0944665887612bc1bc84e48cc7131c586813a852710b414f82ee83ff052c119811c83cb10ac06c8106835f053c02884790241067603682491d6104ce0ea81d919b104ae0238326825310fc08940638c6618c43b780631229036e2af85ec80c7018c09986330c62137426b828d050e0f7451981af019a07fa031c0630252012406d4129826618cc3188635148a0a4c27084dd09ae0a441468287001e004409680c103ca045c48a88c113ba238c0638ab914a215ac00b8a330566286a06dc00b033a04a409986330c6218d4522829309ba0a34143812b15720c3408b88e301b628cc2b581ff83be27720cec1290c6618c414984dd051a04ac186811711c6036c51980c90ede245206dc13309ba135c1eb839d0732030c47080da825704a427986628253018c03d86330c6218d452280a70526138426e84d7050e04a40958a33085e19a427d84fd14362534189802f0062004c37c88c111c6053c1ba80af040a199c3ac86811156042a095c669025604a4031807b026618cc3188635148a029c27084dd09ae13ec27e8a1b129a0c4c15582b3005e004c37c8a23001623041b6814f015e19ac36b873107ae0e641cd8a39147a11ac75e412b8252018c03d86330c6218d452280a70526138426e84d7050e0114095891502962bac27d84fd14362534189802f00261be401888c111c60dd41028437015e199c3ac8681033a042a094c1ff05fa18cc3188635148a029c148828d02f6253427e866880c718cc3188635148a029c148828d00c604a4332869d152613ec27e8a1b129a0bf40bd469d8c6e18d4341c2fb1dc5199609981290d3a2a62094c06302521a0c18282fb026618cc318829309ba135c146828703ca045c34e83dd13ba238c3328ab88d0704a403181330c6618c431a8a45014e137426b8291051a0a1c0f2866913ba13f44a6817b05fa00c40d783dd11c619960658a32825318cc3188635148a029c50d84fb02521994334c13316de2c243198631051a0a1c3884665814e18cc3188a1b06e218d4522843300c60b2427d82f30dea1cbc3b881330c6e189c14682870a3a13cc0f2869d13d22772094c6330c62286c14984e10522004c05f88c1014204a211ac5611c6504a6318863305260a3426e811711c604cc31a8a45014e005c11a8a6b0de62942031c6330c620a4c27084dd05220a3403180bf118204a408b88e3033a29b452880a1150d13061a0804700e104a631986310ede245427082910526018c05f88c11cd604a211ac43706ea06d40a784fb002e02c417a866b02eb1b5c37b41298c6218cc149828d09ba045c471813309c2135c18883dd143628cc00b80c914a1018e31986310c6a2914053829309ae0a1c009806309f613f450d894d0df200c401788e31182081421b8375046a3b8409481330c6618c4146828702e908d602580a70c6218cc31a8a4500c613ec50d84fd129a00c4471819d035f04cc3198631051a0a1c55c81e51552) (ReplayFast.packedGroup 6 0x189c26e84d7051a0014014808f072e0cac32a8e7b13c601ac034804b1dbe0f740ed84bd0aca13c436c89f713f226ec4b6823b921e236c295823b018e180a047c029050e09fc274894b044e13ac31b86350c660a4414683ab089a0c5c25e808f09e207740ca82bd12e625544bc897b12de25f42b5852916ed0af6460863314ea3b2c76f8313057a26cc5bc43138c6e029c50488dd137e032c55e42bd8a5a14ac4ff426196a62cec1738a66811f18d4319828d050e076c2c284f680530a1c13f84e91296089c31b84e1052213cc00882b508e639e400780c114ea12f44b68979113227c449f4023818613ac1d683a90646002c15e80c309d60eb4191800b09c21374267827f0eae13c4011835905b6050c18a802901ed008e27580c3075215fc2788565075a0c8c18b84e912960a1c13f822b097a002c18984e11d6e0a1c148819509ae3acc00584e90c6e133c011808f011a03f403a816314ea24fc4bc896d09fe2baa011c2870522065431a828d02ce05ec3b780230026009c53a826112aa23e44ba88cf12f625b40a580c7084e163c36b4757818613ac3ab83a89e6b00cc28980349e6706540374f31875e2792797c3af054d3cb61108e3e959b2cb439c8e610e7a1b0439a876303963cb456682db07be10642cc8b829e5b074431a86331e562e042c28583075e15641c883ed17053cae4d58b2c9e530a3413f8235081e07da765c291051a0a1c13f8b7b031a2c5253acecb031a063c53a4239829608e402a8a8c9e4f04dc2dc84c69e4b18542cb4f239c6614da239c291051a11ca73bce771e193c8671081808627138426e83129caf395c0e64f1f850e09fc1154f1d8536387206dc28704fe089406d494b8ac6252a78dceb9054d279676782a68c7f18fc0c249018c6e18cc480424393ca090c0ac471f8b020ebc38f4f198ece1ce278bc1cb105a392a51bc03f146d3c565b2861516cd2af655f86151579395e72b83929e271cd439885088cb7007c167865b0dd93c4602086449e1f2d645a282e516e5263e38886370c62263c29d89909e1b01040c14ef79dee0b3a5b7c2cf16de1b92785c2e51da11dbe148828d02f60034059876f00e13c2610685ca9e0f001405e80bb038a00e2047cf010126023c1944f05837a1552781c1a7037205a2780c26b028500c60188213022d3bfe2a58e330a693bf604e80971df706ec0604ef9833e289277ac1e702d13bce1ef83af07513bc61d783a49ddf121c1ee4eeb896e050a774c1e9039d3b9e0a0809c95cf2b9c57282949dcb156c2be85f29dc70e047524ee1883603da76dc44502253b561c08e8183861552691ce8108a5347669182e51a393b361f482d09d8f12cc077841e9d7f0e0c3794ebd87223ae616f83df05b53ad63258752954b0c3455240798dc20aa203ac079000a01d2757c5f50bd609043084ea7848e184274ac20d0b913a360f389ee9d171a8c71081849d130b941524e6b89ea0f341634e558b161c9a728ccd50755116622c845f09c939262f9861104ee1892719c7450e65389e27a82c29c3f0f3470ac3a919ab001c1634ba38ac60eb25b7ce35054918e631c82a483db05dc0f6816896d70dec2aa4b4f83a21612598c54b0a0d2c361db83908d1f156c3474ad983d22942565c5b30a3d0a8e16f82a2958b003c17e82c4956b081436a4ab385ee0b622f8c2fb05b117be2f884ed0bdd2ab60d081829553068470b4aa5801e3a4a543c32f0a692a0e1738ba295031c043934a7385f60b6a537c21514db10f42e44a6b889a0e5252fc1d502c1296e27984ee94a307540e54a4d85be0ebc1624a49831a0582522c2e905a1290e0f3816d02d11d463a884e694830b0c16382df075e0b447398390947b191451dc6bf039528e60eb81ca868f0d1c1634a378142015a519c18d144d28c617382d094570ecc1db8ccc945336441da8cd4944f05cc0ae4a2583ce05aa511c16d02b9287e0e989ec94370edc0eb8a5b072128660f38a0382d605a40cf816d1405284e16f8a0786960b62501c63f03051d1e1da8746940319144f9c6a70d6a1e0a4f7c1d513db072c3c4ce5102c11e0e0ae877783061dd60b6876d833e059a3b2c55b0c991d7e2da87350ec616623aec23f03311d66329878e8ea339941c8474787221d0673482a88cef072c33b80e082eb10d40ba472f82963ae208dc14b02351c8e0a58ebe81cf18ac07346038296180a38fc29b14bd1b5e3168eda898b10c4262419388ea064a342c4310d090a4e1b582928cfb003c33e426f801e09ba0f2c14d03c90aa614b82a88b7b18b42de45bb8c5a16ea2dbc62d0b6d047e0a5811e823b052c08e41218296048230dc6290c350a8e14b82a2854f0a5c15342a5852e0a92166c29905990b4614c82d08163053c05840ad829e02b2085c14d0215041e0a681068213053408446018c561802363c6d70d8d1a4636b86908deb1cbc38f46c98e5e1bd234dc72f0d35000e36480028d831b2436046798d9219e2339c6c90ce5196e364865a8ce31c8c338465f8e46197a380c7590e011bee3ac86fa8e331db438c47138eda1c4a378c76d0de11c763c1871c8e371e2438d473f8ea21d7a337c7510cdd1cee3b287468e631ddc3a046598eee1962395c7750eb91ca63ba873e89cf1cec27344c78e62131a393c72b098d1c9639484c68da71c9c26346498e4a131a13ac6d304e9)) (q (ReplayFast.packedGroup 6 0x2d9c31a863109ba133c445871f0caa106c5c189970b2226624b9c0230c6a18cc2ae8f2f0b01222e5b3871f133920d631a86370046147c0b6858516b20a6439e86a9162e3b2c0ae4585804618dc31a863305220a34143827f106a2dcc28f851d0d3a05b416f8b45052e1cf427386a90dc20a9c1d7888b170216140e8815f1629222e34e8b45077a2afa41ac97316f6222c2a580a709da008c31b86350c662cb44c48b830b6a163c2c88b810b060744301829b10d220d47948b6692e72dec2a586370c6a21cc4b94989965a222c27686350c6208d42d58b6703ce0a6c38f873d17021b0479581ca91172cb4445823516ce0a6c38f873d17021b044d58b2d097a07324bac3590659222e5968b7b0a96029c5c189751312163c2c8888b16ce0a6c39e84e70d82399432a488b8046222a32ac6350c660e4432a81ca931325d45bd854b004618dc31a829104fe21cc39a84ef0e6215742818b6705be0b64566835903ce25ee0d3816a92eb2e0c143827f044e2dec2a586370c6a2e042da84bd141d25ce70e873512ee1cc428182df05b2281c1ac8e9f03422a7a4b8c2970c8d1d3e31b86350e9d25360eb8602927f1cd43988b3092570f7c50d4923816600d248ac11f12270564487c6510d1924064f5892291f3152c4d6471f804618d431985590e3d237601186370c6a2372471c18d02b9237628e88cf85be0b3a460c64b030922fe0c68a02911f0a5c39e46bd84421af23bac0431c451dbe7618abe8e9f1d3c50e476b801a276a3a7c6350c66288429589888e1b3a6c39246d98e9e238a36bcf191e49180e39c857f9c7a072a239c4ff02b90af602180848457180c5bc417d8086385a011c02302fa08ac578818d160905f6115857f15e213a414d82bd0a9611cc70e873b12ee3a0c298832f14ea011c1958329069611342a2817d0bb511ce2bf8af1057a152c0538615045611cc301c18d162511ce2a580a70ba211ca15ec57f04562bc427586350c62180c27984f1057a14ac2fc852f014e2cfc30a8b7f0b520f7c3b542bd8afe018c30a84d70c0613c426e802309e60f4c14d822b15e218dc31986d716fe2d0c1d98a2f0e6614b415e46d78afe0a6c1158af109d618d431885a907be1c340c68b008c0722fc115c57f15e2008c11589eb0dae15fc0118af10456029c2a580630bf21b644f584eb0c6218d430185a907be13cc2788b3f0ed71d1c55c46d996ba13c45b1422b80462bc42bf86d90c061dac2e784e909ae133c3b78b5d0a9614d4197822a8edf008c36c84f309e22cd45b18b05052e1ccc7278ec315611dae01187490d821cec31a863109d616ac0f3857f15e22c7431b86331c3a0a5c0e78b350ba613cc43a854b16b91b66301857f15e21b6423985d10a6e1cec78e47578e7614d2239c4eb0c6218d42d483df08e51b66274832f09ae15fc2e78023099e08ae23285cf0c660a44143827f0656011c11581990ed622f444746038afe2bc401185cf0c0627ac78a829b0c2a18cc26e84d705220a1c36c8b7f0bf21d5c2798b4307a60ecc0ca89948eaf2dc42a58e330a651b6631a863309ba135c27a8b130d3e074477646038c6e18d4301861500c617e436b84f309e22cfc58882970e66393c71a815d129a0a9236bc0a70a9618d4319862716ba13d414d8b3916121ccc7278e3502c20aa432ac1d1075e1612301cb650536180a313c0a700c6152c4d846038e663bfc3a28b710a6e13c42fc8b7e8aff13ac27486330c6215fc2f58afc8aff2bc401184eb09d218cc31884d7099e0a44146828704fe11942f68ae704320a6c3998e1d1c9e3884568818d02ba1dd40c044738536243219cc04901390c4e14d86350c66185439a873d0e72018c3b186c11cc2165c1ca83910ace22f41d78b77169e0732011c02315e108ee14c86468047008c2a584e9129618cc148828704fe08ac11d8afd032a2bac56884f1031a0c4c57a402380460d2c274894b09d618dc31a86330c620a1c13f80a7045611cc18b857f0672180c30a85d315c62be443a89150b51180e274894b15f915fe31b863305220a1c50889fd0a5e06544bc447389d2252c13f82870456029c31b8633097a284450685d115f90ce6274894b04fe0a1c11580a700460a4411a8359034e0ce40d0890115f90ce654a8a9f153a185405380630a9617e454984f115310c4e2fc897c857b38d415442618ba224aa011c4e912960a1c13f822b09d2252c15e8023047713a44a584bc811f01840604069808e18ea011c023099e09fc2748141129613ac31b86350c62138426e84d70522244c0d38049012e0cb419483490166018400583a10b520b74188823b04c2023c0c68ecb00d22c4a11dc60313ed01a63188615014e018c295833912fd008e274894b05220a1c13f80c300463b1411584730afe12f403481a7122501a627484eb0c6a18cc31884e109ba135c146828700920ca40058e7b06923b7c03480610622012c0ed8e37047613c44d183dd02c616ac189860304c214ac03185391409180e4fa853913f508ee27084dd062218dc319862709ee1b642b289f713f208ec4dd457f89d2252c011808e88e713a44a58023057b00a453a808f850e0a440ca827f045618dc31884bd12e225fc29c89788053011c1a083288047030c2708023081e00a400580491d6d00a6011840f050e09fc274894b0822089c06186370c66) (ReplayFast.packedGroup 6 0x118c1954505808a02cc006876b0a0701c4272c2491d6513860248527065513762d18e9489af10f42e544cf818610442b083a881d303a408944598962116225ec4b301e6099c0a0445984d2169c310441d8496183a1d1c44b042e045a189c44b02250a5628984ee8523044c08b866707b20f7406184110ac211f41d6428d88320b72143c44b0b9909fe1848522846b118c2b1822f865600241d5422d88fe12141d5422b80ee01c40e080be82ef05dc0f781688047008c22c41eb80461aaa0f1c0230cc907860118ea882b7008c75641318046139206dc0230529029e1108cb880d708b413b822e80c7078c14081e080b7003408689228047016c031855b15ea2bc402d80630ab6149c4a586370c6a18cc26e84d705220a34143819503ba036c01185b50a9626844eb8a3f14ea14bc2b6874f145a0d041e94023814e0a6c57887331c9e008c31b863500d62c04590818d1446147a035c0a705362bc43998e4f004618dc31a8aeb0a3e05b40358ad081b70a3402d80630ab60a1c0ee8291032a029c14d852701b62bc43998e4f004618dc31a8b2b04562c4c0ad81d502da258c28f854b16e1029e02d8527129607ac5a584cf09ba036c20d80630ab62d8c5b081310e6a1d343988b65014e2d742da86370c6a13842828503146a05b4165876d1d3d07ae02d85271296018c2ad8b6316c2036c09887350e9a1cc45b280a716ba16d4270850305be0b6450383591d3e0684548413180b6149c4a580db16ca018c2ad8b63014e2d742da86370c6a138443940a780b6149c4a580a7052e251434e8b34814f18d431b80230a3e05b402d852712962d84031855b16c62c7439e86a9160a01ae0c6815a80c7396c02dc06b00c6029c2c2863105220a1c1d1805b120214ac098819513220c5c39b41318b0a01ac03180a700b60c4c2fd85fd0a562404143827f044e18c4148897f0332019c03681a1009622d448a891080b708d4098855900b60a6c5bc873d0d8207aa1d1c711062708d4098855900b60a6c70e873d0e6638843608e35062607ac5bc431380d6018c0538585004618dc31a89eb1202152c29581811e1a088476b8a790a3a0d0416f82a5163107ae143827f044e01ac02d85850c6a18c459282210626073c2c98a16826316140358063014e016c14d80230c6e18d40988b770a56189c28f816d0e7a1aa40ae8b108263161403580630bf22bc2035c05b0b0a08d431a8633050e09fc0358559044e07ac5928b77044204c40f58585046a01ac592822100b615645bb828704fe089c31a828d0ba2399c73181df138107ae02d829b0c86016c11a806b0ab216140f585f9165217442e9829b0c6a18c41ca83df126e16ba151c32f06960ca20f5c4bd0b0a186430b828704fe08d4035822700b60e2c01186370c6a18cc1488a110a7614e42a589af140a069c03d8359012624a40f585a502c607d4505851f0c9d07ae3198635142a163431884dd099e16bc4f0841d03f603540f5813b0d361b0a098ca15053618d43188e3f0e7a079c36085af039a0f7c2b5875080d7161430a8af880b708d42c2805b00d615742b082a3026218545bc42a38c2a2dfa098c05b046a01ac2b08585074608842fc828704fe08d4035822700b615842c28633052206544be8615045501ae02d8585046a18dc3198291050e09fc5b08f150ab22d8c1138b1d0bf2088442482a31422139c226853b0a72138437588ad135e2d740d3835911ba2d2a02dc2350b0a018c02d85590ac22d8c2fc8b6080b7018c05385850c620a44143827f00b62d842958227163a08840ca897e80b7018c11a85850c6a18c4146828704fe1574113805b164a2ddc1108a1703ba15a44e1405b850e09fc11a82270aba018c05385850c620a44480852b0bf23b4c5bf897f0262066402d806b001513862a58b60874718545954131846a1614146828704fe15741d180c316522b240fb822903d204c2035ce7909c2135c0358348846b08d457847378c6222f42e9899e846b008c2778585046a22f439b85d1014e14ac48083190c620a441438195101a263c73747378e6e161411a88bd106a161411a88bd004618dc31a86330c620a1c13f85ab03ce089c4d78a111092058c2a5851f1c7e2c8241ac58500c618543198291050e065411581811016386239bc58500c608d445e86370c6614ec78f8a10846b161411a828704fe089c25e82a38bf218cc4248736846b0a1c13f82270b0a008c31a86330c6208d42d488350b0607441518b2b0442238472046cd863a13ba151c615014e018c480852b004618c4148828709de0c740ca899e846b0a1c13f8227004618d43198235106a16042c183af03a2161415186cd0442238444546cd89ba133c5958b1911f21b344b98b208547161401186370c6a0a5c44584e704421b8459588f90c2a2c844f582a30a3925ce34e841a91c318c414d829710961854470488b8b0a26cc39e8b2b0d82073241ac28704fe089c2c2863116fe3b4c30a884b136508d61ef85850c6a18c42d581e7106a3b4c5948e5916c608d45ab82991c7d20d631a80231c8d1dbe4c582a68b0b0a44146828704fe161458a471f86960b3a32ac043155916162c28b5905322dec32a8b810e7a1aa40c6876e8cab16145ac8299106a139c37086550d9a3c3c4b98b448cab0a1c14881951d9616145ac829909ce399439e86c1165a)))) (q (q (ReplayFast.packedGroup 6 0x11520efc153028e0a3c142819915de29c40c781571132228c12c85cf110608cc237809b0932055443e828b0a4e11543908691023a031c0648897113e3b940ef425982ae0a1426c860f15f61754454414781362bbc0ab8155028e09640028047009217bc5388a8b14a6063c198807d00fe00d456d8f0d05be08dc35786e715bd0966197815702a60a1426c828f04fa0cac19385270c1e2bec39b890315de055c0a98285051e29c40cc8051031e096447e85d111fd17be023804914e20284545414795de1e141478285032a051a0bec11f121e02c20a3c09b02fa29c402085ef028e1fe471c4789802e25b22f7c17d14e201043c485ef1e1a1ad440286448f1320140208a8b00fa39da0bec15702a2054c02584c1008e2b6c0378297001a11ec43f8a8b00fa05f223dcadb09be138c3c4831108f5051e04d849904aa2bbc5388041028e2a2c09c86950e3a0ec42f78e7d030517be024815702a228b21d8c46d0baa11520a3ca710082026c24c8aef00fa02940c186b50d5a39943a285370baa051c2938afa828f2bec523828b028e0a14147827d0bee11b42f984550ab6158c2af871b15e62b9c57b864907620f8c1c845a182ae054c142828f1205147e27885bf0a39098627885bf0a3d07e630a85f910f5026e04d81f904c217bc2d04785831a2b3a2f7c4d9050a1844577854b0f0a2ba22d0c26103f2134413e8a228a87081421b8eba84c3150c0fcc15109a209f457d81f90c4609842ea85d312650986130892483f305445778afb09b20a14307809b11ce291c498892908de175c119893b03f2087c0a88157112606d43f0814704ea1a2408f804f00a23c8a0fcc15502a2231c0fc82051242168449c409b82a20a1427184d9051e026c3078afb0aaa249c49785d51269026e2a1809b11ce134413e86250abe17bc2fb8a208bdf2bbc0a8815709c60a3c2aa88910c26054c2a0874b0e8a14c4299832f00a2062403a8a708a870a1426c88e081370a1426c85ef11c2138c14785550696055c0a88891126a17842a1891d013628a22a1c61315de067c1a585430e961d14298832f064917be268827d0bee17ba473c15102a6138c14788e70aaa23ba473c15102a623b447384d104fa28ac47885d515f617be2f78a2394461892516c19f012928ae577854b15d20a1426c860f0c221e144704a2981022a2a470c52711c1289e3b885bc8b43134413e85a10c4917d629385f48f0b134413e85e10f0a1892511c55f1443149c2f943f78e4a1c641fb470d8c5a081421b870d0b75287628b8ea4942f0a141478194942b0d040088029065607841614a1187d22c32507c0090a4e118c2c283a5090a28364ce813094170b7c1ef8998941328ac5144a0789061392502c6410725280e14d8297179127fe0c5815c93fb0a6c14b8dda93f7111408b4545834215124fcc4270936131a0e0c1c101810f3e1e783d1026127de0c6876e93eb0b6c1bc82dc93e310fc22283a493d70cac1bb832c93c3003c16049db8cd610fc07582790225141e1758173144e141c4ebc7310d41270e17e82da93830ed415386df1cc226ea1a3c011068d26fe1a083268b4b149c757422d86ee158c1168563174616941d549bb876a0e4a4d8c00d1c551d5614b8754935b092c243848b1ca60b1a4d5ce1d12ee3a7a485c29b1cb9242617d84f30a41240e0ca807491e7001c03848e9832205721c7c2d31ce60e3a462c15302aa233406488f69177055c0aa800d006922e60ab8153050a0a3c79948b785ce1bda457c15702a2025a443c15702a221fe1ac80968f0300f40218a8b008229c4142828f032a1e023c4cadf05ce294a3c0c15702a2054c03a8317012d1dbe3c481cc8afb05440aa80c30f0115e6000873c88f7137c0ab815309b205544d58a71001a2314443887f1542032406388b7115e0f742bc857d0aca22e445d8205086e08f423d811f15b6294c567868b0ede3a6c0b985bc91a7129412e8138918b2a844d58adb159e23a40aa8153118a0a2c14288f3019a076c46948f3854e1b8c33980d103a62b52474c9ad000a001c538800d11d2005452948e9959e0a2c0a88153050a05543b788e911e6240c0b180f51216035c0ed81531212074c561490382a605444748acf0516055c1428095120601f454781db03a624224d7c25304e91dbe06480c70edd26b656d89ab802229c24d1c2eb05ca297247cc20b02d1083e1be88f8840f083c103816883370c1416c4197832e0a0c0cd499f86de11c4392499d888210e416d49998722265e73482a6932309a425885a70c49263e02483590651262e16c82dd08760c524c4c43d0b8d25fe0f8816a92fb0fac1c84973877a0a9c06886730dc5252e1bd8550928b0c5416d49378902183a488c2690c4524061738b6e91f306ec04680bc8d8709b436148e18bde17d42ad861091bb12d41348620917b0b6416e81eb894e07aa45ac54b0a6922b62598f009117028400f48359b7a0b9c6da476b8dca1ca4598474f890a04c239bc4b50c451c4617382a48d8712d4312402181fe0082018c44900611aae25484af07591a762318ba28cf305e40b341eb887607aa332c33f05f204c2327c26701e612cc0a24643877a0a9a319c633055118de19782a88c6b010c00146339cd20e4a318c37b037a3a92313c3850aa117f6259813e8b5f19e437645a58872164e25781308b0b) (q (ReplayFast.packedGroup 6 0x1cec35148e1852e279246ac7331c9e29221ffc15f138e0b3a03cc06300f225b414e84f714ea13a402383ff15a222c419e85ef0652115c1a88130867b0cf44dc48b186ae220e20382dc87ff011c4fc896d053a13dc1d7829709d62a5c50a888307520eac1ef84631446139c3758a310c760ffa441ca15152e25b453a83af052e030c4418a6b0c0607a46284503808e0cf4194837d0a051396272807291070a5c27584e90bfa0e94231860303ce2b222fec04707420ff419583430bf90ffe5c483bd1721090e27583fb133a0ea203cc079137e0a7414b84eb09ee27b456883ff048631ec61e8c6f18a631f40eb81e90c050ffe061840f07fd090e54b829d052e1ce439e87551c7a1aa419788e102c205b412145fd808e164e19689eb0b2501e603c89be8a1b135426d83dc84bb12b409f4079853a13ac12e89c500f2030c1d483ff088a132c0f84079952e0a742748a89008e1d5419783290bde12a41af8457027e136c1ee891f00f203744e5407989d60a741ff8009152e13a403c88b1136d01e62e9850d04ce01e22e9c20b022507c607c80f703e2050a286c13d00f32a5c5448047053a13a403c88b111aa036448f4079952e0a744e58eef152e275403c8c9d1912249c51d4079952e01e45148c8a87ff0ea454783ac84bb13ac12e84d309b6132c1fe843907fe10fc4e28a9711aa0d7c2fe83ab0a1a174c4db45fd89d200241d0832c8ba70e2c2318abf0bfa274448f80d718b631642fc8a3e8a1b13ac1d58a9708c6116455f89d313a214340fb8281045226f42e98c6c8a1b09dc13d81951d66267c441425d853a13dc27c850d146a2a5c4d48421018607b42e4825d02d205ac0bc81171e0203d212ec29d152e26a421080d509d2193c07681f10c4a09741ee8397090a17ba12ec9cf123e23544e98205086e129412e813b0d2e3a6c2de85bb0c2a28a449d8caa9353132426684b1095e0f744e989c90a7214fc4e68f05135128d614b8c7b187a31e4637873903ae1cfc2b985f9127631fa4e2c29d09ee0a5c63d8c73187a31bc0eb89c503ce05a40bc8b8b05ce27924e2c2970c05143614e83df09ee271451a850c9537044446a4a8998b628a462c4a35952e0f7c0f38047052e139c30189271905271614b8c730c8e00f451a48b194f20f72286c93b1591090e0c48a9702ce2b444f684eb04860b7451589f50a1a01d4292c1bb017d14360ad83a509120f72121c18915a205a474a816704ca13e420781f70512149416c819b0a1a0bfc54480bf00ea122424789d1138a2734458852f04852a5e55c8c4b03a6322a292c2d516d61492470c15f11c22ae46454a8f88fa0f72544c40f080e04c454d8a9715122b645474ad187f62b3618082da93db13ac20682db05ba143c18085ad0b5207cc39b80470b0a0d0c23183dd07490a860c682a080f3072c4f686bf0a5e01e2352c15f0aff15fc3524ac989d605a40b585110b5a16ac2048ac384da188a55fc4810c152af61be835e953f1aa43608a9e957307540ec8c3e956b075454fca9f02bd2ac637186a914912a7e0b68ef503952a765158305033605e41a8816702d23c1426e8524807305e401c4a85852e139c3708a84953308542e64a8589d22a1445449f993f231ea49dc04709d613a449d8463065a27ac25a835e8a07140c0394a2d945a0b6a54ac4e70ea21b8478d4a9387d21d42548c30108060b6a4dfca91137e32945498a2919452a4e0ec8c44952326fc63a4a85889a18da53cc47d090a0caa53aca97077a2a124b6c96d125232924b6c3b312d929ae65683bd1899299e169834b14d60cb2523cef7054d28fe62b846318b908b62318585045a0cb251ac29709ce249e27486eb0dc2249a517c47d026128b61ef875094570c1416d43db88320b6a1ecc3db09a60f62514c2970e721cf43aa873f0d5215cc29781609447327c64e8a21844227da50acc8b077a30fa4fcc3bd187926fe02389348c6f18dc19549b9868604c24d6c4650135269e0f5832c933f0cbc3aa496d877a311249dc0471275220e02384e90652220c03a493b88c616141a185a4927313e427b493589d224ca319c329065a0cbc22686329267242c3aa8931889a0cbc195492f877a076414b87390e7a1d5433786a9065e04660698ec30232062403b492987660ed4625492785520a8c1694337829e0cda119c14d04651d4614d87508c730a5c31c4543829a150a148c445052108e623c823882eb05340ba470d829a1c32492c0471429248e1b289f89243053c4cf466585ee199248ec2971371231e1bb88c6921f13d44d6427f89e609fa481c00d124523fe27a8e1e91fb0a644d34785886e1e1243fc04910fd23c60618e1a91df011c4df40e9841603a22c2c5270b0923b60c78f0c846b149c11a48878092221a143c217050d137621e84dc8627085c189441d89161072368c48f0da1239e1be80bc91c3057c0ea81d31895231e26a84db06f20b0c16084f507ad22a61db890a913f0fc4168489383ea05aa448c43309f616ea441c37d017e18ec05e487d8956188a3c2c2050b750cde1b78051066e1b4a373c15102aa001c07b45ef808e0caa2cdc561081a0eb212cc1d7154108ce21b8ab483bf18542cd409b81361e14577409b850a0a3c0ca809a828f1c6c343409b83be012c0a381530136055c44c88a31106126412c846f0466047c2e786870e36) (ReplayFast.packedGroup 6 0x12a4164805b00f60922069c0e313da13e419782c900b60e3c1ff83b50e8e272c15483e907ce0d2c37186df0ce6398439f8d2f1376291c1708d3b03ae034c068857108de1c321ffc2c900b6038c65b838f865e0a641c783b5055218d4371438f998a32e43198cc281c713c4164805b065e038c1728009126a0ed466040e3854a1b6c712834d059d016e05a891f001213a41ff850509e2016c196850305be0e3c00480e28a070cbc37b40e3816638c4481809704d612b4071814080b713c4197834b00b62dbc1c7c2e705ca2a3a02dc4f106960cbc5b780b306b60d2c1a0832f000e13a416f82e5117600dc19e816d00b60e3c28189f919650e3e1728d1d071e3372282c3ff016a0cbc14c800909d2043431b832d089a141476882990596243231bc32f0696141648080090a0a1d5431b8be68eab18cc3aa83b5174118ce1d981d5145114165e283b30ea90ffe05a832f0532247c1ff84f10a0a18cc76846f785323b42319c2e705ca2ee2282c32f0532002427480b30a0a0cb44578097095a1d5c19e805b05be3b42282c4f10a0a0d2c1978b6e8a0b0d6c1a5829905be0b9445d833d00b6139c48e8d1a87ff02d4197810d07fe0b9c15286db1c4a0b3c4df834b0c650ffe0048bbb07662a145ca40b5923e0024274832907fe13c4282806d011a02d4372401f89e20024274832906961414036809f011a1bdc173801e8def0024274832906962ebc1728a6a8dcb059c27bc16b041205ea1ffc65b123e00242748329069617bc14c8007021a24bc4b984f70dee0ffc372839b00da027c046801f05be0ba41608de68dcb381c0b982e9059e1dac70643ff801213a4194834b0bde001c1ff839b00da027c046801f05be0ba41608d54803f0b3c37286571592007a1ffc299138207541ff88d51c0927066e389f11b891bde2798d5909e635040ea88d51aad13de004892f09d217bc19489c10696001c036808b13a20e6c14c84f705820b7c37b49d193a2368a4e0c4f31a6125ce00484e9065225cc1a9806d011a02d47528bb100c613a42f78ba912e600244e081d50532274a4e0cbbf17822e5c2c281d9157e2f1c5e185f90a9627624b9c4f3175924be14c89c112e624ba512c29909cd24be497800909d20ca4036808d176207544e9ca250c0524be5e2892f172d27065d4897385ce002427489d3065122de0ec870581fe25ca32dc91f001213a4194834b0e0a13c427a865b0a0a29ac5d682e91aa9196e382891f001213a419484f1069617bc2828a3b09d217bc22688b715c60b9c4e0865a95c72f8c17289c1173d22de00484e906520d2c14c88b705322a3c172800909d20ca4036808d127e2b260b68166951f002449a83b5173928ee2268299116e242c1da8b948a0b13a42824705821a1c124f8c2e902e61dac167465b80120ca41a5806d19fe027c17481730cb51c1600484e906520d2c2f7844d13e228ec14c86f709d217bc226800705be242c1d782c11ab213a43828cba919f233c1604a3b947629ae14c86f694770b7c4858007075e0b0450449f189d217bc226800906520d2c14c80091ce224d427383b50dd629ac5d049bf853a282248fc02118c911ce2738e1d0e661b8439d8e4f08e60a92032c91f0a69008656484f509e213a45478065065e26fc51d89f11902324c6208b8f1922074c0b980c302be315401086a093e327c45644ad985323c2a51dc4f5147631c21ffc17305d20ffa531c1e914c52b26025807909d20434032834118c501960038009065201b41be80bf04560a0c0324ab983ea05a2547c10d09ea318c08689f193e20cbc14c8f0b09e2319a51dc29909e23c2c63b49bf865e0a6427a89bf18e232046208c95142b074c46a49bf853213c47678e89137e0aa24f8c00909d20ca42f784a904932af4036c007001201cc038824900d924763758a148a070ed40e9891c871f0ed41c7410d8a06002427584e90166141408689ed018a28ec0aa8757065a0d6c4f8833c8eaf0c5c3ab4503800e13a45478029068217bc2548ab90a06231c1af450380520d042f784a9000e140a55cc007001222e2547c04b00f2318a3bec6c10ef9140e22b839b0a0604c418589e09513063450f410d801213a4059850513da28ec0aa80e3021a025c1ad833c9477001c79a45058166001c00485ef14761412321c2e70c8529d617383b5054d29ae17382ce92e70b9c4b949cf937a00ca010c65900411d5e00489ce8dbb1d5c36e492f800e00244974a3f81fe232a51dc48300e1277e4ef85f2939f02cc4e784ad012d28d60f189029447152c0c68506939f00244e7447388e614d2010c2e902e6008250ac3eb05a50e3e1f5838e93f30a6c1f58e2893db0d0427b4705876e17bc22683930e0a19b47278119800e00240ec811893ab0ecc1da8cf28c6f0ecc49a438f80120b4c1c786e5089a38d431b49d385320d2c37b49d19b4a0a640048735135638940cf82cf012a0ba40598bb6939f02cc7188097139b09ac0a049cb876a18ce00484e90c6527261db8750938f0fac16849c58372069a4dfc3b5188d01b6759806d137d01967598065137f120c2f749bd821e044c2248036891b10e41ea406f80de01cc2468eb293730f7c16e49b7881e0b6a4d4c047067a04c41a88328933f0d5c19e49978d523b0a4b6c15302ae01ba49dc97d05ce265a2edc5f90bb5249e0b08537123f))) (q (q (ReplayFast.packedGroup 6 0x244e889ed18892ca61ac82dc92671d5c494cb2b00120a5c594873d126618d44f6892896531d5459584ef0ab62be40c68b2896572be40c6852716530a5c39e86a902ba05b40b481e71e5a3322510c1d51441271e4e385a8964b16fc28f8523038e2daa299c7450a652c861da8933801224ca58ec7390ece077a57ccaf9196d2c66244822a962f149c1964b1589aa13341bf8465064d2c4e2ac8b0c8a37146c4f44b118a4e3a3a586c5bf0b0d269e4438359134e263a4f2c3b513c92c262df85a8952b0a5c54a4af993b22be257ec5870b0618141ea4af99a6a34bc3aa8af7052e2bf457c4b0587be077a4e0c5ad0b52270416e4aeb84c6189255ac63518c108462c485810422135a4d4c52713510a3655a889315d60a3425b8f009603135c2c34afd8eaa0a5c2b0840d09de0b6c16e82df06423cc41d24af99a7a243469f81e91e592bde293856309dd2bd665880c319d92bc60eb8d9c95d70a3455a809311252b8e0e9829711a92b66136873685470a5c1514ab583ea106455a83da957b08640e74ab582d200c407d47558eaa007c699875512e2010c5008c5e9563063c60b4a8f85d618e2543ce7f0a692a160c6818294d7284c5984a498d521b0455a4a47803e358a068c0ff01a128ee0c689ee93af275c59841878342061a51ac41314530d7416e4a0f85ba27d42758357141d1d5651482970a061d545008c608eab28b414b8754945b280461d4a29852e007c6a18755197928660f38a1e8eab074c3aa433788f20cda50ac297066200fc3584a0189d200244f6492f89d2002455b892f189527ce0c68aa8935327cc230845b135127e611081ce93e70cb44cf832a93e30c0c16d49ed910e24ba4f2c70f0dc6277675e82a693b30ed414b89d9117524c615489310725276616f8a2c93a70cb445e832893a306344e5c2970086280249ac4e9001224d24e3c5ad138309a439b48bd862e22f24dfc1e903bd25f6180897388020b6a49aca79141924be4c7835905b2269c16e491f9aae13d46bb41c38386154a48ecd450186342a486cd35018634223aac73d0c061aa43aa49039ade030c68949019432287a473cd5301863432467cce509e633fa31bc63709ea13cc70947158b161c5245dc3b513c922de14c8e388ed735b40618d108eaf32fc0618cae8eab290c2fe47478dd6271a382ccc109e2331205ac04117fd007e11d80b5003e1bde0208bfc8ddb063c0c246df877a1ac2150cda709ea362a05ac01f016a0a845ff46db8082062c71646739bba13d4706466f896e0502282c0410c8d11ce0ec8dcc878f062c76142a383160cc423942a1808208ea124c66d0d7105fe27a8d3082330714473410d83863a9205ac299144a3c4400f82990e66393c5f983ff180d016e1db897c80430cc4744401f803e13d4279850500b5007e00f80211a81016e16489ed0169007e02d85050042007c16480b5065e356465d81d709d613a46988d5713ee28840c682191aba249c23189dc80b7008402d8d52804304640bf80c30042007c164810d1972352c6858d2f116e2eaa08cc021003e0a640218e750cde191435a86a7054209241de86b1065e04646974249808637341248d8485430a6402186450d6a1a9c6658cdf049306343c1417f82fe008400f805b0592043405a8dc91b02336c5df832f03b20ef417382a11b8d05fe02d801f004235bc14c80430c8a1a9c6c0806d99b63b0c0c68dc68043007c1648505016a04341978021018601b40bf8cb703ae09220bfc1d505320a8c1de82a90d621b8c35486c11d8605fc72242a39726330c558871080db34ec6628d7717620ffc76e87108043007c1648505016a0cbc086805b05320a8c0108ecf00d900860ea829900421b8c35486c102c239140bf80028547369c5ee8e0d0e221b8c35483ff19f909266848705175101b602d82c9016a04341978711176d00861548711077a2e6a00fc4f1003e0084036832f04921b7c6c64249804201b4197801f15b213c469b402189e2007c02d8d8b1b4636942a582c90532092405a832f1e15007e1e3801f054632ec6ab8d410a960082151c2a300db0b2427480090bde0ca405a806d08ba01ec55e401f878e016c00f8db31bba152c6708021831a0b241ff82490d4602d439d8a86803f008400f82a3865e2b62010c2c9054600822fec1d302bd0f1e27882c90dda141448f80b51aaa13c46a384f1078e118c36d8d74878f002400388b90ce6030c278829909d613a4196834b06b60cf41e383a507be17f446c88fd14622e9a339c343018613ac27480090eae0cb41ad86f68bfb0b2403d80b5065e13a4004832d06960d6c48084f109d613a45308be5067a17f433946f7867a0f1c1d2843f14691bb6278805b1ad51b7e36f8e891a611b7e14c8ece8db735cc3198cc0859f06344f942a3853213a4004863505ca1bb437182cf05463a22339c3c70749092614c834d0c6a1d4c2a2405b89d2092402d465b889a27742b9405b80b6355c02d8d3100b6350414c8a1507160b2427480070ce600a41a088c70bde196c254807b06bd19ce02d8cba8c6f37b42788de48c67074c51045058532140e021864687ff074c524438f88c20d7a124c02906820d2c2f7844d0532001c39a890b1c4a0ebc467420982d608240b340e381c6339c2798d0081c713c427a8ce281a70354062405b89d2034c2f780090652) (ReplayFast.packedGroup 6 0x9f45458049110e1384020858515be11343368ae6912b0124457488d83163a2c4ff45a18b4229c2444c043052e061e32286b5030d19b61f5866c8f030a1413e8227111a2b5404d878102ae054c4448a7115b601d414b8e3a911b0a1413e822715aa222456d804b050a0a3c0cc8aef0662063c4b7457d834e29c42be8a8a9113088457d4881801a22e237cc02115811b9e0eb8aa68d7f0ed44cc457d82ae05440a988810df215f44a8804f120915f603e8081125903d647b88c3019623ea010cad501ea00842be8ade8aff075455b42cd83a615fa07dc0fb059a1afa07ac02101860544142827d02aa03d40f380fb0d7e0b345bb441b85720eaa166c2990f02191207dc1cb159e074c550402195ca03ec44a8021003e096658888848043225407d815102aa03d444280f70b4e079c1ef88b300420a6426c82590f02169212cc66d0c8a113435f8abd013503ee01088950592137c268815109b2055420d86e701f6079c472801f07ae09641a58ae5019e22345be8b3d07d20b1416f82cd0dd238f473081cf16f22222446cae509b2137c1eb888d039e28e410c8aaf01360c5c163488d850a09f435f8e65111a222212ccae5112a0b240aa815109be134420d80fb11ca221400481e70042149c196844d11121c3c36081cb04b22bca444c39507260fa45be83b7157500864448885112a0b2401088e5110a00840a8815503ea03d2010c3e709be225400f80070ab60b24268828b02ae05442718155061e00d4483889d0836172c07d8afd03ce07440e586bb0d7e389437089a3019e2d6c5af8e8900420cbc4798a7c93472ccc7668b40913b007c588489595ca227444a8889019e2b6a475c55b0a4e13ba472c4df09a205440aa8ee0913b2b940a8815501ee0f7c44e828504fa089244ac8951541227604d844d0f0219b244acae515be2bcc1db829b050a09f41128887013629842268a04911b11345bb4889910a1d962938764910b13444d6488182ae0544444889d110201544468083112922060ab815102a622140418880913b05440a9805300fe0144472488991120144475488982ae054c44e80551111241e48389a3165d241e4d18b3705d22962475c15102a6241c03e88ea91e7055c0a9800911e51b7e14b86de94c3010c54549a3934629841738b4c96f3113410c809a96ef089404d46c58d8a16ea5b9c2130251107e257841e8b5f16bc1684b7182d206e40b54b578c1a24dc5ab860e96df10fc22283a88ba711142e94b67838a03025b2c2211a5d2d8e21c848702612d861ea8e2707ad11ae2358b5d8da61c7422a4b59871a114a4dac3a7074a15844da42458376069a0e4c389039104b6122812c96af0f2c58a4b4f84162d3a543ca87030526ee19889ba969f10fc74c4a0d941a0d7a4d3ca79134d2d2e1bd8f04967f3a8c232466f812a19bc04c4b2185063aca0e4c1c901792c562ae83aa95f309940de80da941f111c2e349ed8aba0f341d449a78872164a498c47d0872129c098488f911e0b1247fc9eb1d820cb245dc1eb067e078c196488f858e07ac1d5474f895204c23a0c2c5058610e43a7472b86820b0a03cc04b00f11c2e1bc8b148e0f283c34e468f85321912336c29b0e15166602489a682ff05fc69d422d8a4e08b211bc00f046d15be2ae88fe8a830e1474043e78a4e1a3a171c17902d10b8638786e312610b4e02489ec819f0b841718d4d15f2350c1f48cb9076a0e443838e25019e149c004856f05a50b8e06785270eaa3a3a170c2e1196e033c2938755167e13bc2ad8cc485c3033c2938b2082cb393c0f3816502b90a9e38786e3076624c2067caf9054e35a466483b5052e22ec3a887331216387417182e105960f9c3368e3512ee033c154846b08aa1c6c324862f0c5215022b7c34b0e81147e2cc82df0b66148a153caf90a3e350c5a583b50eaa002414b8b2109da352427387330ea2242c370872b07be0fa422682a9054e353419782df05ca0c9c6a389c7164a16cc2b78d4a8a3f2d2c5a78b57111e088436081cd03a6075c0e883b50eaa0e2c14e829711761d4417283e90a3d033e0a580ce8a3f13b469d8d3d0a3e34da067c14d019d2d5e5a58af91ac618cc6994b5383e606940b54b4f96422d2e14b8cb904423cb470e81e71c4205ac0cf8181196e06346614b0d87022d0a2c1c4b11585147e2df8b0d0b06110426d851f168b148c5a1c1c70aa92cfe1d98a490dc61c3c004893082cb05b40b24b3b8ab213ba59cc1c5017d1df6258861e862b0e1c18a45dd8efa177255ac0d315f22ad2462c8c512b92be64ec8af88e830ed4194832d065e11343a049bb80821ac23a0c74113752c16348811e81c303fc0704a9b81aa004c07f8a9a95f324a466149dd87662772571ca9f0e1d2ad6494876a935b09f426c8285045226b24e5c6c104420732032c06502b9135e10684d6925324a45718af90eaa0a5c57b8d4f156a353439c873d0ece1aa40c6815d02da272c630835902d20b740f38b04956b0a5c2068b3905ba1b8c1ac8ab496731d54206856105ba0b6c27782df06423bc4153492992522b8c6a24b35802a2e1a2c1c5bf161a160c24383d48aff15fc2fe492993b224a2596ca9f0e792b8e4948ae315f12cae35483fe9267074c54f89e4925332e43aa8b2b09de24cc57c8297125215842ae8cc7198a07a44e8c1d50c0524a64948b2b15f2)) (q (ReplayFast.packedGroup 6 0x255c21686c3098e18bc4b183890392223c245883506911b0e125824705060d841b5837112b2258c2ddc48b1dc62a941a4431389b6112c224843f018225944ab895f005618b449e89230406256c365820f0352253a06ec95504aa05241408231050604dc09c80d500f6044c08783130252136c211844912ca257c4ab862d01ba254c36a8897005602f449e804b0406140408f868b0d121a4474d8275124616ec0d4895b0b1a163c4a786c312d11b56316895504aa0524118807d06e6253c3698e85023e028c36a820302c624f244ac36b0da63a1408f804b00a202f444b488f818e03344ac86950d263a1408f804b018200b44f0895706d60a7c2168add0c91031e06388cd01922572063c0cd018e23422d0c5930b41198e0a4836900fe128c3314239893e08e2149c9210de20a4a443c48506fe04c2246c48513c60aac1bf8131080e1232082c3830209085e22582170b9116562ca861a910b053421b86528b3f167c25886248aff0dd42bf48819102366c0c78c0e910306340c58c28906b10b41d782df00260a7400782ef058a007c76447898ac210241d647819cda0a3c477474f82e6275c519474185322364766472393d6103c1ac8357074e29e4142470f94c63ba2383c4470df30de409846e788260b72175c83505d20bac6d846df8752129c1d546cd831639da2d0c5a117f91ac6669818f17e91a965048d8b1b4e0ef466846a1844234fa336c45b0655199666281d31a9518f631e81d303b2372a31ecd0103aa3372239c63d03a611ca31eccdf03aa340a2d0c04b031e168231ccd49044235ea2e9cc0904422ffa2d0cd390b27062c0c68c068afb12541b1846a84e306ac4d741fd8846136c0a683df03fa031c064896112ba255c4b18493088618bc263872512ca1a4476c8e9b0de2081427d811f1122012c2be810907e20bca0fec42309b607f400982711336164c31780bf0182012c397849f0936246c045898c84e3004c21184db029a124c5518723098e012c34880c103fe1e2444c41fd884605342d0849303fa131c138813483fb1a4476c81ff021607f44aa45a1884625840fe81348aff06d4057457d829a004c060857d0afe164c23784930b4218b43698e85023a031c4ab8017112d16864c38017114d164e4c18017114515fe2bf898506ea226a2bfc01706e222922bec981002e2282271c01f09dd137e26f8bb31776075c5ca44df89be2f140ec8b9689bf07540e98ba085630ac41e782da89b30ddc18382c289a312bc16183770835000e2ae83cd000513066b882211a8911ee29382d280070ea4001888e8837000c3a043cf80062d8a1d0c00315f10e6e00189a6867b000c47f42e38006164a147c00312610a2e00188ba850b000c506427d800622f212cc00313a508de0018934845b000c4d4422980061c1a105c003045907ae001833c83c7000c4cf41e180060f3a0eec0031249066600181ea82af000c33240238006008a0aac00303c5054e00181e082a3000c7604131800604c206dc00301b5039600182dd095227d41d48243145d00e6171803901ca174a082c0670381040e001847d07aa10344fa874f05b903de07b820b022d008627a8b3a8007000c0a98157098229c4020802104762b7a07dc00f1d91039e293869d08c60024196409b8ac60e92010c27d0136221c010828b03ee0a3c4bd409b8006066427984df051613d42e684eb0b1a1344142827d01ce173c44282290c46026c2d585a90742079c2068103020a03ec1cd410382a2000a073c0030206039c0a8c00f02aa000c0ab823705160a1427a81dd02a600d4005803305be0ab450b82b1007a05b403a815115fe2c8c5938aab14ee07640c888c482a3000c2798acf04b21a9c0a8868f1699096600184f50bfa15fc0af41518d421a9c398868f16622d42073c28f09c6000c2798ea5050a13d414581dd0df209f40aa817b01ce04140a88b0b160e2954750854b03ae03fc46b415183aa0544574817314a5054637c815102aa232435280d7122d0416145828f02f6138c75286f902aa295c57f8b1f16462aac0b9854b147d040e14784e3000613cc752828509b213d430884df051617340ee815702aa0024003825902d200cc0f380e70836295c57f8b1f164605cc2a58941129215a44a340e7851e138c00184f31d4a0a1426c84f50c22137c14585cd0df2054c0aa8b0f16ea2db4534854b02e6232c47a8949128e040c08280e688370a3c2718ea505160a140ee841b16162c1c2a586e71e2d106e0ea89ef0d4a06244b6841b02e629fc0c88b688837292c0c88a6487372d545818b1b169a29740ea81730d49096600f8007000613cc27a828b02ae0a3c0aa816d02f608dc01a8b5516062c6c5a68b5105be2cc45248742844b001c20d4199800609642b084ef02ae054c142828f04fa089404d84c1063a0c840cc88950af90216003839b058d000e042800315b6285c14b832f09c613641a48047110225b400386b1075e2a8452986df076a2a3c5798ae515d213c42ae86cd16290216042804114e1021601e8a17009622044b6847b110e2982001cadb0cda16843c08003046a0ebc50a8aee800719b42d0803f052e0a2c142828f04fa2b9c001870f010a2a841da8390810b0a5c01f86f90c7a19841ef83eb15be0b6c16e82df06960684554863900a60212336c5a10f021be41458285051e) (ReplayFast.packedGroup 6 0x257c4b489610c52175c22a87210e361bd42dc86490f1e04dc1f2861a8157255409884910d0e1e1c349871b0156041c48c825500fe04dc4ad815502a212a44af896912c2175c30d83ed08a5041e24884ad09721a5c4b040ab8d0e1c6c34987870d22255447b849102961b2c4af8685123212b425c84b712c225a44ad862904ae175c30d836908a60f8c26340a9848e092c0228897005a093447b8231050609dc2658423088e10ec22485bb12ca257c4668205015601ec0548ac70216012c028868112b219442bf89631d4a0c241a440ab823a1a2c33f810703ca03540a289188153091c1258449119a111c4b282050c5a10ec4af824d11ee16ec211814b04822554118828300f6042405480ab023a1a2c3448e850cfe09d436981e504a6126c48c894f0126256a084c449119a005449e85bb02421a34328815912c6018628c8556808b0934125824711ee052c120895504620a0c2b988cd008a108c223843b0b7625944af862d040a018400980c1017e012c090868b0d121a4433f81e512320224045894f12b6094c138849b04ea258c26381a906c624f44ac85191dc501861028134808b091c1258573119a00b412688f7048208c41418131008a19a4060807b002600bc49e820102120184063410991ee04d408e842b0d0e257c34986ca80c3092c1238283008a0304017893d0cd200b40988573119a0a04030810907ba0aac33389590b9a2594316843707161244126824b048e23dc0a582830c163a942e7845f12c625841b68d228213091c100802d02621244126824b11ee052c14185650aee0f344b283490c5a10dc4ac810909f216f43b8865306da0c4a084c30f06ba220a030c201005a04c4248824b048e0a0c1ea8eab0556199c2b2857712b23a944b289630c5a13f421b836d110a289a022c02d0262091c1258573119a012c0228013005e02cc49e82010496091c118824d11ee13144ae8277023e1a1c34586930e3619fc0308919096604f44af80d508560422030c49104960904123895504aa04dc06c86d512bd01160168247049615cc1268241050208c414180bf071a011403d813111ee002c35b806106221d844ac84070d960f5434a8e850bed0e360168131008a01ec0258491048e092c466824d11ee09044aa8231000e01dc246895d018e10c409086870d161a4c38986cb12be1d8414e83c3078215941c6860b12c2178c25689691232095c09c476194520c42365c49112aa12cc48c868584aa04e2246c48d1452278a2b9c281089215ca016c24d0496091c47b8241050208c414182770992134c2458609090e12044ac85f70d161a3433f8651005a15cc47b895d119a1a1406080bf008a01dc008831106b20c9a342c013005e1a1449e402d91ee2564016895512c201d444b805117f6175c331c62312d100b606381170062004c016893d112e01441b781b1016117de08f811d00a2031c44b8573805a045a066c1c90496091c01f819312b609044aa8255049a23dc0a582310d2a1a6c742878f023e0474365857312ae16ec098848b090e25644ae8051019a225a2ddc4410892031a2b9c1c90496091c12688f70b7200fc316814b050610cc1fcc4c706e20c4a0e4c24b048e00fc0c9895b049a23dc23c846f12b20c5c4b0403f8496091c12688f704ee133401f847908de25644b0838106ee258c4ad853912d2028e2f18622807f0d841258241048e093447b862d02960a042fb83f9007e1a4c3248433085210dc4ab895f119a0dfc09481c912b100fe1b084d512aa0954316814b027200fc74286d3086610a44ab895f02aa0e1c4ad807f112d00fe4aa8255027204dc1b083f9075e18b43fb8231023e047401f80dd0c8a23343b08233086e040444280a30ee2225c1c4838712c6255c27d85730b790fe6316814b0462257421786d3098e3a142dc811d01ba031a0c9c24b0482091c4aa8255049a23dc316814b04620a0c1fc895f0cc616ec3438e850d261c6c09c807b00fe225c05f80130daa257421781930da623341b2802d12ad1b561258241048e255414783cf12c212c434bc9690bae1152331c24704960fe44af824d11ee11d441a843912b916ee123824b07f2257c120895504aa093447b862d02960a04118811d0b762574063842f0252037406a80cd0cc6225a2ddc24704960fe44af83cf09621b521fcc24b0482091c4aa8255049a23dc316814b050208c41418429111e1a5434985b91d0a0fe408f89230c92012c4ab836906ce0d8c44b896312b203042dd848b0bfd0fe61418281048e092c12688f70482255412a888f0d2e1c64214827708ea11bc4ae8961106a132c2228441119a255c06c82cb07f216342c789690bc6188241ac24b048e093447b846f12c2119c41a8130911f10a4316814b027204dc03d807f01aa036444b88cd017e00ac009802d127a255c280836505960bcc2c5872708ea3b6c4ae48358496091c25586d592d2092c12382830d851b2e24884b5095212bc4b4896112be175c2c7861a8d8714e4189c55512c5085e2bb85c8839303541258241048e255412a81370d2a3a142dc869309b60d8426a824d11ee052c1188479023e014444b8389070e0df44b1895712b618bc491864912be10cc21a8965119a15dc10b841107ad033611886951d0a047c02586970de216e4349824b048e03341d780c705020a0c1898117005a))))) (q (q (q (ReplayFast.packedGroup 6 0x23dc237862f005a0d840a58281007e2464044878f0ca6221421488cd015e257a044c61b0b1e164429c853b12be254c4ad894f0126193a026c02d09b61354126824b048e23dc02689650116181c2f18969014a256423c808912be0e5c1eb40a586ee14e44ad408b8496091c016808b06ee256c26682770c46028e29c89688117092c123804d005a133426a824d11ee256423c808b072e1192045c24b048e259401684cd04ee257c3318089885218bc016836109aa0934125824711ee052c120895504ae041c27d853912ae0de44ad404d8c5e00b426a85770c160a0401684db042e16342bb85cd06c21354126824b048e23dc0a5824112aa173c2f185e70bca3a3c4b48a5b0a1e095c1e9895707160e5c4af8427093a186c3c6878f0e32194c1f98479059625641bb895a805b091c125824d11ee0a0c016846708ea11bc4ae8961009a25a40448965088604c425486c312b502261258241048e01344b4824d11ee00b4237896108ea257414784c30976119c118828304ee072448c84ad0262110422288cd0626255c4af858f12aa095c27d8543036a06ac44b894f0112069a026c24b048e093447b802d08de258413b84ab014500b6125824704ee01340458969014a092c123808b12d200b44ab80ab12c60dc4026824d11ee0904118828304ee134c054843d0896257c46681fd0bc618842e0860a8153092c12380cd12ba108c0458969005a255c055896306e20134054824d11ee052c13b896509f6042c26386490d221c6c084895f0c46092c12385cf0bc62d644b04109849a092c12388f7048225541188277087e233406381ff0212178c4b0410b8496091c0458969009a09dc31186250bc62584249849912be24642028140821318842c6810a81d3028c4b040cd8496091c0458969009a09dc05180cc8117092c12380ab12c601340168957011604c4084844312ca13ec0744109809a022c098824b048e00b44ab80ab12c60dc4054824d11ee08c4094896509f60422094c423029610f4225895f018e1274090c4c70d220472045c04d0152092c123802d12ae093447b824112aa08c4141848b090e12044ac895d12c210b404541098496091c016895708660134054824d11ee09044aa823105060424098848b0902256404589608213092c12380e90482255412b802d12ae10cc055896306e20134054824d11ee052c118828309a6041c4af843f119a031c08484a5123212f44a9859102171e143b48e8502390426102814b0e4a08cc397867f036a012c085889700260302083c49d0b1e194c3c787710c3616dc2e785650c1503a61258247005a255c055896306e2013424383cf0262257c222849d0b1e1c3446640cd8496091c01689570156258c1b8804d049a23dc120823105060f3c4af844503fa2332057c0eb0251022e1b5814b0bae15f424b889512b6131c03d86910b721a1408f891900a2022c44b40ab85061552054c24704960a0c13b862f0c5218b44b1896912ca02a405580af0b8618842ef85e109dd02be1418ea48157142c75240a984ee029609886090c4501361258247005a255c12688f7048225541188283009a256405480a50c5e0c4a054c4cb0992092c1238281085a10cc213843512ba25944af88cd0aee085c2e6841708123a1c33383d2814b0dac248814b112a131c03d85b90d0a246425684b912c225a42eb846a809b091c125824112aa093447b8491005a255c0a5823105060cbc0268897014a246412a80a90f2202ac1fc82470496132c26489570c5225a40a884b112b6257c16582d715c102ae2658491049609041238955050210b4219842712ba25944af8217094e12c42c6896112d2175c30d40a984620a0c34885b9023e1a14025807b01790296248814b095a12e425b84b312c225a44ad895f0bae18a412b83651246109c32986c70d221e3c111811f0b2a01040e580570cba1ae2026c247049609044aa824d11ee1244016895702960a041b9804d014a233421a80a9123212b425c896112d2175c3148b5c8153132c24884c904aa02a403f895b02a212bc4b4895f0c52036479340a982721a6434986510c9209cc05740a5849a092c12388f7048225540168957050201341b9849102960a0c054891901ba029434c80cd0ca225942bf80af12c606c450e893c8153132c24884ad097212cc074896112d2257c4a985d70c52095c21387590b2902961b984cb092213240a5807f01ba256c3498151095e25a44af8629084e1922026c4cb008b004c00b8117119900b6126824b048e23dc1208281046200b40228897015202ac08e811f009601444ac804d0026045c2ff80c6809b08c4123824b0482255412688f7029600b40228897015204c4055811f009a02942488283021225a425c891904aa04e434c8651020d04261188247049609044aa824d11ee052c0168045112e02a409880ab023e01340288959014a12443148109095a12a40cc891912b6257c469819306d21a6434989650c921944212842b0afe257446689630aee145414341098462091c125824112aa093447b814b005a011444b80a9026202ac08f804d014a12444b085d708aa092c12382830e42250c083c57f0625029609884910fee02940838919095a12e4259896112d2257c12b85d708aa1c8437a86c70f1e088c2ca8a3c820f04c4248825500fe256c0aa81510952) (q (ReplayFast.packedGroup 6 0x10341ab870705b50bce1728b308597010c542429d82ae0b1a0ffc2fb03fd0a4604b89cd0131000e004800509ea000a143c1a1155a3ad474f427382e618f2138ccd119fa075466d425b8082061212bc48b0c1d023e012808e84ab17a449b42538a4e0c92128c33b0261093650785c7078a0b1202cc52700521cac736837900b106be00381f5035d09261e68b1484670d44559422f85ca227a116c049041508962038223879204c2039c071140e01ca10bc4e909da161a10ac379070e025a100c353065107fe27982db05b21364279811c83fb0b6c20f82d883cb13d41e6855d057e089416241c99cda0d0402384e9065106c600f800a835f03e41d185ac83571214098411386fa044a0d4cb5316e2036a0d2c1a512fd00de0bc803683270b74559878082fb01244ba4159800a0b0418d82d882a3001c206813b875a04de1d482dd13ea12a423e899d026104d6023822c8253187c25584b1074d048622385c8823b12bc20d411b808e082a043c6410721016629381e105561184195403983960924068403782ce0c340078aa50cce00e401b83830016021c02c80a4822f15841d583a908ae0ff40984113811a1492085c5b51e2502e60e280b881cb13ac07283ac82130b744fa8150820f118c1d540eb8752115c0aa40e991fa0fc43748767137d03760f28255093e036433d8693026d0336293866c817b096c251813a8163136c21e82db06bd02be13b8283034d02ae75881b704ee069a054c2fd05b102960dd80bc81470bec2f88a73152212bc1a881e102620cfc15f409389ea1574728408983a6075c69d4075879201d41638e51000a13b41954075879213a4275822e80c30b0415f800709d60eaa026c3a5074e13ac66a4045864a0c9c2748005058d00fe2798e5f121208545368a72805b071c030402b8496091c126828104ee23dc0a5802d06c2136c01f895d08ea0114026889707120e1c1be838312c6255c4ad89590c5e0a7c03a80c70226045c044801300561c9c49e858b09fe0bd203ac24b048e00b40268897007e25741c489630c5e09dc118824d11ee011423a8361029604841258247005a013444b837d12b6133413b80a2809b00fc01682470496093447b824112aa0a041188277009a01d425f809312ae0dfc1bc838512b2256c4b180510942126c24a81b512d2257c4b085e30b3e11644b2895303f6094408d409384ee08c4140824d048e092c120802d007e013403a88f712ba11d41b08093023a1a2c3468e9b0df602944b180a912b60ddc4ac8051053e0cd2054c02d099a091c12582770942126c24a84a312d2257c4b089190bc6167c327862112ca254c2c681fb11210296118824d0496091c47b803f12ba11d4120802d009a09dc08e868b0e260a0403a804506f60e044ad89590942125414f896912c20f0c2f18565157d024e13b823105020934123824b048200b401f804d00ea133447b807b0126256c051c4a1092a03a44b4409386ee0dec4ac896300a2244c0d7408b85960d3a03ac8f7008a257423a84db00ea045c466808b0c5e293c4b18017070a255a045c3610296048203ac8f712ba11d41b0814b00ea258c317812080eb027c4ae88f7070a0e044ab89e112b201d414f805117ed013604f827704620a0447b804512ba11d426d83610296031c0898117009a258c1c2837b0702255c4f0895b12b201d414f808900a229ec546404d818e0a0426d81170026044c06a8277046201144ae847506c2052c317804d00a225641bf837712ae256c04486490e4e1a4c38b858b01ba2464075895f05960bbc1da83f48113126c251895f01d62462026c1b512ba11d41b0817c808b2574216842f084a255c4b2895f06f20e142cf895b0146258a01fc02d09b6092c1238281007e258c1c2838112ae0114219843512ca23342bb821705220a1a022c24d0496091c47b802d007e258c1c0895908f20e2444b805106c208c458286fd008a0a7419a40458462091c125824d11ee00b41b0803f12c60e2444b838112b2014423c84db070a255c582837b12b613540a5850d07aa15dc4b2862d098e248c24a895f072e258201fc02d09b60d84126824b048e23dc0a582810c5e01344b0846f007e0e0c1bf8377112e255c4ad84950112257c21382cb0e4a1bc402282ef05e60a7427d850d0aee2592044c24b048e01344b0802d007e0ddc4ad849506fe255c12688f708de18bc26d84cd06c213540a582770112259421986490e3614e44b486230b9e181c04540898496091c016803f06ee256c13b859f014500fe1258247049a23dc026896108de00b41b0823104ee256401f8493092a12644af895b12320df41bc889712ae01440da811f122a1a3403d86510cd602c400b88cc807f092c1238959049a23dc026896108de18bc0168361029608c40498965007e2464044889700a2029408f8e9d12bd022613b82470496093447b802d099a18bc0268961011225a40a5838706fa255c4ad84330afa173c31140a58c5e052c028811f122a3a1403d86d313b610dc46640938496091c0448969009a00b426d828104ee15dc10b859f0b9a167426d84d507ae0f741d684f3060e001c1614089849609041238955049a23dc026896108de00b426d84d50502095c2eb8497011225942bb82170b1a186c3c5871d0117114c1c583d68113125c1258241048e25542eb8257049a) (ReplayFast.packedGroup 6 0xa562b08445075909ae22c88dd05b9021e1f483b7010d08de20680e483f707ec362420789d20ed417041dd80220d1416041c5887e0f02033c0671d7d064e0128387018104f613d81c48227007c0038009068239b4221811302561dcc4ce82f706b20d5c58c81308227007c0ee83210325043e00f80091cda110c0148a79088203d61ad813081c704bc00f800700120b64373815702623a8c1934039819e34c200fc01f007234ba019c113021d007e01c801f1a6600cc2798071040e04f407180f4827b00e409e40f5807232da071c0f50a9600cc27a81d700c620b40714207806600e42798d36822305a40b5816d033e044207acd39007303d400f80391a8507de0208c0281eb00e407a8d4883970d0416040f5807200cc27980f51a8d0346353867101a103d60c68039140212341a580f518c107160e2866e82ff05fc0e589930ada26920e5c56b0ad226520bfc96712ca159c4ae415f8d46388432a412f85f225ca089c21311f104464d58a13127d04260b582090dca09ec0fb40e38e66180c39481e702d605a40cf816d14d626aa06ac4eb09d2196c1c940718c4e252c16c403981c601c40378071031a00e401984f5003e33cc497803309ea13cc00f8d0119e60b3407a40719986081c01984f31ae600cc27a8473153e13cc52382330aa212341ab82371402018c3aa873d053620a4416876b07720eec317854d01aa31a45768071025e1c9c32486fb0e360ccc228882704fa20aa037c18d00dd038e01984f5003e000402180e3145a0f5446a8cf081c7074c54f857880df286445f4039831a3a3445f40338212072c089804300de04440af81cb01c6074c0198a9f0ea600e40bf819f02ce0a540b540398072081e3aa891e82ff13e42a58e9f06960b64313882d103a081c05781da827b1d540bf4033822200e41e381cb0eaa191471686a70bfa11ac0b6816902ce09940d38289037600cc0c686728067001c06189bd00662eb201cc3d90072159449c40718fae01c409e826b02d50f661e3875511cd0f1e3aa81cb022606841e38111053626ac6ab43c782be0b361a5848c852b079c0b682cc839728040afc755003e3542089c75518c50446037875501c600e46a088e703a60a6c5964039807204263aa8d4080e3018c3eb8267027901be3aa8cba80731d5400f8d5102be00e416a848c80731d5424b80e302be0c1427584e9052a3bd418080d5022213c40318039179e339c0e980ff03961ed4725403989d61d5424b815f09d20a5477a80e314a21ae4727830513de062401c82dd01aa001c004816902ce099408981f7050201bc03883c7180101c6467819117ed00e616e87550072125c071815f060a13ac28784e9052a3bd418082ff09e2001c00485ad0b5209a408484b502ce044c39b8023074a10a424480711ab2164c4f7415f80721d5416d840d02be07a46ad415f892e00e4071875509e20b6c1ef840d02be0f6465d8a510d763a5c3aa80e117590f665e78df319ce03fc0f481d30ced057e24b84f11539038e3aa8d308073125c278875502be364401c81d7199900e63aa815f092e00e400f8d8903d2364c4be84f1153a2ed40718d91199a0edc03183d91535057e071829b007207a40f384970eaa007c275815f0c6e374c6f781d502d205ac4be85110db616ac20b8c23026a2b0a0afc0e30072079c24b84f10eaa35643aa801f1aa207540b4816b02da144c0cf82db07be057c35386a31cca38841c883b70eaa0b2c5008c4081c700e40f481e7092e13c43aa801f09d6373c6ef8d8b1bc207540b4816b0a22144c0cf85ab05b22a7c309834b0ea6151a01cc49709e21d5424f80391bba28ec6ef4039893e125c3aa801f09e2038c01c8a3b1512339a01cc63708e62f3467283b70071038e07186371ba633944958a2a81c70a6c0c68a1f13a2038a24fc49709e21d546c5849f176a364466686a503ae00e224fc75509e2364400f8d8914560f7c50d8ccc892f1d546aa448d85b213a400482dd065a0664194447d8a462c3428e4479968a147223ac457026111162df84450b5a09a443e409181223baa0d4c1a3071a06a2237c00f13860bf4237811d05b111be4638ab288d705cc0af4465899a1d8222fc0410d9911560618722850f010c5544059808e016207ac043050d02c622380b0818f031c07a408b8936022a229c4f11649028e27980a2811f0dfc04744458ab22c22049c3cd0125041e2b1810688870044395443189e22c4a12ac24104a905462b0815088531104443441f8b7e15642788581048e2c4a20bc5ad096216aa202c387005e2ce2041c7ff0fa601fc0418799014a1fd21fcc2971375021e14d8086806b3b240058035008e3c1a1ebc0070012027404b821507ae3bea1fac3870175085600482151df90e0e1c18efa853f0a7c2388e5505d90c4e189818b031a2fc21f9c43b070e04c2149c42d05250fb6200813082670f546e081331afd0f961ea8dc087c7063460843dd8d62062c0c68bf887af0e0c161427384e6137a1eac3d503a6075467943d595e2333a1e9c2dd06ae04c2136c26d04be17b21e7c4b115d50f0e6688cf902e62e6a1e0c47f094e04c21d1c4a908b60d4409842d7881a0b5a1c6c1f303de036a1b1c5dd1dd10d76293846306490cd640d87a707060292189cbeb031e31e2188c007023a0b6a187c00700120cac27482c685eb))) (q (q (ReplayFast.packedGroup 6 0x4d42518403082a0d64089825101522acc193813116ce120c43f80f3032e01ac14d841906020eec6184419853636a46088b6508bd057e20c82990536365c20c82990536131c6128c9b1bee05b4474819102bd131e25c80110682011c20c813512d6007c2218405098e01cc2578326898f110c0088341008e2cfc193837906bd106609a84b90806106420a8251098613ec3be847588ea02e414d84c309ba185428640b98536130c65384b7022630cc26380b917bd131e26388528a1b0a6c705854b10a6044c61a850d098f003c17e80a913c204645b08489098e1ea2286c29b186a32a45f080b9817202843d444dd9c1e185470844758536130c42c887709ba328c702847509ea1dcc5ed8113017230c405087ae8227044c285c01112d511d614d8e0f08ea383227dc4190d06028c53744dd8a5a14a4406887b037e092c306890f0c1d13660248267064e07ac06042cd80020b32217c297053210ba25cc4b9099b0a5c14c8d50897312e414b829b081a354a263c0510f9d12e625c84c5852e356a25cc4b9026a0a5c6ae44c3838e00b45b582d8897f14f441144b9826a1df425c44bb80920a441f982d8897304d414b820d00d6185442544a1852e0cac245820d00d6212c42485d11085116e30a8822885f08846d844138bf202843d641d983b2249a1a3c3c9068d0eee00088be86d30da4439884f09fe1fc21b4c3690fd613ec3f743698a0213f442642bd900e202427e87e4826b046c2508527057a04d42b18407081a118c0e5c5a5079e392209ac2bd0236149c250849f0466116c254855107da11ec20981cb026a04c424884a7095e12cc2308369082a07f21b4c62d05360a6417e83f505560eec25c88650f5221b442e87df085e053c234836900fe1c9c380834e8397046c15e849f08f6104c11983ed0942116c254843b087210fc0e184bb097e00440e544bf8aa20a6c05d83bb097221343de87a9002e2f7c2da8bdc87770a6c7038ca1185e2f6405083ba8977003c01a44b9896e152c2da8e0c8827128408d82bd093e116c11984a90aa221cc2098131095e12c442f853910f1104e08d849f0466128415e845b09521544439843b087210fc20181c302b21efc14d84131a560a6c0058cf9001e03fc5ec44138a9634b40058cfb001e03fc5ed43ed88260fb225bce0f0a963822254c2fb09e611e222dc233087a04c425784130be226221ddc7a30ad6159c3ce8ea70f590af608d82bd09d6158c24f845b09aa149c19f80cd064a001416a811c857b046c29383bb08b60af42f585f31322098c247cf0302d506ee14d81bb0fb61f143e9805518610af608d84d3026a149c1dd845b05360a5c247848b090e0334192823506960b540ac8ddd192230840c781a10caa1abc33082bd032e013a08dc11b0945070e003801f0589046e2568563038612842938107023610e4254435d84a20f241ae86f9058512a614b8299032e22046a88d6714b6171c6b088090b6a35920e1c1c309420a6409941c389420a646998b11003e149c2af829705360a642548df71b9e063452d8df50a96018c41681c30fed12a614c811b032e220403187f6805700ac30844a18a4e12a42ad8297053223ac00f84f50942118c083857b0be611ac6a844a9894212a408d84ad803e2bda254c4a10ab6149c23185eb095215d411a44a98942149c231828b0ab617ac302834913d600242a781068517000c049828b03c9016627a801100b1128e14c829b1abd128614b829b0eca354a060c29101823bec13d8ee6893f0a5c14d8d5284a30cfc12844978c2a11d4246436b852e0a641b582ec891b0a5c6ac447f80d6204223ac4f90b6a171c43c447381fe1e4a027c473009e01443fe44738f9a014c3e3446b881a0f3a230c4a7095e0c9222fc83b0f3e01443e5420180920802228c297020e01ac10687d8825b01d409840cb90ce032c0648831025a1f421ecc7c10ba21f0a19ac29705360cac0be8c9103420cd21eac46916b90eee4c7847f02f90e4e3a88a4d0e8102564fa809505b50a9619882a4849f018c12743018316130445542a58dba0a92133c45d08e908366ae82211a8106ee3e987e10a5e1f6a0c1c04318bd027e6c08dc5177e28cc6e34099831e06346064095860204c202bcdf90316012c02b816d13fe057c04a8ca880af012c02b8095841a0eec6f1405782ce067c0b48265034e38440dd805717c209bc6f1829708bd015e0c5804100ae1ad43568e4f0e8a28cc0ae8e0b02da02541c985351bc6152448483d4812b015c3568e4f1466382c35786610662378c04a8ca90142068415e834b069a17c46fc40958662378c02b86b500820f6202bc18b00ae0cc42308de3053237e410686551951015e020818b0306067c02b86a70131015e020818b0306067c02581970cbe015c51b809f1952025404cc18b08a10256351873b0a6a393c02480410306067c29d816b013202541338737101a1cca230c0411c5e062c020878288a32b240ae43d9841a0f563478df8878f074c36d43bb852e30d439e83b983160104354864b0f0508361ac82d90be2384416f82fd1c161d3c5f0412189ba083409082da8217042c75c875e87271ad4356865f0dc2393c02b82a5003205721a2c4c90c1e11842fa40eb803e13ac2748345066603ac1d54345803e13ac355433394f2110409842cd831a18fa11bc01f046d) (ReplayFast.packedGroup 6 0x35a419d8057017a0bec000829901061d2432581850442350a041c33b00ae02f417d832f0106043408ec2991ac5043614c85370bf23592041c33b00ae10ec128810d05560664259833f02aa02f417d830d055a0d041978299162a0f5c1f185490a8214d40418c9c821b0cec02b80bd05f6128a05ec29b053202f46af8057067e10ec1288341017a0aac15682af002e04d4204810d049a182c2a880630532065c440817f057a37f2086c55d01af084412b8281048e2c0205ec15f0aa2015c21d825109620b5414d813500d61304180405780ae0adc15c811d05b20d0402b8485087204c4258828f026a0a6c14c80bd1bf237dc612818f032e201440685d10bae202c3fc82410c1d02f62588485026a079430580658532065c4408805101620342e88d6880af02f41978017026a0d0419f806502be035c0868267038a10f40c882c5024e13d402b81748323019405e810d04ce10f40e184a7022e07141cf8341067e035c0af832f002e04d415d812702ea1074108805682eb0a6444082990ffe1f9440087fb10121ec43e383650406140400d80c902e904360e183ab09da13ac19680050589035e0e18e93000a076413382e309da0eaa032c0bd00ca17c42514065868202f41978017052e0a6c14c806504a20f04248819705b22d245a38d971bea22043ff87e5100a20043fd817308d20d942168e5505dd019600b829b053210f416c8df700ca365a05ec01705360a6425780bd04a210f406b8d97095201c41b48da281af12bc128843d01ae10fc19f8341065e005c09a829b03b201941f684030cfa01c43be83691c162f647048d2b0c2a33e407f87c280cb0a6c14c8c251bea06441b48549021a01943fd85011011076621e801704fd035e00b829b053237dc254807106d2381205ec33f095e04c41fd843f087a070c1978017026a0a641a08319062e0a2c1d5827f09d6106c007806300ae22043f287fb0f621fdc00d84de80af0a640c4810d06d237fc6fd8cef1bfa36642fc81d8802f04d425c805702be02f425780d703fe07741a0833f06320c5c1288155051610f421f81c30c160eac275841b001e018c5b38299032e22040bf87fb0f321ec400b8bd483bb12e402b80bd095e035c0ff81dd08760554133807483ff10e411141dd8972035c05e84af00ae057c09a829903860b0403082bf13c2045c008845709ea13cc5b38989024e2afc0cb8881101620043cc88090ace013c61540d7817a12e402b815f09aa0de41be837706f6035c08cc2bf03ba13cc0938299032e22043cc8435100d035e25c80bd06ee0de41bd837d06a6135406b805702be04d414c83cd072e0e6c30584e908860b0c0cb8881001e202c3fe8799100e14a46148bd30142327206bc0bd095e12e402b815f026a0a64023804900060c8c18d811900ea05543058061032e220421c880b0ffa1e640988127009e0dec0da8c28817b12e402b80bd09b607fc274802902be035a0ffc057097202f426d815f0f02035e5a183e2817b015c25c813503fe0cec1e08251081212c405e84f5079a15740f2828b00d6035c1a28281048e146c10b40d79d22084205ec057097207fc128840b096612c4248833b07820cfc0af81350532182c1b98b73097e120c03d84c710c61f8c3e1836708320d3c0b18703106e16e406b80bc898f0a6429d85390986205c3ee87b91a52058c06b8832890704d425c805702be07fc19d83c104a212c41b984b306820a6424188630a76130c40b8e03193e02ac2958082890712e402b815f0532106405588810905130e2e8853910b512fe43d853910c10dce09a84b903fe0cfc305805704a212c419d83c106820cbc0af800105322d0c42e886d10ea21dc2e88e03185a063c29f8a8683ff12e40ff8373064e00141618057097200b4095815f07c510d614c804f1852152c61344198a7212fa1f1c299032e220410d4373897207fc02b815f05320e5c1338e6d057e065c4408225870a086e3ff8483100d07fe25c805702be04d414c84e909ea13cc014832506522afc54c819711020e5c13380050ffa200440588090582159c1c28e01036b14a4403415f82be101c1fd825106a20b54112826700c1057e559840707f609441128267008903ce11982670649015e25c84a3022604d414d829901e630d402b8da881e7065c14d810102be128c25c821b043e03cc14d84c303fe201c263854b1ad9040620c818f07c503ce07984b916e6128c14d84c3001e0a5c14c88070f6218bc241814d0ffe0d6416a81190ff61e641b98017086a06d45d282ef1736040437886ce89bb0a6c6b644c7853635aa0afc29b02da04d40af8e11059a36a2241c1350a7214f440682a18b061fd20afc16d00020a6c26382cd090605b416684dd02be113425184b9052e000414d81850d661dec2ed82a109f62acc14744fb894603cc25c829b158a065c68c8bb716e6334407f87b089bb0a6c251816d00020d640cb84c7059a304463a818f03421fe43fa825f1389131e618888d1b49057e14d84a30972057c19380a900920b642f882df1ada05b400083bb031e061435786590e622cc414d8ca111162f621ddc29b1809057e14d84a3097205b409a833f06760fb45a1877d0602057c1dd8419059a120e0c78c10883330c40c58da48777201c40685390ffd0c06422883d0a72212a0afc1bf0eb903ce0af80490972)) (q (ReplayFast.packedGroup 6 0x68464741d9833e076429381dd1652078e00b816683bb067c14b82991ba63764217816702da0b346c441d980260a5c14c898f1aa1039600f80e4838b12e416e41b386b22ca476284ba8127004c03a84f50ade024c736843b02aa099c1c283e2825b001c00f82c28237004c08d80fd8b0a002434e407588ae01d207bc0f3078a0be40e18243057d03ce07b823301e6099c1ab812c81ef057c27484ed1c2a0f141e482db05ee0f4a04dc0f701f9008e011809a81070a5c14c8c8f19320b5c30f845b192d004e04182970532004c6a8419d815e183a0ccc6f10dfd05fe14b820d00af01ac422401380ae004c16e417d8a96382a0a3c29b1a5632845ec8c2f028e33e2073c3c504cd020e009805705ba020a06ecca90c2a329a064cca30a963282041c01300ae128c19f83410106039c064817500d6182c0cb80dc823f350c1108d6881bb0a6440287f9101617546b440c98026015c251833f0682049c04180e706760c7c22e8267078a01ac08f80c30386111c1858449018209740cb880310021f1c3fc87b110121f4c064820501b9047e02b80130946039c19d8267078a0cfc1a08127010627b455f811f00d60a640cb80630ff2031c0538cf6823f0a64225819700c605fc1f287f681070a641a0888080af015c14d82991abe004c18b811f0636020c1d382b90015020e02b84a3003e047c04184b50992015c18c8317002605d40be839d09dd05f604d83a50c16158414c8d67053235a46b181f91ac905d61e6855d0749020e041811f80ae1332086c7bd0f8614ec3d940cb801e002a041c0570682004c18b833f04a2020c02b84a2812b21a406c87de8107020c1e2830b0e0e112418483a701360e9406185610aba182c14c861f019635a414c8175012a18545eb80ff19e9032e14c80cb10f233d467985b519dd025614d82991a4e2bd430a80ca80af0c5c0098357023e015c0ab808304a1015e18c83170636047c22a801300ae173c1ab8297021a05f42698191012a2b3469241918ac20bd44e3409589a602542e7861f13e20a5c5e58de90c2a0b6c22487c301fe338a0bec319062e0c6c08f80570b9e0d5c1bb8013026212141d285610c3e12820bac3d90f7504361bb801309f204344a28317023e015c1bb801309a6173c1ac835701620a141d285610aba187c2628615091a16d443c4147814211ca065c0cb0f85043608f80570b9e0d5c18c831b062e0ddc009810d033e0b6c0b5820908520c0c4da813104d21282086c317023e004c02b8357065e0b6c2148303074a15842ae85cf0c3e0a5c08684971bdd047e02b835906ae0a6c14b831700260cbc16d81571922068408f89fd021a377208fc29b052e0d5c00982db02ae0c6c18c83591922068402b85cf062e0ddc515809514060d0c2458c210176028419a879b0f5a2b0c2e887ae821b173c1a584f91d3e152c4a5874b10da20743a28ac30a62174443b4105853632847028c2f17b2104c70340bd90f2207c29d887281330a6c2da8d6e80af004c02b835702ae0b6a041c3c503860e9a02bc2970026127c6ae822915ed00ee588862480270a5c09a80571aba015c009810505360a5c08680bd06ae0c5c16a803b0106185408f8de108020fb404c81e30916051c2e885f910da377c2a584531bb5051e405887510de14ec2eb882113ce212208fc297081a356a05ec10d05360a5c082803b0c26020c02b8135023e152410d81471bc618546f08401083a0f0405e84be828f00ec08f85390a76205c0418297020a152410d8057026a101c1fd81eb13ce083441e411f8076020c08f853f0ffe3b5442e411f8106004c1978001150d0436082837706fe0b62082c057099902f62e884c310d902661c08ed5078204c4402848b0ba2202a01dc03b026a1164033c01702d100ee041880d00763b5443b403b826a015c14b829900763764041880d083a21ec03388710baa004c2fc8dd50a9200040c286af0ec602642a58dd08133015c14b8299002e0f7c13084f11bae2b2c2cb4067826a020c406841d10f6004c02b8297053200ec6ec85fb0bf20a6c6e780170fe60c5c0cc839710c62144433836709fe10b41768715077d00ee13e8099026a020c406841d10f618ac00b87f30026015c14b829b053205f4438806708da1ebc0a78375017a0b5418d88510736006427f886705e210b4377858b0e5a1c9c1df84990bf21f8c5e889db007502f60be832d008e02ac0b34099826a020c4068319063a218c4388495083221c420e887b033a06dc3e8819700960264425823f0329026611e846d0762051c08f40138106015c09a829705360a646f88dd31bba101c20683fb0efa37bc0f58615101a107476a887b10ee004c18c831d10c621c420c85d513ce212a009c297026a015c6f8829b0532374c6ee840d1bde18543be8083101a3b5443b80170fe6101c1fd81eb0132004c05e885105aa166443180ab083102f614b829909fe06cc1b8875b0d920bc204cc08305360a5c02b82991ba604d46ee840d0efa37c46f78615101a005c3f9840707f607ac6118bcd020a1ebc0508019192a1664428408385360a5c02b80bd031a362c0418057052e02f42038098817b0a6c14b808300ae377420383fb03d6308c0c58d8e81330fec0f580988107015c14b82991ba606346c4405785320d0419d8057017a0bec440833b00ae02f417d81350532) (ReplayFast.packedGroup 6 0x1e643178375084a124c0a783d480630a6c14b80191aa500b60098527005a0ca453c835106ae0a12016c135005a0c8c16e402d808e004c09a85cf0032094c1a88357050a119c2438489005a0a6c5a580311ad900b6015801305362054410881910361f24249844f047a1c6c3bf86010a5e00c474087f48033004c0168019009e013409a80fc809f2ca41ac8049072e0c9a026c019009a121c0ce8013005a03dc027404d802600b407b804d009f00ac14b820d08fd01360268b4b00a2013c0db80af0329014614b8013005a03dc6ab404d8032004c01680f7052e0b7400b839702d204ac13280ab034e06f40278d568033004c01680f7046a006422e845703660134190805100aa015c16e82d9002e0fec0b4813104ca0e140d381b7009d015e016801301ee08d400c845708ba06cc026805506423b14028813f0056205440b87d5104214bc29487f5103a3a041c483850f3601fc041405580560a5c12a8937015e0834408404d8026006422b802d08ba06cc11a80f700560134194804700a201540188937015e092c40a87f50a5a2072018c02b0026013c055803080ab00b400c845708ba013416e83fb02620e1416c4051852e355a026c013005a08d407b8297041a004c11a801908ba00b422b835104ce0fec0c8861f036603dc1fd84230056004c14d806b107e204441d8841109611c4780849d0c521f6456880b105b605243188847089205fc2c787b706da03641fb4019802608d401680f700560a5c14c820d00d620fc408883b009a263c192832b0bde0d5c56c8009041e3c0442583a70f3e114431484a5002e0b543f4883900320a4a026c013005a0a5c07b8235041a01ac41d802b102220fc14c84ed009a0e941ac8ad91696005c16a88ad109605fc3f488390fb218a4252836d085a13fc0a4829e805b0a5c14c802d1aa101361d58009064d00b6028802d039200b40288013008a117403a811b00560a640cb88810fea1ffc561880d009a0ca400282c1010214e4403404d802613a42768e15057e10ec1128130805b014408d80130532133403a804d005a35a2026c04d02aa0182016c11b00260144266806500ae01cc094807500aa182c015829908ba099c191835f084600b40088127032e22043fa87fd0f8e202c4068b4b011a18ac30b804f066e1e62039c5610dbe045a032c01f010a0c3a02bc051052e0a646a8837d06f20dec26a80130231014608d8013053213341e483cd0c16015c073806506460dec1be8073024e065c440804f0ffa1f1c3cc8051185101ce008807280cb133402b80e700260194024808b002202dc039408b899a015c073806500f60d841cb811b07920f34305812701160e141c380928117004c14c819711021fec3fe87c70ffe200c4058427011611dc0a5849b0c562a02049c0130532047c035883b1092117c42285291851019626683cd02360a6408f809280af046c266801300ae0c9c4778325001213b41d683c9079a182c0158299032e2204150806480af015c26683c9078a01f408d83cd012700ac14c806302662094407825f015e089a02bc11b0532047a02ac4f5079a15bc0aa82be809f004c02a804f0a5614bc429404f8026215c2968874806320544108529103900ae0158031023900b616082c706f203aa015c0570126018c018804f005a004c14c8075026600aa049c04f0062015c00984f5079a024c15f402b802600aa048c307057d00ae413882d0a5214b4015882e80fb0d4c07a40558026202c0da87fc809f00c4251403b821e1ada018c19f02ce005c16d80131652101402b82f901e6067c08982dd14e6270c14d84f704f606fc018801f056a002c048803b0342032201dc02d100e01f41894031833e05ac00b82dd06ae00ec02b8a730026270c27b81bf05060b6c01889f505f204c4594840501e6044c16f81e7041205b404a83d111d611d4009829b112615640a385a903b616cc2c485090da21d0c35486c1013e073c2e9804f0f421e5402a8798812b005c16d8031033e00b40b582dd06ae00ec086805714e6004c4e184f7037e0a0c13d89f505f204c42338b29080a03cc0898a99017a18b421b8099000a0334306809b0b1a224c4e08145028e13b4195815b0376025443b885910d61f44406854d047102560a6802d00260a6c29d84a510a621a43d4809506de0fda04dc01300ae005c16d82f901e62ca453984748133005c4fa805705b60be416e83570262004c1638489090e2ca40cf816b007629cc4e184f7037e00c420280f3022600b404c8893028e13741dd854b009e1ea204cc02d033e015c00b82db05f229cc54c80bd0026270c27b827b13ea0b741ab8131165210140798113021202e40a180130536026c0048099019a0414705403b84d200ec39b407d805a1ea403e87de805b067c0f1819f005a059a040c2c709e6189a016c02d05b6015c00981c701022dac0e3802d065200142a984f30585020602b8013005a071c14c84e90aaa110c5b5855306c20e24440819709f2145c40487990ffa200c3ff87fb0866020424d834f03320daa02bc4cd00ae067c0b384b9005a0b6a02bc1c50a7614fc42e805706b2079425c80e515ee05fa02bc1c50a760a5c14d82991b9e046c6ec842f00ad07160cf829703b207740e2816b06ae12e40f280e515ee083403589111095079614b829b034232420eec2970532)))) (q (q (ReplayFast.packedGroup 6 0x353c6a68d471a92022c05d80fd02da1d9c0f380d91d72077a00bc00b15a204bc1ac801711621362029c145001604dc024835905a62ca416c84e909da0fec20384bb0522115c18a80b3064e00942d0832f0852122c02980c9042206ca09bcd790c7204da0a8c1e701f903b668b80ed1a2904ee30a870e8017002c07bc15f01ee0b6c16e835702ad01960aa869c802f0d4417f82d88017002c0418c608017020c62f80830016019400b819c80cb020c005806502a206d2032c1e9030e03b403283df03aa001c09d855d18d5061e0038005041602660928c4e802f001c002840f013227d44db8ec509da0d5c0c381ab04cd002e0a2800b0372361c6be8c6f002e24a46c1401792d602d45b28016837306e40418c81125232220dcc96b037104ae0958bec837304ac5ff400b8016317c0058178836b04946264179824a30ea01ec1251881002e0a28051001635744948d7a8017004c01e800a80a30884028414588c6149c2b184ef046e007c114810702f215d40a2402d96e200b40b441b39bca36346f38a211bd506ae22481f0800305ac0b381e702da00020cec1251871066e1e2835c827b06e409e4199803e0f5a0cac01f062106462658464830f1154762403980722432027c341009d01d619f8074810b007c04240e58086039201fc03f09522dac14485c882ff0d545594163983626c45de408d87d602340b18750801b003405989ce82c70b7c0b1417d87be28c20bcc5eb079e17ca0b9c63b1711058e1d781c282ab158c23185270012001c00f8585065a013c19f83a502aa0b120adc5630a4e138a0a9c4ad0459053e00881530885013602685a4829b28940a5ce650dd60fa453341498596371a01dc0110052231c01d40bf84562c8405f404f8ac60cec242846302920024027414988c6092434e81ff028f12c42d2410f8682080408740ab83aa02aa026c62504ee098c4ef4023809a10840114145820e1a742b184630a4e166c20381cb090e17cc23585ea8287027c35a40958ab2025209fc1e900c902562df809481e708840798054826f07a40524129824e04a209ac1e903aa0192097c1790cf22a74182819b09e22d2c290412b877202f2094c66500cd03ce77c80f2824f292405e412583a6019a08ecd43045e342a08dc3ff1991046635480bc822f352c4548cb8822b0634088c8c1017904363198cbc82170ed465b41098172393c47140018002042a082c001078d0406000850481fb000408840f580021de2079c0011c4503b60008b1c81d7000414340e780022532072c00113e50376000863481b3000449f40cd80021b5a064c0011dfd031e00089b2817b000439e40bb80021ce205cc0010e6502de0008e1c8163000427340af80021cd2055c0010d3d02a60008e42814b000471f40a1801e270c17e84d105b1027e0008644813700047264099881e23c40618136812b16ac20b8ac302d5024e1f48392811b1d1c512408b8002059c0b4819f03ce1b6458e834b1371020e000850281030fa4518407f85f60f6a039c0011d9e190a033c00116590196000860280c3107c0ed843080af0ebc470405580023cb2029c929001501460d080010ee9013e2b18349079a0f14293833d0b4901361bb81aa806b12ac2d8403180023902015c2211a2d006e0c6818b183d0066185807c802f00040c340138c8e000600c82990536357c0008b29002e004c43f84bd02d1004e000835905b200641c38013093e02a40e08efb0099004e14d82970032044c6a940018036004c000803114e600ac0b58b71005b05ec13c8f02805700040b4401b8002019a009c0311386005c027826e800300c4089801300620054016829b003200045f08ca9046600ac61a80bb01421e6c0b18013006200540168019000208cc14d8be1195230d40508e11005602ec3cd8f05121205f43d44015801e1dcc05482fd1386007c1a880ed006900060008031005a0064119811304d602ec00a816300a63c14484801b09ae014200dc29b00361ea43d78615096d014e0b1826b05360b6c16e8a7305f218c4784805100361e943d587a90f5e1e5c27e858f1c11014614d805117b21fcc43b84fd10f1006e14d80530142328406e801b18e9014e14d8c33185e304430a801b82e61fca00ac0310466044c05d8001005a09ac14d80190056082400a88230f360b6c539881901ba014405089e91866163c40f4015800200c4016829b003200ac00b811308b22d3c3f388230f66014400a801b0f360fd440940518c2a2f7a027c031022600c41198019014a1bcc026c02b053604043fa400183e60004026824502cd013600b840505b50006018812f022607bc0fa81f30b1a00b414d80190056004c000804d002e058c16d89c305ba27d440a88190f3604541ab8737029e0dbc3d981450262208c21587d508ce127406c862907ed0136009829b02ce1fb43cb80af034e089c0db87e90fca014c1108c1c800300c4097811303de07d40f981e7053600640b6816704de02bc0d38e87074206dc4848001009a168c2e682dd13ea0d5c0f083c303b6040409280c6809b013c0b6801305360af43df8855009a1eaa027c16d00260a6c2d984fd057a1ea442987bd009b014c59a40018056000414d86bd1b8900b609a82dd06a200b409a85cf0536006401889c314e6044c05d894b05b60be41d18197020220044038803100a) (q (ReplayFast.packedGroup 6 0x960098025019901666e380a11b89014e110804580820352012c0a71d9201241ac8b2905b210ec035870b008a0a3451a8b5307da014c148814100b2023c012819306720c9c02d805d00be040c24081770166093c0d44045814e004c0228cc9198e330c063808a808b2ca41ef835905b20b7c35f8ec9008a350435b80c91a9101161ef82d905be1afc0e98045041a27dc6ab404587be0b6415982af008a1134571839481d70e540c48f210e11029e0538d43014e037606e805081d304346b140dd824a32f2053c0a7019a003a053c00f01ba02dc71080b91c9e039c05d8e3d1c6a03840c68109019205b44d8816702d2067c0f3818113f208340538a751755039e6bd811b1a9d037635b80dc81c3330c0928d4881bb02dc71080c9180e18e406cc04101d903560c58110819b3514065c125197d032605b8e21031a04240b68167033e3c342e98180818f05b408440c185ca1d3a05fc3f10a3e227a051c5af01c102863a78bbe813b2e646778a3319e1025e5f988ed19850226024809d012e0e0c193407f88f210f40fe405986b2012402c8113018101561ac80590226066200ac23300b20bf4293846f05b60b6427584af00aa0c6c0ac8015056205ac1368f028027004c008c01108f60142030c00f00c10046007801100c3002c69940598142007c07d405585fa06540654011802234d4028805500b1016e16c870b131501661ac8d31196e0b6409b8b2880ab01ac69f805106b208cc08985f10aa2065c69c85a11a6e2d942a5897880a3003c6994011801e015402c80111b02332c6be80dd18dd004602a800f00b2016c008805118ea276461e405b9b5231fc6ca80dd19ad01666bf8da11b1231cc110888880ab003c02a811300b606ac02c80f2807f08cc051807f152200fa02dcc7f183206840a18dac80ab35fc6d0805118e500ee0618ec8801f00ec007815b00b5003e01d800f00b634c469780bf1a7e2d942b08cb700aa02f405781e70d821cc469c8169039a05b404482f31a6e05dc03085bf073216b205fcd3f16ca00e402b8d3c80b7003c02d803a816705dc030405b9a62033c69a405787e204ea027c2e7015e38941688ef311c1009e20881f51572009c05f403b802600ec02780b300ae26c402d40579a5e08b40248d3f16ca015c06385611a79031e024822d1a7e015c063844d1a7a015405880f503ce1bac3098ba902fa16c2063c3ab075e23841738ba880af1854063844d00ae13b4196834b01d23422063c3631a11015e1d683df00ae04ec541405780ae0eaa027c04f018d009e01380f8818f02cc01d80c70027060c00940c7845a3b2405f8d3f175234f465b8b6505ce01cc69d88e1018e0ebc2268b14817f158420881ae8167003c69840958026010c637405b8dee08ea02cc04300822faa01dc03b009f01a40af403b801e00ec6988d3517523424085893a8077003c69a8d31175200ec1f483df1a7a07d455c8b71196e03e4039821313f634ec030817a80770b9c16886e91cc2042c1c8401985ce0512008cd7d1b2a0144638400f9a7200ec697800f0032013c69a84f5068200441f38a4107be0fa469e85590b7e11144e388ee809f34bc01d800f00320f9c05880bd00b6192c05980bf009205441f380bd0d8202c460c822100aa07340f381d1012a305c1f48a93019a052c1d785b3042d00661f384f5079a39b4064400f807613d469780d5001e01647368443075e0b7c00c80b112161bac226871f11dd00666d18da901b2290c02a400f89ea03242938b3b1a6a02c405b86eb1cca25dc02781510092304c60b83e9152629141ca83af170a11340078018819302c40dc80bd0c96032205fcc111b52088405f40d589ea000c1e68e6d036602f43258d3f09ea0f3473680c984422ff405fc0410dd900ee01d8d388167055c058405b817a192c02881a111da3062027c0bd0c96013c63b8c13031e1952027c54b01d6317a01dc04f1a5e0b240598527007634ec0968219043a34d465b80bb0e7e398429381d701ce27241db8a1100b603541f085711d1e07ec55880c88167061c697404f9a7234bc02784f3006e2bdc059804706820044042834708860c1c11580bf09c902ce05980b1025a08840dc412d817a192c0548bf507ba096a059cc151b5e01040c78221116d013e697804f008e0d042c28085016602bc3a6812d044201440548c3c825b36ac63f854b01d502ce6d7805118f502160088341008e3b240d88085025a0d1c73688ef088201f2027cd2f196e013c0aa80b30d4202a2027c1bb0a4e01942b18463020e08b402783c908c2072c2d285a70c3a123a0ddc0b30152088405881b982a23062059cc151b5e01040c780b2836b13d426d83090b8a11e200cc2c7058a2c5c19f80188367055410541ab8202302a0cec0b90bf214ca0a1c0410285061e69d8d3f044202a465b4185939602f20afc10117f9050e0a188ec82af2fac0a8c0410d1d03ae1a685448077011c1a08011007600a419588c7071d032645480c901d6113419784e118f905161da88e0827b01f41934137876a282a06ec0dd13c904be04f82ce81ef02f4084864b02da1db447640ed83160612059c221022100c619880c8802f074c018400b802e103c0054017802e1034005cb290015014e0d1813d02cd005e07b801700a605140058b2907be3444687815101d9014e0a2801700a6) (ReplayFast.packedGroup 6 0x940418c8b19120004588801519020ecc03c83f917d9005608980b5002900060c68c8b017238d405d8e61000200744ee8c80800332346458c8700e216d42a580fd0002048413281a7036e268200ac00b002a044c00e801b00510096012808318e632740538c42804b00b40058ab5004a020c01e8c70805b020c016800b18ea00ce0928c44805b020c62f8083005a00cc1f3803f008e00f449981731892288c623403f807e319c5f482a318d100fe5f780f7192900ce54b8066805b002c00a8113003a1d9401681e7062627bc635402d805a05aa017cc85019e3202014c05100a9002600f800900520d040a7832a804b007c00380090a4e08cc12c8357032a0ccc14e401d8466002c2938a5b09e60bec53985f1007e157c03f400d8032054c00780450022006401780c3004a0e2c026800d004a3522006c06b16a601ec027891d197235045698ad71a9e04240b6816702d2068c0f381ef071a0034118803317560b9c07f817102de028c1ef83ef003a186410f88df11b60644311401d85ce09d40d6869b0272037c33a86571c6a0074388836f0159013e05a812e809b01340428c1e809b063404285d3016a0442022c00f009a18e4022404d801e012c064402f804a003c00880190ac200bc0278d40805f009435b80a4804b01dc036800e8047005c6784021801633da008c0110aca006400580490042158c2938463045a161419689eb0186008a010c019001600bc0128021009a3522012c00b00ae0092017c019001600bc01080b700fa38846df863901b2307c03486b71786337c0398db680fb0064005802f0042013605e86a9031a3b0c65c402f8032002c012802f0c72026a012c00f1b42366c6cf8615044217e405d877b0bb1004600880190016012404080c3004a158c29384630b0a0cb44f5802386b6008c269804c804b006404080c3001601f40128d4a81030064005807d1a9635dc00c822d014e016c683407d801e3672008c01100ef054c00c40578186009600580bd0d82022c110805b039a074c65a8d0500ae33c2008c07d0022009400c807700da030c00580af1c4a351c08e8d4c80ef01dc00c407d803213c4008806d00fa35340578e250ec63524005838b021205b40b48d43123a079c05f407d80320044012807780da1574027c00b017a0ee403b8dbf183e013c0348bc280ef002c06480691756013c6a1406d81c2049402d8cc8804b004400c802500da15741e684f509de01dc0038e6b063a035c0ba407789ea0f342ae824913da0c7410882bf16ae091c21d82810b96085a012c019004a01b66a0812519ca016c67540258aba13c42778049079a06d4736803700ea01f40128327011205d42598250804b0c7404882668033009423d801880bf03fc0cb88cc80a3027c3534041831a14da00cc04100be36ec00c8d81004a01446e480bd0d5201b202fc0410032017c03b801f004a2c440438081011a074c053813f0ed502363ab81351989021e02880248103331c0538e0e80a3149c2ad84e28083014400c80811b7e0084012818d019e36c4293810f1836010405e81090c961dda040c0510032033c00f8009004a149c7478081029a36e2040c025003e149c747800701263532028c01901ba0094028801f0a4e3a3c04080cf001202c4092814b19d1020600f85271d1e043c3b28081016239946bc8cc31422041461b4081831a02f405386a914be331202cc749116900be0c680aa8043003c6bf40198032017c0178dbb1b8e06340408dc50a96016407d89b11b66008460e40599b8a2efc17480588103371c01283e71b92063405e86a902c23b0c13840779bee029c676405582ba09cc0b0402f8032032c02f402185ca0a9200cc051004201240128019005e36c402a816319b236fc6d88527031a01dc1f38dc1132e0a9a03bcdbd05d61d3a02ac18b07721b8c3a48dbf066222d41548dbd07660f9c6e0402f8092149c01780691aa2015409989d5153e0b8202ac52707ce156c277805503a62a7c103405582320272017c88103ee240465e4019804200bc02a80691756350400c8cb880ab350405a8970805f0144010802f00d200942938127024a01547478b931976330c060870480ab02bc7128b9319760204663402f80a202e405e81251c9e192c1ee815d02da059c0cf809680433b2400980250a4e00bc7478021057613842268129022d00be00980250d6e1d940178cb91a96350c6a680b5010d00be3b28128804b01540178077004a354c4948d6c80ab009402a8077805e017c6a28d71044201746b6405b84420172017c08f004a033c1068009011a0d6416c870b165210ec1ef8007018a069407880ef082a05ac0b48b7110fe04c40cf802f00b608540f681eb01b60c9c091844d01d601da047c025011a01560bf83591652015416c80e308763b1a046c051004a033c046820d1a82033c6ab805d831a02f43258181033e0172046c0a1004a043c276808f1a86007c73683af15263534046890b0ea2342c22683df112607d44778ad90b61023e01280a1011e0144110809b0166007c2218e6d08820ebc6bb8cc307a2074c03e8e57089a23ba059c2210136007c2218e6d08820ebc319890b198a11341e8807d11dd029e59580bc81430284052c10117fd0286047805100a62fcc3198c06811f0144045c0b91c9e039a02fc00f1b2d017605c81650149))) (q (q (ReplayFast.packedGroup 4 0x35a2004c009000a0034007c00b01d10026002800d0016350a002c0d3000a030c00a4005818a0024001801f000a0e2c48e802b0eae02a448140099a1a007c00480c515ee345a004c039019e1d5c48e81d30309001e690800b1a3d001600180050a4e002400b40038aba0f3403a800f0006001c0e18e6b06fe0c741d2843b026210240084003801e01d400e80030aba13d41e6824907520c7422e832100020afc1f98290803b0f3426780108037054c00040178ac6055400b8106800b0014003820a8033030c013400d801a0002008c0110001005600c8000801f157432640018002003c041801518c1005e1e4846300ca051c0cd4015810605e2009c5bf0aba160420f8b568013002428540018026005400080831905000600a80010036327c11080171885006e000801500360054000801d044218cc011401b99ee006c678401d9c0633dc021806e8037010c1108114802b0054041800b190a04ac0898c81187e0ed40058a951909005600580830066020c00a801b003a24cc110805d189100760898c410c66325200dc05300b62fc200ac083013200060008025012900060008025190603946df4001804a002c0008083191206343b2802f19020f9c643854b0a0e2e340348bed07720cc402c4001804a00040058c85034202f432581488003) (ReplayFast.packedGroup 3 0x3c1c580070ac2002c00180370012005c5de806302663364440805e804710a423e4021801a002c6b1800b001a0084011800f1b79008e007800b000637042a58001001222040ce81531b850086006800b001e00840258dbf1b6236f46bf80011446007a010c00d001635440058d611ac600846014017802e3a1a004c0090001006600c8022801f003400780608043063c018400f8002054c01281d3001e0082012c01b0016047c00d800b0ede06340078e02804700ec000401d803a102401a4005800a0a52009c0050025007e0028162803b00143c44017800a2dba004c6b7000b00140308005003e0034004800b15ee)) (q (ReplayFast.packedGroup 2 0xc6d840018ac200742df85ab00022d4c00d8622800b0084005838b002200640f7800f000e000c6d8800909e216fc00d80050026000420483fd0796008c1cb8049027900260058dc11b7e35fc000818d0012012c0998cd902c20ef4068801e8013002c6df8c1b07720cc43a48041003617e46e140038032) (ReplayFast.packedGroup 0 0x2a003400280110042000400c800f0716001c005800902ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26253 : (runProg 6 (evenMask 217) (s26253,get4 s26253 0) p26253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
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
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h21 h50 h51 h55 h57 h67 h74 h77 h82 h83 h85 h89 h101 h115 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s26253 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4343,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1430 32),Z5727,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2223,(R (R Z6936 u13 13) u77 77),Z2223,Z2223⟩,⟨Z3182,(R Z7788 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z310,Z4751,Z310,Z310⟩,⟨(R u96 Z1648 96),Z6080,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2377 112),(R Z7118 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3436⟩,⟨⟨Z568,Z5101,Z568,Z568⟩,⟨Z1852,(R (R Z6360 u82 82) u89 89),Z1852,Z1852⟩,⟨Z2648,(R Z7280 u74 74),Z2648,Z2648⟩,Z3684⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5467,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u112 Z2070 112),Z6708,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2993,(R (R Z7515 u82 82) u89 89),Z2993,Z2993⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4415,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u21 Z1484 21),Z5814,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2240,Z6994,Z2240,Z2240⟩,Z3260⟩,⟨⟨Z354,Z4807,Z354,Z354⟩,⟨(R Z1733 u50 50),(R (R (R Z6174 u13 13) u74 74) u77 77),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2409 48),Z7152,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3489⟩,⟨⟨Z697,Z5256,Z697,Z697⟩,⟨(R u101 Z1911 101),(R Z6512 u89 89),(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨(R Z2677 u115 115),(R Z7346 u89 89),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3741⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z5503,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z2122,(R Z6761 u74 74),Z2122,Z2122⟩,⟨Z3032,(R Z7538 u82 82),Z3032,Z3032⟩,Z4015⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4531,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1549 96),Z5870,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2279 112),(R Z7043 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3323⟩,⟨⟨Z405,Z4903,Z405,Z405⟩,⟨(R Z1760 u97 97),(R (R Z6234 u13 13) u77 77),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2462 48),(R (R (R Z7196 u13 13) u74 74) u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3561⟩,⟨⟨(R Z773 u77 77),Z5348,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u101 Z1957 101),Z6562,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R (R (R Z7434 u13 13) u77 77) u89 89),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,Z3794⟩,⟨⟨(R u96 Z1241 96),Z5605,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2158,(R Z6833 u89 89),Z2158,Z2158⟩,⟨Z3081,(R Z7702 u89 89),Z3081,Z3081⟩,Z4115⟩⟩,⟨⟨⟨Z286,Z4643,Z286,Z286⟩,⟨(R u96 Z1601 96),Z6006,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u101 Z2335 101),(R (R (R Z7071 u13 13) u77 77) u89 89),(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3384⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5053,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1819,(R (R Z6315 u13 13) u77 77),Z1819,Z1819⟩,⟨(R u112 Z2484 112),(R Z7250 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3639⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5438,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2030,(R Z6636 u118 118),Z2030,Z2030⟩,⟨(R u113 Z2933 113),(R (R Z7455 u13 13) u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3848⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5661,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2191,Z6868,Z2191,Z2191⟩,⟨Z3133,Z7752,Z3133,Z3133⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4359,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1444 96),Z5734,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,(R (R Z6945 u13 13) u77 77),Z2227,Z2227⟩,⟨Z3194,Z7821,Z3194,Z3194⟩⟩,⟨⟨Z334,Z4760,Z334,Z334⟩,⟨(R u96 Z1652 96),Z6106,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2387 112),(R (R Z7123 u89 89) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3452⟩,⟨⟨Z590,Z5117,Z590,Z590⟩,⟨Z1858,(R Z6380 u82 82),Z1858,Z1858⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7293 u13 13) u77 77) u82 82),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3701⟩,⟨⟨Z1095,Z5478,Z1095,Z1095⟩,⟨(R u112 Z2076 112),(R Z6731 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2997,(R Z7522 u82 82),Z2997,Z2997⟩,Z3881⟩⟩,⟨⟨⟨Z182,Z4443,Z182,Z182⟩,⟨(R (R Z1515 u77 77) u89 89),Z5834,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2248 48),(R Z7004 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z365,Z4811,Z365,Z365⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z6180 u74 74) u82 82),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2429 112),Z7157,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3496⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5266,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u101 (R Z1920 u97 97) 101),(R Z6524 u89 89),(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,⟨Z2748,Z7369,Z2748,Z2748⟩,Z3760⟩,⟨⟨(R u32 Z1206 32),Z5514,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2133 u97 97),(R (R (R Z6779 u13 13) u77 77) u82 82),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3046 u115 115),(R Z7551 u82 82),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4035⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4547,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u96 Z1559 96),(R Z5934 u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2286 112),(R (R Z7048 u74 74) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3327⟩,⟨⟨Z472,Z4939,Z472,Z472⟩,⟨Z1765,Z6284,Z1765,Z1765⟩,⟨(R u112 Z2472 112),(R (R (R Z7201 u13 13) u74 74) u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3613⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5413,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1976 u118 118),Z6575,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2840,(R (R (R (R Z7439 u13 13) u77 77) u89 89) u118 118),Z2840,Z2840⟩,Z3817⟩,⟨⟨(R u96 Z1247 96),Z5625,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2167,Z6841,Z2167,Z2167⟩,⟨Z3101,(R Z7715 u89 89),Z3101,Z3101⟩,Z4135⟩⟩,⟨⟨⟨Z291,Z4679,Z291,Z291⟩,⟨(R u96 Z1605 96),Z6018,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z7077 u13 13) u77 77) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3397⟩,⟨⟨Z544,Z5063,Z544,Z544⟩,⟨Z1828,(R (R Z6326 u13 13) u77 77),Z1828,Z1828⟩,⟨(R u113 Z2507 113),(R Z7255 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3647⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5442,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u48 Z2039 48),(R Z6654 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,(R (R Z7460 u13 13) u77 77),Z2959,Z2959⟩,Z3859⟩,⟨⟨Z1376,Z5692,Z1376,Z1376⟩,⟨Z2203,(R (R Z6886 u13 13) u77 77),Z2203,Z2203⟩,⟨Z3141,Z7757,Z3141,Z3141⟩,Z4271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4379,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1452 96),Z5748,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2231,(R Z6952 u82 82),Z2231,Z2231⟩,⟨(R Z3210 u118 118),(R Z7826 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z341,Z4780,Z341,Z341⟩,⟨(R u96 Z1656 96),Z6144,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2401,Z7130,Z2401,Z2401⟩,Z3458⟩,⟨⟨(R Z613 u74 74),Z5147,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1866,(R Z6392 u82 82),Z1866,Z1866⟩,⟨Z2669,(R (R (R Z7302 u13 13) u77 77) u118 118),Z2669,Z2669⟩,Z3708⟩,⟨⟨Z1114,Z5487,Z1114,Z1114⟩,⟨(R (R Z2107 u9 9) u57 57),Z6745,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3006,(R Z7528 u82 82),Z3006,Z3006⟩,Z3886⟩⟩,⟨⟨⟨Z187,Z4467,Z187,Z187⟩,⟨Z1519,Z5849,Z1519,Z1519⟩,⟨(R u48 Z2255 48),(R Z7017 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z379,Z4831,Z379,Z379⟩,⟨Z1752,(R Z6208 u74 74),Z1752,Z1752⟩,⟨(R u112 Z2433 112),(R Z7179 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3521⟩,⟨⟨Z743,Z5305,Z743,Z743⟩,⟨Z1943,Z6536,Z1943,Z1943⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R (R Z7401 u13 13) u77 77) u82 82),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3764⟩,⟨⟨(R u32 Z1218 32),Z5541,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2139,(R (R Z6790 u13 13) u77 77),Z2139,Z2139⟩,⟨(R Z3051 u115 115),(R Z7688 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4063⟩⟩,⟨⟨⟨Z262,Z4587,Z262,Z262⟩,⟨(R u32 Z1573 32),(R Z5964 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2317 u13 13) u37 37),(R (R Z7053 u13 13) u77 77),(R (R Z2317 u13 13) u37 37),(R (R Z2317 u13 13) u37 37)⟩,Z3335⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4959,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R (R Z6296 u13 13) u77 77) u82 82),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2476 112),(R (R Z7208 u74 74) u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3617⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5422,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u101 Z2004 101),(R Z6582 u118 118),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R Z7444 u13 13) u77 77),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z3823⟩,⟨⟨Z1307,Z5636,Z1307,Z1307⟩,⟨Z2179,Z6847,Z2179,Z2179⟩,⟨Z3108,Z7735,Z3108,Z3108⟩,Z4187⟩⟩,⟨⟨⟨Z295,Z4707,Z295,Z295⟩,⟨(R u32 Z1638 32),(R (R Z6042 u13 13) u77 77),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2359 48),(R Z7085 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3418⟩,⟨⟨Z554,Z5071,Z554,Z554⟩,⟨Z1841,(R (R (R Z6332 u13 13) u77 77) u118 118),Z1841,Z1841⟩,⟨(R u113 Z2550 113),(R (R Z7260 u74 74) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3654⟩,⟨⟨Z1003,Z5456,Z1003,Z1003⟩,⟨(R u48 Z2047 48),Z6668,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7473 u13 13) u77 77),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3863⟩,⟨⟨(R u83 Z1403 83),Z5706,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2209,(R Z6896 u118 118),Z2209,Z2209⟩,⟨Z3155,(R Z7762 u118 118),Z3155,Z3155⟩,Z4303⟩⟩⟩,⟨⟨⟨⟨Z160,Z4399,Z160,Z160⟩,⟨Z1466,Z5785,Z1466,Z1466⟩,⟨Z2235,(R Z6958 u82 82),Z2235,Z2235⟩,(R u55 Z3226 55)⟩,⟨⟨(R Z349 u67 67),Z4802,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6160,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2405 48),Z7136,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3464⟩,⟨⟨Z671,Z5209,Z671,Z671⟩,⟨(R u101 Z1900 101),(R Z6496 u89 89),(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨Z2673,(R Z7313 u82 82),Z2673,Z2673⟩,Z3719⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5498,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2113,(R Z6755 u74 74),Z2113,Z2113⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7533 u82 82),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3991⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4515,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1533 32),Z5862,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),(R Z7037 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3317⟩,⟨⟨Z400,Z4865,Z400,Z400⟩,⟨Z1756,(R Z6224 u74 74),Z1756,Z1756⟩,⟨(R u112 Z2437 112),(R (R (R (R Z7191 u13 13) u74 74) u77 77) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3553⟩,⟨⟨(R Z748 u13 13),Z5310,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1950,Z6548,Z1950,Z1950⟩,⟨(R u55 Z2795 55),(R (R (R (R Z7406 u13 13) u77 77) u82 82) u118 118),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3771⟩,⟨⟨(R u96 Z1232 96),Z5597,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2152,(R Z6800 u82 82),Z2152,Z2152⟩,⟨Z3075,(R Z7695 u89 89),Z3075,Z3075⟩,Z4091⟩⟩,⟨⟨⟨Z277,Z4619,Z277,Z277⟩,⟨(R u32 Z1577 32),Z5990,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2327,(R Z7063 u118 118),Z2327,Z2327⟩,Z3352⟩,⟨⟨Z519,Z5001,Z519,Z519⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z6308 u13 13) u77 77) u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2480 112),(R (R Z7239 u74 74) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3632⟩,⟨⟨Z894,Z5434,Z894,Z894⟩,⟨(R u101 Z2016 101),Z6600,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R u113 Z2921 113),(R (R Z7450 u13 13) u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3830⟩,⟨⟨Z1327,Z5648,Z1327,Z1327⟩,⟨(R Z2186 u74 74),Z6863,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7740,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z4211⟩⟩,⟨⟨⟨Z299,Z4727,Z299,Z299⟩,⟨(R u96 Z1644 96),(R Z6060 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2363 48),(R (R Z7090 u82 82) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3430⟩,⟨⟨(R Z562 u67 67),Z5091,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1846,(R (R Z6344 u13 13) u77 77),Z1846,Z1846⟩,⟨Z2628,(R Z7272 u74 74),Z2628,Z2628⟩,Z3672⟩,⟨⟨(R u83 Z1025 83),Z5460,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R u112 Z2061 112),(R Z6684 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2988,(R (R (R Z7481 u13 13) u77 77) u118 118),Z2988,Z2988⟩,Z3869⟩,⟨⟨(R u32 Z1419 32),Z5715,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2214,(R (R Z6912 u74 74) u118 118),Z2214,Z2214⟩,⟨Z3163,Z7781,Z3163,Z3163⟩,Z4327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4347,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1431 32),Z5728,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2224,(R (R Z6937 u13 13) u77 77),Z2224,Z2224⟩,⟨Z3184,(R Z7790 u118 118),Z3184,Z3184⟩⟩,⟨⟨Z320,Z4753,Z320,Z320⟩,⟨(R u96 Z1649 96),(R Z6084 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2378 112),(R Z7119 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3437⟩,⟨⟨Z573,Z5105,Z573,Z573⟩,⟨Z1853,(R Z6366 u82 82),Z1853,Z1853⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7284 u74 74) u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3688⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5468,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u112 Z2071 112),Z6712,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2994,(R (R (R Z7517 u82 82) u89 89) u118 118),Z2994,Z2994⟩,Z3875⟩⟩,⟨⟨⟨Z179,Z4419,Z179,Z179⟩,⟨(R Z1489 u13 13),Z5816,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2242,(R Z6996 u118 118),Z2242,Z2242⟩,(R Z3261 u119 119)⟩,⟨⟨Z356,Z4808,Z356,Z356⟩,⟨(R Z1734 u2 2),(R (R (R Z6175 u13 13) u74 74) u77 77),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2410 48),(R Z7153 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3491⟩,⟨⟨Z717,Z5257,Z717,Z717⟩,⟨(R u101 Z1912 101),(R (R Z6514 u89 89) u118 118),(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨(R Z2678 u115 115),(R Z7347 u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3756⟩,⟨⟨(R u83 Z1180 83),Z5505,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2128,(R Z6765 u82 82),Z2128,Z2128⟩,⟨Z3035,(R Z7546 u82 82),Z3035,Z3035⟩,Z4023⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4535,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1556 96),Z5871,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2280 112),(R Z7044 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3324⟩,⟨⟨(R u65 Z447 65),Z4906,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1761 u97 97),(R Z6250 u89 89),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2463 48),(R (R (R (R Z7197 u13 13) u74 74) u77 77) u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3578⟩,⟨⟨(R Z774 u77 77),Z5362,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u101 Z1959 101),Z6564,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R (R (R Z7435 u13 13) u77 77) u89 89),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,Z3800⟩,⟨⟨(R u96 Z1242 96),Z5607,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2162,(R (R Z6834 u89 89) u118 118),Z2162,Z2162⟩,⟨Z3086,(R Z7704 u89 89),Z3086,Z3086⟩,Z4119⟩⟩,⟨⟨⟨Z287,Z4647,Z287,Z287⟩,⟨(R u96 Z1602 96),Z6008,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u101 Z2338 101),(R (R Z7072 u13 13) u77 77),(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3393⟩,⟨⟨Z539,Z5056,Z539,Z539⟩,⟨Z1820,(R (R Z6316 u13 13) u77 77),Z1820,Z1820⟩,⟨(R u112 Z2485 112),(R Z7251 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3641⟩,⟨⟨(R u83 Z967 83),Z5439,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u48 Z2032 48),Z6644,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2936 113),(R (R (R Z7456 u13 13) u77 77) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3852⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5671,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2192,(R Z6869 u118 118),Z2192,Z2192⟩,⟨Z3134,Z7753,Z3134,Z3134⟩,Z4251⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z4363,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u96 Z1445 96),Z5741,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2228,(R (R Z6948 u82 82) u89 89),Z2228,Z2228⟩,⟨(R Z3205 u118 118),Z7822,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z335,Z4767,Z335,Z335⟩,⟨(R u96 Z1653 96),(R (R Z6110 u13 13) u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2388 112),(R Z7125 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3454⟩,⟨⟨Z591,Z5128,Z591,Z591⟩,⟨Z1859,(R (R Z6382 u82 82) u118 118),Z1859,Z1859⟩,⟨Z2665,(R (R (R Z7296 u13 13) u77 77) u89 89),Z2665,Z2665⟩,Z3703⟩,⟨⟨(R u21 Z1101 21),Z5480,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2083,(R Z6734 u82 82),Z2083,Z2083⟩,⟨Z2998,(R Z7524 u82 82),Z2998,Z2998⟩,Z3882⟩⟩,⟨⟨⟨Z184,Z4451,Z184,Z184⟩,⟨(R (R Z1516 u77 77) u85 85),Z5837,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2249 48),Z7006,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z366,Z4812,Z366,Z366⟩,⟨Z1749,(R (R Z6190 u74 74) u89 89),Z1749,Z1749⟩,⟨(R u112 Z2430 112),(R Z7166 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3514⟩,⟨⟨(R Z721 u77 77),Z5267,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u101 (R Z1922 u97 97) 101),(R Z6528 u89 89),(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,⟨Z2749,Z7377,Z2749,Z2749⟩,Z3761⟩,⟨⟨(R u32 Z1210 32),Z5534,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2134 u97 97),(R (R (R Z6782 u13 13) u77 77) u89 89),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3047 u115 115),(R Z7556 u82 82),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4039⟩⟩,⟨⟨⟨Z247,Z4551,Z247,Z247⟩,⟨(R u96 Z1560 96),Z5954,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2287 112),(R Z7050 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3328⟩,⟨⟨Z475,Z4948,Z475,Z475⟩,⟨Z1770,Z6288,Z1770,Z1770⟩,⟨(R u112 Z2473 112),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3614⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5414,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1977,Z6576,Z1977,Z1977⟩,⟨(R u55 Z2841 55),(R (R (R Z7441 u13 13) u77 77) u89 89),(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3818⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5632,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2168,Z6842,Z2168,Z2168⟩,⟨Z3103,(R Z7720 u89 89),Z3103,Z3103⟩,Z4147⟩⟩,⟨⟨⟨Z292,Z4691,Z292,Z292⟩,⟨(R u96 Z1606 96),Z6020,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),(R (R Z7079 u13 13) u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3399⟩,⟨⟨Z545,Z5065,Z545,Z545⟩,⟨Z1834,(R (R Z6328 u13 13) u77 77),Z1834,Z1834⟩,⟨(R u113 Z2508 113),(R Z7256 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3649⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5453,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u48 Z2041 48),(R Z6656 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2962,(R (R Z7468 u13 13) u77 77),Z2962,Z2962⟩,Z3860⟩,⟨⟨(R Z1385 u19 19),Z5697,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2204,(R Z6887 u82 82),Z2204,Z2204⟩,⟨Z3152,Z7758,Z3152,Z3152⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨Z141,Z4383,Z141,Z141⟩,⟨(R u96 Z1456 96),Z5749,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2232,(R Z6953 u82 82),Z2232,Z2232⟩,⟨Z3211,(R Z7834 u118 118),Z3211,Z3211⟩⟩,⟨⟨Z346,Z4782,Z346,Z346⟩,⟨(R u96 Z1657 96),Z6148,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),Z7131,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3460⟩,⟨⟨(R Z614 u74 74),Z5189,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1869,(R Z6396 u82 82),Z1869,Z1869⟩,⟨Z2670,(R (R Z7304 u13 13) u77 77),Z2670,Z2670⟩,Z3710⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5491,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R (R Z6749 u13 13) u74 74) u77 77),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3009,(R Z7529 u82 82),Z3009,Z3009⟩,Z3975⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4483,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1522 32),Z5852,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),Z7020,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z380,Z4848,Z380,Z380⟩,⟨Z1753,(R Z6212 u74 74),Z1753,Z1753⟩,⟨(R u112 Z2434 112),(R Z7182 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3522⟩,⟨⟨(R Z745 u13 13),Z5306,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R Z1945 u37 37),Z6542,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R (R Z7402 u13 13) u77 77) u82 82),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3765⟩,⟨⟨(R u32 Z1219 32),Z5582,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2144,(R (R Z6795 u82 82) u89 89),Z2144,Z2144⟩,⟨Z3052,(R Z7690 u89 89),Z3052,Z3052⟩,Z4067⟩⟩,⟨⟨⟨Z263,Z4607,Z263,Z263⟩,⟨(R u32 Z1574 32),(R (R Z5970 u13 13) u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2318 u13 13),(R Z7054 u82 82),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3337⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4981,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R (R Z6305 u13 13) u77 77) u89 89),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2477 112),(R (R (R Z7210 u74 74) u82 82) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3618⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5431,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u101 Z2007 101),(R Z6584 u118 118),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R (R Z2888 u118 118) u119 119),(R (R Z7446 u13 13) u77 77),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z3825⟩,⟨⟨Z1315,Z5637,Z1315,Z1315⟩,⟨Z2183,(R Z6851 u118 118),Z2183,Z2183⟩,⟨Z3109,(R Z7736 u118 118),Z3109,Z3109⟩,Z4195⟩⟩,⟨⟨⟨Z296,Z4711,Z296,Z296⟩,⟨(R u32 Z1640 32),(R Z6046 u82 82),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2360 48),(R Z7086 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3420⟩,⟨⟨Z557,Z5078,Z557,Z557⟩,⟨Z1843,(R (R Z6338 u13 13) u77 77),Z1843,Z1843⟩,⟨(R u113 Z2551 113),(R Z7262 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3656⟩,⟨⟨Z1005,Z5457,Z1005,Z1005⟩,⟨(R u48 Z2048 48),Z6672,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7474 u13 13) u77 77) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3864⟩,⟨⟨(R u83 Z1404 83),Z5707,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2210,(R (R (R Z6902 u13 13) u74 74) u77 77),Z2210,Z2210⟩,⟨Z3156,Z7766,Z3156,Z3156⟩,Z4311⟩⟩⟩,⟨⟨⟨⟨Z161,Z4403,Z161,Z161⟩,⟨(R u21 Z1475 21),Z5788,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2236,(R Z6983 u89 89),Z2236,Z2236⟩,Z3234⟩,⟨⟨(R Z351 u67 67),Z4803,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6162,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2406 48),Z7138,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3465⟩,⟨⟨(R Z692 u13 13),Z5217,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u101 Z1901 101),(R Z6498 u89 89),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2674,(R Z7314 u82 82),Z2674,Z2674⟩,Z3733⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5499,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2116,(R Z6757 u74 74),Z2116,Z2116⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7534 u82 82) u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3995⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4519,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1534 32),Z5865,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),(R (R (R Z7038 u13 13) u74 74) u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3318⟩,⟨⟨Z401,Z4866,Z401,Z401⟩,⟨Z1757,(R Z6226 u74 74),Z1757,Z1757⟩,⟨(R u48 Z2456 48),(R (R (R Z7192 u13 13) u74 74) u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3555⟩,⟨⟨Z749,Z5312,Z749,Z749⟩,⟨(R u101 Z1951 101),(R Z6552 u118 118),(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R u55 Z2796 55),(R (R (R Z7408 u13 13) u77 77) u82 82),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3773⟩,⟨⟨(R u96 Z1235 96),Z5598,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2155,(R Z6803 u82 82),Z2155,Z2155⟩,⟨Z3077,(R Z7698 u89 89),Z3077,Z3077⟩,Z4103⟩⟩,⟨⟨⟨Z283,Z4631,Z283,Z283⟩,⟨(R u32 Z1578 32),Z5992,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u101 Z2329 101),Z7065,(R u101 Z2329 101),(R u101 Z2329 101)⟩,Z3359⟩,⟨⟨Z522,Z5002,Z522,Z522⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6310 u13 13) u77 77),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2481 112),(R (R Z7241 u74 74) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3633⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5435,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u101 Z2018 101),Z6630,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u113 Z2924 113),(R (R Z7451 u13 13) u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3831⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5649,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R Z2187 u74 74),(R Z6864 u118 118),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7748,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4219⟩⟩,⟨⟨⟨Z300,Z4731,Z300,Z300⟩,⟨(R u96 Z1645 96),Z6063,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2364 48),(R Z7092 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3432⟩,⟨⟨(R Z563 u67 67),Z5095,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1847,(R (R Z6346 u13 13) u77 77),Z1847,Z1847⟩,⟨Z2645,(R (R Z7273 u74 74) u118 118),Z2645,Z2645⟩,Z3675⟩,⟨⟨(R Z1041 u82 82),Z5461,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u112 Z2064 112),(R Z6688 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2989,(R (R (R Z7482 u13 13) u77 77) u118 118),Z2989,Z2989⟩,Z3870⟩,⟨⟨(R u32 Z1420 32),Z5716,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2217,(R Z6916 u74 74),Z2217,Z2217⟩,⟨Z3166,(R Z7782 u118 118),Z3166,Z3166⟩,Z4331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4351,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1432 32),Z5730,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2225,(R (R Z6939 u13 13) u77 77),Z2225,Z2225⟩,⟨Z3190,(R Z7818 u118 118),Z3190,Z3190⟩⟩,⟨⟨(R Z323 u3 3),Z4754,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1650 96),(R Z6102 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2385 112),(R Z7121 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3439⟩,⟨⟨Z574,Z5106,Z574,Z574⟩,⟨Z1854,(R Z6376 u82 82),Z1854,Z1854⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7285 u74 74) u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3697⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5469,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R u112 Z2073 112),(R Z6717 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2995,(R (R Z7519 u82 82) u89 89),Z2995,Z2995⟩,Z3878⟩⟩,⟨⟨⟨Z180,Z4427,Z180,Z180⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5830,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2243 48),Z7002,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3262 u119 119)⟩,⟨⟨Z357,Z4809,Z357,Z357⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R (R Z6176 u13 13) u74 74) u77 77),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2411 48),Z7155,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3493⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5263,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u101 (R Z1918 u97 97) 101),(R (R Z6516 u89 89) u118 118),(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨(R Z2679 u115 115),Z7356,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3758⟩,⟨⟨(R u83 Z1191 83),Z5506,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R Z2130 u97 97),Z6772,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3041,(R (R Z7547 u82 82) u118 118),Z3041,Z3041⟩,Z4027⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4539,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1557 96),Z5872,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2281 112),(R Z7046 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3325⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z4911,(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R Z1762 u97 97),Z6272,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2465 48),(R (R (R Z7199 u13 13) u74 74) u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3579⟩,⟨⟨Z775,Z5381,Z775,Z775⟩,⟨Z1963,Z6568,Z1963,Z1963⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R (R (R Z7437 u13 13) u77 77) u89 89),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,Z3810⟩,⟨⟨(R u96 Z1244 96),Z5618,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2164,(R Z6836 u89 89),Z2164,Z2164⟩,⟨Z3092,(R Z7712 u89 89),Z3092,Z3092⟩,Z4123⟩⟩,⟨⟨⟨Z288,Z4659,Z288,Z288⟩,⟨(R u96 Z1603 96),(R Z6010 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2344 u77 77),(R (R Z7073 u13 13) u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3394⟩,⟨⟨Z541,Z5058,Z541,Z541⟩,⟨Z1821,(R (R Z6322 u13 13) u77 77),Z1821,Z1821⟩,⟨(R u112 Z2487 112),(R (R Z7252 u74 74) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3642⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5440,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R u48 Z2035 48),Z6648,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2946,(R (R Z7458 u13 13) u77 77),Z2946,Z2946⟩,Z3854⟩,⟨⟨(R (R Z1359 u74 74) u82 82),Z5679,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2199,Z6872,Z2199,Z2199⟩,⟨Z3137,(R Z7754 u118 118),Z3137,Z3137⟩,Z4255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4367,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1446 96),Z5743,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,(R Z6949 u82 82),Z2229,Z2229⟩,⟨(R Z3206 u118 118),(R Z7824 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z336,Z4769,Z336,Z336⟩,⟨(R u96 Z1654 96),(R (R Z6112 u13 13) u77 77),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2389 112),(R Z7126 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3455⟩,⟨⟨Z600,Z5137,Z600,Z600⟩,⟨Z1860,(R (R Z6384 u82 82) u118 118),Z1860,Z1860⟩,⟨Z2666,(R (R Z7297 u13 13) u77 77),Z2666,Z2666⟩,Z3704⟩,⟨⟨(R u21 Z1102 21),Z5483,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2084,(R Z6737 u89 89),Z2084,Z2084⟩,⟨Z2999,(R Z7525 u82 82),Z2999,Z2999⟩,Z3883⟩⟩,⟨⟨⟨Z185,Z4455,Z185,Z185⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5847,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2253 48),Z7008,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z377,Z4817,Z377,Z377⟩,⟨Z1750,(R (R Z6192 u74 74) u89 89),Z1750,Z1750⟩,⟨(R u112 Z2431 112),Z7170,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3517⟩,⟨⟨(R Z723 u74 74),Z5277,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u101 (R Z1923 u97 97) 101),(R Z6532 u89 89),(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,⟨Z2750,(R Z7378 u118 118),Z2750,Z2750⟩,Z3762⟩,⟨⟨(R u32 Z1215 32),Z5538,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2135 u97 97),(R (R Z6783 u13 13) u77 77),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3049 u115 115),(R (R Z7560 u82 82) u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4043⟩⟩,⟨⟨⟨Z249,Z4575,Z249,Z249⟩,⟨(R u96 Z1561 96),Z5956,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2295,(R Z7051 u74 74),Z2295,Z2295⟩,Z3331⟩,⟨⟨Z478,Z4953,Z478,Z478⟩,⟨(R Z1787 u3 3),Z6292,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2474 112),(R (R Z7205 u74 74) u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3615⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5417,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u55 Z1996 55),Z6578,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 Z2846 55),(R (R (R Z7442 u13 13) u77 77) u89 89),(R u55 Z2846 55),(R u55 Z2846 55)⟩,Z3820⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5634,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2170,(R Z6843 u118 118),Z2170,Z2170⟩,⟨Z3104,(R (R Z7724 u89 89) u118 118),Z3104,Z3104⟩,Z4155⟩⟩,⟨⟨⟨Z293,Z4695,Z293,Z293⟩,⟨(R u96 Z1607 96),(R Z6036 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),(R (R Z7081 u13 13) u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3412⟩,⟨⟨Z548,Z5068,Z548,Z548⟩,⟨Z1839,(R (R (R Z6329 u13 13) u77 77) u118 118),Z1839,Z1839⟩,⟨(R u113 Z2515 113),(R Z7258 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3651⟩,⟨⟨Z989,Z5454,Z989,Z989⟩,⟨(R u48 Z2044 48),Z6662,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,(R (R (R Z7469 u13 13) u77 77) u118 118),Z2965,Z2965⟩,Z3861⟩,⟨⟨(R u83 Z1394 83),Z5700,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2205,(R Z6890 u89 89),Z2205,Z2205⟩,⟨Z3153,(R Z7760 u118 118),Z3153,Z3153⟩,Z4279⟩⟩⟩,⟨⟨⟨⟨Z158,Z4387,Z158,Z158⟩,⟨(R u96 Z1457 96),Z5750,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2233,(R Z6956 u82 82),Z2233,Z2233⟩,(R u55 Z3222 55)⟩,⟨⟨(R Z347 u67 67),Z4799,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1658 96),(R Z6152 u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),(R Z7132 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3462⟩,⟨⟨Z616,Z5192,Z616,Z616⟩,⟨Z1870,(R Z6398 u82 82),Z1870,Z1870⟩,⟨Z2671,(R (R Z7305 u13 13) u77 77),Z2671,Z2671⟩,Z3712⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5492,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6750 u74 74) u82 82),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3018,(R Z7530 u82 82),Z3018,Z3018⟩,Z3979⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4499,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1531 32),Z5857,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2260 48),Z7021,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z382,Z4858,Z382,Z382⟩,⟨Z1754,(R (R Z6216 u74 74) u118 118),Z1754,Z1754⟩,⟨(R u112 Z2435 112),(R (R Z7183 u74 74) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3524⟩,⟨⟨(R Z746 u13 13),Z5308,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R Z1946 u37 37),Z6544,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R (R Z7404 u13 13) u77 77) u82 82),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3767⟩,⟨⟨(R u32 Z1221 32),Z5583,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2145,(R Z6796 u82 82),Z2145,Z2145⟩,⟨Z3054,(R Z7691 u89 89),Z3054,Z3054⟩,Z4071⟩⟩,⟨⟨⟨Z267,Z4611,Z267,Z267⟩,⟨(R u32 Z1575 32),(R Z5974 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2319 u13 13) u37 37),Z7058,(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,Z3339⟩,⟨⟨Z512,Z4984,Z512,Z512⟩,⟨Z1796,(R (R (R Z6306 u13 13) u77 77) u89 89),Z1796,Z1796⟩,⟨(R u112 Z2478 112),(R (R Z7212 u74 74) u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3619⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5432,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2010,Z6590,Z2010,Z2010⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z7447 u13 13) u77 77),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3827⟩,⟨⟨Z1316,Z5641,Z1316,Z1316⟩,⟨(R Z2184 u74 74),Z6853,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3115,Z7738,Z3115,Z3115⟩,Z4199⟩⟩,⟨⟨⟨Z297,Z4715,Z297,Z297⟩,⟨(R u32 Z1642 32),(R Z6048 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),(R Z7088 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3422⟩,⟨⟨(R Z559 u67 67),Z5084,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1844,(R (R Z6340 u13 13) u77 77),Z1844,Z1844⟩,⟨(R u113 Z2556 113),(R Z7263 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3658⟩,⟨⟨(R Z1014 u19 19),Z5458,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R u48 Z2050 48),(R Z6678 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2978,(R (R Z7478 u13 13) u77 77),Z2978,Z2978⟩,Z3866⟩,⟨⟨(R u83 Z1406 83),Z5709,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2211,(R (R Z6903 u74 74) u82 82),Z2211,Z2211⟩,⟨Z3157,Z7776,Z3157,Z3157⟩,Z4315⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4407,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u21 Z1477 21),Z5811,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2237,(R Z6985 u89 89),Z2237,Z2237⟩,Z3250⟩,⟨⟨(R Z352 u67 67),Z4805,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1712,Z6164,Z1712,Z1712⟩,⟨(R u48 Z2407 48),(R Z7140 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3467⟩,⟨⟨(R Z694 u13 13),Z5231,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u101 Z1905 101),(R Z6508 u89 89),(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨(R Z2675 u115 115),(R Z7343 u89 89),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3735⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5501,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2119,(R Z6758 u74 74),Z2119,Z2119⟩,⟨Z3026,(R Z7536 u82 82),Z3026,Z3026⟩,Z3999⟩⟩,⟨⟨⟨Z194,Z4523,Z194,Z194⟩,⟨(R u32 Z1535 32),Z5868,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),(R (R Z7039 u74 74) u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3319⟩,⟨⟨Z403,Z4868,Z403,Z403⟩,⟨Z1758,(R Z6228 u74 74),Z1758,Z1758⟩,⟨(R u48 Z2457 48),(R (R (R Z7193 u13 13) u74 74) u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3559⟩,⟨⟨(R Z771 u77 77),Z5314,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u101 Z1954 101),Z6558,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u55 Z2797 55),(R (R (R Z7409 u13 13) u77 77) u82 82),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3774⟩,⟨⟨(R u96 Z1236 96),Z5601,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2156,(R Z6830 u89 89),Z2156,Z2156⟩,⟨Z3078,(R Z7699 u89 89),Z3078,Z3078⟩,Z4107⟩⟩,⟨⟨⟨Z284,Z4635,Z284,Z284⟩,⟨(R u32 Z1582 32),Z5994,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u101 Z2332 101),Z7067,(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3372⟩,⟨⟨Z531,Z5008,Z531,Z531⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6311 u13 13) u77 77),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2482 112),(R (R Z7242 u74 74) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3635⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5436,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2021,Z6632,Z2021,Z2021⟩,⟨(R u113 Z2927 113),(R (R Z7452 u13 13) u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3842⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z5652,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2188 u74 74),Z6866,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7749 u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4223⟩⟩,⟨⟨⟨Z308,Z4736,Z308,Z308⟩,⟨(R u96 Z1646 96),Z6074,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2375 112),(R Z7093 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3433⟩,⟨⟨(R Z564 u67 67),Z5097,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1848,(R (R Z6348 u13 13) u77 77),Z1848,Z1848⟩,⟨Z2646,(R Z7275 u74 74),Z2646,Z2646⟩,Z3679⟩,⟨⟨(R u21 Z1044 21),Z5462,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u112 Z2065 112),Z6702,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2991,(R (R Z7512 u82 82) u89 89),Z2991,Z2991⟩,Z3872⟩,⟨⟨(R u32 Z1425 32),Z5721,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,(R (R (R Z6932 u13 13) u77 77) u82 82),Z2218,Z2218⟩,⟨Z3167,Z7784,Z3167,Z3167⟩,Z4335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4355,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1440 96),Z5731,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2226,(R (R (R Z6941 u13 13) u77 77) u118 118),Z2226,Z2226⟩,⟨Z3191,Z7820,Z3191,Z3191⟩⟩,⟨⟨Z329,Z4758,Z329,Z329⟩,⟨(R u96 Z1651 96),(R Z6104 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2386 112),(R Z7122 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3451⟩,⟨⟨Z588,Z5107,Z588,Z588⟩,⟨Z1856,(R Z6378 u82 82),Z1856,Z1856⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7291 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3699⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5470,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R u112 Z2074 112),Z6724,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2996,(R (R Z7521 u82 82) u89 89),Z2996,Z2996⟩,Z3880⟩⟩,⟨⟨⟨Z181,Z4435,Z181,Z181⟩,⟨(R (R Z1514 u85 85) u89 89),Z5831,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2247 48),Z7003,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3264⟩,⟨⟨Z359,Z4810,Z359,Z359⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R Z6178 u74 74) u82 82),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2428 112),Z7156,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3495⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5264,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u101 (R Z1919 u97 97) 101),(R Z6522 u89 89),(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨(R u113 (R u101 Z2724 101) 113),Z7368,(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,Z3759⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5508,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z2131 u97 97),Z6773,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3044,(R Z7549 u82 82),Z3044,Z3044⟩,Z4031⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4543,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u96 Z1558 96),(R (R Z5895 u13 13) u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2285 112),(R Z7047 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3326⟩,⟨⟨Z471,Z4935,Z471,Z471⟩,⟨(R Z1763 u97 97),(R Z6276 u118 118),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2471 48),(R (R (R Z7200 u13 13) u74 74) u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3596⟩,⟨⟨Z777,Z5412,Z777,Z777⟩,⟨Z1968,Z6573,Z1968,Z1968⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R (R (R Z7438 u13 13) u77 77) u89 89),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,Z3813⟩,⟨⟨(R u96 Z1245 96),Z5624,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2165,(R Z6838 u89 89),Z2165,Z2165⟩,⟨Z3099,(R (R Z7713 u89 89) u118 118),Z3099,Z3099⟩,Z4131⟩⟩,⟨⟨⟨Z289,Z4671,Z289,Z289⟩,⟨(R u96 Z1604 96),(R Z6012 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2348,(R (R Z7076 u13 13) u77 77),Z2348,Z2348⟩,Z3395⟩,⟨⟨Z542,Z5062,Z542,Z542⟩,⟨Z1822,(R (R Z6324 u13 13) u77 77),Z1822,Z1822⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z7254 u74 74),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3644⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5441,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u48 Z2038 48),Z6652,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2958,(R (R Z7459 u13 13) u77 77),Z2958,Z2958⟩,Z3855⟩,⟨⟨Z1360,Z5686,Z1360,Z1360⟩,⟨Z2200,(R Z6875 u118 118),Z2200,Z2200⟩,⟨Z3139,Z7756,Z3139,Z3139⟩,Z4259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4371,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1450 96),Z5747,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2230,(R Z6950 u82 82),Z2230,Z2230⟩,⟨(R Z3208 u118 118),(R Z7825 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z340,Z4775,Z340,Z340⟩,⟨(R u96 Z1655 96),(R Z6126 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2390 112),Z7128,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3456⟩,⟨⟨(R Z612 u74 74),Z5138,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1865,(R Z6390 u82 82),Z1865,Z1865⟩,⟨Z2668,(R (R Z7301 u13 13) u77 77),Z2668,Z2668⟩,Z3706⟩,⟨⟨(R u21 Z1105 21),Z5484,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2105 u9 9),Z6738,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3005,(R (R Z7526 u82 82) u118 118),Z3005,Z3005⟩,Z3885⟩⟩,⟨⟨⟨Z186,Z4463,Z186,Z186⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5848,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2254 48),Z7016,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z378,Z4828,Z378,Z378⟩,⟨Z1751,(R Z6194 u74 74),Z1751,Z1751⟩,⟨(R u112 Z2432 112),(R (R (R Z7173 u13 13) u74 74) u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3519⟩,⟨⟨Z742,Z5303,Z742,Z742⟩,⟨Z1924,Z6534,Z1924,Z1924⟩,⟨Z2754,(R (R (R (R Z7400 u13 13) u77 77) u82 82) u89 89),Z2754,Z2754⟩,Z3763⟩,⟨⟨(R u32 Z1216 32),Z5540,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2136,(R (R Z6787 u13 13) u77 77),Z2136,Z2136⟩,⟨(R Z3050 u115 115),(R Z7565 u82 82),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4047⟩⟩,⟨⟨⟨Z261,Z4579,Z261,Z261⟩,⟨Z1570,(R Z5963 u74 74),Z1570,Z1570⟩,⟨(R Z2316 u37 37),(R Z7052 u74 74),(R Z2316 u37 37),(R Z2316 u37 37)⟩,Z3333⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4955,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R (R Z6294 u13 13) u77 77) u82 82),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2475 112),(R (R Z7206 u74 74) u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3616⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5418,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1999 u37 37),Z6580,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2866,(R (R (R Z7443 u13 13) u77 77) u89 89),Z2866,Z2866⟩,Z3821⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5635,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2176,Z6845,Z2176,Z2176⟩,⟨Z3105,Z7734,Z3105,Z3105⟩,Z4175⟩⟩,⟨⟨⟨Z294,Z4703,Z294,Z294⟩,⟨(R u32 Z1629 32),Z6040,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2352 48),(R (R Z7084 u82 82) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3417⟩,⟨⟨Z551,Z5069,Z551,Z551⟩,⟨Z1840,(R (R (R Z6330 u13 13) u77 77) u118 118),Z1840,Z1840⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7259 u74 74),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3653⟩,⟨⟨Z1001,Z5455,Z1001,Z1001⟩,⟨(R u48 Z2045 48),Z6664,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7471 u13 13) u77 77),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3862⟩,⟨⟨(R u83 Z1395 83),Z5704,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2207,Z6891,Z2207,Z2207⟩,⟨Z3154,(R Z7761 u118 118),Z3154,Z3154⟩,Z4299⟩⟩⟩,⟨⟨⟨⟨Z159,Z4391,Z159,Z159⟩,⟨(R u96 Z1458 96),Z5751,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2234,(R Z6957 u82 82),Z2234,Z2234⟩,(R u55 Z3225 55)⟩,⟨⟨(R Z348 u67 67),Z4800,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6158,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2404 48),Z7135,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3463⟩,⟨⟨(R Z617 u74 74),Z5195,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u101 Z1899 101),(R Z6400 u82 82),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2672,(R (R Z7306 u13 13) u77 77),Z2672,Z2672⟩,Z3716⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5496,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2110,(R (R Z6753 u74 74) u89 89),Z2110,Z2110⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7532 u82 82),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3987⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4511,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1532 32),Z5859,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),(R Z7028 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z383,Z4861,Z383,Z383⟩,⟨Z1755,(R Z6222 u74 74),Z1755,Z1755⟩,⟨(R u112 Z2436 112),(R (R (R (R Z7188 u13 13) u74 74) u77 77) u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3525⟩,⟨⟨(R Z747 u13 13),Z5309,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R Z1948 u37 37),Z6546,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R (R Z7405 u13 13) u77 77) u82 82),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3769⟩,⟨⟨(R u96 Z1229 96),Z5591,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2146,(R Z6799 u82 82),Z2146,Z2146⟩,⟨Z3073,(R (R Z7692 u89 89) u118 118),Z3073,Z3073⟩,Z4079⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4615,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1576 32),(R Z5986 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u101 Z2326 101),Z7061,(R u101 Z2326 101),(R u101 Z2326 101)⟩,Z3351⟩,⟨⟨Z518,Z4987,Z518,Z518⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R (R Z6307 u13 13) u77 77) u89 89),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2479 112),(R (R Z7214 u74 74) u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3620⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5433,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u101 Z2014 101),Z6592,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R Z2892 u118 118),(R (R (R Z7448 u13 13) u77 77) u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3828⟩,⟨⟨Z1317,Z5647,Z1317,Z1317⟩,⟨(R Z2185 u74 74),Z6854,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3121,Z7739,Z3121,Z3121⟩,Z4203⟩⟩,⟨⟨⟨Z298,Z4719,Z298,Z298⟩,⟨(R u96 Z1643 96),(R Z6058 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),(R Z7089 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3424⟩,⟨⟨(R Z560 u67 67),Z5089,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1845,(R (R Z6342 u13 13) u77 77),Z1845,Z1845⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z7264 u74 74),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,Z3660⟩,⟨⟨(R u83 Z1024 83),Z5459,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R u112 Z2058 112),(R Z6680 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2984,(R (R (R Z7480 u13 13) u77 77) u118 118),Z2984,Z2984⟩,Z3868⟩,⟨⟨(R Z1409 u89 89),Z5713,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2212,(R Z6907 u74 74),Z2212,Z2212⟩,⟨Z3158,(R Z7777 u118 118),Z3158,Z3158⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4411,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u21 Z1481 21),Z5813,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2238,(R (R Z6987 u89 89) u118 118),Z2238,Z2238⟩,(R Z3258 u119 119)⟩,⟨⟨Z353,Z4806,Z353,Z353⟩,⟨Z1723,Z6168,Z1723,Z1723⟩,⟨(R u48 Z2408 48),Z7144,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3488⟩,⟨⟨(R Z695 u13 13),Z5240,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u101 Z1906 101),(R Z6510 u89 89),(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨(R Z2676 u115 115),(R Z7344 u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3739⟩,⟨⟨Z1148,Z5502,Z1148,Z1148⟩,⟨Z2121,(R (R Z6759 u74 74) u118 118),Z2121,Z2121⟩,⟨Z3031,(R Z7537 u82 82),Z3031,Z3031⟩,Z4007⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4527,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1547 96),Z5869,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2275 112),(R (R Z7042 u74 74) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3322⟩,⟨⟨Z404,Z4900,Z404,Z404⟩,⟨(R Z1759 u97 97),(R Z6232 u74 74),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2459 48),(R (R (R Z7195 u13 13) u74 74) u77 77),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3560⟩,⟨⟨(R Z772 u77 77),Z5316,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u101 Z1955 101),Z6560,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R u55 Z2807 55),(R (R (R Z7410 u13 13) u77 77) u82 82),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3793⟩,⟨⟨(R u96 Z1238 96),Z5604,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2157,(R Z6832 u89 89),Z2157,Z2157⟩,⟨Z3080,(R (R Z7700 u89 89) u118 118),Z3080,Z3080⟩,Z4111⟩⟩,⟨⟨⟨Z285,Z4639,Z285,Z285⟩,⟨(R u96 Z1600 96),Z5996,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2333,(R (R (R Z7068 u13 13) u77 77) u82 82),Z2333,Z2333⟩,Z3378⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5011,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1818,(R (R Z6314 u13 13) u77 77),Z1818,Z1818⟩,⟨(R u112 Z2483 112),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3637⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5437,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z2028 u119 119),(R Z6634 u118 118),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2930 113),(R (R Z7454 u13 13) u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3847⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z5658,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2189,Z6867,Z2189,Z2189⟩,⟨Z3132,Z7751,Z3132,Z3132⟩,Z4239⟩⟩,⟨⟨⟨Z309,Z4741,Z309,Z309⟩,⟨(R u96 Z1647 96),Z6078,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2376 112),(R Z7094 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3434⟩,⟨⟨Z567,Z5100,Z567,Z567⟩,⟨Z1850,(R (R Z6358 u82 82) u89 89),Z1850,Z1850⟩,⟨Z2647,(R (R Z7278 u74 74) u118 118),Z2647,Z2647⟩,Z3683⟩,⟨⟨(R u21 Z1050 21),Z5463,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u112 Z2067 112),Z6704,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2992,(R (R Z7513 u82 82) u89 89),Z2992,Z2992⟩,Z3873⟩,⟨⟨(R u32 Z1426 32),Z5723,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2219,(R (R (R Z6935 u13 13) u77 77) u89 89),Z2219,Z2219⟩,⟨Z3181,Z7786,Z3181,Z3181⟩,Z4339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26253 ok26253)
