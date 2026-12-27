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
private def s20787 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 7600770210677578252312) (lf 548875) (lf 548875)) (node (lf 3825541145) (lf 16510099574) (lf 3825541145) (lf 3825541145)) (node (lf 14564384981) (lf 409636) (lf 14564384981) (lf 14564384981)) (lf 3490079)) (node (node (lf 927837191354318991) (lf 7895990182247599030312) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1548449) (lf 9127100424) (lf 1548449) (lf 1548449)) (node (lf 1056861) (lf 115455969345572) (lf 1056861) (lf 1056861)) (lf 3359063)) (node (node (lf 10551960966121102950414) (lf 7600959373956556062766) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 8560262142083443753096) (lf 945832893064970252) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 68727597867093) (lf 810727102260609040)) (node (node (lf 103365905588364) (lf 88519813005320) (lf 103365905588364) (lf 103365905588364)) (node (lf 981902380739747986) (lf 945833994321805326) (lf 981902380739747986) (lf 981902380739747986)) (lf 1153060609606975676) (lf 918836583665786938))) (node (node (node (lf 110511187370117) (lf 9371765728147973521432) (lf 110511187370117) (lf 110511187370117)) (node (lf 12752224443) (lf 1157562554328760358) (lf 12752224443) (lf 12752224443)) (node (lf 138003542139091) (lf 137450094542886) (lf 138003542139091) (lf 138003542139091)) (lf 3195179)) (node (node (lf 7674638256168252850316) (lf 9371846801737359360040) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1459212463857246274) (lf 882780298319118344) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 9445732885817342951584) (lf 1107993268392067122) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3228003)) (node (node (lf 1319071) (lf 9372080992216517935150) (lf 1319071) (lf 1319071)) (node (lf 14027432077) (lf 891789699281633292) (lf 14027432077) (lf 14027432077)) (lf 69827109511223) (lf 783712101566103580)) (node (node (lf 3288702993) (lf 945844441829752844) (lf 3288702993) (lf 3288702993)) (node (lf 134704470319301) (lf 91262015537172) (lf 134704470319301) (lf 134704470319301)) (lf 2105599) (lf 1135020364117164099))) (node (node (node (lf 1171595) (lf 7379508363183486566428) (lf 1171595) (lf 1171595)) (node (lf 16980091053) (lf 1044950573076250706) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 127556637229126) (lf 14832853205) (lf 14832853205)) (lf 3506497)) (node (node (lf 100615582834835) (lf 8043591158634331406380) (lf 100615582834835) (lf 100615582834835)) (node (lf 118211393167559) (lf 9002956938666584981512) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712081641) (lf 945863681135755332) (lf 16712081641) (lf 16712081641)) (lf 3342703)) (node (node (lf 12282306727) (lf 9150666024534118629430) (lf 12282306727) (lf 12282306727)) (node (lf 999913480378695822) (lf 9529868302) (lf 999913480378695822) (lf 999913480378695822)) (lf 113643749955258445950943320) (lf 783720897659125804)) (node (node (lf 168228903354419) (lf 141298384551956) (lf 168228903354419) (lf 168228903354419)) (node (lf 103366625961301253300994070) (lf 1098987168514752532) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3416479) (lf 6346382602065745772560))) (node (node (node (lf 7527046286980775231620) (lf 9371783745845017919518) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 17114325175) (lf 639585916293333000) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 882796790993436708) (lf 8523604047) (lf 8523604047)) (lf 3457353)) (node (node (lf 119307280507017) (lf 8855419034664868462636) (lf 119307280507017) (lf 119307280507017)) (node (lf 119310502125765) (lf 945832893064839180) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523751471) (lf 9224416980828165046342) (lf 8523751471) (lf 8523751471)) (lf 3187075)) (node (node (lf 3154485259) (lf 9371909869724328706120) (lf 3154485259) (lf 3154485259)) (node (lf 14027432137) (lf 7231871352502177021966) (lf 14027432137) (lf 14027432137)) (lf 1702429936701104186) (lf 900815587818102830)) (node (node (lf 65424633258023) (lf 11141390374) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976533143) (lf 135249997512726) (lf 122609976533143) (lf 122609976533143)) (lf 3293463) (lf 9371720687753653223440)))) (node (node (node (node (lf 1204363) (lf 6420223625954293252120) (lf 1204363) (lf 1204363)) (node (lf 12416639145) (lf 17247862820) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 15570108452) (lf 14564368585) (lf 14564368585)) (lf 3227941)) (node (node (lf 26939175854093) (lf 6863008542915004121128) (lf 26939175854093) (lf 26939175854093)) (node (lf 2105529) (lf 115457848393736) (lf 2105529) (lf 2105529)) (node (lf 1827025) (lf 891803990382493734) (lf 1827025) (lf 1827025)) (lf 3490139)) (node (node (lf 105014031999119) (lf 9150512897748741242926) (lf 105014031999119) (lf 105014031999119)) (node (lf 14698537099) (lf 1125976880844144652) (lf 14698537099) (lf 14698537099)) (lf 1675405039931916340) (lf 1134986279256612880)) (node (node (lf 3154436111) (lf 882794046778015752) (lf 3154436111) (lf 3154436111)) (node (lf 1744981) (lf 82470620020756) (lf 1744981) (lf 1744981)) (lf 8523833463) (lf 1080966172667043898))) (node (node (node (lf 110512261243017) (lf 6862900449926877265948) (lf 110512261243017) (lf 110512261243017)) (node (lf 16778756283) (lf 141303753916466) (lf 16778756283) (lf 16778756283)) (node (lf 16846151899) (lf 15570108466) (lf 16846151899) (lf 16846151899)) (lf 3162419)) (node (node (lf 14094090387) (lf 6641611587432091074604) (lf 14094090387) (lf 14094090387)) (node (lf 117111747289221) (lf 74774038855688) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908903) (lf 1098987168514752562) (lf 1908903) (lf 1908903)) (lf 3178857)) (node (node (lf 29140078370853) (lf 9372026952319524274228) (lf 29140078370853) (lf 29140078370853)) (node (lf 121509793800333) (lf 1098955282677858316) (lf 121509793800333) (lf 121509793800333)) (lf 1684412239320891446) (lf 774706001822973982)) (node (node (lf 7583703057) (lf 88520215658510) (lf 7583703057) (lf 7583703057)) (node (lf 990910679573217476) (lf 7248052244) (lf 990910679573217476) (lf 990910679573217476)) (lf 3162371) (lf 1135026961187029059))) (node (node (node (lf 42333143965709) (lf 6641602572536254922782) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228341807) (lf 1157560359734657128) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 137452242026566) (lf 14832804045) (lf 14832804045)) (lf 3195205)) (node (node (lf 118209782161559) (lf 9371756731943835041836) (lf 118209782161559) (lf 118209782161559)) (node (lf 117661570236615) (lf 78074720927756) (lf 117661570236615) (lf 117661570236615)) (node (lf 136905372803241) (lf 9076843027138708570180) (lf 136905372803241) (lf 136905372803241)) (lf 3506545)) (node (node (lf 22542605918217) (lf 8855337977568157040698) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965263) (lf 127552879132686) (lf 7583965263) (lf 7583965263)) (lf 136905775554777) (lf 918828887084392492)) (node (node (lf 29140480991253) (lf 10805411860) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415315) (lf 1099005860212703252) (lf 135804250415315) (lf 135804250415315)) (lf 3547567) (lf 8855148803294062952464))) (node (node (node (lf 43432789811215) (lf 8855419026968287068190) (lf 43432789811215) (lf 43432789811215)) (node (lf 516145) (lf 9076437670186895654920) (lf 516145) (lf 516145)) (node (lf 14967070927) (lf 115454224252964) (lf 14967070927) (lf 14967070927)) (lf 3457357)) (node (node (lf 972878685320454280) (lf 6863008546213539004462) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 119310502125705) (lf 82472767504396) (lf 119310502125705) (lf 119310502125705)) (node (lf 201219084517422) (lf 9076843034835289964626) (lf 201219084517422) (lf 201219084517422)) (lf 3391869)) (node (node (lf 163830319906826) (lf 9372026965513663807564) (lf 163830319906826) (lf 163830319906826)) (node (lf 14027399313) (lf 891790796242960398) (lf 14027399313) (lf 14027399313)) (lf 139654890217658) (lf 1080959575597277230)) (node (node (lf 93696104730989123407757334) (lf 13154656324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061472918) (lf 1107967979624480790) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473689) (lf 7600842263873569800208)))) (node (node (node (node (lf 13221601413) (lf 7822194189957278826520) (lf 13221601413) (lf 13221601413)) (node (lf 16711622837) (lf 1157533967026012198) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 16778215460) (lf 14564270233) (lf 14564270233)) (lf 3162407)) (node (node (lf 44531361882121) (lf 9371765736944066543656) (lf 44531361882121) (lf 44531361882121)) (node (lf 9445588753034933305504) (lf 747672307484622856) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810641) (lf 7748524314949199642662) (lf 1810641) (lf 1810641)) (lf 3408225)) (node (node (lf 999903581619609750) (lf 9150548926545760272430) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 14631403658) (lf 945832893065084940) (lf 14631403658) (lf 14631403658)) (lf 139104664330421) (lf 810731500307120152)) (node (node (lf 855780697969049742) (lf 141296371859464) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327135043605) (lf 13153894420) (lf 64327135043605) (lf 64327135043605)) (lf 9445881521099733975230) (lf 1080973869248479299))) (node (node (node (lf 900812294652502148) (lf 9297870667660967264284) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8389107765) (lf 1044942876494856260) (lf 8389107765) (lf 8389107765)) (node (lf 6241869901) (lf 16778215474) (lf 6241869901) (lf 6241869901)) (lf 3326259)) (node (node (lf 46732801187861) (lf 9297942734051098345516) (lf 46732801187861) (lf 46732801187861)) (node (lf 116561655931012) (lf 882780301003620360) (lf 116561655931012) (lf 116561655931012)) (node (lf 135255501095078) (lf 1099005860212703282) (lf 135255501095078) (lf 135255501095078)) (lf 3195245)) (node (node (lf 1368103) (lf 9150485880549023481910) (lf 1368103) (lf 1368103)) (node (lf 5302181903) (lf 78068681179150) (lf 5302181903) (lf 5302181903)) (lf 16712130775) (lf 1134993975838007326)) (node (node (lf 16174686383) (lf 88520215904270) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 115454224252948) (lf 1761367) (lf 1761367)) (lf 3227907) (lf 1144046255204073539))) (node (node (node (lf 112709673787525) (lf 7895990176750040891422) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228309023) (lf 141304022384748) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 137453047332946) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 963870386017198226) (lf 7896107278036934131756) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 57729259986953) (lf 7748272099076415275020) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930605) (lf 9224480030123436720196) (lf 68727060930605) (lf 68727060930605)) (lf 3252619)) (node (node (lf 89464347826477860678582280) (lf 8855419042361449857082) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5436448785) (lf 78068681310222) (lf 5436448785) (lf 5436448785)) (lf 9445854497302812229816) (lf 981879282807103532)) (node (node (lf 12617973941) (lf 1157516373765963798) (lf 12617973941) (lf 12617973941)) (node (lf 135804250415255) (lf 10066624534) (lf 135804250415255) (lf 135804250415255)) (lf 3244303) (lf 6862963493724590800912))) (node (node (node (lf 96217938927759) (lf 9372026940224896368670) (lf 96217938927759) (lf 96217938927759)) (node (lf 96718788214909369626001440) (lf 747672307484491784) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587351) (lf 107759387836452) (lf 17114587351) (lf 17114587351)) (lf 3162451)) (node (node (lf 10478164998020239958028) (lf 9371765740242601426990) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 128107668906181) (lf 107761535320076) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584194665) (lf 1126015363751706706) (lf 7584194665) (lf 7584194665)) (lf 3359103)) (node (node (lf 3020201997) (lf 9372026971011221946454) (lf 3020201997) (lf 3020201997)) (node (lf 1522263958689046594) (lf 7305793436785970806798) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 68727732084845) (lf 837768491234181172)) (node (node (lf 1107989974287310998) (lf 14094180434) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8120901719) (lf 882787997585014806) (lf 8120901719) (lf 8120901719)) (lf 3440925) (lf 7600959357463881646096)))) (node (node (node (node (lf 40134926016521) (lf 7379508360984463310872) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228341811) (lf 1044926381672955942) (lf 4228341811) (lf 4228341811)) (node (lf 12765696389844770185298) (lf 115459861659686) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3309863)) (node (node (lf 79724190736521) (lf 9371783751342576058408) (lf 79724190736521) (lf 79724190736521)) (node (lf 1613893) (lf 1044909887320260616) (lf 1613893) (lf 1613893)) (node (lf 2105561) (lf 945863679390810162) (lf 2105561) (lf 2105561)) (lf 3514795)) (node (node (lf 270367) (lf 9150666020136072118318) (lf 270367) (lf 270367)) (node (lf 12249052440094493409292) (lf 7748515293456293724172) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 138554908508340) (lf 1080947480969371672)) (node (node (lf 855780697969049742) (lf 10805673996) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 119311307530437) (lf 884756) (lf 119311307530437) (lf 119311307530437)) (lf 1056895) (lf 1135019264605519939))) (node (node (node (lf 106507) (lf 9371720694350722990108) (lf 106507) (lf 106507)) (node (lf 16980091067) (lf 945864784204152902) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 13154222148) (lf 6241820701) (lf 6241820701)) (lf 3375425)) (node (node (lf 47830836387863) (lf 7527082324569524437036) (lf 47830836387863) (lf 47830836387863)) (node (lf 12027664488512367419458) (lf 891787500258377736) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 62129453998121) (lf 9002902928456405270596) (lf 62129453998121) (lf 62129453998121)) (lf 3162479)) (node (node (lf 161631833489447) (lf 9371900852629469298742) (lf 161631833489447) (lf 161631833489447)) (node (lf 14966972615) (lf 675618012786769934) (lf 14966972615) (lf 14966972615)) (lf 16577650871) (lf 900812289283219496)) (node (node (lf 11879653521) (lf 1318932) (lf 11879653521) (lf 11879653521)) (node (lf 65426781003847) (lf 945863679390810132) (lf 65426781003847) (lf 65426781003847)) (lf 3293443) (lf 6346364587667236257808))) (node (node (node (lf 6346382602072256233604) (lf 9371765731446508404766) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819325087) (lf 7748263089678137262088) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 16375513196) (lf 6376087583) (lf 6376087583)) (lf 3293511)) (node (node (lf 31337759301653) (lf 9371864818334892130348) (lf 31337759301653) (lf 31337759301653)) (node (lf 99135754491495030974873608) (lf 76968230027276) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1639378441600868396) (lf 9076743949046417866822) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3449251)) (node (node (lf 1044936279962468488) (lf 9372062984415078187066) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14027448525) (lf 78072573624334) (lf 14027448525) (lf 14027448525)) (lf 69827377979483) (lf 1144008871808360492)) (node (node (lf 134153036562613) (lf 141297311383574) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804116164807) (lf 108861718052886) (lf 135804116164807) (lf 135804116164807)) (lf 3457297) (lf 8043555114444149587984))) (node (node (node (lf 113811198828687) (lf 6715398561528040243240) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564833) (lf 1044909887320129544) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 1098987168514752548) (lf 17114587295) (lf 17114587295)) (lf 3342675)) (node (node (lf 990895282853224588) (lf 8855274920576303972398) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 128107668906121) (lf 9396125708) (lf 128107668906121) (lf 128107668906121)) (lf 140753663492272) (lf 3539327)) (node (node (lf 59926403915789) (lf 9372081028500401651824) (lf 59926403915789) (lf 59926403915789)) (node (lf 118211795902611) (lf 9224254820455253835790) (lf 118211795902611) (lf 118211795902611)) (lf 139105067245789) (lf 927841584031490102)) (node (node (lf 3825655833) (lf 1319020) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 9224263832052555104278) (lf 5973385241) (lf 5973385241)) (lf 3359007) (lf 9372026932528314974224))))) (node (node (node (node (node (lf 17314627594) (lf 8855148807692109463576) (lf 17314627594) (lf 17314627594)) (node (lf 8120639529) (lf 17248993398) (lf 8120639529) (lf 8120639529)) (node (lf 14564384969) (lf 13153894436) (lf 14564384969) (lf 14564384969)) (lf 3522847)) (node (node (lf 927837191354310794) (lf 8855220874082240544808) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 2105533) (lf 9127215112) (lf 2105533) (lf 2105533)) (node (lf 106390194915959185433296928) (lf 1126015363751493668) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424599)) (node (node (lf 10551960982613844549654) (lf 8855337970971087274030) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 14698537165) (lf 1044912086343516172) (lf 14698537165) (lf 14698537165)) (lf 68727597867061) (lf 837748700024881168)) (node (node (lf 12617883788) (lf 74775447896072) (lf 12617883788) (lf 12617883788)) (node (lf 117661972979858) (lf 9076842997451894620174) (lf 117661972979858) (lf 117661972979858)) (lf 1153060609606779068) (lf 927843783054745658))) (node (node (node (lf 92919001391241) (lf 8855401009271242670104) (lf 92919001391241) (lf 92919001391241)) (node (lf 137451705696443) (lf 141302814277682) (lf 137451705696443) (lf 137451705696443)) (node (lf 16846135515) (lf 13153894450) (lf 16846135515) (lf 16846135515)) (lf 3244331)) (node (node (lf 7674638256168252850312) (lf 9298239969427482083368) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 117111747322053) (lf 891787497708077064) (lf 117111747322053) (lf 117111747322053)) (node (lf 2900034) (lf 945864778902454322) (lf 2900034) (lf 2900034)) (lf 3260771)) (node (node (lf 1319069) (lf 9371765743541136310324) (lf 1319069) (lf 1319069)) (node (lf 14832738501) (lf 9224263826554996965388) (lf 14832738501) (lf 14832738501)) (lf 66528440148023) (lf 819740898585133084)) (node (node (lf 7583703085) (lf 1157552656979132428) (lf 7583703085) (lf 7583703085)) (node (lf 134704738771141) (lf 108856349065236) (lf 134704738771141) (lf 134704738771141)) (lf 2105597) (lf 1144027563506122819))) (node (node (node (lf 1155085) (lf 7379517370382741323804) (lf 1155085) (lf 1155085)) (node (lf 16980091037) (lf 115459526328402) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 13288439878) (lf 14832853197) (lf 14832853197)) (lf 3522881)) (node (node (lf 118207768879251) (lf 8855247897879028072492) (lf 118207768879251) (lf 118207768879251)) (node (lf 13893181639) (lf 9076743914961557405704) (lf 13893181639) (lf 13893181639)) (node (lf 16712016041) (lf 9076743947946906239044) (lf 16712016041) (lf 16712016041)) (lf 3408241)) (node (node (lf 12282355879) (lf 9372026953419035902006) (lf 12282355879) (lf 12282355879)) (node (lf 1712209) (lf 107761669537806) (lf 1712209) (lf 1712209)) (lf 113643749955258445950812216) (lf 810742495423397932)) (node (node (lf 168229171789875) (lf 107762944606228) (lf 168229171789875) (lf 168229171789875)) (node (lf 103367511432038939215151126) (lf 1126008766681628692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3449251) (lf 7379400270195359711248))) (node (node (node (lf 7527046286980976582788) (lf 7600959365160463040542) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12819226783) (lf 639585917232857096) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 945847186716147748) (lf 6375989279) (lf 6375989279)) (lf 3490121)) (node (node (lf 828750302635278472) (lf 9372026947921477763116) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 128106595147973) (lf 76973061865484) (lf 128106595147973) (lf 128106595147973)) (node (lf 7583948847) (lf 1126008766681940038) (lf 7583948847) (lf 7583948847)) (lf 3219847)) (node (node (lf 3959791627) (lf 9298239987019668127816) (lf 3959791627) (lf 3959791627)) (node (lf 16174948557) (lf 7305658328797149446158) (lf 16174948557) (lf 16174948557)) (lf 1702429936633724986) (lf 927837185984978990)) (node (node (lf 65424633258007) (lf 17248337958) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804653068439) (lf 137449020801046) (lf 135804653068439) (lf 135804653068439)) (lf 3375385) (lf 6715398548333900709904)))) (node (node (node (node (lf 9799024772) (lf 6715371531134182948888) (lf 9799024772) (lf 9799024772)) (node (lf 12416639129) (lf 141298384650278) (lf 12416639129) (lf 12416639129)) (node (lf 16711885013) (lf 884772) (lf 16711885013) (lf 16711885013)) (lf 3260709)) (node (node (lf 44531361898509) (lf 7379517376979811090472) (lf 44531361898509) (lf 44531361898509)) (node (lf 1450145) (lf 9127690248) (lf 1450145) (lf 1450145)) (node (lf 2105567) (lf 7748515307749944885286) (lf 2105567) (lf 2105567)) (lf 3539291)) (node (node (lf 122606218043535) (lf 9298086850338686091310) (lf 122606218043535) (lf 122606218043535)) (node (lf 14631420108) (lf 7748380185467472363532) (lf 14631420108) (lf 14631420108)) (lf 1675407238955171892) (lf 1143993478645571600)) (node (node (lf 385063) (lf 891801246032773128) (lf 385063) (lf 385063)) (node (lf 64327135158341) (lf 294932) (lf 64327135158341) (lf 64327135158341)) (lf 8523833439) (lf 1116994970222878778))) (node (node (node (lf 756688309946753156) (lf 7379409283991684235292) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16778772667) (lf 141304022384690) (lf 16778772667) (lf 16778772667)) (node (lf 16846119123) (lf 884786) (lf 16846119123) (lf 16846119123)) (lf 3195187)) (node (node (lf 29139004497941) (lf 7527055302971760164908) (lf 29139004497941) (lf 29139004497941)) (node (lf 116561924391109) (lf 1098953083654127624) (lf 116561924391109) (lf 116561924391109)) (node (lf 2023623) (lf 1044950569250865202) (lf 2023623) (lf 2023623)) (lf 3211625)) (node (node (lf 160531650773029) (lf 8855274924974350483510) (lf 160531650773029) (lf 160531650773029)) (node (lf 990906280989720716) (lf 1107962482066817036) (lf 990906280989720716) (lf 990906280989720716)) (lf 1684415537855774774) (lf 783713201077731358)) (node (node (lf 11879702701) (lf 10805690382) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269854716114) (lf 1044926379994693652) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3187075) (lf 1144034160575987779))) (node (node (node (lf 42334217707533) (lf 8043555122140730982430) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228341791) (lf 1157562558757945448) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 127557442535506) (lf 16980353237) (lf 16980353237)) (lf 3227973)) (node (node (lf 118209782210711) (lf 9371765739143089799212) (lf 118209782210711) (lf 118209782210711)) (node (lf 1646665) (lf 639588115316588556) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 9224416979728653418564) (lf 132506789159081) (lf 132506789159081)) (lf 3277173)) (node (node (lf 57727112241189) (lf 9150485882748046737466) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465169) (lf 9530343438) (lf 5436465169) (lf 5436465169)) (lf 136905641238745) (lf 927836086473351212)) (node (node (lf 64324987412517) (lf 17247862804) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748119) (lf 1108013059601661972) (lf 119311441748119) (lf 119311441748119)) (lf 3178765) (lf 9297870661063897497616))) (node (node (node (lf 43433863553039) (lf 9298140884738121613342) (lf 43433863553039) (lf 43433863553039)) (node (lf 499761) (lf 9224011622776840503304) (lf 499761) (lf 499761)) (node (lf 17114587355) (lf 891820483057057828) (lf 17114587355) (lf 17114587355)) (lf 3539277)) (node (node (lf 1286173) (lf 7600878309163263246382) (lf 1286173) (lf 1286173)) (node (lf 128106595147913) (lf 9395535884) (lf 128106595147913) (lf 128106595147913)) (node (lf 201218144714798) (lf 9224416987425234813010) (lf 201218144714798) (lf 201218144714798)) (lf 3416479)) (node (node (lf 163831125213194) (lf 9372081008709192351820) (lf 163831125213194) (lf 163831125213194)) (node (lf 16174948497) (lf 945833992576712718) (lf 16174948497) (lf 16174948497)) (lf 138555311210682) (lf 1116988373153112110)) (node (node (lf 135801968320663) (lf 13154394180) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 1125982378402398230) (lf 1777753) (lf 1777753)) (lf 3522841) (lf 8855220860888101011472)))) (node (node (node (node (lf 1122313) (lf 7379481339386699038744) (lf 1122313) (lf 1122313)) (node (lf 12416524441) (lf 945847192018108454) (lf 12416524441) (lf 12416524441)) (node (lf 16711884953) (lf 11140481062) (lf 16711884953) (lf 16711884953)) (lf 3211559)) (node (node (lf 82209907429036952849072140) (lf 7379535391378320605224) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 565315) (lf 74770146426888) (lf 565315) (lf 565315)) (node (lf 2105565) (lf 8560235097389424853030) (lf 2105565) (lf 2105565)) (lf 3440993)) (node (node (lf 999903581619609742) (lf 9371909855430677545006) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14631420042) (lf 1044912086343630860) (lf 14631420042) (lf 14631420042)) (lf 138555110105300) (lf 819738699561877528)) (node (node (lf 104465417232550) (lf 1107974028146950152) (lf 104465417232550) (lf 104465417232550)) (node (lf 102762974726248130400632900) (lf 13288128532) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1153061709118423230) (lf 1117002666804314179))) (node (node (node (lf 900812294652559497) (lf 7379454319987958022172) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8389107757) (lf 141300398391364) (lf 8389107757) (lf 8389107757)) (node (lf 8389369947) (lf 108864805060676) (lf 8389369947) (lf 8389369947)) (lf 3522871)) (node (node (lf 1243039680132481045) (lf 6715425585324827770924) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 116561924366468) (lf 9076680864566774104072) (lf 116561924366468) (lf 116561924366468)) (node (lf 1908841) (lf 7748524331441874059332) (lf 1908841) (lf 1908841)) (lf 3244397)) (node (node (lf 30239724216359) (lf 9371846809433940754486) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322848423588720590862) (lf 891790796242714638) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 16712130743) (lf 1144001175226966046)) (node (node (lf 11879686313) (lf 945844441963970574) (lf 11879686313) (lf 11879686313)) (node (lf 48934106587207) (lf 127550328553492) (lf 48934106587207) (lf 48934106587207)) (lf 3252619) (lf 1144050653250650179))) (node (node (node (lf 112710479126669) (lf 8855220868584682405918) (lf 112710479126669) (lf 112710479126669)) (node (lf 8523341855) (lf 1108019659557224564) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 15570141288) (lf 6376087639) (lf 6376087639)) (lf 3211591)) (node (node (lf 963870386419859607) (lf 8043681230626878980140) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 57729259970569) (lf 8559928838321111941132) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722466349) (lf 8560235114981610897478) (lf 62129722466349) (lf 62129722466349)) (lf 3277175)) (node (node (lf 828759099802173576) (lf 9150666026733141884986) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7583965257) (lf 891790796242845710) (lf 7583965257) (lf 7583965257)) (lf 9445854497302006923448) (lf 1080958476085649452)) (node (node (lf 134153036562613) (lf 88520752775190) (lf 134153036562613) (lf 134153036562613)) (node (lf 122609976631495) (lf 91269531746326) (lf 122609976631495) (lf 122609976631495)) (lf 3293455) (lf 7379472327789397770256))) (node (node (node (lf 113810124972175) (lf 9298275992726942973982) (lf 113810124972175) (lf 113810124972175)) (node (lf 1564861) (lf 74770146295816) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 945864778902454308) (lf 14967038111) (lf 14967038111)) (lf 3195219)) (node (node (lf 85837127663781805736230924) (lf 7527109347266800336942) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 119310502109321) (lf 108861046964236) (lf 119310502109321) (lf 119310502109321)) (node (lf 111225898279994892218925104) (lf 9224471030620763357266) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3383707)) (node (node (lf 7315234853) (lf 9372026973210245202010) (lf 7315234853) (lf 7315234853)) (node (lf 1522266157712302146) (lf 7748515294555805351950) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 68727732019293) (lf 918833285130903604)) (node (node (lf 1107986675685179542) (lf 17248698450) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973401625) (lf 9076680872263355498518) (lf 5973401625) (lf 5973401625)) (lf 3473693) (lf 7822320286348798918672)))) (node (node (node (node (lf 40134926082057) (lf 7896026202248525037592) (lf 40134926082057) (lf 40134926082057)) (node (lf 8254906427) (lf 1157552658723962918) (lf 8254906427) (lf 8254906427)) (node (lf 12765696389844770185298) (lf 127554489745446) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3326247)) (node (node (lf 114908697059469) (lf 7600959370658021179432) (lf 114908697059469) (lf 114908697059469)) (node (lf 46734412161093) (lf 1098953083654012936) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777825) (lf 1044942872669356082) (lf 1777825) (lf 1777825)) (lf 3539297)) (node (node (lf 270365) (lf 9298239972726016966702) (lf 270365) (lf 270365)) (node (lf 12249124504285802504204) (lf 8560172032700990390284) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 1135043461982617780) (lf 1116976278525206552)) (node (node (lf 104465350049934) (lf 88520081571852) (lf 104465350049934) (lf 104465350049934)) (node (lf 134704738771155) (lf 16375513108) (lf 134704738771155) (lf 134704738771155)) (lf 1056893) (lf 981897974504865859))) (node (node (node (lf 122891) (lf 6862972507520915324956) (lf 122891) (lf 122891)) (node (lf 12685058221) (lf 1044943976006484038) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 135253084520516) (lf 8389369933) (lf 8389369933)) (lf 3408193)) (node (node (lf 47832447000599) (lf 7600869300864496861228) (lf 47832447000599) (lf 47832447000599)) (node (lf 1468216364308684866) (lf 9002902895471056437256) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 66527500509225) (lf 9076689904751377694788) (lf 66527500509225) (lf 66527500509225)) (lf 3211631)) (node (node (lf 161631833538599) (lf 8855401025763917086774) (lf 161631833538599) (lf 161631833538599)) (node (lf 13893165199) (lf 7231799294908138962958) (lf 13893165199) (lf 13893165199)) (lf 1144050661371592886) (lf 1080956277062393896)) (node (node (lf 16174686377) (lf 1056788) (lf 16174686377) (lf 16174686377)) (node (lf 47834326425623) (lf 945864778902454292) (lf 47834326425623) (lf 47834326425623)) (lf 3318163) (lf 6420151563962208682000))) (node (node (node (lf 7526974222789667537028) (lf 8043618172535514284062) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 17114325179) (lf 8559919828922833928200) (lf 17114325179) (lf 17114325179)) (node (lf 6376054863) (lf 16509747308) (lf 6376054863) (lf 6376054863)) (lf 3342663)) (node (node (lf 84628054252200188107210772) (lf 8043708252224643252268) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 99135754527527676485877768) (lf 76969169551372) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1639371844329504812) (lf 9224317901636362715206) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3473785)) (node (node (lf 8560118009301034123400) (lf 8855365006862502707272) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027448521) (lf 1098956382188896270) (lf 14027448521) (lf 14027448521)) (lf 69827377979451) (lf 810743594935025710)) (node (node (lf 1499191) (lf 1157560354231730198) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 127553416003606) (lf 118211661586583) (lf 118211661586583)) (lf 3522833) (lf 8855211853688846254096))) (node (node (node (lf 783713206245908618) (lf 6862972514117985091624) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 2105535) (lf 74774038609928) (lf 2105535) (lf 2105535)) (node (lf 778333) (lf 1107994367903711268) (lf 778333) (lf 778333)) (lf 3391829)) (node (node (lf 990895282853224588) (lf 9150422825756193669166) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8560262142083443769540) (lf 135249326424076) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 140753663295664) (lf 756683906732064784)) (node (node (lf 103365905588364) (lf 1319041) (lf 103365905588364) (lf 103365905588364)) (node (lf 120410819158163) (lf 891790798793261070) (lf 120410819158163) (lf 120410819158163)) (lf 139105067245757) (lf 954863182198366262)) (node (node (lf 8120639543) (lf 2105452) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 8560235088593331830806) (lf 8120901705) (lf 8120901705)) (lf 3408159) (lf 6346382606463792283672))))) (node (node (node (node (node (lf 1138821) (lf 9297870665461944008728) (lf 1138821) (lf 1138821)) (node (lf 8120639513) (lf 16778535034) (lf 8120639513) (lf 8120639513)) (node (lf 16711885015) (lf 13288128548) (lf 16711885015) (lf 16711885015)) (lf 3178789)) (node (node (lf 1187857) (lf 9150368779262130241576) (lf 1187857) (lf 1187857)) (node (lf 1515697) (lf 107761266884616) (lf 1515697) (lf 1515697)) (node (lf 1827037) (lf 1126027458379579428) (lf 1827037) (lf 1827037)) (lf 3359067)) (node (node (lf 10551960982613844549646) (lf 9150485876150976970798) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 13893214347) (lf 1098955282677268492) (lf 13893214347) (lf 13893214347)) (lf 66528305913909) (lf 954842291477438480)) (node (node (lf 103365905588364) (lf 10805641224) (lf 103365905588364) (lf 103365905588364)) (node (lf 119860996235410) (lf 1107963581578444814) (lf 119860996235410) (lf 119860996235410)) (lf 1153060609204125884) (lf 954865381221621818))) (node (node (node (lf 110511187435657) (lf 9371909843336049639448) (lf 110511187435657) (lf 110511187435657)) (node (lf 137451705696443) (lf 17247862834) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967070931) (lf 13288128562) (lf 14967070931) (lf 14967070931)) (lf 3309867)) (node (node (lf 7674638256168252833928) (lf 9372026945722454507560) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 112713432342661) (lf 945830694041829384) (lf 112713432342661) (lf 112713432342661)) (node (lf 2023657) (lf 1044943972181000242) (lf 2023657) (lf 2023657)) (lf 3309923)) (node (node (lf 1319065) (lf 9371864822732938641460) (lf 1319065) (lf 1319065)) (node (lf 13758931085) (lf 8560235083095773691916) (lf 13758931085) (lf 13758931085)) (lf 69826975031351) (lf 837755297094647836)) (node (node (lf 3288670225) (lf 141296640294924) (lf 3288670225) (lf 3288670225)) (node (lf 134705007206597) (lf 115454224138260) (lf 134705007206597) (lf 134705007206597)) (lf 2105593) (lf 1144030862041055299))) (node (node (node (lf 15944059559947) (lf 9371765730346996776988) (lf 15944059559947) (lf 15944059559947)) (node (lf 1564735) (lf 141302814310504) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 134153707094086) (lf 16980353243) (lf 16980353243)) (lf 3547567)) (node (node (lf 100615985504407) (lf 9150395803058917769260) (lf 100615985504407) (lf 100615985504407)) (node (lf 14430052551) (lf 1044909887589253128) (lf 14430052551) (lf 14430052551)) (node (lf 15638012073) (lf 9224317900536851087428) (lf 15638012073) (lf 15638012073)) (lf 3441009)) (node (node (lf 100067236446375) (lf 9372062982216054931510) (lf 100067236446375) (lf 100067236446375)) (node (lf 5436465229) (lf 108861181181966) (lf 5436465229) (lf 5436465229)) (lf 113643749955258445145505848) (lf 837764093187670060)) (node (node (lf 168229171806259) (lf 108862456250388) (lf 168229171806259) (lf 168229171806259)) (node (lf 103367511432038939215052822) (lf 1044950569250865172) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3482023) (lf 9371648630159615164432))) (node (node (node (lf 1171471) (lf 8855401012569777553438) (lf 1171471) (lf 1171471)) (node (lf 17114325167) (lf 7748272096877392019464) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 1044926379994693668) (lf 8523603999) (lf 8523603999)) (lf 3539273)) (node (node (lf 972878685320454294) (lf 9298276000423524368428) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 110514274869385) (lf 1107962482066096140) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523472943) (lf 1044950569519480914) (lf 8523472943) (lf 8523472943)) (lf 3244411)) (node (node (lf 3959808011) (lf 9372026963314640552008) (lf 3959808011) (lf 3959808011)) (node (lf 14027432081) (lf 7748380186566983991310) (lf 14027432081) (lf 14027432081)) (lf 140204713140443) (lf 954858784151855150)) (node (node (lf 65425170161703) (lf 1318962) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798002144061571270) (lf 747680004871340054) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408153) (lf 6862972500923845558288)))) (node (node (node (node (lf 9463472261) (lf 7379454317788934766616) (lf 9463472261) (lf 9463472261)) (node (lf 16711622839) (lf 882796797234806822) (lf 16711622839) (lf 16711622839)) (node (lf 14564368537) (lf 16375513124) (lf 14564368537) (lf 14564368537)) (lf 3309861)) (node (node (lf 26939175854089) (lf 8855256902879259574312) (lf 26939175854089) (lf 26939175854089)) (node (lf 2105521) (lf 135249057988616) (lf 2105521) (lf 2105521)) (node (lf 1826977) (lf 8560172046994641551398) (lf 1826977) (lf 1826977)) (lf 3318163)) (node (node (lf 855771900802154638) (lf 9371873826633658515502) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 119860593524874) (lf 882782497342373900) (lf 119860593524874) (lf 119860593524874)) (lf 139104933028053) (lf 774702703288090648)) (node (node (lf 385039) (lf 945844441561317384) (lf 385039) (lf 385039)) (node (lf 46734814781461) (lf 11140382740) (lf 46734814781461) (lf 46734814781461)) (lf 115457138711704186634616894) (lf 1135009369000796218))) (node (node (node (lf 900803498022609028) (lf 8043492070646436053020) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1548349) (lf 891820489163980868) (lf 1548349) (lf 1548349)) (node (lf 1126021967399051474) (lf 16375513138) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3277107)) (node (node (lf 46731190542357) (lf 7600842279266732589100) (lf 46731190542357) (lf 46731190542357)) (node (lf 954875284611965060) (lf 7748515291257270468616) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2023591) (lf 115455969345586) (lf 2023591) (lf 2023591)) (lf 3342697)) (node (node (lf 160532187643941) (lf 9150422830154240180278) (lf 160532187643941) (lf 160532187643941)) (node (lf 1695823) (lf 9529622542) (lf 1695823) (lf 1695823)) (lf 140204444672215) (lf 837756396606275614)) (node (node (lf 11879702697) (lf 17248141326) (lf 11879702697) (lf 11879702697)) (node (lf 1098997070630109380) (lf 107756703334420) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3195139) (lf 1117024657037197379))) (node (node (node (lf 42334217805837) (lf 6715398556030482104350) (lf 42334217805837) (lf 42334217805837)) (node (lf 8523341883) (lf 141303619682412) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 14093746258) (lf 16980353229) (lf 16980353229)) (lf 3293509)) (node (node (lf 819742003801809042) (lf 7379535393577343860780) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 57729259987013) (lf 639588116256112652) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621220008) (lf 1107993268392394820) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3309941)) (node (node (lf 57727112241161) (lf 8855364999165921312826) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436448841) (lf 137448483930126) (lf 5436448841) (lf 5436448841)) (lf 136905641107641) (lf 954857684640227372)) (node (node (lf 64324987412501) (lf 135250735710228) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415303) (lf 135247849947156) (lf 135804250415303) (lf 135804250415303)) (lf 3293453) (lf 6420223621556246741008))) (node (node (node (lf 43433863667727) (lf 9371927861033094037534) (lf 43433863667727) (lf 43433863667727)) (node (lf 1056825) (lf 9126969352) (lf 1056825) (lf 1056825)) (node (lf 14967070879) (lf 945863679390810148) (lf 14967070879) (lf 14967070879)) (lf 3457359)) (node (node (lf 10478020867438799912972) (lf 7896026214343152943150) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 128107132035269) (lf 91268860657676) (lf 128107132035269) (lf 128107132035269)) (node (lf 201219084238894) (lf 1098993765584830546) (lf 201219084238894) (lf 201219084238894)) (lf 3473789)) (node (node (lf 163831125229578) (lf 9372026966613175435342) (lf 163831125229578) (lf 163831125229578)) (node (lf 1728595) (lf 1044913185855258638) (lf 1728595) (lf 1728595)) (lf 139654822838458) (lf 1135002771931029550)) (node (node (lf 855785096552431766) (lf 13288874054) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973401685) (lf 7305793441184017317910) (lf 5973401685) (lf 5973401685)) (lf 3375389) (lf 7379508356586416799760)))) (node (node (node (node (lf 22541666230281) (lf 7600842268271616311320) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622809) (lf 1044926379994693665) (lf 16711622809) (lf 16711622809)) (node (lf 9150562459341049888920) (lf 107763280150566) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3227943)) (node (node (lf 82209907429036952849072136) (lf 8855274917277769089064) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 581699) (lf 882780298319003656) (lf 581699) (lf 581699)) (node (lf 1810593) (lf 945847188461338662) (lf 1810593) (lf 1810593)) (lf 3473761)) (node (node (lf 8191210140627843072142) (lf 8855419035764380090414) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1679437) (lf 76973062111244) (lf 1679437) (lf 1679437)) (lf 138555110105268) (lf 837753098071392280)) (node (node (lf 96768768655502) (lf 1125988426656464904) (lf 96768768655502) (lf 96768768655502)) (node (lf 102762089264516544363790356) (lf 14093533204) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1153061708849987774) (lf 1144024264971190339))) (node (node (node (lf 1138699) (lf 6641602571436743295004) (lf 1138699) (lf 1138699)) (node (lf 8389107741) (lf 1098986072023400516) (lf 8389107741) (lf 8389107741)) (node (lf 6241869853) (lf 115461874925636) (lf 6241869853) (lf 6241869853)) (lf 3522875)) (node (node (lf 1237015) (lf 6862999537914772619308) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 9224254817156718952456) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 8560181070686570725444) (lf 66528037642313) (lf 66528037642313)) (lf 3309933)) (node (node (lf 1324087980348211239) (lf 9371864823832450269238) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027448519) (lf 1107963581577723918) (lf 14027448519) (lf 14027448519)) (lf 17114783959) (lf 774711499381112872)) (node (node (lf 11879686289) (lf 1044923633766301710) (lf 11879686289) (lf 11879686289)) (node (lf 65426915254355) (lf 7248166932) (lf 65426915254355) (lf 65426915254355)) (lf 3260675) (lf 1144052852273938499))) (node (node (node (lf 112711552868493) (lf 8855256897381701435422) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819325111) (lf 1157562559697469558) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 134155988795496) (lf 6376087631) (lf 6376087631)) (lf 3227975)) (node (node (lf 1253401) (lf 8855337969871575646252) (lf 1253401) (lf 1253401)) (node (lf 99135754527527676485877828) (lf 639588120148426764) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68726792233005) (lf 945864780647383110) (lf 68726792233005) (lf 68726792233005)) (lf 3408249)) (node (node (lf 1044936280432255142) (lf 9298239979323086733370) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5436416017) (lf 945833992576598030) (lf 5436416017) (lf 5436416017)) (lf 9445854496202495295672) (lf 1116987273641484332)) (node (node (lf 16376070325) (lf 141297310908438) (lf 16376070325) (lf 16376070325)) (node (lf 135804653068499) (lf 10066739222) (lf 135804653068499) (lf 135804653068499)) (lf 3408145) (lf 7822194185559232315408))) (node (node (node (lf 113811198713999) (lf 9372080983420424912926) (lf 113811198713999) (lf 113811198713999)) (node (lf 1564857) (lf 891787497707831304) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 1044943972181000228) (lf 17114587343) (lf 17114587343)) (lf 3277139)) (node (node (lf 120957017759884) (lf 7600896323561772761134) (lf 120957017759884) (lf 120957017759884)) (node (lf 128106595131529) (lf 115458116829196) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789224625) (lf 9224480037820018114642) (lf 132506789224625) (lf 132506789224625)) (lf 3408255)) (node (node (lf 7315365933) (lf 9298276037806919712880) (lf 7315365933) (lf 7315365933)) (node (lf 1522266157846519874) (lf 882783599538503694) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 114852675792889672658288700) (lf 1080962874132160564)) (node (node (lf 9076653869361651826838) (lf 15570575464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 9224254824853300346902) (lf 5973385289) (lf 5973385289)) (lf 3490077) (lf 9150485859658302554128)))) (node (node (node (node (lf 110510650499205) (lf 8855256894083166552088) (lf 110510650499205) (lf 110510650499205)) (node (lf 8254873651) (lf 141298385125414) (lf 8254873651) (lf 8254873651)) (node (lf 1558312547588472923) (lf 11140956198) (lf 1558312547588472923) (lf 1558312547588472923)) (lf 3522857)) (node (node (lf 114908697059465) (lf 7822320299542938452008) (lf 114908697059465) (lf 114908697059465)) (node (lf 1459208065542299714) (lf 7231871349203642138632) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 2105553) (lf 107759387836466) (lf 2105553) (lf 2105553)) (lf 3162467)) (node (node (lf 270361) (lf 9372026949020989390894) (lf 270361) (lf 270361)) (node (lf 100344827939109294114897932) (lf 882782500026875916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2023543) (lf 1143997876692082712)) (node (node (lf 3288719401) (lf 141296639705100) (lf 3288719401) (lf 3288719401)) (node (lf 121510330785989) (lf 16509747220) (lf 121510330785989) (lf 121510330785989)) (lf 1056889) (lf 1080977167783411779))) (node (node (node (lf 9597722763) (lf 7379481341585722294300) (lf 9597722763) (lf 9597722763)) (node (lf 16980091061) (lf 1157552660871446598) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 137452107808836) (lf 6241755165) (lf 6241755165)) (lf 3440961)) (node (node (lf 47832447049751) (lf 7822230229749414133804) (lf 47832447049751) (lf 47832447049751)) (node (lf 1468220762355195970) (lf 8560235080896750436360) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1621361844068098088) (lf 9224263857341322543172) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3244399)) (node (node (lf 100617059377319) (lf 9150548930943806783542) (lf 100617059377319) (lf 100617059377319)) (node (lf 14966972559) (lf 9529753614) (lf 14966972559) (lf 14966972559)) (lf 2039929) (lf 1116985074618228776)) (node (node (lf 16174686353) (lf 2105364) (lf 16174686353) (lf 16174686353)) (node (lf 65426781003799) (lf 1044943972181000212) (lf 65426781003799) (lf 65426781003799)) (lf 3326211) (lf 7379382255796850196496))) (node (node (node (lf 7527046280383705464964) (lf 8855274911780210950174) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819292335) (lf 630578721870413832) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 16778215532) (lf 8523604055) (lf 8523604055)) (lf 3408201)) (node (node (lf 84628054252200188107210760) (lf 9150539918246993887276) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 99135754527527676485861384) (lf 882782497342128140) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1639378441399271468) (lf 1044943972449714246) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3506553)) (node (node (lf 1044936280432255112) (lf 9371873840927309676616) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 16174948559) (lf 1107963581577854990) (lf 16174948559) (lf 16174948559)) (lf 68727731871803) (lf 819750794189783086)) (node (node (lf 65424767508519) (lf 1157562553255018518) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164759) (lf 10067214358) (lf 135804116164759) (lf 135804116164759)) (lf 3326229) (lf 9150359758868735950864))) (node (node (node (lf 927828394321764490) (lf 7379481348182792060968) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1548473) (lf 1098953083653881864) (lf 1548473) (lf 1548473)) (node (lf 778329) (lf 1126008766681628708) (lf 778329) (lf 778329)) (lf 3424597)) (node (node (lf 52231030431767) (lf 9297996778346138517550) (lf 52231030431767) (lf 52231030431767)) (node (lf 7969930299079227113608) (lf 882782497342259212) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1153054011328954544) (lf 774698305241579536)) (node (node (lf 12617908397) (lf 1157502079175065608) (lf 12617908397) (lf 12617908397)) (node (lf 120410953375891) (lf 9224263827654508593166) (lf 120410953375891) (lf 120410953375891)) (lf 139105067049149) (lf 1080963973643788342)) (node (node (lf 3825639449) (lf 16375881844) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 945838392368316438) (lf 5973286937) (lf 5973286937)) (lf 3440927) (lf 7379400274593406222360))))) (node (node (node (node (node (lf 1204357) (lf 9371657641756916432920) (lf 1204357) (lf 1204357)) (node (lf 12416639157) (lf 17249026170) (lf 12416639157) (lf 12416639157)) (node (lf 14564384921) (lf 14093533220) (lf 14564384921) (lf 14564384921)) (lf 3195173)) (node (node (lf 9346855575561) (lf 9371729708147047514152) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515681) (lf 108860778528776) (lf 1515681) (lf 1515681)) (node (lf 1827033) (lf 1126034055449444388) (lf 1827033) (lf 1827033)) (lf 3391835)) (node (node (lf 86441664369572614550765582) (lf 8855364992568851546158) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14698520715) (lf 1107962482066227212) (lf 14698520715) (lf 14698520715)) (lf 68727329169461) (lf 1080943082922860560)) (node (node (lf 1433647) (lf 747686057956655112) (lf 1433647) (lf 1433647)) (node (lf 119861130453138) (lf 10066509844) (lf 119861130453138) (lf 119861130453138)) (lf 2089087) (lf 963872580610580538))) (node (node (node (lf 110512261177481) (lf 9372026936926361485336) (lf 110512261177481) (lf 110512261177481)) (node (lf 137451705696443) (lf 135250735710258) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003676356819) (lf 14093533234) (lf 138003676356819) (lf 138003676356819)) (lf 3326251)) (node (node (lf 14161207443) (lf 9372062974519473537064) (lf 14161207443) (lf 14161207443)) (node (lf 117111478853765) (lf 1044909887320375304) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908935) (lf 108858899480626) (lf 1908935) (lf 1908935)) (lf 3342691)) (node (node (lf 1319057) (lf 8855392017465150701620) (lf 1319057) (lf 1319057)) (node (lf 14832738445) (lf 945832894810177548) (lf 14832738445) (lf 14832738445)) (lf 1684415537923154006) (lf 918820090991370268)) (node (node (lf 7583703081) (lf 1157562552583929868) (lf 7583703081) (lf 7583703081)) (node (lf 9003002018649834406084) (lf 127550328438804) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2105585) (lf 1080983764853276739))) (node (node (node (lf 24740957921293) (lf 9372026939125384740892) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228341815) (lf 1108013062487457896) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 135253218738246) (lf 14832853149) (lf 14832853149)) (lf 3178821)) (node (node (lf 118208171548823) (lf 9297969755648862617644) (lf 118208171548823) (lf 118208171548823)) (node (lf 14430101703) (lf 1107960283043561480) (lf 14430101703) (lf 14430101703)) (node (lf 136905372803273) (lf 1044942872938086468) (lf 136905372803273) (lf 136905372803273)) (lf 3482023)) (node (node (lf 1384489) (lf 9372080996614564446262) (lf 1384489) (lf 1384489)) (node (lf 5436465225) (lf 115458251046926) (lf 5436465225) (lf 5436465225)) (lf 113643749955257345633878072) (lf 900814488306475052)) (node (node (lf 1482805) (lf 127554154201108) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 115455969345556) (lf 119311441748167) (lf 119311441748167)) (lf 3514795) (lf 7379409277394614468624))) (node (node (node (lf 25840603766799) (lf 9371909846634584522782) (lf 25840603766799) (lf 25840603766799)) (node (lf 17114325151) (lf 8559928836122088685576) (lf 17114325151) (lf 17114325151)) (node (lf 14967070935) (lf 108856349179940) (lf 14967070935) (lf 14967070935)) (lf 3391821)) (node (node (lf 7969822190145161576584) (lf 9372080991117006307372) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 128107668906183) (lf 1125976880844013580) (lf 128107668906183) (lf 128107668906183)) (node (lf 201219084517454) (lf 9003056058540317540434) (lf 201219084517454) (lf 201219084517454)) (lf 3277179)) (node (node (lf 163831125229612) (lf 9372062992111659581512) (lf 163831125229612) (lf 163831125229612)) (node (lf 16174948553) (lf 882783596854001678) (lf 16174948553) (lf 16174948553)) (lf 139654890217690) (lf 963865983540813870)) (node (node (lf 65424633159703) (lf 2105394) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 882787994900512790) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3424537) (lf 7379481334988652527632)))) (node (node (node (node (lf 13221568645) (lf 6641602569237720039448) (lf 13221568645) (lf 13221568645)) (node (lf 12416622761) (lf 1157532867514368038) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 16509747236) (lf 16711885001) (lf 16711885001)) (lf 3326245)) (node (node (lf 26939175837705) (lf 9150404808059149271080) (lf 26939175837705) (lf 26939175837705)) (node (lf 2105505) (lf 137448081276936) (lf 2105505) (lf 2105505)) (node (lf 1810649) (lf 9224254833649393369126) (lf 1810649) (lf 1810649)) (lf 3375457)) (node (node (lf 999887088878010510) (lf 8855401021365870575662) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 13826097290) (lf 891789696731332620) (lf 13826097290) (lf 13826097290)) (lf 136905641074869) (lf 783709902542848024)) (node (node (lf 3154436111) (lf 1044923633363648520) (lf 3154436111) (lf 3154436111)) (node (lf 64327135158293) (lf 409620) (lf 64327135158293) (lf 64327135158293)) (lf 1153061709118619870) (lf 1144016568389754938))) (node (node (node (lf 900812294115631236) (lf 8855148809891132719132) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4094124061) (lf 945863684692525124) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 16509747250) (lf 1810525) (lf 1810525)) (lf 3309875)) (node (node (lf 46732801155093) (lf 8855220876281263800364) (lf 46732801155093) (lf 46732801155093)) (node (lf 112163609419908) (lf 8560172030501967134728) (lf 112163609419908) (lf 112163609419908)) (node (lf 1630375) (lf 1098993765584617522) (lf 1630375) (lf 1630375)) (lf 3178861)) (node (node (lf 160532187676709) (lf 8855337975369133785142) (lf 160532187676709) (lf 160532187676709)) (node (lf 44535523106831) (lf 78067741655054) (lf 44535523106831) (lf 44535523106831)) (lf 140204444672183) (lf 927828389891956766)) (node (node (lf 11879702673) (lf 747686058359308302) (lf 11879702673) (lf 11879702673)) (node (lf 1098999269854716100) (lf 108856349179924) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3219847) (lf 1135039055815114819))) (node (node (node (lf 9887797121270329483274) (lf 7379481342685233922078) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 4228309039) (lf 141303753916524) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 134154512400466) (lf 16980353181) (lf 16980353181)) (lf 3342661)) (node (node (lf 963857191877664914) (lf 7527109346167288709164) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 40136939708425) (lf 7231763265011608305676) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930637) (lf 1126007667170312260) (lf 68727060930637) (lf 68727060930637)) (lf 3211639)) (node (node (lf 57727112224777) (lf 9371873833230728282170) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965261) (lf 747675606019506190) (lf 7583965261) (lf 7583965261)) (lf 9445854497302812360920) (lf 963864884029186092)) (node (node (lf 64324987297813) (lf 10805755926) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 1126034055449444372) (lf 119311441649815) (lf 119311441649815)) (lf 3211535) (lf 6641602564839673528336))) (node (node (node (lf 9961593105863934074890) (lf 9298239963929923944478) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1056817) (lf 74769206771720) (lf 1056817) (lf 1056817)) (node (lf 14967038159) (lf 1044942872669356068) (lf 14967038159) (lf 14967038159)) (lf 3539279)) (node (node (lf 10478164998020239958036) (lf 9150404811357684154414) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 114912455598217) (lf 9395650572) (lf 114912455598217) (lf 114912455598217)) (node (lf 1974385) (lf 1108000964973789266) (lf 1974385) (lf 1974385)) (lf 3506557)) (node (node (lf 1417261) (lf 9372026969911710318676) (lf 1417261) (lf 1417261)) (node (lf 50033618231379) (lf 78072573739022) (lf 50033618231379) (lf 50033618231379)) (lf 2072701) (lf 1144009971319988270)) (node (node (lf 1107989974287311014) (lf 17248600134) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401673) (lf 8560172038198548529174) (lf 5973401673) (lf 5973401673)) (lf 3391773) (lf 9371765723749927010320)))) (node (node (node (node (lf 40133852274697) (lf 7895990173451506008088) (lf 40133852274697) (lf 40133852274697)) (node (lf 1531963) (lf 1044926383820439590) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 108862791794726) (lf 1794139) (lf 1794139)) (lf 3260711)) (node (node (lf 82209907429036952849055752) (lf 9150422822457658785832) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 680003) (lf 945830694041714696) (lf 680003) (lf 680003)) (node (lf 1777873) (lf 891820483057057842) (lf 1777873) (lf 1777873)) (lf 3490145)) (node (node (lf 1318945) (lf 9371927869829187059758) (lf 1318945) (lf 1318945)) (node (lf 59928551661581) (lf 1107962482066341900) (lf 59928551661581) (lf 59928551661581)) (lf 136355885252788) (lf 927825091357073432)) (node (node (lf 104465417232526) (lf 1157507577001721868) (lf 104465417232526) (lf 104465417232526)) (node (lf 102762974726248130400518164) (lf 15570108436) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2105473) (lf 1080976068271767619))) (node (node (node (lf 1006739467) (lf 7822194192156302082076) (lf 1006739467) (lf 1006739467)) (node (lf 12685107373) (lf 1107993271278157892) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 127556503011396) (lf 8389369941) (lf 8389369941)) (lf 3350935)) (node (node (lf 30238650343447) (lf 7379508371979579588652) (lf 30238650343447) (lf 30238650343447)) (node (lf 47834058006599) (lf 7748524298456525225992) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 891820485607211076) (lf 66528037642281) (lf 66528037642281)) (lf 3342701)) (node (node (lf 161631296618535) (lf 9371873831031705026614) (lf 161631296618535) (lf 161631296618535)) (node (lf 14027448463) (lf 82472901722126) (lf 14027448463) (lf 14027448463)) (lf 140204310192311) (lf 783718698635870248)) (node (node (lf 16174686381) (lf 1107974028549603342) (lf 16174686381) (lf 16174686381)) (node (lf 65426915254295) (lf 891820483057057812) (lf 65426915254295) (lf 65426915254295)) (lf 3285391) (lf 5829855753602429288464))) (node (node (node (lf 112711552966797) (lf 9297978755151535980574) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819325103) (lf 630578717038575624) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 135255500439656) (lf 8523604059) (lf 8523604059)) (lf 3260743)) (node (node (lf 13745439023113) (lf 9150485875051465343020) (lf 13745439023113) (lf 13745439023113)) (node (lf 99135164195684672269221896) (lf 9395404812) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1639378441600868428) (lf 9002956972751445442630) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3424633)) (node (node (lf 1044931881915957384) (lf 9372026955618059157562) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7583965201) (lf 1044913185855143950) (lf 7583965201) (lf 7583965201)) (lf 2056315) (lf 1135001672419401772)) (node (node (lf 16376103093) (lf 1157552657650221078) (lf 16376103093) (lf 16376103093)) (node (lf 122609976631447) (lf 107762206408726) (lf 122609976631447) (lf 122609976631447)) (lf 3440913) (lf 7895981161854204739600))) (node (node (node (lf 96217938911371) (lf 6641602578033813061672) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564849) (lf 945830694041583624) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 108858899480612) (lf 14966972575) (lf 14966972575)) (lf 3293523)) (node (node (lf 120958896832669) (lf 8043618181331607306286) (lf 120958896832669) (lf 120958896832669)) (node (lf 128107132035209) (lf 127552744914956) (lf 128107132035209) (lf 128107132035209)) (node (lf 140753663492304) (lf 1108013059601694824) (lf 140753663492304) (lf 140753663492304)) (lf 3506559)) (node (node (lf 7315234829) (lf 9372063014101892137072) (lf 7315234829) (lf 7315234829)) (node (lf 120410953392339) (lf 9076680867865308987406) (lf 120410953392339) (lf 120410953392339)) (lf 114852675792886373586534460) (lf 1135006070465912884)) (node (node (lf 1107989974220062870) (lf 17248878696) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901717) (lf 7748524306153106620438) (lf 8120901717) (lf 8120901717)) (lf 3522845) (lf 9298059812248247402512)))) (node (node (node (node (lf 92919001325701) (lf 9150404799263056248856) (lf 92919001325701) (lf 92919001325701)) (node (lf 11585104751533025091634) (lf 1157560355305472038) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832853203) (lf 135251071254566) (lf 14832853203) (lf 14832853203)) (lf 3162411)) (node (node (lf 7674566190327676371080) (lf 8855337967672552390696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1459212463588810818) (lf 7748380183268449107976) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1712289) (lf 1098986069003108402) (lf 1712289) (lf 1712289)) (lf 3195235)) (node (node (lf 270353) (lf 9372062977818008420398) (lf 270353) (lf 270353)) (node (lf 14027432133) (lf 7748524300655548481548) (lf 14027432133) (lf 14027432133)) (lf 69827109511255) (lf 774704902311346204)) (node (node (lf 7583703087) (lf 882782501436162060) (lf 7583703087) (lf 7583703087)) (node (lf 134705007206611) (lf 16778215444) (lf 134705007206611) (lf 134705007206611)) (lf 1056881) (lf 1117005965339246659))) (node (node (node (lf 1155211) (lf 7600842270470639566876) (lf 1155211) (lf 1155211)) (node (lf 12684992669) (lf 141300532609094) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 115462009143366) (lf 8389369885) (lf 8389369885)) (lf 3473729)) (node (node (lf 1252047979033067543) (lf 7896017206044386557996) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1468220762757849154) (lf 945830695786921992) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1621357445551554600) (lf 8560235113882099269700) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3285391)) (node (node (lf 11745435815) (lf 9371909859828724056118) (lf 11745435815) (lf 11745435815)) (node (lf 122609439662223) (lf 91268994875406) (lf 122609439662223) (lf 122609439662223)) (lf 66528440393833) (lf 1144006672785104936)) (node (node (lf 32439284441139) (lf 91270269943828) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426780905495) (lf 108858899480596) (lf 65426780905495) (lf 65426780905495)) (lf 3350935) (lf 7600743184681767469072))) (node (node (node (lf 7527046286980976582794) (lf 9297996769550045495326) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819292319) (lf 78074452492296) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 137455463252086) (lf 6376054815) (lf 6376054815)) (lf 3424585)) (node (node (lf 84628054252200188107194376) (lf 9298113870836938735660) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 114912455614661) (lf 891789696731086860) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523751503) (lf 9003056051943247773766) (lf 8523751503) (lf 8523751503)) (lf 3539321)) (node (node (lf 3959808045) (lf 8855401035659521736776) (lf 3959808045) (lf 3959808045)) (node (lf 14027448465) (lf 1125977980355772430) (lf 14027448465) (lf 14027448465)) (lf 69827243499579) (lf 837765192699297838)) (node (node (lf 30239992635415) (lf 1318948) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 134150485868566) (lf 135804653068487) (lf 135804653068487)) (lf 3277079) (lf 9297933711458680799248))) (node (node (node (lf 927837190414786698) (lf 7600842277067709333544) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1548465) (lf 1125974681820758024) (lf 1548465) (lf 1548465)) (node (lf 1056863) (lf 1044950569250865188) (lf 1056863) (lf 1056863)) (lf 3473749)) (node (node (lf 10551816850933027094542) (lf 9371783754641110941742) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 8560262142083443769480) (lf 891789696731217932) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 2007157) (lf 783705504496336912)) (node (node (lf 11812577420) (lf 725157614459142152) (lf 11812577420) (lf 11812577420)) (node (lf 119861130461395) (lf 8560235084195285319694) (lf 119861130461395) (lf 119861130461395)) (lf 1153060609606975708) (lf 1144014369366499382)) (node (node (lf 8120639541) (lf 17248977012) (lf 8120639541) (lf 8120639541)) (node (lf 8120901657) (lf 11140382756) (lf 8120901657) (lf 8120901657)) (lf 3473695) (lf 6420178589958019465240))))))
set_option maxRecDepth 524288 in
private def p20787 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c44880fd0026168c4a38499051e0a2417584d11b16232a175c5a30b42251c2d289451272140421b8a4c80af03f400985a1093a1264249828f05120a0c02b82eb09660c041518939139603a441080ad0d8910de2d285a30a250bae02b84c51489015e07e80130b42169c4a185a3128e127424c849309a224dc4658d870fde0bac19583010086015c25988450bae24e431f8d95086d18fe07e80130b4216944a28499051e0a241ff8d88886f168c2d08947046a10fc08f85a5128a165c21b45d78b4616844a38235087e047c2d289450b2e14041fb84378a8e264436a42eb8b42169c4a185a3128e1344465893701fa004c2d289450b2e1264249828f05120a0c14c82a3127214041fb843705d612cc2a386d50b8219ec1cb80e9104202b44cd42eb81fa004c146828902b903f62d085a5128a169c4a1828d05120bac25984b7112203f40ae431b8b82199c18d45c38b42169c4a185a3128e133c4d280490c7d03f62d085a7128616944a282eb096e224401387ef005220846cc8d9301fa170c2eb88cb008e18fe6bd88448baf0a3414181848b87168c2d089470b4e250c1468283134a13440bd88ca81fb16842d3894306ae16944a283ff023a124c14782830086025c2eb85d90b8617142f3863f0d2a037407e86c581ee211207ec0b50b4616844a3859709160a3c13d843f046a120c13880fd02222162175c5a10b4e250c2d18947093a124c17584d1099e232c49a89370dae3644195804300aa015c3f78845023e06a421f82350d8a17544c8c5c10bde03c249bc5a10b4a251424c828f051208146cc8d888daf16842d2894512720fdc2d189470a02169c4a182eb099e24d426888cb0b2e0a3414185470dae170c2eb89911b0e1fbc0d48936932316842d2894512720fdc2d189470a02165c2a386d70b86175c2d3894305d6133c49a84d111960a341418d93126f0614362c04300aa1fbc08f8d8e85d716842d289450b4e250c2d189470b2e264452282eb05ea364c49b86c50b861b5c6cc8a33127214041fb8546946716842d289451322366452282eb05ea28cc51f82cb0efe0e246cb83f1057a0a7c6cdcd170ca136661018205112200a44104d979322291417582f50b42169c4a18d93126e1b142e186d70b4a25142cb84990926151c6cac4ff075d24de2d085a71286165c24e8493091613cc1a7834906ae24d449b87ef065602641a04d93834e06a444880270fdd36462d085a71286168c4a382a3126a133c4c882f51489363e1ab8096846308c42bb499b933621126c6c6d50dd61ba26c5cd870fde00546c4c0e91041361e24e828f051a0154052460d8c1a1936346864c924707644914d858b9217aa6c1c55d140d360614e86478946191c6bfc6e10d3935f64d28171141135ee249828f050603ea33ac18b143916d61ba80030cea1afc2da4d3b9a7604ea6bcc1cf025d35de2d084750941096612c81129aeb10d42298d728c7b09c42a289c10c7935a61b08d689ae726740794d7184f6122c0894d6f824603da6b6c06b00d21ffa6b5c1ab030135a615182fc9acf10241d54d6586b611a46b084a10606102415944fd8b4e0d9c27e4d638b4e13f26b0c44108860aca400c80100ce205267fc4a319fe05a2431c4f109d5213e431806b00d2213a431c86300ce24026afc3f1133935762e4869a9383170c36b499d890617bc375869081db2704076499b80ae03e234bc6eb0cf5171e2e3869709051bc637986f0847726744cd8290836706cc11d817a81c70494071410d824204326adc40906c20a8c18049c18bea09c42e38640937f26fc4e082909ab311342c240e7824a039a2e8c6150da217426abc6eb0bdd355636886e49aa7120c34286f30d1d1a0637986809aa3187c357c6e10d5d16ae30f85ab0d5e137244bcd3b026d1a7e34f84a28bbf1afc2ef48958926122c147827b085a029c08848938b4e169444b8893096a225232cc68d0cb1353e01d818902d9353604c807c9a5f348c3084627807a34ba2dfc5bf0c4d352e2dc86249a9316fc30d4d2b8c360afc2df865a8b9f1b8c2e745af8b5e04ea693c1e11a56349a6a3c6590d1a18626a2c00f001525062d385a5097212ec4a04d438ca61b8c3394d41854216a632385ab0b52000a307c5bf0c1d34fe008832505650dce14b83728ce3345c3384d118006344409746778d1a19da69ec6bf0ce934ee25186130dc61a7a69cc3730b6f19d42db86a29a6f168c2d08d35850609ec11085689a67063c09d4d3183c234762518d1d038934be008800a8b5f184c2d7862b038934b62d385a5093a126425382fd099934ae09d8cfb0c5534a62d786130271276e0ef89da9a4f07840e246a38d46128a692c6291a471b843024d219a4234742514d218396070a2e5c6e10b95347e0e684a303863476351862d8d7e18b268dc16f1a0334040b54d19807a01fa48dc525123d22c62d385a3123622c209ac5af0c2604d22d8c5b10005345e37086469a2b00f404c807e9237169c2d184d309aa246a689c13b0b5b16b430948b19162133c45745bb89461a942dcc5bb0b72000a688c6050dc216a2687c03d0015343615f86530b5b16bc2d680029a17128c15f8d098d3e341e37186529a0b128c67f816c8c471b4431145b38b661a8635084a29a070f6c1c34d01894633fe31186d10d4133f63108cfb8dc6184a67cc13d02a9) (ReplayFast.packedGroup 6 0x1343f040c98092012c41c401f8b4e1684249828f050603dc00f80fb108d030e172802c818300840a24077823601da046c3f702360814056807781be13140774021851209ec0f684ad03e1007e2d385a30b42007c4b980210ace281a010c5a30b42169c4bc828304f6155c2ae822512ad007e00f80b50b42169c24c828f051201dc2d085a7004225bc05689bc80ef039441340218b42169c13d848b003e02d4147811110e2168c4bc85a512ee165c24c849307fe081405c897106ee0f9c216851d0aae0084281869d1251008611a843f0aea36342a1401f81ee169c2d0828d05120a0c13d818511c6007c01081730475008600f85a10b4e03dc141828d030a008200fc5a10b4e007c2e086e90b4625e411a843f0b4a25dc2cb82310aee10dc494402182ee238a00fc5a10b4e046c07b85a512ee1274147828d0bca1b540468929003e209c1ff820501ba004c05287f9002a22942cb828d05120a0c0ec815d09fe12cc2a3401f89320a3c14480e50daa03dc2d085a50b4e25dc2cb849d051e0a34064897107e2007c3fc80a50202008c01288a5099a080c4d180c30a89007e2d085a50b4e25dc0648971011a24a4060801f040603fc452401f8b42169c0468929019225c431d811b0b4616842d38979046a165c36a85a512ee0fc406082710d2212641478289050603a4010801f03b213fc2a34021851216842d285a712ee0fc42cb828300ee002c01081d309fe150a03bc5a10b4a169c4bb83f10b4625e421f811b01ee165c03b887108be18fc24140778b4e1684245828f018a015c123824f12ae247403b825881ff0a3c144849901d2004c2d085a50b4e25dc1f886910baa168c4bc843f0236165c014896506aa120c04a845f00ca35c443840c98b42169c31d85a312f208d408d85a512ee165c06380c910e2015c0fd825104e216842d3808d125217ec08d80f7093a0a3c14680c10ff2028403280fe818303dc2d385a1034a068445281b311c5023631d85fb0bca168c2d085a712f208d408d80f70b4a25dc2cb849d051e0a340ff8633104e030423e83f107f625c44b288e7018e0324438805704a209c4083806501421fe404685a70b4212641448269034a02244528107005221c406380e6811b16842d385a512ee03041fd896507e225c423e85e50c66209c0ff863b0bf6168c4bc8235023603dc2cb8997018e0324438805704a209c408381a5011a2294014897c818316842d385a512ee1794319882703fe168c4bc85030daa175408d859709320a3c14485430a8e03a40728013003e008400580c102021fe436f817b012d1b7e07b863f86a2232c31f417b81ee169c2d0828d050606840bd88e28203008c01286da81830a3c14485a10b4e16944bb85e50c66209c24c80e503fe168c4bc85030b2e1b542a1863b0bf608d408d80f7093a0a340618971018e0324438805704a203fc138806501120302061c6910bf6168c2d085a712f210fc08d80f70b4a25dc2cb849d051e0a342918057018a21c422f84830202019404580c181421fe2010c5a10b4a169c4bb80c3018225c42918056803f008400f86da8c6707fc08d83ff0156036a07bc5a70b4218cc413869d1252124c147828301ee02ac4de4667823a21122f3c6d90bcd03de07b88468c67239c33385a70b4216944bb80c3018225c402b853b0a46280a0f4c6df03d2172431946678cce12641478289001a03a2473c28f0512126407248d9933a03c2465c5a70b421274147828d00820c140508d7112da1fe443880691359224644888a1059a062c50d48a183162842448c18b141d1bb6020800a8463140c11846db8b4e168436d84b50dd91b6e2d385a10db625922ecc5f90d1d17162e285d88bf31bcc2fc484581be131407947ef8a5618ac367c6e30d9d1b5e0f180568d87169c2d185a10d861b5c4bc46ed8976229236dc4b711411b5e26988e68d87169c2d086c28d8b28a44ed8a1e8d87133c26a88e28cc316842d389690b4625ac36184d10cc11b0e5128a090b421a7449281c913951a76144828303a119ee17a82ae8c1b18340964667807e002a2edc5c90bb5198607e88d88c7f0a342d085a312d6169c4b48283030a23642688d7c8c3b342425145ef8c8e0a822ebc69d0945170e2b48a4a898b17bc37585e4886f0a2414184ff03b103ae075816f09a2011c03189a4863b151c16e86db05d71b1c330426b801a002a119c28d051205520d1c5c90c39015e02b89ff00ae16842d289450b46251c14482830b85015e2d085a7128616944a28057126612d41a985a3128e165c249828f050613fc07e88cb0346134411984f30d8617043748577087e1b1207ec28d050605f202bc5a10b4a25142d389430b46251c02b8935099e03f449c85010a26293207ec49d01fa004c24c84c505fe12cc17582990b42169c4a18057126a0d3c2d18947099e10ec2d289450b2e0a24141843700860c7433386690b82171436186ed09e609ac2bb84ff0b87140c49144c585d616842d389430b46251c02b8935099e03f400985a5128a0a3414482e3148a12dc44884af02b510de2d08057126a03f4009849d051e0a3405285c30fdd0bae07e80130932127417e85a10b4e250c2d1894700ae24d42678493051e0a244e580e90752208406b89d9014e0f6c068405781fa004c24e849900ae0bac1518d2d06010bae2d085a71286)) (q (ReplayFast.packedGroup 6 0x19ea026c01d066227ba010c28d04f6007403281910506015c0c6863300420b0c2558a291a6e088c2498a5480430a3413d801d00ca06440c686330966007c026849d09160d042588313004203e202bc28d04f600740328191051214740f780f7031a18cc162805681ef34dc07f801d00ca12cc28e8d3702f61b0413d828903de0a340c885a501ee03e431987c511261a9c290815f0972252a360c51d04f60a240f7801f0b4e16942d185a10506029c36282210ad203fc36146a783122882060c0a70181186e25784a901f1184e35f86d28b871afc373401f803e1f9425784a70465007e00e87e5095e0634032827b051a066425585c3003e34dc52a817b1452124e10e87e0803f1f9425384af09560074032827b051a0664249818d0b86184c2d285a11436287c30d86c1003d186e2d385a510fe242425b89068c27170c00e87e5095e063424983b100ca09ec14681990b42015c0ed8d330c3618dc35386130d821dbc25146c18b4e169428f84df1231184e2d285a1121a147c484401f803e247c25b88868b8700743f284af031a124c1d8806504f60a340cc84ab094e168c2d0832d058618cc50d8a4900ae076c09d861b0c2618dc37186c10c4213b46a78589042e170a249c7e5095e129c11984928cf703fc3f04493803a1f940c6804d0b461684249848b0cf60b1c189817b0ff119ee00e8065095e09ec14681990956129c2d089130cf629242c48d3714951fe62b4842c8fe30cc451e47e58b46168469a801d00ca122c24e8341009a124c21683128c671694319869d110a12d443e46e58b4e168c48384d112151b6e14a82bf1a0e1882329c6e30ca60aee14a82ba8c0b04bc2518d7f0c0903ae255827b051207bc25382c507b61b1436d87c501d500862d285a10041126614a84988d7b1b4435e46df8dc2181409545638b12158a2d9c5630b661b92319c5a70b4a18ca36dca2114961f1451581df13b900762d085a31a6a007236bc05714911b163f289d10d8a078c505415f8dae169c2d2815f0ab6224c4a984bb1291057e2d385a50b46057a36bc5a50b42007c36d86df0972259a33dc5a70b4a19ea34ec4b709722412319c919110612ec48140eb8c66292200ec0eb003a12b45038a030b12007c27889fa8cf7244444084b7121d19d61df87ea803b03ac146827b032612cc14182270b4e169414480ff003a23ec47c84b702aa21ea010c37d014e008429d401d81fe007425588a1052a19d40ed818b1a3a282a33ac01d095603fc0758a0709660a0c13d82270b4e16942d185a10926122c29d828f0cea13844aa855912a20c0c216837d06ee03e4155889112910a3e34e85a70b422534270894e803b0a3413d819301d612cc25889ad009a0a3c24e849309160a3413d833b06260c3c03f8083085a044444a83db00160b24028801c81d703ac25489f681d703ac25289f681d70a3413d81930506089c07f86d70cf603ac0c589e28fd70a5468640eb84f60a240f785a70b46168447f88fd11f223a42ac88f7060623cc26780ea8cf716843f0867b0b121a744a747e18b4e168447a88ff09be23e236bca210dae1f822dbc295077216dc1ba47c58b4e16943e28941125e12dc49847e58d8a07840f389d48fc329546938a2a8f8b169c2d2888d111e12d444546e99446087447a46df8b4a168436d88a68daf062c51040578b4a168402b463393ae288c2c486d680af18cc02b85210a3e23b202bc5a10b4a18cc02b852312251aee37186ba8ceb007c27886748d8724ac49684b7111119ee0c58a1e893334ac09d42598d4e128a0afc975114612ec4b140f9809a127424c82fb1a8a0bfa075ca1d149e078451240c980220aba026c5a70b461684147849d0926122c146828304f6001436f8065032e03242b4856704b200fc1848307014203e40c0804c81930a3436f806504f6065c00285a70b460a3c24e849309160a0c11386c3007e028407c80c906820c1425786e9031a03fc3e240c989260a0c147803f01f20194146849d014209ec1138197000a169c2d180eb060e063433d80c90fc21fa441f88f502be011c4d340eb89260a0c14780f900ca0a3424e80a104f635c40cb85a70b460136026818d0fc21f94483890b0fd203ac41f47e589be1fac03488528fc322bc26f88ac8cf703242d3867b09be24523e2c8f9107623f407587e48dd3278c0c488ab116227ea0afc15f0ab6242a36fc04113591b0e141803f051a060233dc67b0d3b1394271801e8cf7169c06484df11f2157c503466592022574270895a8cc3213c3f845eb823602b410080de8603037c16d83010bd513ce2cf81a7097213ca31fc1b5014118ee23585948c6723bc48d89108c070d8422184a08beb049406381148bb30da405040fb824603ea2eac00f0cf51726201846f06b612822e0c4830bb2041a2cbc11b045e03ba2bbc3f30172036a2a1c11f009210f407944c58396073c5d7447d807e0c3221bc40701c90c76192803f00b50c06322866484d302b421c8666812706a41ab8092849f0d4c25a83fb063908ee1ed80ce8463003c17282ae83671a642fa41a18592129c180418585ca00c20bdc28304f6088200ec01d01490576151832a8203172430140ff940e08744f3404d8cc21b0c02640f7803e16942d08959096e2262064c5a30b42248448b8d8311fd01362d0828d050626940c080c90f8a) (ReplayFast.packedGroup 6 0xa32499c401126311bc115492f88560c42075c03d01320034075805b047f08fc6b7492d80820c42495c4050465031606280e4924b11c4492492988e6032c12f8110924b098429b817a9247090409f492188260854074491f837a029229dc413080e14ea48ec403082203422d3c41301c90eb607280e90baa0eb41d780a707ba11041c3456982ee15a42d388849237104c141490388560c4400483848d97110c2248384803b00743654603803a180a2e4c01d0b91128600e8d64845700742504229843a2e3a0ebc22904e608aa0eac1d704fa0752070c00d01c2240a48cc3b90571245e1968312922b0c54196830e922700dc2dc460d8c1a0a7a488c32d05751a5601d8694921f0c942ea490d86760c4a485c2930b7524260e688e8920b1a7c2c186a892070264016490181e223fe04988fd8b8a17ca47dc173025523e62df816a91ef14fc27887ac91eb0a4c12c48f380763412075c00d01d523be4e0855491d31a8c473c62d0381238e25c812a919700ec03748b1807633fa457c58509b522b6020808291570a542dd48618ab22182135c03f04d5229e01f8325061d22960be80589147087468e452983c614a2450c1030202120a362c6c509b922660a58136912b352c44246ad826e352435648938cd20afa448c18f026d223e323829e911b062c09b488b831634ea42ac18b0275207640e80b910a922266948606910f062c67f4885807205a2441c2cd0ca11afe6cd82ba8ca30aec35f865091030b346c0420d841a08ca43dc0050142027c0dc8030836306c4161487184c6044a014c029042603a2423c3a305c2211600882b0907f13c436284da9077020c03e8839835e0292103c20703e1209e0c5889690030ec41c4837e8ff3078c0e247f18222020a148c9f313e20a423f2c5110ad51f861b18d628f8b0f9406746f3881a0392375c3630dd306dc16146e78c26185a372cd5308351b8e1dc82bc89f30d9427c456982ee013a031c2f50d21017e031800500bd13ee2b5856904c213ea370c56d0ace08e414441f7847a0a220f9c1f704ea07ca36cc2cd05391b5e2b785870acd1b4e1d082b08da30e8415946c18d820e12365c421084e1282363c56b051209cc13d46c58d5e175a361c3a107061b0600382b28d7f345c14e45a98b520a72359c35d05851aae2b784d88d5313c425f46a7871e0dc2352c00f05ca0ac234dc20501f11a660a4812a8d2b06340b44693831a33fa348c00f05611a3e0c481e583ce04ea0eec1e503ba03e22d2c5a50afd1a3620b83748d13072c097468785960e2415846858292225a341c18902d119f60b9812e805f0264017467b85a20af231cc639094519c615782b3059619b61c482bd0cd3350c1b846638b7218bc0e0465f839a070207dc44f048603ea194c3290565190e0b986428c8b0b3c15e4643829e04aa2d3c5a70c491906692812e8a531a7c36785288c7f171c37b463b852e000a31cc67706e118de33882a08c6b0a5c2dd46338a560dd42c384170ad918c60df812e86030ff4180461b823635ca076c11b01d9180608d8d74849f1674127426987f209a2046c439011917de6b688008bd70fe42f54185801e06122bbc11d0aed0a8614982a08a8f16742a345458b3a15122a0c59d0a8103c608d80f081df046c07740f3823603ca2c6c5990b190a7e149829e853b0a4c14e42b9852a0ae215ec2950579025e08f809681bf047406f40db823a036a06ec11d01b915d62cd85748beb191431a45e18c8a17da2eec6990d11176634c86628ba71a6430040038c6e000a2e6c6370c6116f631b85dc8b671a342f045a78d1a17322d2c6c70cd9168e36386688b431b6434145978db219f22cac6d90cbd164e37586868b231bcc342458f8d7e1b2a2c2c6d10d65160e37186aa8b031b8435444a38d4a128a241c69b090515fe34a84828aab1a4c24145538d22120a2a8c68f090509c63208270800716f40014371852e0dc21bac29706e9040e08c8102820b04640824095823e025215fc295057d041e08c810689e70d4c279454f88e617d227dc5a10c7513e6093863e89ef049c2ec431d80220c7221bc125086d08de11b8d6a8127047c049449d886a165a249c4091ad1122e2d18d58814b049c052409f824e027a051c1270145028609380a081eb048c07a411582420452088c12102210b0e2d384fa851f169c27c428d8b4e13da074c12501d1039609280e48513168c2c242838b4a155213dc5a10b2908ce2d28552844f16942a8419b8b4a153a087c121021d044e0908112832b16842c9417b8b4216420afc5a10b1d04fe2d1858281ff168c2c040fd8b4615fa07cc2710906357432140f78c7209c2075c03d01320172060c19504ee066a02bc2950c3901362c485b280431a342e9401f877e0afa00ec01d094e12bc026401d850609ec69b82230916127400e806500420d0400f813f01fe0a3c3f0404d8466007a010c04d003a0634245849d00ca0d042d1827b051a066448585a1121a0a0c69b822711ea03f42ad88ad0dca294200fc01d00ca1274245828d050609ec01084a9095e0d040cb8d370446015c00f861b0c661fc43748a4a803f0a3413d801d00ca00840cb80c1003d015e0c6801c8043007c00e8065051a0a2413d8191004234dc02b84a7095603ac0c681ef0dad015e141827b044600740c6848b093a01941a0828d0322))) (q (q (ReplayFast.packedGroup 6 0x9642dd860f02c204aa458c14b112d21d614986a304b217bc2c7860f0a161354097450f843a143a439c327045521be216806a90db24dc189486b807e10ac49783270dc121a641e85ef0f93105c3e4431b823e0c6a10dc11d043518e614b86388b530a4c2d445e587f2179208bc11d022d15a601c8568875b10341d64301823a0c02430c11d11dd1a9e01f86a690530d1c4ad425f85be097a3dcc3591051007e14a801e82b30ffc3dc415782b20a140ab485f85e222923dec0410f7921760538d02841700fc49940c58416031242dc17711091f0e02087c290af085448d485386d6247a2d3c2150b4d20c62268922905f0c5418746698dc60ee4334482d85a60a7a415c35f014120a61ad82ae900b0e841c187e5800e0ac23efc331031e12623eac38f10791f2e1df82bc83230fec25a8544827b06b412e813d03211f0618f82af06b60c3a3dcc2050a89179605680df072e1a5c2f2469b827a064a18dc35100920c6c2a94683932a16244c946538242049400380ce8c8300fc188452f8d42188c341422f839a26e210dc3ff0d3505f62c4852a80d701ac10d89f880d70a04145817d0ca6010c297812300d6049c3e887d90f8211643208435045e03c42ab85ed0b221072329c1230a5e0a2c140818113f226640bb81270fa21f6432085570f8208bc21a806b08b204943dc8287083a1a2c2f080ef015602b43e787d50fca074a320c1270502125409f8a050aba1f7a297c06b13f2049c092852f0f92001401f80410c8226644d5898502ee0c5c0338069005a27a444282cb0186188432989ec8f930c541884641807e01044cc8087135514be4fc821b05160a040be852e8c7b03c447e80968a5f01ac31e89990072190429787451a011cc600b88cc8c8318f44cc80390c821cc444286250ea216e2320c751007226ac03388948c7b049c090812300860c7401f89e900b20a4c00685ab0f7a26ac03388b08b5727a424d849f0c8202ce17e80b28a5f01ac22c824b13f2266401c852f135604142fd85930c7a1cc42d581688e630104093812112e518f6219855d083914be4cc803900d627e403381690c3e1abc26e855d105a28120fcc12702460a04145882a810316242b887b480d701ac0fc8080843705cc4ef41f993f213c44b489f4822f08141ff863c810315b4090848d04f228140408195022e15742ad886c822f218442d4081824227e45028495050204fc035882912f621ac42f84350abe08bc43a80810436048409387cb03521cc408b8271036603c402380490d8902060928121100a07e410288570a5e21ca035c1210502127c24a828b00d604fc50282c310ba21a42ae886e80d715b40358829105a27e40908127093e0a2c16187c90b0e048c27386b90d5e135c26c8315009205bc02f899880d720b42b6849f05160b0c196812702421f244178853010201aa417c58713f2061c19684e90d721abc26b8315061520b62b7856a90530484091849f051620a4161882e90530484091882d105225c4418855d0ad628124b9c18700f525c64fc84f113ea0a0424a813f12d215b2035c06b135525be144856a92db1b742a3452f891a09e4297827a92d70a2c13c819292d3123413c84a504f5259e24f828b058523be2ce820507fe23bc2a244c98992358a4b1c281051605f2353c3250022229c18884a1055d111e1dc86a6847f111c11f495d852e0a4c65f468380761a0a275c18d09d5256e1f7845b090506d60da80a4927f0e8c1d2822a8a1f05cc287493b86220d6418942ad801e0ab2303c54f080e031c13a80e48b07160c303432980220ca2499c32506190686243848903411b2e1ac86cb070e24cc1c248a587320ac2433c38d06e521960068d0e8bdf0a4c2f748438d42210635e8862907b0a5c69c482b82fa017a412c00700b5208e0bc812a9033049c0918281051622923fec121024a24ec43280b710451fde0908125127e219c05b88248feb0b0c26647f3931a0b4452047ed8936049c24f8125005600cc00782fa8f87049c09087bd867601f22dec035007626ac01c899905020a2c0be85bc8c8327b416789848b7b049c090812300be0c0c03e450f8c82070a21fc2cf016508ee0908125014e08ea11ac00104b102ce24d812702461254092895b1332003405987c30f7a26e405680ab0fe61fb41d7850f0a2213fc3fa87f7040a0ffc11a843f01e227a44c289df0be2258c4e0814f0a8d094e2328253020902ce4dc895b13d2277c415812502461ff41438281016602c40e8881881670a7c32785bd016607244f2482b92ba00140038999001a20ac00a89849057277c143812102460a04145812512c620ac4198153107a04f40668843016e074409188410392274a41ec123024220ac4ef8287024e0a0403d883d00ce26c40e881c910812596124827092c702b4055860c92bb27a44adc0111331252e16982cd1315060e1af894a82ff05fc13f818281930c94064426184c211c429b827a92b3010419d830e92af10140cd495587760dc24a9c363036125461ae828c8227099c23c8112929f111409f4651859e19424a6c13f0a31252e0d78075014125061328940926f119c49b494989e2136a4a3caa7128b32941678c9a92871124115494188ea09ea014c411005124e62158386926f100c301425f86460b8411540cb84be032c239811487230e4414f493586ce) (ReplayFast.packedGroup 6 0x1eea3ffc0bb017a1ffa40ac8eb0fc601a442647e9824e049440a87e9002a21fa51dc49b093e12bc51d4825824e048c0048824947712a417f413b837e04ea4a5c48d04f212b413d4661824e0484330484f807626aa3e3c94b131e0b3c51d4661909e19843f3806d0f8d198609381210cc133fe20b8c4f842e01aa4a7c22100d507a60f485449257084c21b439f846624ac205838281ff03fc4a7839f027d2fae10e8c0097d31004225822a886310c45f3c5530b2610725f2c36f08350e7e1cf8384943328640b44441888211ac1154b3992362ce20d8c35d03612f7e6b0842c97bb103c0cd4bdb8a32144c207821104652ebe1d083828d971b2c1884b39880224c2553c4410802119c11549b193620ac2522c93b1aee0c4a51fc9370646172418949b1856624dc1c2494385620abc2008942934b0c9415749698526238a458c03b12d116b601b85ac90db00fc57546e986b628fa339c2950b71179621c85e48b6b0a5c2da464f808221b2061c00f018500be006802e85cf0b9c301463186ce1ba2150c6790c9e0a820b1c1630c6230bc4d88c2507722e3c1c683710ce6341c0048aa7057d18c60b189b1184a2e3c00484a5167230a20b1ca451716058c5c684ad173a26c45c984a9175e2e5a0b1c9b117260a4c4588b97094a2e741dc89a51a62058c3184bb185f2038259cc38d16712ebe166800905262ebc2514a4d9a46076c526812a975f220432c891512312e1e0ef869f0b76347467d816502752ce616686bf8d7e2a9e196863694ab11c44994a5183760b0a527c3b906e129360a38144949700e457b4a4988e2057a437c9ad10de26c652289b0944b099c13d4637871a18dc1874867871a0cec4ac863786260c5420b86368b5b16b469946378c6e219a4ecc5e101e126c60968b988b5f077c10e85ae9113183c2e6812f13b2070a437c12d13ed1a3e13c84950502089443746098b9a08740e144e78c1204aa096c29309ce04b41b68a09095e12ac12c84a3182635243268a250d1d04b609684e7184d04b6522812c90d3001c4d8460b8c162752273c12d1112139a1c5c60f0cf904b65c7812d095e12ac1498b8d14922e72096c1a309ce12bc253838b171a2e6c5cb812d10d1292669882590b7635240b281e4825b052c096463183161a8434f85d70c4633ec69181670c6204ea355c4f10d55139e2738b8b148b0e34434c00910d128fe248848906c210b4186482d852620b42eb486d8f860cec43689588d1f2d043478c2e947b145c28a85790751139e2738a2a94671a7c0f38cfb10a928ae2538c089453096c13d44e789ce301a510c5190a26084449544e99256145a273c0a700120a4c27885d704b21a8468b8d490d7a12bc25584e7144228942748c2f18261a3c5a044e997d22f945f58b390b12063c2744a2580120cec4ac8313062a0df414e82cb0591288600484f10956139c1498a209447062c0f24a21981e281c60881e31145139e497831508560c4c19682c706fe0e242734a1f83be344a50ecbd9014e30fa4bdc1cd18f125a60a5897a91130724149896890570a4c4154841842e071230ac889031e210430a4a1b82ee2c1a2d4c2d30b5128666a884da8d5305cc0b445838b061aa250ac22b003a0e7c1bf4a11829e27524bdc5ad11210c6e21e831a8f930a4c18b80371a8116060b98692897b12f4214842312f5146e1498d40897b0c4c4bb831085430a843e48372825b0e2414985d70d5e160469184f1120a12f4096829b0a7a071c26b856f0a3516be0c585ae82fb078c0be4a0f8526272a505cbe7014e3262504cc27014e2f52503cc07014e2f424ebc9d704b1280e62780a717bd27fe61a80a717ad19fe175867e93f7312c0538bda93ef31340538bdc83472e540538b8682a328540a88a190346120a4f9c03915dd27be0bb816a934f00e40b88d108c23269c0a586111a462752471c0390b7520ae0b8831711c506e60dc882a8ddf177437749e7836e358a4aac38f12a9278e18b86d893bb18bc0e149db976235e40b98cac932f00244cb831293b3058c001488983be34ca356c88913a912fe278814d0d5a12fa4ebc60f13ab072409649d3859a196c32782bb122a1b624e8c39b06fd267621583151339143e0e4850e939700ec2dd467d839219f24dec4290681269e0a589a69363026401549ad816a02a24d3c1df02712696004800310eb196c33c88fc87170e2c0e5887493470a5425148e389461a842eb864d0b0a348c471829c8c13182426d4881852a22023f7c1e30fdd2676189832d11050e461678390932f00244cb48af989a190c544464b915e192a4cdc14b029e2a7a245c48b0ad5265e04c899108da01f24c8c0091321238e47184da932b0eec15f46d7852e0eec68544e78542192432586bb0b0a139c36b84d69323026468a807d04c7098c088498b871e18e24bec401075125ee01f887304560cd41874979836e06f402e4977867221ca306c2d3029e183202cc123024e01624bac401075d137609784dd0c1316143044971859a223e149888e92d3175c691867c90e70c844394931862624ec498495b8922125c1d748e788da043a305c8e70c1524ce13281949247111407e482d9a2e20b248fc3b90c71246e2208449062123f615f868d865a1a3418946bf8d7e0a7a477c42b125e1b2e3658312919b0a4c46688969163052c14988b1119b)) (q (ReplayFast.packedGroup 6 0x16602c8123024e0c744cc803900d622ac4f640bb801e1bb203dc93908560024189406b894e04841408279044201ac066807b0936123405d842b07cd02ee145807b050e049402c8127018612bc0ad80ba82430164246827900f605ec3e18123024e0c74066828703e2049406181d30516065c25789ab13c2062451387e311e22664043868281770a1c13c80cd03ea1234145827b0326259c2538143024202ec2708140824309e4246827b03a604843fb84e111d9048613c848d04f604840c0884d09c221620c0c49b050e08cc0e981250172066440d880b096e291a0a1c1d3024204940a1881d0ff905060e98121024a05040f740bb83a6048409287f7017a02ec403414383a6048409287fd017a02ec401414183a6048409287fe80f709e4256848d093e0a2c0c9822f056a01ec1a0814080f7049c090804100f5050614582790326033414381ed03a626ac4f089e50316077c0a040cf800e050a059c00706f60aca02cc059047606044f48315093e1254195803f03d626142d484a713e9016611d818113d2258c1498315019a126c246849f092a0cac021803f03d6016400380b30f8e0ae40678d4113020e241c6829113190ae600389e90526060418a80cd093612344e28d4107120e3451c8291870612941f4423b847600e44cc423b806a258c02181eb00b216ac3e1884e83f300fc19541ef90a202dc40b418193d207bc0fc81810476240c1c487c913f108ee0f781f9006e0a4c1438281051609e414880030cf208ec4dc838d06e108ee0e983bd07762804117c4ab13d907be0fc818103a60a1c140828b04f226ac02087c3125a00e449789ed082e07bc14841f983f226620f7c3bb0b6906061408279044606044f2806b0b7a049c09181ef133227a402f82931a3506061408279044627940f789e900860a04145818113f20c5c0bb88ce83df087450241eb801a20620e9c0cd139d066640f80b9127902ce021849b093e0044059415590fa1f3400b88088283049c0908814819f126c24f82b5019d02be41a87fb015e20da066c0cd13c9033e17e843e819b0334067823b13d9034e0e4860a819b033c0538121050209e409280cd03b6034c3178141129d050e154838482830a542de85b881a707044ef81c9137101be03785d1026d033e4f8814301a6050443c82b5052a126c1438281093e125414580cf02c60eac0e984a51ac605541c781cd124e27d427889f882ab125424d83ab000e127c4e182b105960bfc4e387ed028e24144e440cf90f2034c0908125019a1a3c067853703b60ec40a08295092a05542de86e082ab16d42dc84170c5e21040354143828227f2069c14110f20ad424d848d0242125409283e50ca6034c0ed87c50756055419689f102c606645298a3507720ac416582b90cae18b469e81c519fe050a0ccc9f1092a126c1d58199038a197c10b89c300d60c0c1594199850209e431786771a02050a0aac9f110f20ad40928121093612341f280d30f8a00240ed81410626105c0a186790b9a070411789fc82870dd41b983b914a60e3c4e6414190f21b640a081250242050c06983b1019a055429884ad000e00240938199005600b40a382bd03d6196c5098d49112204dc4b989b283d70af43388657054618b469e851706ea071c20b8c4f038506662528007056a126c24f89f105fe19b41584155800e002416582b113e20e241b88679052a000c44985bd122d050e0a08121024a050c004880c828705040f586d9050e049c14581250286003c015802d05ea05520a1c9670282049c090814300f607ac4b5414382821294143814103d60a2c0ad849b10f20ad424f82ff091a09e40cc8341104a21e40a1897f05a226d20a1c8790fe6127c15a848d06820a2c13c814103d6066436c828703d60a2c0ad849b056a127c17f85330a72194c158838910420adc0a182d10fd2063c50b4143850e0a2c0ad898f130e063c43f869d120d050636c8879056a126c24681270242127c145812507ca07bc32980d30f8a002425481411296050c3f68d6300f628ec15883890cc21fcc332899312fe0ee4410c3311125199616889f48cc3127c15a848d0682126c1f28661136626dc1dc866512be137c4b046d98d1e21e415a86d910421f12412c661135e25fc4da814d113e21f4271889a90430484092868f0db20334406c539019d1b6643c82b50db212a425281ef89361234143812104f204941f281ef01a51b6624d8879000e0ad42468287024e048424f812505f600b4410880d07ca08cc0698a3d03b6071c0e0862b0c5e341c326883302c6290452186d913c60c5441289a0906728bc3718a36901b0ad40938007024a127c24d82fb005a208424a83a9050e048c14589f1095a058c0ad89c314622624506814d10662034056889c90f327b425589ed13e2340c0b18009050e049c0908281051609e409284af03de034c68489cd138626fc06181e113020b1c253807d138e056c0cc89a9029a063c43c4d09852e0ec40038d09058a0ac41c483710cf2173468581c3042e01ac2de80029a1707244ef4d0982c627a23e2c49b091a048409287c49a0727c40908125019e0ec4681828104f20882681c06b082e16f42da4d01882e253a347c48d0d1d28b60c48896904334043e38a2c9037207c40d851f1041289e0ef81e7144d34063e38a3105a22622475c01b0032) (q (ReplayFast.packedGroup 6 0x8f412188350b3a046c13e856f01c602242fc855107f60fc41ff88b7117e203c1b08437017a22e2044c343092222d4125859d023604140448d570aa60fec1f888b7117e050c1b488bb00d21f3a044c8b504960414081834301c60e242ce8743045a03c4077803700ce16e440786cd04360ffc06c866101121b743e7836b06d2230c45b84b50a16151a071c59d023608b445e83f70aa6120c6ab810101de019c055408d848208e411e88b50496090c41a859d023608b413f80e3117e0a0408c85ed1aae17e42c8810500ca01a43e780a300260f0c45e83f7011a154c4078347004a22da1e1c241047208f445a827905be2304238832f9192157c20e4281847a090407188bf048620d421c8281080222f208cc23d0482038c45f8239116a092c12188350b3a046c13e822d01de046445e80ab07ee10dc03380b501621a0c3e74119847a090407188bf05be11c408c40e3848208e411e88b50496090c41a859d023609f4116827f07e20cbc2fd85f90202355c1e180f11052154402188b706960d241a287cf118622e405280e3089a05721e1c27f04fa08f41208243106a08e445a824b065e17f42d083f104e610e421a88bd11820a04243840d0812203c45b80b9056e0f1428e851f119215940bd4281848208f41218835086a2304217828102490cbe1f8859d02360414081806500d202d405c87cf101e028c0118013004a21dc45b84bb068e0adc16d82eb0afe10e437988bc8503090411e846b02332324120823d04fe060a07cc12508a202d407c88490496040c2fe85d30b421bdc11388bb02320db41eb80a7117e0e1c1f883c30502147c464422788a211d4234846f1192230445f855f0a3e163208cc12508a2046421a88c1050223240c1c4df027b0b0c4614119820617ec6ab85f90b3a046c07883a9023215441fd83ff116e203c15180e91172009402487ce82330d1c1a288b7054622e207cc59d08a2046c085846d08f211dc23988c1119222ec45f8435049a157c1f8851f169a317c2c684ab0dee312419785c681ef143411340bd816a090411c823d116a092c08185fb1aae04042fc8497068612441218835023608b421e80f100921f3c1b5836906be230c45b88bb0b3e20a42a888bf07f60ff4462880f0a1a19941ee83aa816308b42fd8d5701e2010c08085f9048208f40588389015609f413f80bd01d2009445b83f501ee120c2cf88c306d6126c2268575065503de120823d04fe0d0c1a683531172230c071c44d0fc2018c19540bd892e104c2088407014a231445b88bf0046167443b8829040622ec07b8183033a22a2033c8b50496046413e822d04fe040c08280b500ca039407185a7086e125c1f58411118a22fc45b859d017a22cc03387cf0046028443b8043040612ec07885f1036617844e08271105215140ce88bb0a3a147c45489411191019e2ce8065116a092c08c822d00ce0d5445485531aae03c404480f9040604f443b468f869a154c6ab80f10086012405087ce893702ac05888b90bf617e46ab80f10086029401282ad116e0d3414d83f513d61542055c0ab101e02b445e40ab816202ac4084495892a126a341c119069601a423185c08cf311e4088467188920d84092466d8892124c1518361024a0f4c4be406b86ca01aa332c413042a089a292c5250b19198608e83ff0b8d14b6296847104f511061ab84408cbf194c63b817715fd194e0b98171164115d61c482cb0d21106621985750dde1062317c18d16c918761cc81248c1734fc13c820a8b07053c2c186428c070a5430e86e2817f079c1df80be8c031fbc3fc45d186b604922e4cba1029a2e9a2dec14b14e116d613e8275044116ae4a282d105a6325a2d4c38308ce0e1229cc1711129126e24d8aea8a6f2ea40bb8ad88a670874608453188460c4225ec4bd0392073c65844bd9792072c5d9449b808605dc24d41bd837a0b0a250cc2b093f087462e449b981612560b8817315f1123622a8345086110fe0de8d6284db067c4b241fd87d6125c08e83b103fa02ac05688c1117a22dc46184530816167c2418555118a17846c289c10b2a081425a80f10322010c21f80dd077e0b6a0fec3eb092e07f4009826d11c212342cf80a3014a010c30d845f08b6212c03988da84db004c1f58497023a114c4dd86010906010c2f080a5093a1cc43e841fd87d6047424a845303fa120c136807683fb17846c2849d01be07f445a449587d623040fe8076888306a404a443f823a004c052843f0882123421a8453092a16742a98d5701de02ac45b80170f9d125646b80170fb9123646980170fb1110622088d506ae1f4a220c01706a61f6a21fc8d1002e1f5a1f3c44f048635ba1b9c37315262a6c0e68a6e86e70dcc55581cf14e50dce0e581c914f901661d08058863b314410e8c2680b301641c14137826e0afe6a382be80b301644d842e780b2250a16fc05917d10ae602c8b3885230164522428b80b224c2143c0590d950a0602c844084f30164553425f80b228fa11dc05905cd08be02c8a148457016425e41f180b223ba0f7c05910e507ae02c897683a7016449f41b580b21a9a0ccc059126d060602c825e803b016400e415b80b2180a0a1c0590b91050602c84a0824f01646bb412580b208aa090c31f0242048e002830e82430b7c18f82ae819b016402082c9154e0c4a035c0550369) (ReplayFast.packedGroup 6 0x8f4120827f0117167c2ce88c3118a13046b14077890e11441208239047a22d413e83f507f60fbc45e88c5117e03dc23384710a3a2304464855f0b190186116827f0bc20404078835100860194050404f88a2046c236847908ee11cc46088c9117622fc2af8599049a0d1c41483ef0b8e17d42f086f7043e03c429280390382013c2e58628808b08f41208239116a090c41a8451004a22dc08d827d06aa0114030880f07fa01dc424846d08f22304464855f0b322f9a03bc48708a21214125807700d222ec093846f119222fc2cc80b9114101de08285ff0bf217142a8826f012901861218241047a20d411c88b5004a22dc13e804506aa114408d827f00ee212403380610bfe02c42e288c50882025446181a5099221da03bc48708a211b423c8473018a230446488bf1166157c2cc824d07de18fc292406186aa121c2288485023601a403388bb0bf2049c23788c9117e16641f78550808b121c013c013002e03a440740258486090411e8835047209f41168025004e1f3c030807701de03c402180491172011400980e902ba02aa022c22d047a090411c88b5048620d408d8025004e1f3c030812500ee03c4022808b08a209fc04688c908f2212412581050bfe1714047408d845a08f41208239116a090c41a811b004a009c3e78061024a01dc0788045009222e404584510b32024423684690332212445d88bf04a602341a585ff0bf223142a885c507da0fcc22088bd101e230c28684c710ad0246116823d048208e445a8243106a046c01280270f9e0184092807701e2011404584511182157c20e8241047a09fc34585db011f110409e408b824a11443a1808b011e2124236847908e6230446488bf049a157c20e868b0bba17d437b821f0a4a198a047c12508a2092c03488bb0286049c23488bf119223042cc855f083a1a2c2c885dd0202154437b8103076e163203bc8b5024a11442f686f10bf2164403b808f1092092c03481031176050c0938469117e2324460855f0b1a0ef420d408f88a211b423c832f118101de2f685910bf21bc42f088b5106a114408d83c5117e0d44424846d08f211dc46088c911761664126855f0b1a0d2c20d83b50905018611e8241004e1f3c0128243106a08b413f8273090e0fac207840308220a0446288bf101e081403b806500c2199c06f8043009217a445c85c50882230c6b182f1065501de07785f10bce036c2bb80b5022a2122030c23d04821044407840f118a08142ce8403117e090c41a828107d6046c11c88b5045a09fc0328061011e024407785f10366355c2f382710aa615dc124845b109222a403c88ba80c31044407801510ee0a0407985f30b8a024c461803d899613f2013c243048208f441a811b047222d4116827f0232203c01383eb081e100c14088c5117e1674102803d00260294051804301e617c40d985e10bce15dc424807100e622a445d824904da116c13888c3090606741a288771172132c3f0403d840a01da013c23d048204644078025048620d411c822d04fe049401e84f7014a0194009802710ee080406e80610155037641a807701de0fcc2f688bf0bf20f12030c241047a09fc01e80a5004e21dc0098025024a0464407827d00c203741d782a30baa22e414188c50b3a0ffc1b684510486090411e8835023609fc07e8d630aae109c46188c1069e1b9206ec23d04720804012812508a2090c1208835023622d413e822d04fe09cc27f857b0a1a0e84462832b0b3a03e41ff88b901ba12cc2a386dd0b8e0d3c09e40dd87fe1674100845105f6358c46184af069e069c25b81ed02a221840ee88b280c30804012812508a2090411e827f0752359c15185d509fe143445c8d63118a230c2ce84b707fe0d3c330896c807b0094092823d048204644078043007a004c013809910ee0804120823d045a090c41a8269117a09cc07885ed0be217e42c885e700c22124239810d117e02d41f980dc80c311441208239047a22d4125810301720f0c45f403d804a08f41208119048608e413e822d04fe028c030803d00ca049441a800b0c4e014417e81a111720f4c1e283a90bf6355c1134061804a049401e80650086114411e8241101e090c41a8239116a08b40038061067e22f405583f901e617b42f885f90b2e0f1445f81a105320e5c1ca84ff06de03f4460856508da2324424824d020906860d082fc878b114445a847310920d461258104867f19b424982a303430cfc0d0411984fa104408c40258486090411e8835047209f4116827f04e61214247844d0afa112c22288b9044e17c42f985e70b8a009408c8835117a203c1a880a5014600f4030801105fa0cec18643518026009c2f58876804b20d445c8025116a230402f87cf00922b9c2af8029832a2322012c0ab01d200a4009802510ee1f3c0248351034a025a113c0f101de012405587cf0233009407440b181b2090411e8089011a22ec11c88b50496090c41a811b045a17ec2e98d570dee03c40778227023222dc1408125089a112c45c88bd009202c43e7428188121044055411981b2090411e8243106a0404044859d023609fc1fd80e389060d4c09e40d9848208f4044808d1176090c41a843d086a22e418188c08113090411e8243106a09cc2448089087a10d445c88c106c60d6446188bb09be232405ec565032902261a182410472))))) (q (q (q (ReplayFast.packedGroup 6 0x20d445e84390686046c02f88c30b3e028a02fc085117a20d41b38363116e0ab445c805f0536012456e4045810a09cc116827d106a00a445e8439092e0d0c08d80ab01ca03a402288c306ce0d741b188b7055a22ec45c805f0536013c024899f11b10116055827d092e03a400980e5016a09cc1168029117a10e41a1811b0b3e011402488b906c20d6445b88bb009e15442bf85f90d020bac0338849018e22fc15b82d7071a0f02027c45b08c622fc0638848808b06a445e8439068618f2014c8bd07ea0fdc1f688b7118a22fc1ad83670a5a22ec03088c2804f009424b8241047a09f401388c306ce0d8c45b802907f60ff4462880f0a1a03dc1d688568053090c120823d106a009401388c306c622e421e836b0f9e01241a1822d13b219ac0148299063100a6116823d0482090c41a80250686009c461836b0f9e0d8c45c8049087a125c1b388b713b20d7445d84910236256c1d4850d118a1674241882908aa22fc1bb88c0804f009424b83430486090411e8835023609f42cf8029118210d4022836506c20d643e788b71176115402788bf07de0adc2aa8595004e0b5c16d8299096a256c28688c4809f090411e8029118200940228359117611541b088b7048620d421a859f092e12241a18491023609cc03b88c507f615442c884df119206542ab857b009d01de120823d004a01141ac88bb04e614b40304045848208f412188350052230421a8025068608b413988b9008a114c22a8459117e22ec424835f06b61f3c45b8049035203c448085f300ca17142a78097002e203a022c241047a22e412188350052230421a859f004a0d0c08d822d00ee23140448849008a1f3c024807901e2357c45f404584e608f41208243106a0094244859f0052230402288c902360da41af88b711760fec2468557032901e62cf811b009203c44808d5700ca154c30383ff101d01de120823d008a23240148025092e09f4139850d0a5a0a0c24b849107560ebc1c382ed00e7001c1574045848208e411e88b5048620d401488c1086a009424b849104fa09342af8457008a231428680f70a3a163437a8593009f106c1b683aa808b115c1208239047a22d42af824d048620d421a859f004a0d0c08d827d0112212402286f70b8e19841f8880f00ee22fa022c58d0a3e148426f84e1117e22cc45d88a900f2032a014c025092e12441218241047a20d402288c5005215ec2b288c900e622e421e804f117e0ddc1d5407386b2137c45d4029848208f4012802906b222ec2448273032a018626f88c88053090411e8045004a12242488243106a22e421e802906ee10b2014c241047a2314012848904e622fc014804f87e2167c01283430922090c120823d106a046c11c88b5049a024425a84df116e0d6c45d404584fa009424b80f70a1a12941414025847a0904121883504fe00942178439086a22f446080451192013c462840b024a11a40c188ba809f090411c823d008a23241218835004a10d44608439117a09e4240847b085e08b413f827301b22124236812508121034407813d116e22fc28f88b5049a12d408b81a9033e1f3c4548071032d0116120823d048620d40128435118209cc23580bc804b090411e8273008a01cc464804f048208f403988c9004a22dc03088c306a601141218835047208b413f8273091e022c2028413117e203c0fe856502f6152407e408b848208f404588bd07d601cc4648025116e01844618353008a02341218835023609cc46284b5012a120c2a885e10b22024c45f8195048208f42ab856517ca2302049c243048208f441a8239116a08b41398407101e02ac24e80930aca230204ac241047a01cc464804504e6065413d85651182114c22c88bf10920f44088409382f6147404a408f817a2302045c241047a01cc464804504e602f40454073848208f403088c3008a009445b8073024a024c20588c5096a023a049c04500e60494120823d004a22dc03088c306a602341218835045a02c446284b5012502c61f5811b080a104c45f80ab08ba028e24185e101dd01ce0468241047a009445b8243106a08e445a822d04fe11342258445117222f446083f500e5024e120823d004a22dc1fd8045011a090c41a8239116a08b413f8093024a113422288b900e62302049c241047a023c11c88b5049a009445b83fb00c2230c1a9808d048620d408d822d04fe123c04888bf080e203c055809308ca212449488b30a4202560ac86d51aae03ba049c2050236155410d861b0bce06a402180df0f9e004c052409188ba147c2e386f70dba16342a0855709fe03f2047c241047a009445b806111860d4c022844b05be049445f840d08ba147c430880e8117090411e8025116e01844618353008a090c41a8239045a09fc16f88bf081a07f44074077818e10da039c34d0236157c24684570d1e22ec24180650bc204041a880f11092012403987ce80c309fc161404f824a15f40ca4045848208f401288b7048620d411c88b5045a09fc02288b900c2022c0274061890e1214120823d04fa0fd41fd83ef07fa22f446288bf101e143407b828307c60f5407385d5074d013e1a6845102361a3c241806502020d44424846d08f22304464855f0861011611e8241047222d4121883508a2009445b811b045a09fc18a80450f9e013c424824b00c21be403b80e3011b) (ReplayFast.packedGroup 6 0xc5406380d90516129c16280050012032c13480e301260a5c0b68c4c812733945bf8b25157a0634049416d80020a5c25984f1051a1ec43ce87a709ca05b450c861f02ea1abc20c84d6865f0c5c233856c862f0c5c081831985260a5c61a41038646040a014c14b00510c5e18b830b0ace0cd42bc8124862f0a4c14b8423024a03bc61a404b83ae1d7a023c04b008e01243a4404b8e4e012c38f42fd88ce11bc18542ed8f021c0c024872481bf010406f42e7807a0492091c2ab05660d6c09142df85260a5c1e38c348337256422180d881470cec051831f03360b22138c6390d0e180a0cdc3cf0249045e0cd811704e2053c64642dd912e175c0b086de85b7110c19542d7862e192c14e423f884a08fa15bcc3d043a308a156c1e703ca1b9c295429b8c863322141c1250656119c185428180762cf2138c149022d09be0bb817315f9093e0e489a683ff07fc12741ad835a33e2136c82f0bdd07ee149888883d307ec0f442698b6a1bca133c407033d098e1b2819e84ab015427c425386ca027a128c4f109660c5418f8949051a1ad43a985b883832a5c5aa84f11602027c04387070b7502760048d3f0192229c48d8409008b0cf4092402d805a28ac0038251140e302460384a50952303c5ff8c01180a300c5c581e7013a186430b86590c5a1f2c0e082cb0da60112128ca2b0012301460484a50952303c5ff83b910ea3524600809d83c22152016ca2b02c630246038163094a303c2548a07180a2ffc0168619144500b60b18a07094a303c2548bff02a22cf41df8007001219642d9801f0f96191405f832d05962a0406a8313006200b41be837b083e1094261809d082a0492126c39b04970f241bf424982c6300a123c03915e5090e121824711ba141c47242478a0a140c46f4243918e231428088bc82ab058c4fb401582aa23ac3f38015102509060c6818b16c108fe20f8124841b145428c840b041908b6568817116a9068610d82a309120682115c0390a71089e0538286815f00ec34940a1807e0282055c0ab015d018622d8060819b0cec066421f87421b02103c255040d086e2048670835311e4512405f8e961ca4034806d0dfa017c3a040e38dda002c016803f10f501f60038009010601f407181a91071085661481df1835084e202812481c70024071883a84030524446405380a60caa0c8c19102e205cc56a41fd83162d8a0f6c18b169d07761e68124834f069c65484c518cd06f60d38ca882bb05c40ae41b382e62c020d5c53702e205cc57141a986ca0aba08cc11906e5069e0d381c903962f020d3c97b174506962388a28823b047422d80b90b8104865d28bc5029e29da08ac115024217220cfc44308ce04920cec5f70f7e1edc03687ba8337045c557814b1539065e215830a83232b2c0bb8b5883070024188417b8f82074c159415f835a097434d415d911a33f404a415980761aa20a8c3bf03ce1f7a09ec99d125d049e03e826300fd0166004800500b104860a4814f175504660a784bc822f2a54637814d18c1015e02b87ca822b29e42de8a6e8223104c10a8232821b00e40b54107889a04fa082c36b0379039605580e482070c7c09240f997ba22940cd40a1914e269469f835b014103de14b85d681e7063c42140f187420e12077c335024103b616687ca81d301040f840e787a601761ce812480b7016c11f805c81cb145c49080ae81c70d6c1b4807c81bf0cdc18740dd8742033e15580cf0561036e224812481b3010448640cb800a0ac2063c03f045503160af846b08e20e0205ec46f05cd02c601f81f081470f8419c82c88143074c15184290621025e1c28383083e0f24092409583162212049c0870ad102460bc84dc811f196432682bb122a0a72046c42b0709022e1338678811315dc125845f0172178c2fc8102810b084c0a9407984a2118c083407784e609fc0cb40679ad606ac139819680bf06bc050404f83a6049419182aa808b07240e68c0c807b0e74360402983c21ab2013cb9317b230146208c250c22305a012c1bb0079008e120823d048609f41398835023600941a18497004e22f421c8029008a1f3c1b5836906be0d9446188b7117622e42cf829b00be02ac07280e9009e004c011857f10ee0bac25c82dc80bf090411e8025008a1f3c01388bd06d6230c2cf8273045a090c41a802908720d0c08d80a3048208f401280450f9e0d7c45d848904e601da022c027004a08f41208243106a08e445a827d045a09cc022805f08fe019c45b836106b60d9c45c88bb11860124230845b08aa06a446488bf118215942968925118a22cc0fd824701d9019e139822d04fa090c11e824104720094013804500be20d445e84390686019c07785f10be627042d180791186021445d83591172012414d8318810b0094244823d048209cc230845b08aa118c46488bf118221242b2852d019605ec46288b30a3a07ec0c84079845a090c120823d106a009c45e843904720094022827301de17c42cb827d00be00a41ae8363117622e423084550536232446083970aca13fc491406784e608b413e8243047a090411c8025004e011402f8489106a019403388bb00ef118422a808f1191019e1ac835d1172230c02488ff0a85018615b833280bf20d401488bd0872125c02f80e9101e01842cf89831186005c1b388b680c30d0c08d80a280bf)) (q (ReplayFast.packedGroup 6 0x1cfa05bc297052a02dc08082c718e504062378103080a04041928315008e057c163816f852e0a5458f8cd302f203ec27789e709ce1d1c25d875482bf10140238015052e0a5426682c7094a1bac66d8b1f19b229240bc85890eb1040614b8295058e335205bc7e5060a0c0c1434079852a05bc4f380fb19c233745de8cdf18ea15c40fa404783fe08b403c846f008e017405b83230606050c0674017852a05fc32f82430e8e1bf43868017157502de0ff822d00f211bc023805d016e100c0a1823f00790176200805c816f0aac0ff404780f207fc1ad83590556011c11683770571011e03c846f03fe08b41628015052a00fc020805906120c140dc803d028603f4155817f0cbe10043ab87490dfa049407a804706ba0b7c5904079845a07fc03c8497058a182c528832680f308b40ff830d063e067c0ce822d03fe0c3408183d708e611c4228831f033e0c8c1628015052a03f418b892b065209a403283350f461ccc38e8349040e0ccc0af866f0efe040405b8078866b0a5427084df065e1d8c397871717f2057c05b877884d300540ff822d058a0c3418f819f020611c418b8473064a0a5413487a309c20cbc3b18ce316fa019c268805e84d307fc11682c5052a081c033865f04d10cbe2ac84df0f350ca63da84df0f410c5e00a81ff061a0c8c07e822d020611c418f819f064a0c541628001052a29443ce87a70f5e1ec42ac8ce3164605dc2728a18861b07fc18b830d000a0abc11681ff004a11f41628326840f137c1034327852a05fc32f82ee862f07fc11682c5052a0ddc11f8d3f055605fc32f836705df1d2c134875285bf133c3a942c5858a0f4c1e38103066a0b0407382aa858b0f4c1e38103050703bc11f830a845b07fc0da817f052e06cc0b68297045a129c3a9828309e23132144c29701821d04132c18b0c5d06ce132817703650a0e14b8c4a84d3005426f84e30eb229543a04265964e05c464042638f121e0c26f878e84c3129c118815684bb00541498297198a0f6c5fa41ff83fe094e1498295186507fe0ff8293052e0f6461a41ff83fe0a4c61d41ff83fe00541498c3c845b06ec253828e840f138c3b741ff802a292400a8293056e075c2c4878e83ef036413187bc83eb073c26e41ad873a0ca207dc0fb0f5a1e4c25c873c81f703ec39c84b50e7503ee25d84b70f21038e3a98755096e1cd200ac04f002a03ec07183d307b210ac0d4c6e1034a1b1a071c0fb009e005418c80ef01c60494233819788e21b82071c04f01f60c6405181a901de077400a84a70806100420387e501c621141468297013e065c0d687910e321c1c00b8ac30a7e2b020cbc29719ce2dfc5928abd010e065a071c00f01c506b60d684f10a7e33b2051c0ef0082036419d89590c9e033423388a701461a9405241a9802a013c07d8319035203bc253828d0f5a07d4092846f08e21e7c26f87b283eb013c18c80ef002a03ec0d484a7051a1eb42018401080e0f3c3f280cb0e360a5c0fa8bfb052e002c5e2800f01ae2af20fac4f117fa002c5e3800f01ae2afa0eec3df03b906b667784f119d106a60778405024a0f7c2538956832f1c1428285010e0207dc38440fb809e108c07d85670ad612ac0d240fb809e123c063819b08460a5c149844f089a112c298830b12060cb416080cb19822dcc58c8177031a1a5431085cf119605fc023404f809e05b407d84210ace1134225890281f7013c00a86e1085605b205ac2ef0249013e0b6853508e2013c00380a706f20fa420182b10359013e23881f1011a0014200804f0123040c1ce81970ba20aba027c01505260a5c14a8cb3011a03a44ba895b08920d040cb402380460a2200ac0fb08e20a5c14a8535016a06a40508015163e02441f240158352028407d847101de0b1400a804e835303ec29a847105260a5c14a8cc11966129c25782c704f606a465f827704ca13c414788ad04821da205ac293052a10ac0ce8c330856067407d81ad07360ae40208113016a0a4c1ed8bd6816b03ec29a8471052602d41f484af0182098413d824104ea1d7439586f3016e1c3a0d6c42b05260a54046800903ea0c4a07dc293052a03ec0d681ff085602c401f86410ace15b4053837906260c9c1f3828b058e1014203824d176e32ec64b8bed0a2e078c10387130ef602b439141ff814206b607d8293052a10ac0ce81ad032e07d61638c32835b03ec215819d0ace15e42b684ff05260a54195836106ca0d8c49d800900820234288850d186612bc1ed8241018209a437f87690e1e1d6c3b0876b002e07fa0cec059043e097c06e40a1802202820bac4e50ed103ee07d816d852a0a5c61f409185260a5414b8cb319aa100c20284010556144c28b83150ade071c0488c7281f705b41e683cf080a100c24b8293052e129c1468015108e33046618cbf09e21ec43c887ad0a4212ec3be873b041203ec257879d03ea139412e876881f708241498297094e32fc66084f106762dcc0d6818d0ed1005616384a7079e101c20084050806121c24b84ff095e0b7c35280cb0a260aac07d8313002a029609380a5107209dc3f8401582fe0c540ab8001052e0304473825301260054116825117010056149818d033a1c843b580150eca08142f2416d862e1214244846f02da031c141416d862e0f84237846708a2122424284ff0aae0a5c197821705fa) (q (ReplayFast.packedGroup 6 0xa5c14a8c3f00260c0c1c3800102da006c00b833d08ea12140008303065a004c053805f0dc203f414a808100de12942568c2517b2310c6208615182d020614a8b4480df0a5462382951892310c0408c4480bf0e841bf4017802e006e0008252802f004c1818103002e00040b6401787320dfa000c30300260ce400080170302006c0814001895e017c19d8339052e0a4c18183150002040c6608b731916063c03780b88003017c19d8339052e0a4c181800116e6322c0c78293052e0c54660806f05260a5c05cc4a7197d01be2ab832d0966218c27889510d721e9c3b486af1266135c2ac87b080030cec19c830506b20c940c084a7000235143f2840d030a06e4061405f86760ce4182830306b2004c00b83250302040c257801b00be35142538001865a000414b895100f22dfc5928c93157a31fc0c78087029201ba03cc297013e055c03c8abf170232545938087029a1bea03cc001052e0704278899b0e75017e0098303002e0ce40c0810300360c8c25387e50956254420583a300be1b8413d806b84e6096c4b7405f852e33c46758cf511ee33ca00dc3990fca0e0200bc293060a0c0c00980170632006c113833b06720a4c1bf810f095e102c20684ab03e603043b3872b0ed61c3c3ae80b90a462fca00dc33b003312bc120401780260c0c19c8359024a11241bf831880270a4c00a8017187a005c00980bd052e0a4c035807906720c0c00c801b0b12032c66183cd03ba017c0f5844d019e15643d384f1094a32fa067c7570f5e1ea4270855f0eda08dc3c640cb85260f6461d407980d60a5c14980bd0032161c00d8017002a032c27782ef019e33142c48cc3079a20c40cf80790651033e00c80cb09be13843b1801b052602f427782ef002e00541e983c703de08dc15b87828197006400d80cb09ca1d2c375879c8197006c009831500022862035c297052602f400c80130036005c00a831506b20d8c25782ef106201ac12e8cc5191e0f6466880cb09b61e7435884e519f60792065c29309e2129c665406b86420d8c1ac80190b0e006c06582ef00d6137c270855b0f0608dc3b140cb86420d8c1ac801900361ebc3a9879d0ab61e2411b8174817b005c12940798ab20cbc3d3406b86521eba02fc3630dd6067c0928751089a15643ab403386c20bea00cc019002a14d4524401980361d6400c86eb0f61006600a801705260a5400c8cbd00361d6441887b500661eac2ae80130ae232e4277800102d61884367805f00cf13c465a405f802e0a4c14a80470762129465d85270a7a13342898361089207e415c4033802a006c3ac88310f6a004c00b8293052a006465e85730ae20a5c65980470e7e0c0c0cc83770f461e543d2834909720fd416a867f07250066023873f002e0ec414980190606066425787a30f2a12e425384ab12ba332464683db09c60ab45f74019802a006c3ac88310f6a166c023873f0026005c1498297052a03643d5825508661c2c08f835700be0b0418287950572006425c87a505b20fd432e82eb0d2e15fc1c984590ae21ccc55a86070065017e06c8293062600fc03384af04821dba009c293002a005c6678297052a32dc66083d9199a1624524801b0eb21bac3d880470e7e0f4c1e381ef00be004c03587950582193c3d18067040d01ae1498295097213cc1a986c90bb20b6202fc01b052e0a4c00b8295196e005466083d91492333c66685890eb2011c39f83d3078e07bc58e8ab100d61c2c043801916ea193c3ca401b852e0a4c00b807902e631b400d8017052601e41e9805e80f30a5c149801b002e33041e983c703de2c740b88c7080bf0f1c0f7826e8037005c1498295196e05cc6354017852a0c9418f801700360b8c32f831f002e006c1718015052a312418f801700360b8c000829500be1adc2df816b043a3092031c2951885017e18f80170806040c03182a3033211cc191814300360b8c17a8325062a0a541c2807d064e13bc31884db00be2dea031c31f002e006c171816c80370a5c14a801b187e005c191840302060c9400d82a3054a011c00a83d500c603e407e828d03aa0a540bf865f0486038c66f40639442041c13e823d09d1006e162828d002e100c081847105820a5c00a81d7063a098a00bc325002e1124200812508e209e400a8079003601e40318295052e335458f817719a600040bf825080f3005c154844900c610040928473062a011c14b80e7095e07741468079030a044407d8b2519ca05fc0fb8177051101e6146840101ce02f403c809f016f01f43764079852e011c3de809302fe06cc39a874709721d4a031c4a7064a005c2248401024a11c413c8015052e0a540318cdb19aa2c7c0bb817f0ea21d642ac855f0eae1d1411c813e80c711c422480150037037407e829502fe197c3a887570eb215646244017819602dc067823f080a1f94233809704ce0c941918017058a0c54023801501ea006c4188a2100f1006e14a865f052a1d2c39a874d0e8e1d54386871f068e080c25d801b015a0c0200bc2c50562001400b823f0515005e03187e5008e00542028407099a0414161827f050a03fc28981d9002d032e06584a702d9032e1918325062a04040cf80cb051504060238297052a10140808cd502de31ca080c407080a011c00a8297095e07740c28a49051a03ec6758abd18fe33a464985890292) (ReplayFast.packedGroup 6 0x8e034801985260a54619801900920004187800505650066024804f00020a54129803d00460064624402380460dfa00cc04f00020124129806100b6018c062803d008e03f40058295084a08fc1a083eb0566004407a817f0cbe1d043a4871f0eae1d640d880750b36162c00c831b0df9018e2d4809680c302cc0c1405b80920a4c14a8c3306b600041554049809e000414a8253073a0e8407e8063015a0184184835d06be016c07a817f0cbe00643a4871f0dfa0124590405b8022016a030c25300c602b4000806d00820184008809b00b501861298063015a01b4032834306ee013c1ce83a101fa03d4030836706d201ba030c001052a05fc32f87470e921c7c3a5874f0eae0fbc030843b0236116c2cd85a480df000414a80ab03ae1e043c682ed0f12133c590406d84a60e840278295015601b2031c0010616018c129839d0732011402783a100db002c14a81d5034e1dc43ad825700ee088a031c04f052a02aa023c3a10d86008e0a182aa80330004038801909a213543cb401980021e6426987ae8017002c02380628017006403681d5008e01bc0058001052a00f40d3802280db01bc023801900020e8403682aa804700043b98775099e134c0118776808b0cdc022407180021d5c16f874880df011c0b64053813a189a023c019000201540008959095e0a5c132402596ca29940a68b7e80170064000806f0016098400080190016009403981bb008e01bc14b829501160a3c03883110baa0d7423482ab010a054c0e980ad0412083c66b8ab718e62eec06881cf17ee035c388400b80de0064000800b000a0044007885300a60a9c03d807f00f200f40408143012501e614b829500f1020600c805306ce000401e812505e224d203dc01900f6014e0408019094e014a040c0190016003c0088853000a01bc04086b300ff061c14a807f0111020600c800101020aac005800f0022001c002806f036e13d404180ad050d020600c800b001e00444298005030e254403f818d0101002e00c8001055e0064005807b85c624d2005c00100320acc1b3806f052a022c005807a81170104044c18d03f9002e242801900020acc1b3806f052a24d431882c30baa09dc13f89790016020c1bd804f044a04fc32f808881070a5c14a8c9119aa2c7c55b8c7302f2052439a407b8812006414b8295024a0e7403cc18b192101be0008079000a01ba03cc01900020abc254893480e300941878005055d01be2548951061d0066037801905260a540c68b7080df0004149829512b230ca00cc293003101b6000803d0d86087c69f8403028608fc1b38326809f00040278067925e002449c403d883e00f202ac05507320b84155405581de0a0c11f833905cd014e077828c8067112430e401d803a0dfa00bc013046609f4108894c8027145c0378512800300cc000801300aa01ec00b829300ce014c15b81d705260a54396875f0f0601b400c8b7080a7019c01980010026015403d80170526075c15b811300a5019e02080330002020c01980010026015403d801700ce042c08481d705260adc3af878309ca06543c740678526022c0eb82b700a71d7c3c784e50f0500ce00b8293052a30cc000801300f201540098001052601c42128443060e12bc019807b002e08fc1f5806900ca129c1648d5b081e10441c180a7024e06bc21f806700a6064c15b81d7048a1c943c287830f0e1e2c38a87890e5a10e41a4859d023901c625780bc80cf01c443840338002004c00b8293052a00cc1648c328067015400b8293052a0d840618cb700aa0d84061801705260a54019823f05f2019c05c403392a6004c000805506c2030c03d8017052a0dfc05b80ab03ae112410d84090f060cac01984df007e12a43c780c108f23532061c4af05d208fc05ec0d9018102e64a980010026015400b80b780f60a4c15b81d70f11015600b8293052e0a5465984af191602dc16580b9198201540c380bd01b2129c4ae84bf155a026417487bd08da07ba05ec2970526005c14a8cb300aa01a625780c080ab02e401f8001062601541498017052e000405c8cc1016e0d8414a8cb3095e322c68c8b73031e1d8c37f80690e5611b411d895d051a13c43b440558526005c14b80b919820a5465984af191601540c5874102e631b205cc0b706c20a4c14b8017052a32cc05c8b7305b6036205cc293002e0a5c58c8295196612bc6458065031e3304060817702fe1d0205bc293052e005c14a8cb30002004c164407986c20b2200bc0010026005c03c82a3059102b61cc823e80f3005c0008013003601e4049c42506fd01e60098001002e0b24172801b063e0a5c253828d095e0c9418a809308da036403c40938026000400b82c9054a0b9419280b70026000400b82c905ca0c7c14b84a7051a12bc192831500f301e4049401b83020b2200bc013000205b41918325002e01ec00d805f03ae03f40bf80888157309410e8c4881130a543a887450eae1574624401b802600040b68323064a03d400b807b063e0c1c212823f0732075c00d80a70fca103c1798411014a239c0bf874f0e9a1c7c3a2870d0eaa1ca40568205011101be11e813e80370004009816d00f60c7c11f839906460c9407a8017175e248c00d81d7052a05fc0ea8745015608a45e1401b852a104c0bf81d5048606f43a14017852a0c9432f40018002)))) (q (q (ReplayFast.packedGroup 6 0x252031c025006607c40c48035085621745e880e3180101862158009000e24bc189804f06460dfc0a182b080a311bc1638340805b002409e802c806700940068c06806303e458c402781f22962012c02500a201040068131006210ac074892f062624ec06c833d00c2009c019832d014e001c252801d10be2bc4619803902f1009e0308051006210ac06c80e9014e0104189832d125e0c54012813100c6009c4418a4b024d018e09884a502de01dc093803915d1018602880310856036407480a700820c4c196892f062a0094006813103220c94035802709620184441824d02a500ce25880610066092c0814061830230da018c051001a00c461a8105014500c60128051008200340188af50322018461f80e115120674625814b13a6183c6a4800302c204aa030c065094e21bc625806102e900c60838b94804b0144020800d00c610ac074892f062624ec06c8007014e282419e8025184600cc0c64025984a0cb418a865111062a0c61484a5185e007400f802505f2195c0a380310bbe01d2051c05315e9018e0068c2680c3062c0308c4c80a306e402880b1014e018c0518b37165a077c08d40a3801a06e4028809900c602c4215803f125e0c94189832d062a029c0c4803b0146038c4ff40a3822a038c5ec4099807e12ac0c980c680c706e401f8051125e0c94058800d14122d046158c23025a309409e8c29094a05446174051801a2d1c01d8189017e188c0ac8c4c801b018c00680510132014c6014099801a2e2c0068099180a018c028816310ca2a04167803f035d026603180510322003400d84a70146300c6048a8105a6302c0a680c480a300340dd402b80220504064400d80c606d403181b700a2045c0c881c103962f5c1dd8099001a04d419689950caa196c0c586bd1a9204dc24c84ed03ca051c0ed8587187614ec01541c180c606dc028811703222e440e081cb81f62a120e0cbb1184630dc0dec14b01f9045e01f816310ca03845418a6d039207ec47a40e1859e0382028c063036e064402881311866129c051811700cd014603181b703220194021816300a203ec04141b7836e018a070c08f029203820dbc07b16862d2c0b1817304d6297c0a486991a5e2232031c1b715d600e424a806283770a0431a41b7892a06dc56b8aef0137072404d416182c222620dcc0f900f62b220dbc03900c5012e02586e0836300e456441af871a1afa0adc2e902b5069e4d1819f8cee19641dc88fc83370b3c047418f829a019a035c03f08560c4c24b848f031e066c035886a833b21945d880a8833700fc2158313090e125c24784a5031e09ec435402583ce0efc0124191807e06441878313085207ba0c8c03f067a01140f7853080a7004445387b900a504d64cb886481f3062c07c4127885624bc093831281e70cc4079405d8296208a027c31f089210ac02e8009009d025619886db0129017621580f11272065c02e4127862a0cb408ac51b10021faa028c4a700a1038630c888c80a3028c19d8959007e04c402886370229014618a848702c6343c0288d19024e061c1e782c90596247414e81db026a1922051c33b090e09ac17480e080370364214819b06762564051801a81bf0644095409d864a037c04e41998396026a0cac60f0541035e5bf817101ad0386070899081f7062c07d40c78856031c4358641090e012a0c9c42b03260c4c49d82c7067208ba0c9c3c713a1063e1cd854b06fe144c28b81430af60744142820f0fe9017e0ce805e831b1f9412f837e809709ec139825b0915007602583e9003906166078183895a2ffa0baca8902ea2d1a0c0cb910c2227fa0bcc9ff0cea30ea0bac86515e905be60b8c4701b62f62037c1e300dd05b60f181cb00dd047608e8b9281db30940768bd482bf19f45cf4157843a03d20a9cc5518522e5c4fd821501a904fe30780bc827305cc08fc8f90179022604489dc823b310c33e8c24823707240374113871a2e2a088c18b008f052c023410f816e348c47d4109831603d2000c00105b9041e000824e820b00044714101800222c207fc001145903ce00080f281fb00044eb40fb80021a1207cc001045503d60008d0481cf000448940e38002287a06ec0010b59036e0008a3281af000429740af800202ba06ac001121103460008580819f00044d340cb80021b12062c0011209030e00085288183000441f404d8002013205fc0010b6102f600082588173000435140b78002175a05ac0010d4102b600084a2813f000434f40038002000a04dc0010c09025e0008d1e8127000468e408b84022a2a044c0010b7102160008d2081072d14543886515e502065418b4110ca2bba036c1e100d901fe1dc827080f700044e540798772191203bc001170d01d606a80be80e30004323839080df0004474406d8002222a034c0011145019e000882680c70004443406185a612fa02dc2f3016901560c6800111e5013e19583a107320a44370404b86b2036a024c4670425011e0008896804b0afc09c4023843a2f8a00cc2f30089005600085ba80170e8c69f4001802a0a5414b8c3f000225640008019046212bc0608019002a002c14b84a7036a03bc0ab809f0e6e1bfc0128023010e2c2c0a68b2480472a7c55e814b152d006614b8293186a0056000801912b2008c00a80668047000400c80550046002c14982b70095) (ReplayFast.packedGroup 6 0x58c61c809382e602f42df8167030e024a081c103013a020a084c38b0179040e081810515dd040e081806d01c22b5c2878af8820701b407ac0b71a460282079c00b18e503c64478971128d024e05b8a4d0125033665680cd1955038610e80db8072036a041c4af010502ae0e780ce810712b404140a198ba057c6184083895202840368065015602dc6918c41188630cc4158643010502ae31382470ca602d431180ab02d5028607884a90142002c05b8d2301e6219407040f398962bd4626882b186903c625480a1001602ec05b8d2301c322bc62540a1801612a4050886501c202dc69180ef98ae30bc5468a11173903960728ab1158a048c53d40e5877201e433d8cc681430284254800b01c2316c62b8afb105630ea070c041034d02fe01c80be814302ec31384a902fe002c02080a1067a0cdc0d38c5b016e348c05a858502e6043c09781c70232074c28b8519124215bc1f384d901ca13c45e540db82e2047a06ac3bb01721b5c69e868c819b160c55240c98242043c5e340b394ea2ef43218bbe814b32ac64c8cad13c62c42050c04106260c3c221842d08da0104244833d107501f6020886680e70cec02c81b500f9016e039806d001a0382027c04f00e601b404780a1014a016a050c00d18c5016e253800d1522016c05040a580da006c03940a198c220b4632408f895e01b2043c00b00523012039cc0100da30445f584af17fe062c2558d27181d01b60058c0480b72e841c68c6080b30b9435280ef019901561df817c807f001c1d086d100be00f43f280c70606109402d80a4805b10140094011814e0e840788baf007a031c21283cb0249002e008800b00aa00b401f400b8022002c02a8c0100b20db46088a070b5e060a02ccc1117d603440268c0e80ab002c0088c0302c6301a026c3bf02050066167808e8023006401f8011009a01640368beb18020a0402a81ed01e901b6608800d17fd01660748c0118222fac5ff818b0236349c60484a5181d0136026804f85020052026c0e9095a30445408c0f17d60b3c447804d0712105c1c2403f8016300a010c01500762d42008c011003309ac09b40118016301c6018a8100220ee400c8bff181e046c2528c08803300441dc81310309004616782bd0cae34f408983708017002c605400f87460e940e9804508520c4a005c02109520044600802100b2003c050800b1a7e03241c483a505960064056883d0cb2105c488820a8033013c02288a6801f12b460380ad016a196433b86bd007e04b40208b03160e0ee448f867b06ea0e2452b8417001e0062033c21d00d9016602c83a11a7e019c05e85bf18220e8469f821d15d601b601c89ee80230044605404f990601545aa403f817a16fc01f8b57160605dc34a403f89e204ac59e40118022300401082b5009e049c606803f0432301c5c580b90b1e34f409881cd01aa262c1c7844712aa0ecc28484ad03d2286c043404f82823002008cc0b004212a4008403f817a16fc04b8ad903560432008cc01009e00fc192892f002201b404f86bb00e6087402a8097165d01ce6428b5f09e204aa036cc8700aa2d6a008c011064a1bb40598073035a34fc10584090089013e6008b8b009e01840368533012d013e01080db01ba10ac046804f073a0bf425681a881b701b404b821d015a04b4584406d960a321c01c817700d9006615982b106260c8c00c406780c207c2010cbff004200346084021828600846008067064a00440648d3f0da20b2c1c484a50269019e10e818b01b62baa010c00d182230040a18c0b043a062c010810900ce0c9469f83a501d5019e10e80bd0b7e12540b34021843a003415a80210082019c19280110192002c36886e905fd036e01c80f480cf062c03381570072036a010c18b00422d5c53082d1097d00860c583311a9e03cc31280211531050e0a18bfe82130a040844143980200340a0cc0d1822087404b8b8a827b182405e4137820a2baa09acc070cd2303a096c0390ce504ae19884ea824f00fc192801100a6229c18887b91379021e3ea80c1015e105c18a892d16b9008632c80210576232c165808701922c0a091c2cd071a223a08dc18f1501023e04780ac822f05cc0d98627170104565078acc81c70e3456b40bf82e205aa036c21d023d00a603680a707b600a4071833b12b20b2405f838281c701b41ed802906760364071895880db12ac03640db9606053452b406d80da2f54036811501b630ba08ac06d095e304a036c11517c212bc0368bd2822b12bc08b811b022a307c08dc0db03c601a461041178052010419d842b062504562d78c5e8207162430040e3859210940ad40e1895e2ffa06ec061127100a6014807b168100a603d8b3d00f603742558029094e02dc5c18d230296275459a4029894e2d240148b2c81bb12bc59f4055843a0152048c399012103461248a06809f0c9402740c7863e048a062c155187102fe20481a0807b0c8c01e40b180760342051c3890bdd02665868865154102565878865154502260e4808880eb052c000406b83920e34306406382920002019c1fb046900962b381a50ad5003601280330856003404c80b10c820c94031400d806610ac012800d01d203640308063980a00b4601400d804a00340318a0718022bac59e81df01b9018e019842b004a0e1c0f883b110da2cf40318c05092a)) (q (ReplayFast.packedGroup 6 0x19414c80fb008a020201dc10512162c4403a8b1315b60e3448f84a5162d00be024802f0076242a017c0490016014402180fb00ca02b448580750002051c0408c29150621a4017841105960bdc11f804c80a303bc024403b80762d02026c6590c9a0af4400829e807f01ec01f404b815a19dc1c68a4f009612941358a68809709ac533404980da308c00a89f300ea30a407d890f150501166138163184501061358a72807b007c1354039836a30d2016c6ed00e6042c5ef80d880430184022808c803300e45784005800a001c0f84017802e2d1a008c0110031007e014886e801f003c00c40138742017c063803d047e004c207804910090066010800b00f62d04256805100f6006401080b90c2602f4307804b005a12a400f826b014e01040508055166d006603d801916ee0084028801900f62de4025802d043a013459d80a704d6038456740518042006403d804b168610ac2548057001224bc189893b062a0144051837e80af02341c489711691013e0e481fa809701ec5a3807b005a012c0b1826b0952007a025c01900f62d0a022c39d085603740cb809080832e140848b34803300b4020801904d5010603d81b1002900fe0828acc806f00dc577402d80f6297c2548b49029e043c5a5402b874234fa012c21d027100860158025004100ae257802516d202c46534025895e01ec5a98b7b02122cca00fcb49159220ac5a5401d96d6058c5b340198012229c192802b0621005e01b8af4802312b400884ff001e00a40208017085603a449783131276029c00e4017801e00a400c801700d6007c6154017805200b400b4019801e00a400c806b016a00943118ca7094202fc58a826b0c4e2aa45da8071193900960078029003201ac00fc0bd0c1e05cc6bc8b8e8033003c0148017013612840424017801631f463b8c7b0b1208742b880b90b861582008c011001e00a40208019014e005c215892f062624ec00ec33d003a123c0254017801e00640538029002e007c6164019801e00a400b8c2d18b2003c074810902062f3a00bc00b18f10046008800f005210ac0748041125e0c4c49d80a7067a00741cd837f004a10142bd851703a209d413d82210ad9004604780110952003c00b8019005b029c00fc029017a173407a821d0206070c0e48b89179a01345df401780820a1c20f801707120e6c022826c802f005c1c14019814e00a404f8d07185203b461740118022023a00bc02d002d004600780410952004415b802906da006405a80bd013e30f46aa85cd1a0e158c20b82870626029c196803f192e007c505403f8ff2024c5f8401180820e840da8011007a004c01f80170a9a0e7a00cccd11942040c666400f895e01fc0078ca3009e31a40418019195e02f430789da803312a465580ad0c9a001c0048cad013205cc0608315125a14c4214817b01d60292007c07f009e03cc03c84ad001e02ac00c81c9021201bc4fb4019834605b45cd400f810612a400780ab013a051c00c81a3172e015c1df84bb018500660048095003206444348411005d02ae5ce810919dd027604e810f1731027608480d303c627da007c007001202743e08095001e068c5ce87e50596015a03fc0ab009e01fc653806b010605cc0b18c97013a12b45878039016e02f409c810f0d5e16fc10b814702d2061c0a284a909f61aac652407f8156013c0b18009095a01fc0d38ca080ff12b4003807f185d02ae02780ab00da310c0848b928157020c03684ad015612a400480d5018a058c0b9810918762e5c2db811b018102ae256809d015602cc056867718b62e642238107165102ce0b980bd0212183c3448b9a8157001c00487c1001e12a425687e517b615bc00382b3062a0b2c00480ad0cb202ac62d85b71232105c48b40ab82e6032a04dc173033101ae0058c66809f013c079806b194632b40b984a9195613c404c80bb10ca32640558b10813332ac55282d1019901ae02780f300d601e666a8109177501ae02780f300f212a4020801910ca01ac04a8bc715c220ac5e24095839204240678b2680d733040848bb8803301ac0b98cc100322afa03cc04100ca351408b84a900d7026c064404f809e01b425684a900d601e46538ca5192e20ac086809480f3010403c809904d602b4078819b071a29ca055c2cd05ad026605b8d17013225c41c68adb13c62ed204cc969162501e66508c9b193a02b405e80b7077205cc08784f10cb2183c2df86af0cf604bc0a384d9154202640e3856f10ca216c0558187041a0512035c4a900da013c03580e3008201e413580b3021203f466e814f157101e632f8079177a2efc4158ade81c732dc0848bb680d712a4256806d009e01ac089407983920e340ca812e80d7038c135809f1a0e01e40728bcd158e01ac67b4079821201e2071c96901c62cac0848ae481c7038c48f4113895212b4036804f0106027c683811304d604640728ccc82370c5420b892c823302e469e809f0d9e02f43078173012604bc10b81bf02320a6c5594119877218ca089c0bd0c1e2e440e48109025e05c458e410d994a16ac2c140b3827e02ca055cbad161a02ac64f40ef93e6242a03cc09f1a0e29b45c880791739013e25680411a8a013c25480bd015a183c08e819f01dd020e257808301e6309c628821d01263132081c21d0125020e257806d0106058c08182b71846) (q (ReplayFast.packedGroup 5 0x16c00880070026016c00880bd0b7e173400a8003001200cc00581c4800700d40018018801b004c008805b001a087400780db002a004402d806314b90036008805b002e0524087800d18b9005e0068a8e8003004c02d801100f602f400a800101f616fc00b821d027a002c0344017801a004c02d8a6b00a629fc0278ab4801704a4005400d801a0042009c02700230044010805a801f05cc013821d004a01a405e80010b7e002e0998166801302f44858d4903f6059409d400780020052001c0031a8900161358003800a009c002807700050016002808700220082002c9ad000700240038003000a029c61a8155184e2e54603800d0a1e3142004c005014e000c0048c18800f002400280a700063064003801d001600140538003172a0424626400b800a029c003800301e5001e0028003014e06d400380170029000e00180090016304a003c0a7000e006c016400b801e06d4001800915da000c004800b001e307405e85bf02ee019c0578c2100362cfa001c003001600140538007001e003401684a70026016c59681bd1691004e005800f015a000c02d81b5094e039c57b81bd15ad000e0058005014e001c007800d005a06d425380f7017a348c00980370005004e02d8b6d159a01745b7400f802600240b18c148017003c004801f001600860148c128017002c007401f8026009c00f8b8b001a2e7c088821d172e036c56b890f01f629b200fc00b0026009c0068109093e009c0e4808901b6070c03a8af90c56314c67d890f0115004e01381631722300c08480c4801f00240108c17172600346028c430a1e3122004c005014e003a002c0a90012004c002836d1412008c0d18097140500265eb800902c6007c50e802b01522f8c006892f17a60c54254888113f500ae0688163034628240e4813c800b0014009c0130742023401580608043009c6444005800a06d40104029983a04245c6402780b603ec082802f004e00a40b1803104d601ec5314031805e0454013402f803a009c014816300b601f4082802f00822b6a014c05b004e007401480fb01f22a9401e8b10805f05244664027803a016c01381b5002a01d42538c36804f007402d8027020a00bc018818b094e011c58d4031820a016425380bd0c1e00c40a5810101bd00c603d8ad2805f04440178149017a000431d402f820a129c52d4027803a016c0148027007200a40188029094e016401780d7007500be0a5815d005d009e00e805b0052009c07d8aac804f007402d81b501f600a4013403b8052129c592402f81fe2b4200ecc250092002c017803b007e0a6403d80fb121600745b5807500962cc201dc03b0086) (ReplayFast.packedGroup 0 0x800500050006000800c8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20787 : (runProg 6 (evenMask 217) (s20787,get4 s20787 0) p20787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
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
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h21 h50 h51 h55 h57 h67 h74 h77 h82 h85 h89 h101 h115 h118 h119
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
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s20787 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4929,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1430 32),(R (R Z6342 u13 13) u77 77),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2269 112),(R (R (R (R Z7400 u13 13) u77 77) u82 82) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3465⟩,⟨⟨(R Z351 u67 67),Z5334,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1650 96),(R (R (R Z6779 u13 13) u77 77) u82 82),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2463 48),(R (R Z7547 u82 82) u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3716⟩,⟨⟨(R Z746 u13 13),Z5543,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1870,(R Z6952 u82 82),Z1870,Z1870⟩,Z2958,Z3999⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z5962 u74 74),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z2131 u97 97),(R Z7153 u118 118),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R Z3206 u118 118),Z4519⟩⟩,⟨⟨⟨Z182,Z5001,Z182,Z182⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z6448,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2327,(R (R Z7422 u13 13) u77 77),Z2327,Z2327⟩,Z3519⟩,⟨⟨Z403,Z5381,Z403,Z403⟩,⟨(R (R Z1737 u2 2) u50 50),(R Z6829 u89 89),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2487 112),(R Z7695 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3769⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5586,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u101 Z1954 101),(R Z7004 u118 118),(R u101 Z1954 101),(R u101 Z1954 101)⟩,Z3006,Z4135⟩,⟨⟨(R u32 Z1215 32),Z6074,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2170,(R (R Z7202 u74 74) u82 82),Z2170,Z2170⟩,(R u112 (R u96 Z3300 96) 112),Z4643⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5117,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u96 Z1560 96),Z6630,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),(R (R Z7455 u13 13) u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3618⟩,⟨⟨Z541,Z5438,Z541,Z541⟩,⟨Z1796,Z6866,Z1796,Z1796⟩,⟨(R u115 Z2659 115),(R Z7749 u118 118),(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3825⟩,⟨⟨(R u115 Z971 115),Z5702,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R Z2028 u119 119),(R (R (R Z7071 u13 13) u77 77) u89 89),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3073,Z4315⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6184 u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2211,(R Z7262 u74 74),Z2211,Z2211⟩,Z3331,Z4753⟩⟩,⟨⟨⟨Z298,Z5267,Z298,Z298⟩,⟨(R u96 Z1605 96),(R Z6734 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2409 48),(R Z7491 u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3656⟩,⟨⟨Z600,Z5499,Z600,Z600⟩,⟨Z1846,(R Z6910 u74 74),Z1846,Z1846⟩,⟨(R u55 Z2796 55),Z7786,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3866⟩,⟨⟨(R u21 Z1045 21),Z5778,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u112 Z2067 112),Z7097,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3127 u53 53) u57 57),Z4383⟩,⟨⟨Z1375,(R (R Z6298 u13 13) u77 77),Z1375,Z1375⟩,⟨Z2233,(R (R Z7305 u13 13) u77 77),Z2233,Z2233⟩,Z3428,Z4812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4938,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1444 96),(R (R Z6384 u82 82) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2279 112),(R (R (R Z7405 u13 13) u77 77) u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3491⟩,⟨⟨Z356,Z5352,Z356,Z356⟩,⟨(R u96 Z1654 96),(R (R Z6786 u13 13) u77 77),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2474 112),(R Z7579 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3739⟩,⟨⟨Z767,Z5563,Z767,Z767⟩,⟨(R u101 Z1912 101),(R Z6958 u82 82),(R u101 Z1912 101),(R u101 Z1912 101)⟩,(R (R Z2970 u50 50) u57 57),Z4043⟩,⟨⟨(R u21 Z1160 21),Z5990,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2136,(R (R Z7183 u74 74) u118 118),Z2136,Z2136⟩,(R u55 Z3222 55),Z4539⟩⟩,⟨⟨⟨Z187,Z5062,Z187,Z187⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z6528 u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u101 Z2335 101),(R (R (R Z7438 u13 13) u77 77) u89 89),(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3553⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z5418,(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨Z1756,(R (R Z6834 u89 89) u118 118),Z1756,Z1756⟩,⟨(R u115 (R u113 Z2605 113) 115),(R Z7702 u89 89),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3793⟩,⟨⟨Z894,Z5649,Z894,Z894⟩,⟨Z1968,(R Z7028 u118 118),Z1968,Z1968⟩,(R (R Z3023 u51 51) u57 57),Z4195⟩,⟨⟨(R u32 Z1221 32),(R Z6102 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2184 u74 74),(R (R (R Z7210 u74 74) u82 82) u118 118),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3317,Z4703⟩⟩,⟨⟨⟨Z262,Z5209,Z262,Z262⟩,⟨(R u32 Z1574 32),Z6668,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),(R (R Z7460 u13 13) u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3633⟩,⟨⟨Z548,Z5442,Z548,Z548⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z6886 u13 13) u77 77),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2672,Z7757,Z2672,Z2672⟩,Z3831⟩,⟨⟨Z992,Z5713,Z992,Z992⟩,⟨(R u48 Z2038 48),(R (R Z7076 u13 13) u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3081,Z4335⟩,⟨⟨Z1315,(R (R Z6214 u74 74) u118 118),Z1315,Z1315⟩,⟨Z2218,(R Z7280 u74 74),Z2218,Z2218⟩,Z3339,Z4780⟩⟩,⟨⟨⟨Z309,Z5303,Z309,Z309⟩,⟨(R u32 Z1629 32),Z6746,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2429 112),(R (R Z7515 u82 82) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3675⟩,⟨⟨(R Z617 u74 74),Z5521,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1853,(R (R Z6917 u13 13) u77 77),Z1853,Z1853⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z7821,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,Z3874⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5813,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u112 Z2074 112),(R Z7119 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z3153 u117 117) u121 121),Z4407⟩,⟨⟨Z1385,(R (R Z6310 u13 13) u77 77),Z1385,Z1385⟩,⟨Z2240,(R Z7351 u89 89),Z2240,Z2240⟩,Z3436,Z4818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4959,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1452 96),Z6416,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2286 112),(R (R (R Z7410 u13 13) u77 77) u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3498⟩,⟨⟨Z366,Z5362,Z366,Z366⟩,⟨(R u96 Z1658 96),(R Z6793 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2478 112),Z7598,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3759⟩,⟨⟨(R Z773 u77 77),Z5574,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R u101 (R Z1922 u97 97) 101) u117 117),(R Z6985 u89 89),(R (R u101 (R Z1922 u97 97) 101) u117 117),(R (R u101 (R Z1922 u97 97) 101) u117 117)⟩,Z2991,Z4071⟩,⟨⟨(R Z1195 u85 85),(R Z6012 u118 118),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2156,(R (R (R Z7192 u13 13) u74 74) u77 77),Z2156,Z2156⟩,Z3260,Z4575⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5071,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1532 32),Z6546,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2350 48),(R (R (R Z7443 u13 13) u77 77) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3561⟩,⟨⟨Z478,Z5429,Z478,Z478⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6843 u118 118),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R (R u115 Z2626 115) u119 119),(R Z7720 u89 89),(R (R u115 Z2626 115) u119 119),(R (R u115 Z2626 115) u119 119)⟩,Z3811⟩,⟨⟨Z936,Z5669,Z936,Z936⟩,⟨(R u55 Z1996 55),(R (R Z7042 u74 74) u89 89),(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R u115 Z3033 115),Z4247⟩,⟨⟨(R u96 Z1236 96),(R Z6126 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2189,(R (R Z7241 u74 74) u89 89),Z2189,Z2189⟩,Z3321,Z4719⟩⟩,⟨⟨⟨Z286,Z5229,Z286,Z286⟩,⟨(R u32 Z1578 32),(R Z6688 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2401,(R (R Z7473 u13 13) u77 77),Z2401,Z2401⟩,Z3642⟩,⟨⟨(R Z562 u67 67),Z5467,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1828,Z6894,Z1828,Z1828⟩,⟨Z2749,Z7768,Z2749,Z2749⟩,Z3854⟩,⟨⟨Z1014,Z5743,Z1014,Z1014⟩,⟨(R u48 Z2045 48),(R (R Z7084 u82 82) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3101,Z4351⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z6244,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2225,(R (R (R Z7293 u13 13) u77 77) u82 82),Z2225,Z2225⟩,Z3385,Z4802⟩⟩,⟨⟨⟨Z334,Z5309,Z334,Z334⟩,⟨(R u32 Z1642 32),(R Z6751 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2433 112),(R (R Z7526 u82 82) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3697⟩,⟨⟨(R Z695 u13 13),Z5531,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1858,(R (R Z6936 u13 13) u77 77),Z1858,Z1858⟩,⟨(R u55 Z2841 55),(R Z7826 u118 118),(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3880⟩,⟨⟨(R u21 Z1101 21),Z5859,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2107 u9 9) u57 57),Z7128,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3163,Z4427⟩,⟨⟨(R Z1409 u89 89),(R (R Z6322 u13 13) u77 77),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2248 48),(R Z7357 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3454,Z4860⟩⟩⟩,⟨⟨⟨⟨Z160,Z4981,Z160,Z160⟩,⟨(R u21 Z1477 21),Z6427,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R Z2316 u37 37),(R (R Z7416 u13 13) u77 77),(R Z2316 u37 37),(R Z2316 u37 37)⟩,Z3505⟩,⟨⟨Z380,Z5372,Z380,Z380⟩,⟨Z1712,(R Z6800 u82 82),Z1712,Z1712⟩,⟨(R u112 Z2482 112),(R Z7690 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3763⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5581,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1946 u37 37),Z6994,(R Z1946 u37 37),(R Z1946 u37 37)⟩,(R (R Z2997 u114 114) u121 121),Z4107⟩,⟨⟨(R Z1199 u119 119),(R (R Z6042 u13 13) u77 77),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2164,(R (R (R (R Z7197 u13 13) u74 74) u77 77) u118 118),Z2164,Z2164⟩,(R u48 (R u32 Z3274 32) 48),Z4615⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5101,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1549 96),Z6574,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z7448 u13 13) u77 77) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3614⟩,⟨⟨Z519,Z5434,Z519,Z519⟩,⟨(R Z1787 u3 3),(R Z6851 u118 118),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2647,Z7738,Z2647,Z2647⟩,Z3818⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5692,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u101 Z2014 101),(R Z7057 u89 89),(R u101 Z2014 101),(R u101 Z2014 101)⟩,(R u115 Z3045 115),Z4275⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z6174 u13 13) u74 74) u77 77),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2203,(R Z7250 u74 74),Z2203,Z2203⟩,Z3325,Z4736⟩⟩,⟨⟨⟨Z294,Z5257,Z294,Z294⟩,⟨(R u96 Z1601 96),Z6724,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7480 u13 13) u77 77) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3649⟩,⟨⟨Z568,Z5480,Z568,Z568⟩,⟨Z1841,(R (R Z6903 u74 74) u82 82),Z1841,Z1841⟩,⟨(R (R Z2756 u50 50) u53 53),Z7780,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3861⟩,⟨⟨(R Z1039 u82 82),Z5751,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u112 Z2058 112),(R (R Z7090 u82 82) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3108,Z4367⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R Z6276 u118 118),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2229,(R (R Z7298 u13 13) u77 77),Z2229,Z2229⟩,Z3395,Z4808⟩⟩,⟨⟨⟨Z346,Z5328,Z346,Z346⟩,⟨(R u96 Z1646 96),(R Z6758 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),(R Z7536 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3706⟩,⟨⟨(R Z721 u77 77),Z5538,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1864,(R (R (R Z6941 u13 13) u77 77) u118 118),Z1864,Z1864⟩,(R (R Z2888 u118 118) u119 119),Z3886⟩,⟨⟨Z1114,Z5871,Z1114,Z1114⟩,⟨Z2113,Z7136,Z2113,Z2113⟩,Z3190,Z4483⟩,⟨⟨(R u32 Z1419 32),(R (R (R Z6330 u13 13) u77 77) u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2255 48),Z7369,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3460,Z4900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4933,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1431 32),(R (R Z6344 u13 13) u77 77),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2273 112),(R (R (R Z7401 u13 13) u77 77) u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3467⟩,⟨⟨(R Z352 u67 67),Z5336,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1651 96),(R (R (R Z6782 u13 13) u77 77) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2471 48),(R Z7551 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3719⟩,⟨⟨(R Z747 u13 13),Z5547,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u101 Z1899 101),(R Z6953 u82 82),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2959,Z4007⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z5963 u74 74),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R (R Z2133 u97 97) u121 121),Z7161,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,(R Z3208 u118 118),Z4523⟩⟩,⟨⟨⟨Z184,Z5043,Z184,Z184⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6512 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u101 Z2329 101),(R (R (R Z7434 u13 13) u77 77) u89 89),(R u101 Z2329 101),(R u101 Z2329 101)⟩,Z3521⟩,⟨⟨Z404,Z5413,Z404,Z404⟩,⟨Z1749,(R Z6830 u89 89),Z1749,Z1749⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z7698 u89 89),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3771⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5597,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u101 Z1955 101),Z7008,(R u101 Z1955 101),(R u101 Z1955 101)⟩,Z3009,Z4143⟩,⟨⟨(R u32 Z1216 32),Z6080,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2176,(R (R Z7206 u74 74) u82 82),Z2176,Z2176⟩,(R u112 (R u96 Z3306 96) 112),Z4647⟩⟩,⟨⟨⟨Z247,Z5128,Z247,Z247⟩,⟨(R u96 Z1561 96),(R Z6634 u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z7456 u13 13) u77 77) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3619⟩,⟨⟨Z542,Z5439,Z542,Z542⟩,⟨(R u115 Z1797 115),Z6867,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u115 Z2663 115),Z7752,(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z3827⟩,⟨⟨(R u115 Z980 115),Z5704,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z2030,(R (R Z7072 u13 13) u77 77),Z2030,Z2030⟩,Z3075,Z4319⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6194 u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2212,(R Z7264 u74 74),Z2212,Z2212⟩,Z3333,Z4758⟩⟩,⟨⟨⟨Z299,Z5269,Z299,Z299⟩,⟨(R u96 Z1606 96),(R Z6737 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2410 48),(R Z7494 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3658⟩,⟨⟨(R Z612 u74 74),Z5505,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1847,(R (R Z6912 u74 74) u118 118),Z1847,Z1847⟩,⟨(R u55 Z2797 55),(R Z7790 u118 118),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3868⟩,⟨⟨(R u21 Z1050 21),Z5784,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u112 Z2070 112),Z7098,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z3131 u53 53) u57 57),Z4391⟩,⟨⟨Z1376,(R (R Z6300 u13 13) u77 77),Z1376,Z1376⟩,⟨Z2234,(R (R Z7306 u13 13) u77 77),Z2234,Z2234⟩,Z3432,Z4814⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z4940,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u96 Z1445 96),(R Z6408 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2280 112),(R (R (R (R Z7406 u13 13) u77 77) u82 82) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3493⟩,⟨⟨Z357,Z5353,Z357,Z357⟩,⟨(R u96 Z1655 96),(R (R (R Z6788 u13 13) u77 77) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2475 112),Z7590,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3741⟩,⟨⟨Z768,Z5564,Z768,Z768⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z6964,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,(R (R Z2971 u50 50) u57 57),Z4047⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z5994,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨Z2144,(R (R (R (R Z7188 u13 13) u74 74) u77 77) u82 82),Z2144,Z2144⟩,(R u55 Z3225 55),Z4543⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5063,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z6532 u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u101 Z2338 101),(R (R (R (R Z7439 u13 13) u77 77) u89 89) u118 118),(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3555⟩,⟨⟨Z471,Z5422,Z471,Z471⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6836 u89 89),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u115 (R u113 Z2615 113) 115),(R Z7712 u89 89),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,Z3794⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5659,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1976 u118 118),(R Z7029 u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R Z3025 u51 51) u57 57),Z4199⟩,⟨⟨(R u96 Z1229 96),(R (R Z6110 u13 13) u77 77),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2185 u74 74),(R Z7221 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3318,Z4707⟩⟩,⟨⟨⟨Z263,Z5217,Z263,Z263⟩,⟨(R u32 Z1575 32),Z6672,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),(R (R Z7468 u13 13) u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3635⟩,⟨⟨Z557,Z5453,Z557,Z557⟩,⟨Z1818,(R Z6887 u82 82),Z1818,Z1818⟩,⟨Z2673,Z7758,Z2673,Z2673⟩,Z3847⟩,⟨⟨Z993,Z5714,Z993,Z993⟩,⟨(R u48 Z2039 48),(R (R (R Z7077 u13 13) u77 77) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3092,Z4339⟩,⟨⟨Z1316,(R (R Z6216 u74 74) u118 118),Z1316,Z1316⟩,⟨Z2219,(R Z7281 u74 74),Z2219,Z2219⟩,Z3372,Z4782⟩⟩,⟨⟨⟨Z310,Z5305,Z310,Z310⟩,⟨(R u32 Z1633 32),Z6747,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2430 112),(R Z7522 u82 82),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3679⟩,⟨⟨Z671,Z5524,Z671,Z671⟩,⟨Z1854,(R (R (R Z6932 u13 13) u77 77) u82 82),Z1854,Z1854⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z7822,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,Z3875⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5816,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R u112 Z2076 112),(R Z7121 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3156 u117 117) u121 121),Z4411⟩,⟨⟨Z1406,(R (R Z6311 u13 13) u77 77),Z1406,Z1406⟩,⟨Z2242,(R Z7352 u89 89),Z2242,Z2242⟩,Z3439,Z4822⟩⟩⟩,⟨⟨⟨⟨Z141,Z4969,Z141,Z141⟩,⟨(R u96 Z1456 96),Z6422,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2287 112),(R (R (R Z7412 u13 13) u77 77) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3500⟩,⟨⟨Z377,Z5363,Z377,Z377⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6795 u82 82) u89 89),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2479 112),Z7612,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3760⟩,⟨⟨(R Z774 u77 77),Z5576,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R u101 (R Z1923 u97 97) 101) u117 117),(R Z6986 u89 89),(R (R u101 (R Z1923 u97 97) 101) u117 117),(R (R u101 (R Z1923 u97 97) 101) u117 117)⟩,(R (R Z2993 u114 114) u121 121),Z4075⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z6022,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2157,(R (R (R Z7193 u13 13) u74 74) u77 77),Z2157,Z2157⟩,(R Z3261 u119 119),Z4579⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5078,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1534 32),(R Z6552 u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2351 48),(R (R Z7444 u13 13) u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3579⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5431,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1763 u97 97) u114 114),Z6846,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2628,Z7734,Z2628,Z2628⟩,Z3813⟩,⟨⟨Z941,Z5671,Z941,Z941⟩,⟨(R Z1999 u37 37),(R Z7044 u74 74),(R Z1999 u37 37),(R Z1999 u37 37)⟩,(R u115 Z3034 115),Z4251⟩,⟨⟨(R u96 Z1238 96),Z6142,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2191,(R (R Z7242 u74 74) u89 89),Z2191,Z2191⟩,Z3322,Z4727⟩⟩,⟨⟨⟨Z288,Z5231,Z288,Z288⟩,⟨(R u32 Z1582 32),Z6702,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),(R (R (R Z7474 u13 13) u77 77) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3644⟩,⟨⟨(R Z563 u67 67),Z5468,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1834,Z6895,Z1834,Z1834⟩,⟨Z2750,Z7776,Z2750,Z2750⟩,Z3855⟩,⟨⟨(R Z1036 u82 82),Z5747,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u48 Z2047 48),(R Z7086 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3103,Z4355⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z6250 u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2226,(R (R Z7294 u13 13) u77 77),Z2226,Z2226⟩,Z3388,Z4803⟩⟩,⟨⟨⟨Z335,Z5310,Z335,Z335⟩,⟨(R u96 Z1643 96),(R (R Z6753 u74 74) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),(R Z7532 u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3699⟩,⟨⟨Z697,Z5533,Z697,Z697⟩,⟨Z1859,(R (R Z6937 u13 13) u77 77),Z1859,Z1859⟩,⟨Z2866,Z7831,Z2866,Z2866⟩,Z3881⟩,⟨⟨(R u21 Z1102 21),Z5865,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z2108 u9 9) u57 57),Z7130,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3166,Z4435⟩,⟨⟨(R Z1410 u89 89),(R (R Z6324 u13 13) u77 77),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2249 48),Z7360,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3455,Z4861⟩⟩⟩,⟨⟨⟨⟨Z161,Z4996,Z161,Z161⟩,⟨(R u21 Z1481 21),Z6428,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R Z2318 u13 13),(R (R Z7417 u13 13) u77 77),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3506⟩,⟨⟨Z383,Z5374,Z383,Z383⟩,⟨Z1723,(R Z6803 u82 82),Z1723,Z1723⟩,⟨(R u112 Z2483 112),(R Z7691 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3764⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5582,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1948 u37 37),Z6995,(R Z1948 u37 37),(R Z1948 u37 37)⟩,(R Z2998 u114 114),Z4111⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R Z6046 u82 82),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2165,(R (R (R Z7199 u13 13) u74 74) u77 77),Z2165,Z2165⟩,(R u48 (R u32 Z3280 32) 48),Z4631⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5104,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1556 96),Z6578,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),(R (R Z7451 u13 13) u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3615⟩,⟨⟨Z522,Z5435,Z522,Z522⟩,⟨(R (R Z1788 u3 3) u51 51),Z6853,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2648,Z7739,Z2648,Z2648⟩,Z3820⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5694,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u101 Z2016 101),Z7058,(R u101 Z2016 101),(R u101 Z2016 101)⟩,(R Z3048 u121 121),Z4299⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z6175 u13 13) u74 74) u77 77),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2204,(R Z7258 u74 74),Z2204,Z2204⟩,Z3326,Z4737⟩⟩,⟨⟨⟨Z295,Z5263,Z295,Z295⟩,⟨(R u96 Z1602 96),Z6725,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7481 u13 13) u77 77) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3651⟩,⟨⟨Z588,Z5483,Z588,Z588⟩,⟨Z1843,(R (R Z6906 u74 74) u89 89),Z1843,Z1843⟩,⟨(R (R Z2757 u50 50) u53 53),Z7781,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3862⟩,⟨⟨Z1040,Z5764,Z1040,Z1040⟩,⟨(R u112 Z2061 112),(R Z7092 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3109,Z4371⟩,⟨⟨Z1360,Z6288,Z1360,Z1360⟩,⟨Z2230,(R (R Z7301 u13 13) u77 77),Z2230,Z2230⟩,Z3399,Z4809⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5329,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1647 96),(R (R Z6759 u74 74) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2456 48),(R Z7537 u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3708⟩,⟨⟨(R Z723 u74 74),Z5539,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1865,(R (R Z6944 u13 13) u77 77),Z1865,Z1865⟩,(R (R Z2890 u118 118) u119 119),Z3987⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z5895 u13 13) u77 77),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2116,(R Z7140 u118 118),Z2116,Z2116⟩,Z3191,Z4487⟩,⟨⟨(R u32 Z1420 32),(R (R (R Z6332 u13 13) u77 77) u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2259 48),Z7377,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3462,Z4906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4935,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1432 32),(R (R Z6346 u13 13) u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2274 112),(R (R (R Z7402 u13 13) u77 77) u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3488⟩,⟨⟨Z353,Z5337,Z353,Z353⟩,⟨(R u96 Z1652 96),(R (R Z6783 u13 13) u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2472 112),(R Z7556 u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3733⟩,⟨⟨(R Z748 u13 13),Z5548,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u101 Z1901 101),(R Z6956 u82 82),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2962,Z4023⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R (R Z5970 u13 13) u77 77),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7165 u118 118),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,(R Z3210 u118 118),Z4527⟩⟩,⟨⟨⟨Z185,Z5046,Z185,Z185⟩,⟨(R (R Z1515 u77 77) u89 89),(R (R Z6516 u89 89) u118 118),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u101 Z2332 101),(R (R (R Z7435 u13 13) u77 77) u89 89),(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3524⟩,⟨⟨Z405,Z5414,Z405,Z405⟩,⟨Z1751,(R Z6832 u89 89),Z1751,Z1751⟩,⟨(R u115 (R u113 Z2603 113) 115),(R Z7699 u89 89),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,Z3773⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5624,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u101 Z1957 101),Z7016,(R u101 Z1957 101),(R u101 Z1957 101)⟩,Z3018,Z4147⟩,⟨⟨(R u32 Z1218 32),(R Z6084 u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2179,(R (R Z7208 u74 74) u82 82),Z2179,Z2179⟩,(R u112 (R u96 Z3309 96) 112),Z4671⟩⟩,⟨⟨⟨Z249,Z5137,Z249,Z249⟩,⟨Z1572,(R Z6656 u118 118),Z1572,Z1572⟩,⟨(R u112 Z2377 112),(R (R Z7458 u13 13) u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3620⟩,⟨⟨Z544,Z5440,Z544,Z544⟩,⟨(R u115 Z1799 115),(R Z6869 u118 118),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u115 Z2664 115),Z7753,(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z3828⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5706,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u48 Z2032 48),(R (R Z7073 u13 13) u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3077,Z4327⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6198 u74 74),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2214,(R Z7272 u74 74),Z2214,Z2214⟩,Z3335,Z4767⟩⟩,⟨⟨⟨Z300,Z5299,Z300,Z300⟩,⟨(R u96 Z1607 96),Z6741,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2411 48),(R Z7495 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3660⟩,⟨⟨(R Z614 u74 74),Z5506,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1848,(R Z6915 u74 74),Z1848,Z1848⟩,⟨(R u55 Z2807 55),(R Z7818 u118 118),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3869⟩,⟨⟨(R u21 Z1056 21),Z5785,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u112 Z2071 112),Z7100,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3134,Z4395⟩,⟨⟨Z1378,(R (R (R Z6306 u13 13) u77 77) u89 89),Z1378,Z1378⟩,⟨Z2236,(R Z7321 u89 89),Z2236,Z2236⟩,Z3433,Z4815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4942,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1446 96),Z6410,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2281 112),(R (R (R Z7408 u13 13) u77 77) u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3495⟩,⟨⟨Z359,Z5359,Z359,Z359⟩,⟨(R u96 Z1656 96),(R (R Z6791 u13 13) u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2476 112),Z7591,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3756⟩,⟨⟨(R Z771 u77 77),Z5565,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u101 (R Z1919 u97 97) 101),(R Z6982 u89 89),(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,Z2984,Z4063⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z6002,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z2145,(R (R (R Z7189 u13 13) u74 74) u77 77),Z2145,Z2145⟩,Z3234,Z4547⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5068,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1519,Z6534,Z1519,Z1519⟩,⟨(R Z2344 u77 77),(R (R (R Z7441 u13 13) u77 77) u89 89),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3559⟩,⟨⟨Z472,Z5423,Z472,Z472⟩,⟨(R Z1760 u97 97),Z6841,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R (R Z7713 u89 89) u118 118),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3800⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5660,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1977,(R (R (R Z7038 u13 13) u74 74) u77 77),Z1977,Z1977⟩,Z3031,Z4211⟩,⟨⟨(R u96 Z1232 96),(R (R Z6112 u13 13) u77 77),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2186 u74 74),(R (R Z7238 u74 74) u89 89),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3319,Z4711⟩⟩,⟨⟨⟨Z267,Z5223,Z267,Z267⟩,⟨(R u32 Z1576 32),(R Z6680 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2388 112),(R (R (R Z7469 u13 13) u77 77) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3639⟩,⟨⟨(R Z559 u67 67),Z5454,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1821,(R Z6890 u89 89),Z1821,Z1821⟩,⟨(R Z2680 u114 114),(R Z7761 u118 118),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3848⟩,⟨⟨Z999,Z5728,Z999,Z999⟩,⟨(R u48 Z2041 48),(R (R Z7081 u13 13) u77 77),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3094,Z4343⟩,⟨⟨Z1317,(R Z6226 u74 74),Z1317,Z1317⟩,⟨Z2223,(R (R Z7285 u74 74) u118 118),Z2223,Z2223⟩,Z3378,Z4785⟩⟩,⟨⟨⟨Z320,Z5306,Z320,Z320⟩,⟨(R u32 Z1638 32),(R (R (R Z6749 u13 13) u74 74) u77 77),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2431 112),(R Z7524 u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3684⟩,⟨⟨(R Z692 u13 13),Z5526,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨Z1856,(R (R Z6933 u13 13) u77 77),Z1856,Z1856⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R Z7824 u118 118),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,Z3877⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5834,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z2083,(R Z7122 u89 89),Z2083,Z2083⟩,(R (R Z3157 u117 117) u121 121),Z4415⟩,⟨⟨(R Z1407 u89 89),(R (R Z6314 u13 13) u77 77),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2243 48),Z7353,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3451,Z4828⟩⟩⟩,⟨⟨⟨⟨Z158,Z4971,Z158,Z158⟩,⟨(R u96 Z1458 96),Z6425,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2292,(R (R Z7413 u13 13) u77 77),Z2292,Z2292⟩,Z3501⟩,⟨⟨Z378,Z5369,Z378,Z378⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6796 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2480 112),(R Z7613 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3761⟩,⟨⟨Z775,Z5577,Z775,Z775⟩,⟨Z1924,(R (R Z6987 u89 89) u118 118),Z1924,Z1924⟩,(R (R Z2994 u114 114) u121 121),Z4079⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z6026,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2158,(R (R (R Z7195 u13 13) u74 74) u77 77),Z2158,Z2158⟩,(R Z3262 u119 119),Z4587⟩⟩,⟨⟨⟨Z194,Z5089,Z194,Z194⟩,⟨(R u32 Z1535 32),Z6558,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2352 48),(R (R Z7446 u13 13) u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3596⟩,⟨⟨Z512,Z5432,Z512,Z512⟩,⟨Z1765,Z6847,Z1765,Z1765⟩,⟨Z2645,Z7735,Z2645,Z2645⟩,Z3816⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5679,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u101 Z2004 101),(R Z7051 u74 74),(R u101 Z2004 101),(R u101 Z2004 101)⟩,(R u115 Z3042 115),Z4255⟩,⟨⟨(R u96 Z1241 96),Z6146,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2192,(R (R (R Z7243 u74 74) u89 89) u118 118),Z2192,Z2192⟩,Z3323,Z4731⟩⟩,⟨⟨⟨Z289,Z5254,Z289,Z289⟩,⟨(R u96 Z1599 96),Z6712,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),(R (R Z7476 u13 13) u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3645⟩,⟨⟨Z565,Z5469,Z565,Z565⟩,⟨Z1839,(R Z6896 u118 118),Z1839,Z1839⟩,⟨Z2754,(R Z7777 u118 118),Z2754,Z2754⟩,Z3859⟩,⟨⟨(R Z1037 u82 82),Z5748,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u48 Z2048 48),(R Z7088 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3104,Z4359⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z6252 u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2227,(R (R (R Z7296 u13 13) u77 77) u89 89),Z2227,Z2227⟩,Z3393,Z4806⟩⟩,⟨⟨⟨Z336,Z5312,Z336,Z336⟩,⟨(R u96 Z1644 96),(R Z6755 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),(R Z7533 u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3703⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5534,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨Z1860,(R (R Z6939 u13 13) u77 77),Z1860,Z1860⟩,⟨Z2885,Z7832,Z2885,Z2885⟩,Z3882⟩,⟨⟨(R u21 Z1104 21),Z5869,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z7132 u118 118),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3181,Z4455⟩,⟨⟨Z1411,(R (R Z6326 u13 13) u77 77),Z1411,Z1411⟩,⟨(R u48 Z2253 48),Z7361,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3456,Z4865⟩⟩⟩,⟨⟨⟨⟨Z180,Z4998,Z180,Z180⟩,⟨(R u21 Z1484 21),(R Z6432 u118 118),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R (R Z2319 u13 13) u37 37),(R (R (R Z7418 u13 13) u77 77) u118 118),(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,Z3515⟩,⟨⟨Z386,Z5375,Z386,Z386⟩,⟨(R (R Z1735 u2 2) u50 50),Z6808,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2484 112),(R (R Z7692 u89 89) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3765⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5583,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1950,(R Z6996 u118 118),Z1950,Z1950⟩,Z2999,Z4119⟩,⟨⟨(R u32 Z1206 32),(R Z6048 u82 82),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2167,(R (R (R Z7200 u13 13) u74 74) u77 77),Z2167,Z2167⟩,(R u48 (R u32 Z3283 32) 48),Z4635⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5105,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1558 96),Z6580,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2363 48),(R (R Z7452 u13 13) u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3616⟩,⟨⟨Z531,Z5436,Z531,Z531⟩,⟨(R (R Z1789 u3 3) u51 51),Z6863,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7740,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3821⟩,⟨⟨Z967,Z5695,Z967,Z967⟩,⟨(R u101 Z2018 101),(R (R (R Z7068 u13 13) u77 77) u82 82),(R u101 Z2018 101),(R u101 Z2018 101)⟩,Z3052,Z4303⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z6176 u13 13) u74 74) u77 77),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2205,(R Z7259 u74 74),Z2205,Z2205⟩,Z3327,Z4741⟩⟩,⟨⟨⟨Z296,Z5264,Z296,Z296⟩,⟨(R u96 Z1603 96),(R Z6726 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z7482 u13 13) u77 77) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3653⟩,⟨⟨Z590,Z5491,Z590,Z590⟩,⟨Z1844,(R Z6907 u74 74),Z1844,Z1844⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7782 u118 118),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3863⟩,⟨⟨(R Z1041 u82 82),Z5767,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u112 Z2064 112),(R Z7093 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3115,Z4375⟩,⟨⟨Z1369,Z6292,Z1369,Z1369⟩,⟨Z2231,(R (R (R Z7302 u13 13) u77 77) u118 118),Z2231,Z2231⟩,Z3420,Z4810⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5330,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1648 96),(R Z6761 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2457 48),(R Z7538 u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3710⟩,⟨⟨Z743,Z5540,Z743,Z743⟩,⟨Z1866,(R Z6949 u82 82),Z1866,Z1866⟩,(R Z2892 u118 118),Z3991⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5956,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2122,Z7144,Z2122,Z2122⟩,Z3194,Z4499⟩,⟨⟨(R u32 Z1425 32),(R (R Z6338 u13 13) u77 77),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2260 48),(R Z7378 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3463,Z4911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4936,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1440 96),(R (R Z6348 u13 13) u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2275 112),(R (R (R Z7404 u13 13) u77 77) u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3489⟩,⟨⟨Z354,Z5339,Z354,Z354⟩,⟨(R u96 Z1653 96),(R (R Z6784 u13 13) u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2473 112),(R Z7565 u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3735⟩,⟨⟨Z749,Z5562,Z749,Z749⟩,⟨(R u101 Z1906 101),(R Z6957 u82 82),(R u101 Z1906 101),(R u101 Z1906 101)⟩,Z2965,Z4035⟩,⟨⟨Z1148,Z5978,Z1148,Z1148⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R (R Z7173 u13 13) u74 74) u77 77),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3211,Z4531⟩⟩,⟨⟨⟨Z186,Z5053,Z186,Z186⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z6526 u89 89),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2333,(R (R (R Z7437 u13 13) u77 77) u89 89),Z2333,Z2333⟩,Z3525⟩,⟨⟨(R u65 Z447 65),Z5416,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1753,(R Z6833 u89 89),Z1753,Z1753⟩,⟨(R u115 (R u113 Z2604 113) 115),(R (R Z7700 u89 89) u118 118),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,Z3774⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5634,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u101 Z1959 101),(R Z7017 u118 118),(R u101 Z1959 101),(R u101 Z1959 101)⟩,(R (R Z3020 u51 51) u57 57),Z4155⟩,⟨⟨(R u32 Z1219 32),Z6100,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2183,(R (R Z7209 u74 74) u82 82),Z2183,Z2183⟩,(R u112 (R u96 Z3310 96) 112),Z4695⟩⟩,⟨⟨⟨Z261,Z5189,Z261,Z261⟩,⟨(R u32 Z1573 32),Z6666,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),(R (R Z7459 u13 13) u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3632⟩,⟨⟨Z545,Z5441,Z545,Z545⟩,⟨(R u115 Z1808 115),(R Z6876 u118 118),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨Z2671,(R Z7754 u118 118),Z2671,Z2671⟩,Z3830⟩,⟨⟨Z989,Z5707,Z989,Z989⟩,⟨(R u48 Z2035 48),(R (R Z7075 u13 13) u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3078,Z4331⟩,⟨⟨Z1307,(R Z6210 u74 74),Z1307,Z1307⟩,⟨Z2217,(R (R Z7273 u74 74) u118 118),Z2217,Z2217⟩,Z3337,Z4774⟩⟩,⟨⟨⟨Z308,Z5302,Z308,Z308⟩,⟨(R u96 Z1608 96),Z6742,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2428 112),(R (R Z7513 u82 82) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3672⟩,⟨⟨Z616,Z5508,Z616,Z616⟩,⟨Z1852,(R Z6916 u74 74),Z1852,Z1852⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z7820,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,Z3870⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5787,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u112 Z2073 112),(R Z7118 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3152 u117 117) u121 121),Z4399⟩,⟨⟨Z1380,(R (R (R Z6308 u13 13) u77 77) u89 89),Z1380,Z1380⟩,⟨Z2238,(R Z7343 u89 89),Z2238,Z2238⟩,Z3434,Z4816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4953,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1450 96),Z6412,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2285 112),(R (R (R Z7409 u13 13) u77 77) u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3496⟩,⟨⟨Z365,Z5360,Z365,Z365⟩,⟨(R u96 Z1657 96),(R (R Z6792 u13 13) u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2477 112),Z7596,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3758⟩,⟨⟨(R Z772 u77 77),Z5573,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R (R u101 (R Z1920 u97 97) 101) u117 117),(R Z6983 u89 89),(R (R u101 (R Z1920 u97 97) 101) u117 117),(R (R u101 (R Z1920 u97 97) 101) u117 117)⟩,Z2988,Z4067⟩,⟨⟨(R u55 Z1167 55),Z6006,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2146,(R (R (R (R Z7191 u13 13) u74 74) u77 77) u89 89),Z2146,Z2146⟩,(R Z3258 u119 119),Z4551⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5069,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1522 32),Z6542,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2348,(R (R (R Z7442 u13 13) u77 77) u89 89),Z2348,Z2348⟩,Z3560⟩,⟨⟨Z475,Z5427,Z475,Z475⟩,⟨(R (R Z1761 u97 97) u114 114),Z6842,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u115 (R u113 Z2617 113) 115),(R Z7715 u89 89),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,Z3810⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5668,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1984,(R (R Z7039 u74 74) u82 82),Z1984,Z1984⟩,Z3032,Z4223⟩,⟨⟨(R u96 Z1235 96),Z6118,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2188 u74 74),(R (R Z7239 u74 74) u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3320,Z4715⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5225,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1577 32),(R Z6684 u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2390 112),(R (R Z7471 u13 13) u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3641⟩,⟨⟨(R Z560 u67 67),Z5455,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1822,Z6891,Z1822,Z1822⟩,⟨Z2748,(R Z7762 u118 118),Z2748,Z2748⟩,Z3852⟩,⟨⟨Z1005,Z5731,Z1005,Z1005⟩,⟨(R u48 Z2044 48),(R Z7082 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3099,Z4347⟩,⟨⟨Z1327,(R (R Z6234 u13 13) u77 77),Z1327,Z1327⟩,⟨Z2224,(R Z7291 u74 74),Z2224,Z2224⟩,Z3384,Z4800⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5308,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1640 32),(R (R Z6750 u74 74) u82 82),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2432 112),(R Z7525 u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3688⟩,⟨⟨(R Z694 u13 13),Z5529,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1857,(R (R (R Z6935 u13 13) u77 77) u89 89),Z1857,Z1857⟩,⟨Z2840,(R Z7825 u118 118),Z2840,Z2840⟩,Z3878⟩,⟨⟨Z1095,Z5849,Z1095,Z1095⟩,⟨Z2084,(R (R Z7123 u89 89) u118 118),Z2084,Z2084⟩,Z3158,Z4419⟩,⟨⟨(R Z1408 u89 89),(R (R Z6316 u13 13) u77 77),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2247 48),Z7356,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3452,Z4848⟩⟩⟩,⟨⟨⟨⟨Z159,Z4973,Z159,Z159⟩,⟨Z1466,Z6426,Z1466,Z1466⟩,⟨Z2295,(R (R Z7414 u13 13) u77 77),Z2295,Z2295⟩,Z3503⟩,⟨⟨Z379,Z5370,Z379,Z379⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6799 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2481 112),(R Z7688 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3762⟩,⟨⟨Z777,Z5580,Z777,Z777⟩,⟨Z1943,(R Z6990 u89 89),Z1943,Z1943⟩,(R (R Z2996 u114 114) u121 121),Z4091⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z6040,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2162,(R (R (R Z7196 u13 13) u74 74) u77 77),Z2162,Z2162⟩,Z3264,Z4607⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5095,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1547 96),Z6562,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2360 48),(R (R Z7447 u13 13) u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3613⟩,⟨⟨Z518,Z5433,Z518,Z518⟩,⟨Z1770,Z6849,Z1770,Z1770⟩,⟨Z2646,(R Z7736 u118 118),Z2646,Z2646⟩,Z3817⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5686,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u101 Z2007 101),(R (R Z7053 u13 13) u77 77),(R u101 Z2007 101),(R u101 Z2007 101)⟩,Z3044,Z4259⟩,⟨⟨(R u96 Z1242 96),Z6162,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2199,(R Z7248 u74 74),Z2199,Z2199⟩,Z3324,Z4734⟩⟩,⟨⟨⟨Z293,Z5256,Z293,Z293⟩,⟨(R u96 Z1600 96),(R Z6717 u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),(R (R Z7477 u13 13) u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3647⟩,⟨⟨Z567,Z5470,Z567,Z567⟩,⟨Z1840,(R (R (R Z6902 u13 13) u74 74) u77 77),Z1840,Z1840⟩,⟨(R (R Z2755 u50 50) u53 53),Z7779,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3860⟩,⟨⟨(R Z1038 u82 82),Z5749,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u48 Z2050 48),(R Z7089 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3105,Z4363⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z6272,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2228,(R (R Z7297 u13 13) u77 77),Z2228,Z2228⟩,Z3394,Z4807⟩⟩,⟨⟨⟨Z340,Z5314,Z340,Z340⟩,⟨(R u96 Z1645 96),(R Z6757 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),(R (R Z7534 u82 82) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3704⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5537,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1863,(R (R Z6940 u13 13) u77 77),Z1863,Z1863⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z7835 u118 118),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z3885⟩,⟨⟨(R u21 Z1105 21),Z5870,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2110,Z7135,Z2110,Z2110⟩,Z3184,Z4463⟩,⟨⟨(R Z1412 u89 89),(R (R Z6328 u13 13) u77 77),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2254 48),Z7363,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3458,Z4866⟩⟩⟩,⟨⟨⟨⟨Z181,Z4999,Z181,Z181⟩,⟨(R Z1489 u13 13),Z6444,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u101 Z2326 101),(R (R Z7421 u13 13) u77 77),(R u101 Z2326 101),(R u101 Z2326 101)⟩,Z3517⟩,⟨⟨Z401,Z5378,Z401,Z401⟩,⟨(R (R Z1736 u2 2) u50 50),Z6811,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2485 112),(R Z7694 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3767⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5585,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u101 Z1951 101),Z7002,(R u101 Z1951 101),(R u101 Z1951 101)⟩,Z3005,Z4131⟩,⟨⟨(R u32 Z1210 32),Z6063,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2168,(R (R (R Z7201 u13 13) u74 74) u77 77),Z2168,Z2168⟩,(R u48 (R u32 Z3284 32) 48),Z4639⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5107,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u96 Z1559 96),(R Z6584 u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),(R (R Z7454 u13 13) u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3617⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5437,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6864 u118 118),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7748,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3823⟩,⟨⟨(R u115 Z969 115),Z5697,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z2021,(R (R Z7069 u13 13) u77 77),Z2021,Z2021⟩,Z3054,Z4311⟩,⟨⟨Z1255,(R Z6182 u74 74),Z1255,Z1255⟩,⟨Z2209,(R (R Z7260 u74 74) u118 118),Z2209,Z2209⟩,Z3328,Z4743⟩⟩,⟨⟨⟨Z297,Z5266,Z297,Z297⟩,⟨(R u96 Z1604 96),(R (R Z6733 u13 13) u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2408 48),(R (R Z7488 u13 13) u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3654⟩,⟨⟨Z591,Z5492,Z591,Z591⟩,⟨Z1845,(R Z6908 u74 74),Z1845,Z1845⟩,⟨(R u55 Z2795 55),Z7784,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3864⟩,⟨⟨(R u21 Z1044 21),Z5775,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u112 Z2065 112),(R Z7094 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3121,Z4379⟩,⟨⟨Z1374,(R (R (R Z6294 u13 13) u77 77) u82 82),Z1374,Z1374⟩,⟨Z2232,(R (R Z7304 u13 13) u77 77),Z2232,Z2232⟩,Z3427,Z4811⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5332,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1649 96),(R Z6763 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2459 48),(R Z7546 u82 82),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3712⟩,⟨⟨(R Z745 u13 13),Z5541,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1869,(R Z6950 u82 82),Z1869,Z1869⟩,Z2946,Z3995⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5958,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R (R Z2130 u97 97) u121 121),Z7152,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R Z3205 u118 118),Z4511⟩,⟨⟨(R u32 Z1426 32),(R (R Z6340 u13 13) u77 77),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2261 48),(R (R (R Z7398 u13 13) u77 77) u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3464,Z4923⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20787 ok20787)
