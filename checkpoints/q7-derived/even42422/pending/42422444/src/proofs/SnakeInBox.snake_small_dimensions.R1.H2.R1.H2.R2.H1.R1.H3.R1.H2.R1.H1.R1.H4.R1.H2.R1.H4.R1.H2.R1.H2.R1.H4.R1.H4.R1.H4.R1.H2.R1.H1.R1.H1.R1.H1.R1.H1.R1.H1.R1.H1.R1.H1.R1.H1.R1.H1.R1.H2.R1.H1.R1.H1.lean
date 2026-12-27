import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s26894 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1080959579020197934) (lf 286731) (lf 286731)) (node (lf 1482805) (lf 141303619682324) (lf 1482805) (lf 1482805)) (node (lf 5973286937) (lf 9076689875064563744782) (lf 5973286937) (lf 5973286937)) (node (lf 3490077) (lf 108857154650150) (lf 3490077) (lf 3490077))) (node (node (lf 1187857) (lf 16107724912) (lf 1187857) (lf 1187857)) (node (lf 138001528610971) (lf 1157562556744679498) (lf 138001528610971) (lf 138001528610971)) (node (lf 1621361843598065704) (lf 129749620391956) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3342667) (lf 129749620391986) (lf 3342667) (lf 3342667))) (node (node (lf 120407194837147) (lf 9297996768450533867548) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105505) (lf 129751499767816) (lf 2105505) (lf 2105505)) (node (lf 2023543) (lf 1107967979624742934) (lf 2023543) (lf 2023543)) (lf 3473791)) (node (node (lf 22542605918217) (lf 136353133035596) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040730827) (lf 1062926485121548300) (lf 16040730827) (lf 16040730827)) (node (lf 115457138711701987074490430) (lf 15838576676) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 756694358199435294))) (node (node (node (lf 110511187370117) (lf 1116991674574110772) (lf 110511187370117) (lf 110511187370117)) (node (lf 134153036562613) (lf 141303619682340) (lf 134153036562613) (lf 134153036562613)) (node (lf 122060489179290) (lf 9076861011850404134926) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326247) (lf 16509747250) (lf 3326247) (lf 3326247))) (node (node (lf 10403111059) (lf 1144034165206794330) (lf 10403111059) (lf 10403111059)) (node (lf 8389107741) (lf 74769206771720) (lf 8389107741) (lf 8389107741)) (node (lf 132507057823949) (lf 10066624534) (lf 132507057823949) (lf 132507057823949)) (node (lf 3490145) (lf 134148203888690) (lf 3490145) (lf 3490145))) (node (node (lf 103914386186381) (lf 7379508369780556333096) (lf 103914386186381) (lf 103914386186381)) (node (lf 179226167271490) (lf 8781541966586139164680) (lf 179226167271490) (lf 179226167271490)) (node (lf 2039929) (lf 909811792090546202) (lf 2039929) (lf 2039929)) (lf 10939924496)) (node (node (lf 59927477723173) (lf 9298276037806919712880) (lf 59927477723173) (lf 59927477723173)) (node (lf 999913480043151502) (lf 1125977980355641358) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2105599) (lf 129749620391972) (lf 2105599) (lf 2105599)) (lf 1116982328389730334))) (node (node (node (lf 42332338626571) (lf 900822190994817082) (lf 42332338626571) (lf 42332338626571)) (node (lf 135252279746710) (lf 13556596769) (lf 135252279746710) (lf 135252279746710)) (node (lf 14967070935) (lf 84666958954516) (lf 14967070935) (lf 14967070935)) (node (lf 3359031) (lf 134153707094086) (lf 3359031) (lf 3359031))) (node (node (lf 100615985504407) (lf 92368640737296) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309039) (lf 9076473698983914684424) (lf 4228309039) (lf 4228309039)) (node (lf 140203907735727) (lf 82470351716374) (lf 140203907735727) (lf 140203907735727)) (node (lf 3375473) (lf 137447141425220) (lf 3375473) (lf 3375473))) (node (node (lf 122606218076303) (lf 9371783753541599313964) (lf 122606218076303) (lf 122606218076303)) (node (lf 114362699792520) (lf 76968364245004) (lf 114362699792520) (lf 114362699792520)) (node (lf 69827243630683) (lf 84669375070234) (lf 69827243630683) (lf 69827243630683)) (lf 878300893584719896)) (node (node (lf 131403519221903) (lf 141296371826696) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432137) (lf 78069889286158) (lf 14027432137) (lf 14027432137)) (node (lf 3449251) (lf 6979993636) (lf 3449251) (lf 3449251)) (lf 13087604776))) (node (node (node (lf 112711552966797) (lf 1080973872671359048) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622839) (lf 141303619682354) (lf 16711622839) (lf 16711622839)) (node (lf 140752388227232) (lf 557076) (lf 140752388227232) (lf 140752388227232)) (node (lf 3195205) (lf 15838576744) (lf 3195205) (lf 3195205))) (node (node (lf 828750302635278472) (lf 7896017195049270280216) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516153) (lf 9127116808) (lf 516153) (lf 516153)) (node (lf 16846332147) (lf 82468875419670) (lf 16846332147) (lf 16846332147)) (node (lf 3449251) (lf 1107996566927065162) (lf 3449251) (lf 3449251))) (node (node (lf 1319057) (lf 138550545711156) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 909804095509151756) (lf 1679437) (lf 1679437)) (node (lf 68727732084845) (lf 1062934181703385114) (lf 68727732084845) (lf 68727732084845)) (lf 878294296783290396)) (node (node (lf 7583703081) (lf 9530515470) (lf 7583703081) (lf 7583703081)) (node (lf 65426781003799) (lf 78069889384462) (lf 65426781003799) (lf 65426781003799)) (node (lf 3490065) (lf 671782) (lf 3490065) (lf 3490065)) (lf 981879287706239020)))) (node (node (node (node (lf 1597573) (lf 819754099167117364) (lf 1597573) (lf 1597573)) (node (lf 29140480991253) (lf 10805788698) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232909905995) (lf 8781559984283183562766) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490079) (lf 135247849734182) (lf 3490079) (lf 3490079))) (node (node (lf 82209907429036952849072136) (lf 16913031292) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 137451571470490) (lf 1157555961956515948) (lf 137451571470490) (lf 137451571470490)) (node (lf 8255299691) (lf 1098987168514752532) (lf 8255299691) (lf 8255299691)) (node (lf 3195219) (lf 108857154650162) (lf 3195219) (lf 3195219))) (node (node (lf 120409073868947) (lf 138548935098396) (lf 120409073868947) (lf 120409073868947)) (node (lf 614467) (lf 137448081276936) (lf 614467) (lf 614467)) (node (lf 69826975031351) (lf 84665751076890) (lf 69826975031351) (lf 69826975031351)) (lf 131952334995523)) (node (node (lf 57728185999397) (lf 9150666036628746534988) (lf 57728185999397) (lf 57728185999397)) (node (lf 16040730767) (lf 1062926485121810444) (lf 16040730767) (lf 16040730767)) (node (lf 140204578824415) (lf 16778215460) (lf 140204578824415) (lf 140204578824415)) (lf 810737553727979550))) (node (node (node (lf 900803498022609028) (lf 900819991971561526) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 34638307680295) (lf 1056806) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241869901) (lf 10066509844) (lf 6241869901) (lf 6241869901)) (node (lf 3375405) (lf 671812) (lf 3375405) (lf 3375405))) (node (node (lf 151734483877909) (lf 1144046257687216240) (lf 151734483877909) (lf 151734483877909)) (node (lf 16980091067) (lf 74771354255368) (lf 16980091067) (lf 16980091067)) (node (lf 139104127393965) (lf 909809593067274262) (lf 139104127393965) (lf 139104127393965)) (node (lf 3195235) (lf 135247849914418) (lf 3195235) (lf 3195235))) (node (node (lf 103364831715468) (lf 9371783751342576058408) (lf 103364831715468) (lf 103364831715468)) (node (lf 44535120453701) (lf 1071931485487513608) (lf 44535120453701) (lf 44535120453701)) (node (lf 113643749955257345633878072) (lf 10335322138) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 981874338628845584)) (node (node (lf 130304812884109) (lf 630578723279699976) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071978770662473870) (lf 7453160223793056235534) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 3162371) (lf 137447141310500) (lf 3162371) (lf 3162371)) (lf 878296496611885096))) (node (node (node (lf 24740957921293) (lf 981886984287633466) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655849) (lf 671777) (lf 3825655849) (lf 3825655849)) (node (lf 1827031) (lf 2550431764) (lf 1827031) (lf 1827031)) (node (lf 3473723) (lf 13556842570) (lf 3473723) (lf 3473723))) (node (node (lf 819742003801809042) (lf 109960827043856) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8523341855) (lf 74769341120520) (lf 8523341855) (lf 8523341855)) (node (lf 62129856946281) (lf 108861718052886) (lf 62129856946281) (lf 62129856946281)) (node (lf 3506545) (lf 135247849914436) (lf 3506545) (lf 3506545))) (node (node (lf 8191075032088930599054) (lf 9298077842039919706156) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663051) (lf 82472767504396) (lf 1663051) (lf 1663051)) (node (lf 13946306041455445885018) (lf 909811792090791962) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 900809545872900120)) (node (node (lf 130853696299150) (lf 76974471299084) (lf 130853696299150) (lf 130853696299150)) (node (lf 16174948497) (lf 1107963581577871374) (lf 16174948497) (lf 16174948497)) (node (lf 3178761) (lf 135247849734180) (lf 3178761) (lf 3178761)) (lf 1116985077504344104))) (node (node (node (lf 918828892453732493) (lf 13691805772) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416524441) (lf 17247830084) (lf 12416524441) (lf 12416524441)) (node (lf 1876131) (lf 851988) (lf 1876131) (lf 1876131)) (node (lf 3342661) (lf 16778215528) (lf 3342661) (lf 3342661))) (node (node (lf 32437673631771) (lf 6346391615862070296604) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564849) (lf 909801896485896200) (lf 1564849) (lf 1564849)) (node (lf 68727597867061) (lf 1125982378402398230) (lf 68727597867061) (lf 68727597867061)) (node (lf 3187075) (lf 129749620686930) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 9298077849736501100602) (lf 417827) (lf 417827)) (node (lf 44535388872717) (lf 9395650572) (lf 44535388872717) (lf 44535388872717)) (node (lf 139105067245805) (lf 111055640772644) (lf 139105067245805) (lf 139105067245805)) (lf 819744752848519196)) (node (node (lf 11879702673) (lf 88520216166414) (lf 11879702673) (lf 11879702673)) (node (lf 135804653068487) (lf 1071934784022134798) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293461) (lf 16375513126) (lf 3293461) (lf 3293461)) (lf 1144008874291871788)))) (node (node (node (node (lf 9463472261) (lf 918833290969448500) (lf 9463472261) (lf 9463472261)) (node (lf 64325524299813) (lf 1318948) (lf 64325524299813) (lf 64325524299813)) (node (lf 67626072694811) (lf 1071934784022396942) (lf 67626072694811) (lf 67626072694811)) (node (lf 3260709) (lf 557106) (lf 3260709) (lf 3260709))) (node (node (lf 114908697059465) (lf 1080981569252753494) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094124077) (lf 630578717172793352) (lf 4094124077) (lf 4094124077)) (node (lf 68726792478797) (lf 6979993620) (lf 68726792478797) (lf 68726792478797)) (node (lf 3342675) (lf 111056177938482) (lf 3342675) (lf 3342675))) (node (node (lf 981886983818403986) (lf 6715425577628246376478) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1459208065542299714) (lf 1098953083654127624) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 140204444672215) (lf 84669374955546) (lf 140204444672215) (lf 140204444672215)) (lf 756694357259911184)) (node (node (lf 89464347826477860678565896) (lf 9372081008709192351820) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 16040845515) (lf 78067875872782) (lf 16040845515) (lf 16040845515)) (node (lf 9445881521099734106334) (lf 5503336484) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 900809546275553310))) (node (node (node (lf 1812045835) (lf 963870386754863158) (lf 1812045835) (lf 1812045835)) (node (lf 65424633258007) (lf 409633) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241755165) (lf 82468875190292) (lf 6241755165) (lf 6241755165)) (node (lf 3457327) (lf 16375513156) (lf 3457327) (lf 3457327))) (node (node (lf 30238650343447) (lf 7526956208386795044880) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992669) (lf 1107960283042840584) (lf 12684992669) (lf 12684992669)) (node (lf 1135039063399170220) (lf 1071939182068531222) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3342691) (lf 1126035154961088562) (lf 3342691) (lf 3342691))) (node (node (lf 86441664234464075638292494) (lf 9150485872852442087464) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 57729259986953) (lf 1107960283043528712) (lf 57729259986953) (lf 57729259986953)) (node (lf 140754200477880) (lf 10335617050) (lf 140754200477880) (lf 140754200477880)) (lf 1144003925214478352)) (node (node (lf 129754989961356) (lf 141296371269640) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436448785) (lf 78067876003854) (lf 5436448785) (lf 5436448785)) (node (lf 3227907) (lf 1098987168514752548) (lf 3227907) (lf 3227907)) (lf 819747502097350696))) (node (node (node (lf 9887797121271134789642) (lf 1135009371618508858) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3825639449) (lf 2105448) (lf 3825639449) (lf 3825639449)) (node (lf 1826975) (lf 311316) (lf 1826975) (lf 1826975)) (node (lf 3375425) (lf 135253487173706) (lf 3375425) (lf 3375425))) (node (node (lf 1253401) (lf 7526974227183351070744) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 891787497707962376) (lf 17114325179) (lf 17114325179)) (node (lf 132507192107217) (lf 129752439291926) (lf 132507192107217) (lf 132507192107217)) (node (lf 3309941) (lf 9076707920249398837318) (lf 3309941) (lf 3309941))) (node (node (lf 1318945) (lf 136351119769646) (lf 1318945) (lf 1318945)) (node (lf 58829979607051) (lf 76969169682444) (lf 58829979607051) (lf 58829979607051)) (node (lf 139105067032763) (lf 1071941381092048922) (lf 139105067032763) (lf 139105067032763)) (lf 963859940656201752)) (node (node (lf 3288719405) (lf 141296639967244) (lf 3288719405) (lf 3288719405)) (node (lf 1522266157846519874) (lf 111060204470286) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 3244301) (lf 137447141605412) (lf 3244301) (lf 3244301)) (lf 810742501865848876))) (node (node (node (lf 25839664226315) (lf 1080976071694614604) (lf 25839664226315) (lf 25839664226315)) (node (lf 1531963) (lf 141303619682372) (lf 1531963) (lf 1531963)) (node (lf 16443613413) (lf 16509747220) (lf 16443613413) (lf 16443613413)) (node (lf 3293511) (lf 135255903092846) (lf 3293511) (lf 3293511))) (node (node (lf 50031738724379) (lf 7379454319987958022172) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548465) (lf 1071931485487153160) (lf 1548465) (lf 1548465)) (node (lf 139104933028069) (lf 1071939182068793366) (lf 139104933028069) (lf 139104933028069)) (lf 3375485)) (node (node (lf 1315079681447600162) (lf 9298239979323086733370) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 100344827939109294114947084) (lf 9395912716) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9445872513900345131196) (lf 135247849373732) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 13087506460)) (node (node (lf 16174686381) (lf 8657354772) (lf 16174686381) (lf 16174686381)) (node (lf 122060220711062) (lf 909805195021025294) (lf 122060220711062) (lf 122060220711062)) (node (lf 3293463) (lf 5503336486) (lf 3293463) (lf 3293463)) (lf 900815593925050414)))) (node (node (node (node (lf 40134926016521) (lf 963877534721294388) (lf 40134926016521) (lf 40134926016521)) (node (lf 134153036562613) (lf 10805084196) (lf 134153036562613) (lf 134153036562613)) (node (lf 138003676356811) (lf 1071934784022577166) (lf 138003676356811) (lf 138003676356811)) (node (lf 3211559) (lf 852018) (lf 3211559) (lf 3211559))) (node (node (lf 114910844559497) (lf 1080983768276009050) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094074909) (lf 8707493781512778776584) (lf 4094074909) (lf 4094074909)) (node (lf 68727060930605) (lf 1099008059235991572) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375457) (lf 1107996566926999602) (lf 3375457) (lf 3375457))) (node (node (lf 33537051025429) (lf 102265185058846) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630279) (lf 1062924286098440200) (lf 1630279) (lf 1630279)) (node (lf 1144050661371822262) (lf 1107970178647621658) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 819744752043212816)) (node (node (lf 12349415560) (lf 9150666044325327929434) (lf 12349415560) (lf 12349415560)) (node (lf 14966907023) (lf 909805195020632078) (lf 14966907023) (lf 14966907023)) (node (lf 1056895) (lf 108856349327396) (lf 1056895) (lf 1056895)) (lf 963877533244899358))) (node (node (node (lf 5033385995) (lf 1080963977066709046) (lf 5033385995) (lf 5033385995)) (node (lf 135802102669463) (lf 1318980) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376087583) (lf 1107967979624251412) (lf 6376087583) (lf 6376087583)) (node (lf 3277107) (lf 13288226886) (lf 3277107) (lf 3277107))) (node (node (lf 1252030385236410391) (lf 6198817656675055681552) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228341815) (lf 675614714251886600) (lf 4228341815) (lf 4228341815)) (node (lf 69826572574767) (lf 82467935797270) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342697) (lf 6979993668) (lf 3342697) (lf 3342697))) (node (node (lf 87421577519247) (lf 8855419032465845207080) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729259970569) (lf 8781289767206029213708) (lf 57729259970569) (lf 57729259970569)) (node (lf 69827377979451) (lf 135250265948186) (lf 69827377979451) (lf 69827377979451)) (lf 878294296514854936)) (node (node (lf 61026184060967) (lf 88519813398536) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712333) (lf 78070828793870) (lf 1712333) (lf 1712333)) (node (lf 3293443) (lf 1071967769371164708) (lf 3293443) (lf 3293443)) (lf 900812295390167080))) (node (node (node (lf 112710479126669) (lf 13423108168) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639513) (lf 17248993398) (lf 8120639513) (lf 8120639513)) (node (lf 2105567) (lf 6979633172) (lf 2105567) (lf 2105567)) (node (lf 3506497) (lf 15972810834) (lf 3506497) (lf 3506497))) (node (node (lf 84628054252200188107194376) (lf 7379472332187444281368) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819226783) (lf 1062924286098178056) (lf 12819226783) (lf 12819226783)) (node (lf 9445818464107209818288) (lf 137449020801046) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3277175) (lf 1126008766681727046) (lf 3277175) (lf 3277175))) (node (node (lf 270353) (lf 8043618184630142189620) (lf 270353) (lf 270353)) (node (lf 99740291233316286277107722) (lf 1098955282677268492) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1144052860663316666) (lf 891797394118197274) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 1134996726496591896)) (node (node (lf 3288703017) (lf 88520215789582) (lf 3288703017) (lf 3288703017)) (node (lf 65426915254343) (lf 130851414065166) (lf 65426915254343) (lf 65426915254343)) (node (lf 3375377) (lf 409638) (lf 3375377) (lf 3375377)) (lf 918828892922937388))) (node (node (node (lf 10671497359) (lf 14362894422) (lf 10671497359) (lf 10671497359)) (node (lf 11585104751533025091634) (lf 111061479604298) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 62129453998121) (lf 5503336468) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195211) (lf 108856349327410) (lf 3195211) (lf 3195211))) (node (node (lf 50031738707979) (lf 9297933718055750565916) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515681) (lf 108860778528776) (lf 1515681) (lf 1515681)) (node (lf 1135043461982863540) (lf 891795195094941718) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3506557)) (node (node (lf 1324087980348203042) (lf 9298077857433082495048) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 129756332400842) (lf 134149814779916) (lf 129756332400842) (lf 129756332400842)) (node (lf 2089087) (lf 13288128548) (lf 2089087) (lf 2089087)) (lf 1080953531236483100)) (node (node (lf 32439284441139) (lf 2105364) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973401673) (lf 1098956382189158414) (lf 5973401673) (lf 5973401673)) (node (lf 3490073) (lf 129749620391974) (lf 3490073) (lf 3490073)) (lf 963865988708352046))))) (node (node (node (node (node (lf 141841429446666) (lf 1116988376039227438) (lf 141841429446666) (lf 141841429446666)) (node (lf 31339638579237) (lf 10805755926) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901657) (lf 909805195557945358) (lf 8120901657) (lf 8120901657)) (node (lf 3359007) (lf 1107994367903711270) (lf 3359007) (lf 3359007))) (node (node (lf 9346855575561) (lf 16644333688) (lf 9346855575561) (lf 9346855575561)) (node (lf 104466222637210) (lf 141304022384722) (lf 104466222637210) (lf 104466222637210)) (node (lf 7449976939) (lf 135247849619476) (lf 7449976939) (lf 7449976939)) (node (lf 3391821) (lf 134148203774002) (lf 3391821) (lf 3391821))) (node (node (lf 120407060603027) (lf 7527172387765978988572) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445588753034933305504) (lf 130851011411976) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 69827109511255) (lf 1107967979624923158) (lf 69827109511255) (lf 69827109511255)) (lf 3506559)) (node (node (lf 57727112241189) (lf 138552156323916) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027415695) (lf 1098955282677383180) (lf 14027415695) (lf 14027415695)) (node (lf 140204578889967) (lf 15972810788) (lf 140204578889967) (lf 140204578889967)) (lf 878294296917508126))) (node (node (node (lf 92919001391241) (lf 1135006073083625524) (lf 92919001391241) (lf 92919001391241)) (node (lf 1499191) (lf 141303753916452) (lf 1499191) (lf 1499191)) (node (lf 137453853434010) (lf 9003083042754686468110) (lf 137453853434010) (lf 137453853434010)) (node (lf 3424553) (lf 16778215474) (lf 3424553) (lf 3424553))) (node (node (lf 10335994003) (lf 1117024659922944112) (lf 10335994003) (lf 10335994003)) (node (lf 12685107381) (lf 74769340989448) (lf 12685107381) (lf 12685107381)) (node (lf 139104396091597) (lf 82466727821334) (lf 139104396091597) (lf 139104396091597)) (node (lf 3514795) (lf 135247849734194) (lf 3514795) (lf 3514795))) (node (node (lf 87971467575436) (lf 98967321215016) (lf 87971467575436) (lf 87971467575436)) (node (lf 14430052551) (lf 909801898499457032) (lf 14430052551) (lf 14430052551)) (node (lf 66528440393833) (lf 84667898576922) (lf 66528440393833) (lf 66528440393833)) (lf 13087408144)) (node (node (lf 59926403915789) (lf 9372063014101892137072) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071971074081079438) (lf 82472901722126) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2105597) (lf 130849266237476) (lf 2105597) (lf 2105597)) (lf 1134996726899245086))) (node (node (node (lf 24740957888523) (lf 918836589504331834) (lf 24740957888523) (lf 24740957888523)) (node (lf 135252682399894) (lf 13557309514) (lf 135252682399894) (lf 135252682399894)) (node (lf 1827035) (lf 84669374873620) (lf 1827035) (lf 1827035)) (node (lf 3359035) (lf 135253218738246) (lf 3359035) (lf 3359035))) (node (node (lf 118208171548823) (lf 7527046280379342618640) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309023) (lf 84671522357256) (lf 4228309023) (lf 4228309023)) (node (lf 16175194287) (lf 1107967979624382486) (lf 16175194287) (lf 16175194287)) (node (lf 3408241) (lf 129749620686916) (lf 3408241) (lf 3408241))) (node (node (lf 105014031999119) (lf 7527172396562072010796) (lf 105014031999119) (lf 105014031999119)) (node (lf 13490503816) (lf 9395404812) (lf 13490503816) (lf 13490503816)) (node (lf 69827243630651) (lf 1062934181702942746) (lf 69827243630651) (lf 69827243630651)) (lf 819744752580083736)) (node (node (lf 131404458745999) (lf 1071945231127920648) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948557) (lf 78070828810254) (lf 16174948557) (lf 16174948557)) (node (lf 3482023) (lf 129749620506660) (lf 3482023) (lf 3482023)) (lf 963862690173468712))) (node (node (node (lf 774704907479523460) (lf 1117002669690388552) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416622761) (lf 141304022384690) (lf 12416622761) (lf 12416622761)) (node (lf 194620672196642) (lf 13288128532) (lf 194620672196642) (lf 194620672196642)) (node (lf 3227973) (lf 15972810856) (lf 3227973) (lf 3227973))) (node (node (lf 101165808427144) (lf 7527172385566955733016) (lf 101165808427144) (lf 101165808427144)) (node (lf 96718788214909369626001440) (lf 74770146443272) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16846348531) (lf 82470351814678) (lf 16846348531) (lf 16846348531)) (node (lf 3473785) (lf 1126010965704982602) (lf 3473785) (lf 3473785))) (node (node (lf 1335331) (lf 9372026952319524274228) (lf 1335331) (lf 1335331)) (node (lf 59928551710789) (lf 76971317182476) (lf 59928551710789) (lf 59928551710789)) (node (lf 114852675792889672658288700) (lf 311332) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 774708756574732316)) (node (node (lf 7583703057) (lf 17248141326) (lf 7583703057) (lf 7583703057)) (node (lf 65427317907527) (lf 909805195020877838) (lf 65427317907527) (lf 65427317907527)) (node (lf 3522833) (lf 852006) (lf 3522833) (lf 3522833)) (lf 1080958479508570156)))) (node (node (node (node (lf 1335443) (lf 878301994975412276) (lf 1335443) (lf 1335443)) (node (lf 64324987412517) (lf 8657354788) (lf 64324987412517) (lf 64324987412517)) (node (lf 52232909905947) (lf 9076707889463073259534) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522847) (lf 137447141425190) (lf 3522847) (lf 3522847))) (node (node (lf 82209907429036952849055752) (lf 17046986878) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 137451705688218) (lf 1157559260625666158) (lf 137451705688218) (lf 137451705688218)) (node (lf 7449960523) (lf 1107994367903711252) (lf 7449960523) (lf 7449960523)) (node (lf 3227987) (lf 108858631045170) (lf 3227987) (lf 3227987))) (node (node (lf 837756402579759250) (lf 92369580261406) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 680003) (lf 74771354501128) (lf 680003) (lf 680003)) (node (lf 1684415537923154006) (lf 84666959036442) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 734170311808974864)) (node (node (lf 57727112224777) (lf 9298239989218691383372) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966939847) (lf 9003074034455920082956) (lf 14966939847) (lf 14966939847)) (node (lf 140204578824383) (lf 4563812388) (lf 140204578824383) (lf 140204578824383)) (lf 819744752982736926))) (node (node (node (lf 900812294115631236) (lf 918834390481076278) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 34638307680279) (lf 2105382) (lf 34638307680279) (lf 34638307680279)) (node (lf 8389369947) (lf 82466727706644) (lf 8389369947) (lf 8389369947)) (node (lf 3391789) (lf 852036) (lf 3391789) (lf 3391789))) (node (node (lf 151736094490645) (lf 1135043456478969976) (lf 151736094490645) (lf 151736094490645)) (node (lf 12685058221) (lf 891787497707831304) (lf 12685058221) (lf 12685058221)) (node (lf 1135039063399366860) (lf 82468875304982) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3228003) (lf 1099008059235991602) (lf 3228003) (lf 3228003))) (node (node (lf 1302559) (lf 109962437656616) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 1062924286098735112) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905775554745) (lf 108861986488346) (lf 136905775554745) (lf 136905775554745)) (lf 1080953530431176720)) (node (node (lf 103365905588364) (lf 725157614459142152) (lf 103365905588364) (lf 103365905588364)) (node (lf 1712209) (lf 9076473702282449567758) (lf 1712209) (lf 1712209)) (node (lf 3187075) (lf 909835981346619428) (lf 3187075) (lf 3187075)) (lf 783718705078321192))) (node (node (node (lf 42333143965709) (lf 981891933633462330) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655833) (lf 1318994) (lf 3825655833) (lf 3825655833)) (node (lf 17114587351) (lf 294932) (lf 17114587351) (lf 17114587351)) (node (lf 3506491) (lf 129755928952906) (lf 3506491) (lf 3506491))) (node (node (lf 963857191877664914) (lf 8855355968876922372112) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819325111) (lf 9127100424) (lf 12819325111) (lf 12819325111)) (node (lf 111225898279995991998988336) (lf 111060741341206) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3539313) (lf 137447141605444) (lf 3539313) (lf 3539313))) (node (node (lf 8191210140627843104918) (lf 9371864818334892130348) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 58829979623499) (lf 84671790792716) (lf 58829979623499) (lf 58829979623499)) (node (lf 13946306040904549089338) (lf 84667898822682) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 900803493190197272)) (node (node (lf 1071961176731410574) (lf 10805673996) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1522266157846519874) (lf 9529868302) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 3211529) (lf 137447141425188) (lf 3211529) (lf 3211529)) (lf 1134999476013858856))) (node (node (node (lf 918828892453707908) (lf 963882481382768716) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16711622825) (lf 141303082745924) (lf 16711622825) (lf 16711622825)) (node (lf 1990851) (lf 15838576660) (lf 1990851) (lf 1990851)) (node (lf 3162439) (lf 130857722298476) (lf 3162439) (lf 3162439))) (node (node (lf 50029859676187) (lf 6641539521041959993372) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564833) (lf 74772293926920) (lf 1564833) (lf 1564833)) (node (lf 204517216788532) (lf 891795194289618966) (lf 204517216788532) (lf 204517216788532)) (node (lf 3219847) (lf 130849266532434) (lf 3219847) (lf 3219847))) (node (node (lf 29140078370853) (lf 119859250413626) (lf 29140078370853) (lf 29140078370853)) (node (lf 59929625468997) (lf 9395798028) (lf 59929625468997) (lf 59929625468997)) (node (lf 139105067245757) (lf 5503238180) (lf 139105067245757) (lf 139105067245757)) (lf 900809546141335580)) (node (node (lf 16174686383) (lf 1062927584633036814) (lf 16174686383) (lf 16174686383)) (node (lf 135804653068439) (lf 1098956382189010958) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326229) (lf 16509747238) (lf 3326229) (lf 3326229)) (lf 810743601377476654)))) (node (node (node (node (lf 1122313) (lf 12080930868) (lf 1122313) (lf 1122313)) (node (lf 64324987297813) (lf 1056804) (lf 64324987297813) (lf 64324987297813)) (node (lf 67626072629275) (lf 1098956382189273102) (lf 67626072629275) (lf 67626072629275)) (node (lf 3309861) (lf 13288128562) (lf 3309861) (lf 3309861))) (node (node (lf 114910844559503) (lf 1117010366271782998) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094124061) (lf 76974940848136) (lf 4094124061) (lf 4094124061)) (node (lf 68726792478765) (lf 129749620506644) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359067) (lf 111057654333490) (lf 3359067) (lf 3359067))) (node (node (lf 981886983952621714) (lf 6862999530218191224862) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1459208065542299714) (lf 1107960283043086344) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 140204444672183) (lf 1062934181702828058) (lf 140204444672183) (lf 140204444672183)) (lf 774708755769425936)) (node (node (lf 101166882300040) (lf 136353804124246) (lf 101166882300040) (lf 101166882300040)) (node (lf 14966939791) (lf 9529622542) (lf 14966939791) (lf 14966939791)) (node (lf 9445881521099733975230) (lf 6979731492) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 918823944785068062))) (node (node (node (lf 5033271307) (lf 963877534855512118) (lf 5033271307) (lf 5033271307)) (node (lf 65425170161703) (lf 1318962) (lf 65425170161703) (lf 65425170161703)) (node (lf 8389369885) (lf 82470351585300) (lf 8389369885) (lf 8389369885)) (node (lf 3506479) (lf 16509747268) (lf 3506479) (lf 3506479))) (node (node (lf 47830836387863) (lf 5829873768000938803216) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091053) (lf 675614713312362504) (lf 16980091053) (lf 16980091053)) (node (lf 1135037413527748780) (lf 1098960780235407382) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3178857) (lf 1107994367903711300) (lf 3178857) (lf 3178857))) (node (node (lf 86441664369572614550798358) (lf 9298059825442386935848) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 57729796874309) (lf 78074720927756) (lf 57729796874309) (lf 57729796874309)) (node (lf 140754200461496) (lf 129752707727386) (lf 140754200461496) (lf 140754200461496)) (lf 734172511369134104)) (node (node (lf 1062952877965025420) (lf 141296371286024) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7583965257) (lf 9529753614) (lf 7583965257) (lf 7583965257)) (node (lf 3252619) (lf 1107994367903711268) (lf 3252619) (lf 3252619)) (lf 878301994170105896))) (node (node (node (lf 95117487743109) (lf 1144016570873266234) (lf 95117487743109) (lf 95117487743109)) (node (lf 8120639541) (lf 17248911468) (lf 8120639541) (lf 8120639541)) (node (lf 17114587295) (lf 4563714068) (lf 17114587295) (lf 17114587295)) (node (lf 3408193) (lf 137452510462026) (lf 3408193) (lf 3408193))) (node (node (lf 13745439023113) (lf 6641539518842936737816) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292335) (lf 909801896485879816) (lf 12819292335) (lf 12819292335)) (node (lf 132507192107185) (lf 130851950936086) (lf 132507192107185) (lf 132507192107185)) (node (lf 3342709) (lf 9224281872839343685702) (lf 3342709) (lf 3342709))) (node (node (lf 270367) (lf 9298140893534214635566) (lf 270367) (lf 270367)) (node (lf 12175328519691929477186) (lf 76970377641996) (lf 12175328519691929477186) (lf 12175328519691929477186)) (node (lf 140204578660539) (lf 1098962979258925082) (lf 140204578660539) (lf 140204578660539)) (lf 981891931351760920)) (node (node (lf 3288719401) (lf 141296640262156) (lf 3288719401) (lf 3288719401)) (node (lf 1761367) (lf 9530130446) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 1099008059235991588) (lf 3293453) (lf 3293453)) (lf 819749701120606252))) (node (node (node (lf 25840603766799) (lf 1117004868713644108) (lf 25840603766799) (lf 25840603766799)) (node (lf 67624059232307) (lf 141303753916484) (lf 67624059232307) (lf 67624059232307)) (node (lf 16376496357) (lf 16778215444) (lf 16376496357) (lf 16376496357)) (node (lf 3342663) (lf 137454926381166) (lf 3342663) (lf 3342663))) (node (node (lf 32437673615371) (lf 92369446043676) (lf 32437673615371) (lf 32437673615371)) (node (lf 1548449) (lf 1107960283042988040) (lf 1548449) (lf 1548449)) (node (lf 139104933028021) (lf 1098960780235669526) (lf 139104933028021) (lf 139104933028021)) (lf 3391869)) (node (node (lf 30239724216359) (lf 9298276008120105762874) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724082829) (lf 9396092940) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153060609606975676) (lf 137447141064740) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 963859940924637212)) (node (node (lf 11879653521) (lf 270356) (lf 11879653521) (lf 11879653521)) (node (lf 135254830145686) (lf 78070829056014) (lf 135254830145686) (lf 135254830145686)) (node (lf 3326231) (lf 6979731494) (lf 3326231) (lf 3326231)) (lf 918829992434565166)))) (node (node (node (node (lf 40134926082057) (lf 981883685752750132) (lf 40134926082057) (lf 40134926082057)) (node (lf 134153036562613) (lf 17247830052) (lf 134153036562613) (lf 134153036562613)) (node (lf 122610245001371) (lf 1098956382189453326) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 15838576690) (lf 3227943) (lf 3227943))) (node (node (lf 7674638256168252850316) (lf 1117012567442522202) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107765) (lf 639585916427550728) (lf 8389107765) (lf 8389107765)) (node (lf 62129722466349) (lf 1126030756914511892) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408225) (lf 6979993650) (lf 3408225) (lf 3408225))) (node (node (lf 85835946946058649289785356) (lf 119857371365406) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1468220762355195970) (lf 1071931485487398920) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1117028513516011702) (lf 1125984577425539098) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 837759150552727568)) (node (node (lf 101166882300040) (lf 9298239996915272777818) (lf 101166882300040) (lf 101166882300040)) (node (lf 16040648847) (lf 78070828662798) (lf 16040648847) (lf 16040648847)) (node (lf 1056893) (lf 111055641018404) (lf 1056893) (lf 1056893)) (lf 981874339568369694))) (node (node (node (lf 9814001127880497659915) (lf 1116992774085738550) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 135802505322647) (lf 2105412) (lf 135802505322647) (lf 135802505322647)) (node (lf 8523604055) (lf 1125982378402168852) (lf 8523604055) (lf 8523604055)) (node (lf 3309875) (lf 13288407110) (lf 3309875) (lf 3309875))) (node (node (lf 1252047979033067543) (lf 6346391609265000529936) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228341807) (lf 675614715459846152) (lf 4228341807) (lf 4228341807)) (node (lf 1648379043718709294) (lf 891795194289373206) (lf 1648379043718709294) (lf 1648379043718709294)) (node (lf 3244399) (lf 129749620506692) (lf 3244399) (lf 3244399))) (node (node (lf 105014032031895) (lf 9298140890235679752232) (lf 105014032031895) (lf 105014032031895)) (node (lf 99135754527527676485877828) (lf 675616911396077580) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68727732002907) (lf 137449289236506) (lf 68727732002907) (lf 68727732002907)) (lf 774708756306296856)) (node (node (lf 61026049777679) (lf 141296371531784) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712329) (lf 78072305188878) (lf 1712329) (lf 1712329)) (node (lf 3318163) (lf 1098989367538040868) (lf 3318163) (lf 3318163)) (lf 900827139132686376))) (node (node (node (lf 112711552868493) (lf 13423370312) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639157) (lf 17249026170) (lf 12416639157) (lf 12416639157)) (node (lf 1826977) (lf 130849265991700) (lf 1826977) (lf 1826977)) (node (lf 3522881) (lf 16375513170) (lf 3522881) (lf 3522881))) (node (node (lf 101715094462601) (lf 7527046284777389129752) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325167) (lf 1071931485487136776) (lf 17114325167) (lf 17114325167)) (node (lf 1153054011731607728) (lf 82467935895574) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3309943) (lf 1107994367903989830) (lf 3309943) (lf 3309943))) (node (node (lf 1319071) (lf 112162266251316) (lf 1319071) (lf 1319071)) (node (lf 12175328519691862294538) (lf 9395552268) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135045111048782010) (lf 891797395594592282) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 1144003925751349272)) (node (node (lf 3288702993) (lf 78073982910478) (lf 3288702993) (lf 3288702993)) (node (lf 52232641470535) (lf 134149948997646) (lf 52232641470535) (lf 52232641470535)) (node (lf 3408145) (lf 557094) (lf 3408145) (lf 3408145)) (lf 11544059948))) (node (node (node (lf 11745239183) (lf 14631067738) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558541550665754) (lf 141300801011786) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66527500509225) (lf 6979731476) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244363) (lf 111055641018418) (lf 3244363) (lf 3244363))) (node (node (lf 10404369013426501148682) (lf 6862999529118679597084) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105529) (lf 111059801817096) (lf 2105529) (lf 2105529)) (node (lf 1117027414004498612) (lf 9076689879462610255894) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3539325)) (node (node (lf 1384489) (lf 136352864600136) (lf 1384489) (lf 1384489)) (node (lf 114362968260748) (lf 135249326424076) (lf 114362968260748) (lf 114362968260748)) (node (lf 69827243729007) (lf 13556596772) (lf 69827243729007) (lf 69827243729007)) (lf 1116982328255512604)) (node (node (lf 1378131176279400482) (lf 17247535124) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 8120901719) (lf 1125977980356034574) (lf 8120901719) (lf 8120901719)) (node (lf 3277083) (lf 130849266237478) (lf 3277083) (lf 3277083)) (lf 963877534318641198))))) (node (node (node (node (node (lf 1204357) (lf 1135002774548742190) (lf 1204357) (lf 1204357)) (node (lf 33538661834789) (lf 10067386390) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794139) (lf 909805197034340366) (lf 1794139) (lf 1794139)) (node (lf 3408159) (lf 111056177938470) (lf 3408159) (lf 3408159))) (node (node (lf 82208726765350394861289480) (lf 16644595832) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 137451705696443) (lf 141303753916520) (lf 137451705696443) (lf 137451705696443)) (node (lf 8255283307) (lf 137447141310484) (lf 8255283307) (lf 8255283307)) (node (lf 3457357) (lf 137447141310514) (lf 3457357) (lf 3457357))) (node (node (lf 120409073885339) (lf 112160655638556) (lf 120409073885339) (lf 120409073885339)) (node (lf 565315) (lf 134149546344456) (lf 565315) (lf 565315)) (node (lf 69827109511223) (lf 9224480004834669281302) (lf 69827109511223) (lf 69827109511223)) (lf 3539327)) (node (node (lf 57727112241161) (lf 8855419052257054507084) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040730823) (lf 1125976880844259340) (lf 16040730823) (lf 16040730823)) (node (lf 140204578889951) (lf 16375513124) (lf 140204578889951) (lf 140204578889951)) (lf 774708756708950046))) (node (node (node (lf 110512261243017) (lf 1144013272338382900) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339772796967) (lf 311329) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126021967331803290) (lf 9076897040647423164430) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3457321) (lf 13288128580) (lf 3457321) (lf 3457321))) (node (node (lf 29139004497941) (lf 1135039055815114787) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107373) (lf 9126969352) (lf 12685107373) (lf 12685107373)) (node (lf 139104396091565) (lf 82467935780886) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539297) (lf 137447141425202) (lf 3539297) (lf 3539297))) (node (node (lf 103364831715482) (lf 8043618178033072422952) (lf 103364831715482) (lf 103364831715482)) (node (lf 117661167575234) (lf 74773770682376) (lf 117661167575234) (lf 117661167575234)) (node (lf 113643749955258445950812216) (lf 1125984577425555482) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 963859940119330832)) (node (node (lf 11068532865974057410572) (lf 9372081028500401651824) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1071978771065159822) (lf 675618013994729486) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2105593) (lf 134148203773988) (lf 2105593) (lf 2105593)) (lf 1144003926154002462))) (node (node (node (lf 42333143932939) (lf 12483584058) (lf 42333143932939) (lf 42333143932939)) (node (lf 1515577) (lf 13557047370) (lf 1515577) (lf 1515577)) (node (lf 17114587355) (lf 1062934181702746132) (lf 17114587355) (lf 17114587355)) (node (lf 3391803) (lf 137452242026566) (lf 3391803) (lf 3391803))) (node (node (lf 118209782161559) (lf 95667175669776) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243487) (lf 7305604282303086018568) (lf 4228243487) (lf 4228243487)) (node (lf 17114718383) (lf 10066739222) (lf 17114718383) (lf 17114718383)) (node (lf 3457393) (lf 130849266532420) (lf 3457393) (lf 3457393))) (node (node (lf 122606218043535) (lf 8855355984270085161004) (lf 122606218043535) (lf 122606218043535)) (node (lf 114362699792520) (lf 76970377510924) (lf 114362699792520) (lf 114362699792520)) (node (lf 69827243499579) (lf 1107970178647736346) (lf 69827243499579) (lf 69827243499579)) (lf 837759151089598488)) (node (node (lf 104465417232526) (lf 76974471151628) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948553) (lf 78072305205262) (lf 16174948553) (lf 16174948553)) (node (lf 3514795) (lf 130849266352164) (lf 3514795) (lf 3514795)) (lf 981877088682983464))) (node (node (node (lf 918820095555379332) (lf 1144024267454660680) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416622745) (lf 141300532297796) (lf 12416622745) (lf 12416622745)) (node (lf 1990885) (lf 13556596756) (lf 1990885) (lf 1990885)) (node (lf 3260741) (lf 16375513192) (lf 3260741) (lf 3260741))) (node (node (lf 1269787) (lf 8855355973274968883224) (lf 1269787) (lf 1269787)) (node (lf 1564861) (lf 74771354402824) (lf 1564861) (lf 1564861)) (node (lf 137455464251635) (lf 1062931982679687190) (lf 137455464251635) (lf 137455464251635)) (node (lf 3506553) (lf 1126010965705162826) (lf 3506553) (lf 3506553))) (node (node (lf 303139) (lf 139650191573046) (lf 303139) (lf 303139)) (node (lf 42336231399437) (lf 76972793577484) (lf 42336231399437) (lf 42336231399437)) (node (lf 114852675792889672121417788) (lf 3355754532) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 783715955829489692)) (node (node (lf 11879702701) (lf 88520216051726) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 78070828908558) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178773) (lf 15838576678) (lf 3178773) (lf 3178773)) (lf 1116987276527599660)))) (node (node (node (node (lf 1597587) (lf 837768497676632116) (lf 1597587) (lf 1597587)) (node (lf 64324987412501) (lf 17247289380) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626072694859) (lf 78072305565710) (lf 67626072694859) (lf 67626072694859)) (node (lf 3178789) (lf 130849266532390) (lf 3178789) (lf 3178789))) (node (node (lf 79724190736521) (lf 981902377450422358) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548349) (lf 630578715964833800) (lf 1548349) (lf 1548349)) (node (lf 8255266891) (lf 111056177938452) (lf 8255266891) (lf 8255266891)) (node (lf 3277139) (lf 1098987168514752562) (lf 3277139) (lf 3277139))) (node (node (lf 981871590655615122) (lf 7527046288075924013086) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1630403) (lf 891787497708077064) (lf 1630403) (lf 1630403)) (node (lf 1684412239320891446) (lf 909811792090529818) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 734172510832263184)) (node (node (lf 89462576903014139050622984) (lf 9372026965513663807564) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 16040681671) (lf 9076861010750892507148) (lf 16040681671) (lf 16040681671)) (node (lf 140204310388959) (lf 108856349179940) (lf 140204310388959) (lf 140204310388959)) (lf 837759151492251678))) (node (node (node (lf 900812294652502148) (lf 12215148598) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 30239992635415) (lf 10805084198) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869853) (lf 82467935666196) (lf 6241869853) (lf 6241869853)) (node (lf 3457325) (lf 15838576708) (lf 3457325) (lf 3457325))) (node (node (lf 151736094523413) (lf 1144050653250650147) (lf 151736094523413) (lf 151736094523413)) (node (lf 12685058205) (lf 74773770174472) (lf 12685058205) (lf 12685058205)) (node (lf 1135039063399366828) (lf 82470351699990) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3260771) (lf 1099009158747635762) (lf 3260771) (lf 3260771))) (node (node (lf 17044242358287) (lf 7896107275837910876200) (lf 17044242358287) (lf 17044242358287)) (node (lf 57729259987013) (lf 1071931485487693832) (lf 57729259987013) (lf 57729259987013)) (node (lf 140754200477940) (lf 111061009776666) (lf 140754200477940) (lf 140754200477940)) (lf 1116982327450206224)) (node (node (lf 129754989985965) (lf 88519813005320) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436448841) (lf 84671925010446) (lf 5436448841) (lf 5436448841)) (node (lf 3195139) (lf 108857154650148) (lf 3195139) (lf 3195139)) (lf 810740302842593320))) (node (node (node (lf 42334217707533) (lf 1080966176089964602) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639543) (lf 2105426) (lf 8120639543) (lf 8120639543)) (node (lf 14967038111) (lf 108856349065236) (lf 14967038111) (lf 14967038111)) (node (lf 3522875) (lf 130855440597066) (lf 3522875) (lf 3522875))) (node (node (lf 963870386017198226) (lf 9298077826646756917264) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819325103) (lf 74770146426888) (lf 12819325103) (lf 12819325103)) (node (lf 111225898279995991730552880) (lf 10067001366) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3178869) (lf 1126035154961088580) (lf 3178869) (lf 3178869))) (node (node (lf 8191210140627843104910) (lf 9371927868729675431980) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 50032947060747) (lf 693631312992616460) (lf 50032947060747) (lf 50032947060747)) (node (lf 140204713140443) (lf 84669375217690) (lf 140204713140443) (lf 140204713140443)) (lf 10939990040)) (node (node (lf 130854635823246) (lf 17248124940) (lf 130854635823246) (lf 130854635823246)) (node (lf 185823237136450) (lf 9530015758) (lf 185823237136450) (lf 185823237136450)) (node (lf 3326217) (lf 130849266532388) (lf 3326217) (lf 3326217)) (lf 1144006675268616232))) (node (node (node (lf 1171471) (lf 981896879892283468) (lf 1171471) (lf 1171471)) (node (lf 16711622809) (lf 130852689133636) (lf 16711622809) (lf 16711622809)) (node (lf 1990819) (lf 15972810772) (lf 1990819) (lf 1990819)) (node (lf 3211591) (lf 137454792163436) (lf 3211591) (lf 3211591))) (node (node (lf 32437539397643) (lf 7526983236581629083676) (lf 32437539397643) (lf 32437539397643)) (node (lf 2105535) (lf 74773770321928) (lf 2105535) (lf 2105535)) (node (lf 204517485223988) (lf 909809593067536406) (lf 204517485223988) (lf 204517485223988)) (node (lf 3244411) (lf 134148204068946) (lf 3244411) (lf 3244411))) (node (node (lf 1315075283132653602) (lf 8855419042361449857082) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 51132458639373) (lf 108861046964236) (lf 51132458639373) (lf 51132458639373)) (node (lf 139105067180221) (lf 130849265991716) (lf 139105067180221) (lf 139105067180221)) (lf 918823944650850332)) (node (node (lf 11879686313) (lf 1062927586042937358) (lf 11879686313) (lf 11879686313)) (node (lf 135804116066455) (lf 1107963581577969678) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211543) (lf 16778215462) (lf 3211543) (lf 3211543)) (lf 819750800632234030)))) (node (node (node (node (lf 22541666230281) (lf 13087703092) (lf 22541666230281) (lf 22541666230281)) (node (lf 93089501971846011145191444) (lf 2105380) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 104576584825608357357961242) (lf 1107963581578231822) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326245) (lf 13556596786) (lf 3326245) (lf 3326245))) (node (node (lf 97316510998665) (lf 1135024764781297750) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107771) (lf 630578717978099720) (lf 8389107771) (lf 8389107771)) (node (lf 59930564993069) (lf 134148203888660) (lf 59930564993069) (lf 59930564993069)) (node (lf 3391835) (lf 1062960569982206002) (lf 3391835) (lf 3391835))) (node (node (lf 1286173) (lf 7896017198347805163550) (lf 1286173) (lf 1286173)) (node (lf 178125716103234) (lf 74772294172680) (lf 178125716103234) (lf 178125716103234)) (node (lf 136905775308983) (lf 1071941381091786778) (lf 136905775308983) (lf 136905775308983)) (lf 783715955024183312)) (node (node (lf 12349472937) (lf 139654889193596) (lf 12349472937) (lf 12349472937)) (node (lf 16040681615) (lf 78068681179150) (lf 16040681615) (lf 16040681615)) (node (lf 9445881521099197104318) (lf 129749620244516) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 10940039198))) (node (node (node (lf 1812062219) (lf 981884785264377910) (lf 1812062219) (lf 1812062219)) (node (lf 65424633159703) (lf 2105394) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 1062931982679457812) (lf 1826911) (lf 1826911)) (node (lf 3162419) (lf 16778215492) (lf 3162419) (lf 3162419))) (node (node (lf 47832447000599) (lf 7379400270195359711248) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091037) (lf 675614713446580232) (lf 16980091037) (lf 16980091037)) (node (lf 1957999) (lf 1107967979624366102) (lf 1957999) (lf 1957999)) (node (lf 3211625) (lf 111056177938500) (lf 3211625) (lf 3211625))) (node (node (lf 86441664369572614550798350) (lf 9371846801737359360040) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 44535120437257) (lf 639588117464072204) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056315) (lf 130852219371546) (lf 2056315) (lf 2056315)) (lf 734173610880778264)) (node (node (lf 1433647) (lf 10805641224) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 78068681310222) (lf 5436416017) (lf 5436416017)) (node (lf 3260675) (lf 111056177938468) (lf 3260675) (lf 3260675)) (lf 837761900606865448))) (node (node (node (lf 112709673787525) (lf 918844286085726280) (lf 112709673787525) (lf 112709673787525)) (node (lf 3825541145) (lf 17248927854) (lf 3825541145) (lf 3825541145)) (node (lf 106390194915959185433296928) (lf 111055640772628) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440961) (lf 852050) (lf 3440961) (lf 3440961))) (node (node (lf 31337759301653) (lf 7379409281792660979736) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819292319) (lf 74772293910536) (lf 12819292319) (lf 12819292319)) (node (lf 132507191877809) (lf 134150485868566) (lf 132507191877809) (lf 132507191877809)) (node (lf 3211639) (lf 108858631143494) (lf 3211639) (lf 3211639))) (node (node (lf 270365) (lf 9298239972726016966702) (lf 270365) (lf 270365)) (node (lf 12175256454401242972170) (lf 76972793561100) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1144052860663513306) (lf 1125984577425801242) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 1080953530968047640)) (node (node (lf 3288719377) (lf 1157554856002420748) (lf 3288719377) (lf 3288719377)) (node (lf 48934106587207) (lf 9530310670) (lf 48934106587207) (lf 48934106587207)) (node (lf 3211535) (lf 1099009158747635748) (lf 3211535) (lf 3211535)) (lf 837764099630121004))) (node (node (node (lf 25840603750411) (lf 1135019267223158860) (lf 25840603750411) (lf 25840603750411)) (node (lf 34638576115739) (lf 141304022384708) (lf 34638576115739) (lf 34638576115739)) (node (lf 66528037642313) (lf 108856349179924) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457353) (lf 137455329034356) (lf 3457353) (lf 3457353))) (node (node (lf 50029859659787) (lf 6862963500321660567580) (lf 50029859659787) (lf 50029859659787)) (node (lf 2105533) (lf 9127215112) (lf 2105533) (lf 2105533)) (node (lf 1135043461982863588) (lf 1107967979624628246) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3416479)) (node (node (lf 1324083581899038754) (lf 9372062984415078187066) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 130305886871693) (lf 129751768203276) (lf 130305886871693) (lf 130305886871693)) (node (lf 1153060609606910140) (lf 409636) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 981874339434151964)) (node (node (lf 16174686377) (lf 1318932) (lf 16174686377) (lf 16174686377)) (node (lf 135254360244374) (lf 1062927584633323534) (lf 135254360244374) (lf 135254360244374)) (node (lf 3375385) (lf 5503483942) (lf 3375385) (lf 3375385)) (lf 11678277678)))) (node (node (node (node (lf 1188989886728896521) (lf 981891933230809140) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16376070325) (lf 141303082745892) (lf 16376070325) (lf 16376070325)) (node (lf 138003407790235) (lf 1107963581578412046) (lf 138003407790235) (lf 138003407790235)) (node (lf 3260711) (lf 15972810802) (lf 3260711) (lf 3260711))) (node (node (lf 7674638256168252850312) (lf 1135026963804553306) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094009373) (lf 78074452492296) (lf 4094009373) (lf 4094009373)) (node (lf 68726792233005) (lf 84672461881366) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440993) (lf 129749620506674) (lf 3440993) (lf 3440993))) (node (node (lf 85837127663781805736280076) (lf 7379481348182792060968) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 179225227747394) (lf 1107960283043233800) (lf 179225227747394) (lf 179225227747394)) (node (lf 1144050661371592886) (lf 10335076378) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 900809545336029200)) (node (node (lf 1417261) (lf 9298276025712291807322) (lf 1417261) (lf 1417261)) (node (lf 16040845455) (lf 1098956382188765198) (lf 16040845455) (lf 16040845455)) (node (lf 1056889) (lf 5503483940) (lf 1056889) (lf 1056889)) (lf 981891931754414110))) (node (node (node (lf 1155085) (lf 1135007172595253302) (lf 1155085) (lf 1155085)) (node (lf 104465954168982) (lf 13288874054) (lf 104465954168982) (lf 104465954168982)) (node (lf 6376054815) (lf 10334978068) (lf 6376054815) (lf 6376054815)) (node (lf 3326259) (lf 129755660517446) (lf 3326259) (lf 3326259))) (node (node (lf 1252047979033116695) (lf 7526983229984559317008) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228341791) (lf 7305586267904576503816) (lf 4228341791) (lf 4228341791)) (node (lf 1648386740300103726) (lf 909809593067290646) (lf 1648386740300103726) (lf 1648386740300103726)) (node (lf 3285391) (lf 130849266352196) (lf 3285391) (lf 3285391))) (node (node (lf 122606218076311) (lf 9371927866530652176424) (lf 122606218076311) (lf 122606218076311)) (node (lf 99135754527527676485877768) (lf 693631310173995020) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68727732002875) (lf 84666959151130) (lf 68727732002875) (lf 68727732002875)) (lf 783715955561054232)) (node (node (lf 11142328850567662002190) (lf 891787501667663880) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1974481) (lf 1071934784022020110) (lf 1974481) (lf 1974481)) (node (lf 3326211) (lf 1107996566926999588) (lf 3326211) (lf 3326211)) (lf 918826693899681832))) (node (node (node (lf 112710479093893) (lf 963880282359513160) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416639145) (lf 17247535154) (lf 12416639145) (lf 12416639145)) (node (lf 2105553) (lf 134148203528212) (lf 2105553) (lf 2105553)) (node (lf 3547567) (lf 16509747282) (lf 3547567) (lf 3547567))) (node (node (lf 87971199107208) (lf 95667712540696) (lf 87971199107208) (lf 87971199107208)) (node (lf 17114325151) (lf 1098953083654012936) (lf 17114325151) (lf 17114325151)) (node (lf 1153054011597390000) (lf 891795194289471510) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3408249) (lf 111057654399050) (lf 3408249) (lf 3408249))) (node (node (lf 1319069) (lf 9371864822732938641460) (lf 1319069) (lf 1319069)) (node (lf 14698520779) (lf 76970377658380) (lf 14698520779) (lf 14698520779)) (node (lf 1144052310303523002) (lf 9224263834251578359834) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 734173611149213724)) (node (node (lf 7583703085) (lf 9529729038) (lf 7583703085) (lf 7583703085)) (node (lf 65426781003847) (lf 135249460641806) (lf 65426781003847) (lf 65426781003847)) (node (lf 3440913) (lf 13288128550) (lf 3440913) (lf 3440913)) (lf 13087637548))) (node (node (node (lf 11745353871) (lf 14631329882) (lf 11745353871) (lf 11745353871)) (node (lf 11585104751533025091610) (lf 1157554860163170378) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1621361844068098088) (lf 129749620244500) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3260747) (lf 5503483954) (lf 3260747) (lf 3260747))) (node (node (lf 87421711769747) (lf 8043591149838238384156) (lf 87421711769747) (lf 87421711769747)) (node (lf 1450145) (lf 9127477256) (lf 1450145) (lf 1450145)) (node (lf 1135041812513980596) (lf 9224263832052555104278) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3359103)) (node (node (lf 26940786663461) (lf 8855419050058031251528) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062963875027697804) (lf 137448349712396) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 115457138711704186634616894) (lf 671780) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 1134996726765027356)) (node (node (lf 1378133375302656034) (lf 111061479538708) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 5973401625) (lf 891790797048430606) (lf 5973401625) (lf 5973401625)) (node (lf 3391773) (lf 134148203773990) (lf 3391773) (lf 3391773)) (lf 981880387217866798))))) (node (node (node (node (node (lf 1335429) (lf 1144009973803499566) (lf 1335429) (lf 1335429)) (node (lf 33538661834773) (lf 17248206870) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398212635) (lf 8707773007988211138574) (lf 51133398212635) (lf 51133398212635)) (node (lf 3473695) (lf 1126010965704917030) (lf 3473695) (lf 3473695))) (node (node (lf 82209907429036952849072140) (lf 16912769148) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1126004373065261210) (lf 141304022384744) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 7315742795) (lf 108857154650132) (lf 7315742795) (lf 7315742795)) (node (lf 3162451) (lf 909835981346619442) (lf 3162451) (lf 3162451))) (node (node (lf 120409073901723) (lf 119857237147676) (lf 120409073901723) (lf 120409073901723)) (node (lf 581699) (lf 135249057988616) (lf 581699) (lf 581699)) (node (lf 66528440148023) (lf 10335059994) (lf 66528440148023) (lf 66528440148023)) (lf 95668450910254)) (node (node (lf 57727649128485) (lf 9298140910026889052236) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027382927) (lf 7453376395475658784780) (lf 14027382927) (lf 14027382927)) (node (lf 140204578889919) (lf 16509747236) (lf 140204578889919) (lf 140204578889919)) (lf 783715955963707422))) (node (node (node (lf 756688309946753156) (lf 837769597188259894) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 31339772796951) (lf 1318950) (lf 31339772796951) (lf 31339772796951)) (node (lf 137453651968154) (lf 693636807732150292) (lf 137453651968154) (lf 137453651968154)) (node (lf 3522857) (lf 13556596804) (lf 3522857) (lf 3522857))) (node (node (lf 1243022086335823893) (lf 1135039058432458864) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685107357) (lf 74770146295816) (lf 12685107357) (lf 12685107357)) (node (lf 132507057627309) (lf 891795194289356822) (lf 132507057627309) (lf 132507057627309)) (node (lf 3162467) (lf 134148204068914) (lf 3162467) (lf 3162467))) (node (node (lf 846764701413228684) (lf 9297996775047603634216) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1646665) (lf 1062924286098554888) (lf 1646665) (lf 1646665)) (node (lf 113643749955258445145505848) (lf 10335174682) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 963877532305375248)) (node (node (lf 130304007577741) (lf 111061479989322) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978771065127054) (lf 7305586271203111387150) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2105585) (lf 135247849619492) (lf 2105585) (lf 2105585)) (lf 774711505823563816))) (node (node (node (lf 42334217674763) (lf 963872585778118714) (lf 42334217674763) (lf 42334217674763)) (node (lf 3825655861) (lf 17248632906) (lf 3825655861) (lf 3825655861)) (node (lf 14967070879) (lf 1071941381091704852) (lf 14967070879) (lf 14967070879)) (node (lf 3440955) (lf 13556662346) (lf 3440955) (lf 3440955))) (node (node (lf 118209782210711) (lf 7527172381168909221904) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341871) (lf 693629116385280008) (lf 8523341871) (lf 8523341871)) (node (lf 139654084812974) (lf 10066886678) (lf 139654084812974) (lf 139654084812974)) (node (lf 3482023) (lf 134148204068932) (lf 3482023) (lf 3482023))) (node (node (lf 7010483411371519295630) (lf 9150503889449974857772) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 13960290440) (lf 1098955282677137420) (lf 13960290440) (lf 13960290440)) (node (lf 67627146502203) (lf 891797393312874522) (lf 67627146502203) (lf 67627146502203)) (lf 878304192119652376)) (node (node (lf 130854635831471) (lf 76968364351500) (lf 130854635831471) (lf 130854635831471)) (node (lf 14027399313) (lf 1098956382188912654) (lf 14027399313) (lf 14027399313)) (node (lf 3547567) (lf 134148203888676) (lf 3547567) (lf 3547567)) (lf 1080956280485314600))) (node (node (node (lf 918828891648401540) (lf 13691543628) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16711622837) (lf 111061479538756) (lf 16711622837) (lf 16711622837)) (node (lf 1876163) (lf 671764) (lf 1876163) (lf 1876163)) (node (lf 3293509) (lf 16509747304) (lf 3293509) (lf 3293509))) (node (node (lf 17044376608779) (lf 9298077831044803428376) (lf 17044376608779) (lf 17044376608779)) (node (lf 1564857) (lf 891787497707978760) (lf 1564857) (lf 1564857)) (node (lf 2007157) (lf 1107967979624480790) (lf 2007157) (lf 2007157)) (node (lf 3539321) (lf 9224480033421971603530) (lf 3539321) (lf 3539321))) (node (node (lf 319523) (lf 8043699252721969889338) (lf 319523) (lf 319523)) (node (lf 59928551710733) (lf 1062926485121449996) (lf 59928551710733) (lf 59928551710733)) (node (lf 114852675792886373586534460) (lf 4563714084) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 810737553593761820)) (node (node (lf 11879702697) (lf 141296774184974) (lf 11879702697) (lf 11879702697)) (node (lf 65426780905495) (lf 78072305303566) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277077) (lf 15972810790) (lf 3277077) (lf 3277077)) (lf 1135001675037114412)))) (node (node (node (node (lf 106663500726404) (lf 900818892459933748) (lf 106663500726404) (lf 106663500726404)) (node (lf 64325255864357) (lf 294945) (lf 64325255864357) (lf 64325255864357)) (node (lf 50033349713947) (lf 1062927584633438222) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195173) (lf 135247849914406) (lf 3195173) (lf 3195173))) (node (node (lf 114908697059469) (lf 981902379597906006) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094124085) (lf 630578717038575624) (lf 4094124085) (lf 4094124085)) (node (lf 1941613) (lf 1107996566926999572) (lf 1941613) (lf 1941613)) (node (lf 3293523) (lf 1107994367903711282) (lf 3293523) (lf 3293523))) (node (node (lf 981886983952629915) (lf 95668115193886) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1663171) (lf 74773770420232) (lf 1663171) (lf 1663171)) (node (lf 1684415537855774774) (lf 84667898560538) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 734173610343907344)) (node (node (lf 89464347826477860678582280) (lf 9372062994310682837068) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13624729743) (lf 78067741655054) (lf 13624729743) (lf 13624729743)) (node (lf 140204310388927) (lf 111055640870948) (lf 140204310388927) (lf 140204310388927)) (lf 878304192522305566))) (node (node (node (lf 1006739467) (lf 13087719478) (lf 1006739467) (lf 1006739467)) (node (lf 65424633258023) (lf 17247830054) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369933) (lf 891795194289242132) (lf 8389369933) (lf 8389369933)) (node (lf 3359023) (lf 15972810820) (lf 3359023) (lf 3359023))) (node (node (lf 1237015) (lf 1144050655733727352) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 1098953083653881864) (lf 16980091061) (lf 16980091061)) (node (lf 1080994217999302828) (lf 1062931982679572502) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3309923) (lf 1126030756914511922) (lf 3309923) (lf 3309923))) (node (node (lf 86440483642843358226989070) (lf 8855337967672552390696) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 40136939708425) (lf 1098953083654569992) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153058410315284664) (lf 10335436826) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1134996725959720976)) (node (node (lf 129754184654988) (lf 88519813136392) (lf 129754184654988) (lf 129754184654988)) (node (lf 7583965261) (lf 693632412504244238) (lf 7583965261) (lf 7583965261)) (node (lf 3219847) (lf 108858631045156) (lf 3219847) (lf 3219847)) (lf 878300894658461736))) (node (node (node (lf 42334217805837) (lf 1116994973108994106) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639465) (lf 1319016) (lf 3825639465) (lf 3825639465)) (node (lf 2089183) (lf 129749620129812) (lf 2089183) (lf 2089183)) (node (lf 3350935) (lf 134153975529546) (lf 3350935) (lf 3350935))) (node (node (lf 963870386419851410) (lf 7379400274593406222360) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819325087) (lf 74771354386440) (lf 12819325087) (lf 12819325087)) (node (lf 111225898279994892218925104) (lf 10067181590) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3277173) (lf 909835981883523142) (lf 3277173) (lf 3277173))) (node (node (lf 8191210140627843072142) (lf 9297996778346138517550) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 58829040082955) (lf 9395535884) (lf 58829040082955) (lf 58829040082955)) (node (lf 140204713140411) (lf 1062934181703090202) (lf 140204713140411) (lf 140204713140411)) (lf 13087473688)) (node (node (lf 1450033) (lf 88520081833996) (lf 1450033) (lf 1450033)) (node (lf 185823505571906) (lf 108861181181966) (lf 185823505571906) (lf 185823505571906)) (node (lf 3457291) (lf 135247849914404) (lf 3457291) (lf 3457291)) (lf 783720904101576748))) (node (node (node (lf 17043571204107) (lf 1080976068271767587) (lf 17043571204107) (lf 17043571204107)) (node (lf 9150418326558640242840) (lf 141303216980036) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 133056209371298) (lf 16375513108) (lf 133056209371298) (lf 133056209371298)) (node (lf 3260743) (lf 134156391448686) (lf 3260743) (lf 3260743))) (node (node (lf 50029725442059) (lf 86871887822876) (lf 50029725442059) (lf 50029725442059)) (node (lf 1548473) (lf 1062924286098194440) (lf 1548473) (lf 1548473)) (node (lf 139104933028083) (lf 1062931982679834646) (lf 139104933028083) (lf 139104933028083)) (node (lf 3309947) (lf 135247849914450) (lf 3309947) (lf 3309947))) (node (node (lf 1315079681179164706) (lf 9150566947541339553850) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 59928551661581) (lf 111060070252556) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664527037) (lf 134148203528228) (lf 139104664527037) (lf 139104664527037)) (lf 10940022812)) (node (node (lf 11879686289) (lf 10804822036) (lf 11879686289) (lf 11879686289)) (node (lf 135254830145734) (lf 891790796243107854) (lf 135254830145734) (lf 135254830145734)) (node (lf 3277079) (lf 111055640870950) (lf 3277079) (lf 3277079)) (lf 837765199141748782)))) (node (node (node (node (lf 40133852274697) (lf 963869287243235380) (lf 40133852274697) (lf 40133852274697)) (node (lf 12617973941) (lf 4563697697) (lf 12617973941) (lf 12617973941)) (node (lf 104576584825608357357895706) (lf 1062927584633618446) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162407) (lf 671794) (lf 3162407) (lf 3162407))) (node (node (lf 114908697043081) (lf 1144031964036055126) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094074925) (lf 630578721601978376) (lf 4094074925) (lf 4094074925)) (node (lf 68727060930637) (lf 134148204068884) (lf 68727060930637) (lf 68727060930637)) (node (lf 3318163) (lf 1098989367538040882) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 8043591150937750011934) (lf 15944730714125) (lf 15944730714125)) (node (lf 178125984538690) (lf 74773770567688) (lf 178125984538690) (lf 178125984538690)) (node (lf 1144050661371822294) (lf 1098962979258662938) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 810737552788455440)) (node (node (lf 11812544648) (lf 9298239994716249522262) (lf 11812544648) (lf 11812544648)) (node (lf 16040845511) (lf 78069889138702) (lf 16040845511) (lf 16040845511)) (node (lf 9445881518900173848766) (lf 135247849472036) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 963859941058854942))) (node (node (node (lf 5033287691) (lf 981891933365026870) (lf 5033287691) (lf 5033287691)) (node (lf 93696104730989123407757334) (lf 557089) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6376087639) (lf 1071939182068416532) (lf 6376087639) (lf 6376087639)) (node (lf 3195187) (lf 111063962566726) (lf 3195187) (lf 3195187))) (node (node (lf 47832447049751) (lf 85771570872336) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 82472499068936) (lf 1564735) (lf 1564735)) (node (lf 62129856929839) (lf 10066640918) (lf 62129856929839) (lf 62129856929839)) (node (lf 3309929) (lf 1126010965704917060) (lf 3309929) (lf 3309929))) (node (node (lf 86441664369572614550765582) (lf 8855355982071061905448) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 48933166948361) (lf 8707502790911056789516) (lf 48933166948361) (lf 48933166948361)) (node (lf 69827377979483) (lf 134150754304026) (lf 69827377979483) (lf 69827377979483)) (lf 756694357796782104)) (node (node (lf 26941189316623) (lf 17248092168) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965201) (lf 909805195020763150) (lf 7583965201) (lf 7583965201)) (node (lf 3285391) (lf 111057654333476) (lf 3285391) (lf 3285391)) (lf 878304193193394216))) (node (node (node (lf 95118293082253) (lf 918844288233209928) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639529) (lf 17248977012) (lf 8120639529) (lf 8120639529)) (node (lf 1827025) (lf 5503238164) (lf 1827025) (lf 1827025)) (node (lf 3473729) (lf 15838576722) (lf 3473729) (lf 3473729))) (node (node (lf 84628054252200188107210760) (lf 92369177608216) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325175) (lf 74773770305544) (lf 17114325175) (lf 17114325175)) (node (lf 1153054011731837136) (lf 135249997512726) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3252619) (lf 1107994367903809606) (lf 3252619) (lf 3252619))) (node (node (lf 270361) (lf 7896026217641687826484) (lf 270361) (lf 270361)) (node (lf 12175328511995280900106) (lf 1062926485121433612) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1144052860663513274) (lf 7453376403172240179226) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 1116982327987077144)) (node (node (lf 7583703087) (lf 88520215658510) (lf 7583703087) (lf 7583703087)) (node (lf 48934106587159) (lf 129751902421006) (lf 48934106587159) (lf 48934106587159)) (node (lf 3244303) (lf 1126034055449444388) (lf 3244303) (lf 3244303)) (lf 900814494413422636))) (node (node (node (lf 1215997190170861578) (lf 14362632278) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 67623924949019) (lf 141300532576326) (lf 67623924949019) (lf 67623924949019)) (node (lf 66528037642281) (lf 111055640870932) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162443) (lf 137455463252086) (lf 3162443) (lf 3162443))) (node (node (lf 50031738740763) (lf 94568469331996) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515697) (lf 9127362568) (lf 1515697) (lf 1515697)) (node (lf 9298276040563618513076) (lf 7453376400973216923670) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3473789)) (node (node (lf 1324087979945549858) (lf 8855355999663247949896) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 130306155323533) (lf 130851279847436) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153060609204256956) (lf 557092) (lf 1153060609204256956) (lf 1153060609204256956)) (lf 981891931620196380)) (node (node (lf 16174686353) (lf 1056788) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568553853078) (lf 1071934784022282254) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3424537) (lf 6979878950) (lf 3424537) (lf 3424537)) (lf 13087653934)))) (node (node (node (node (lf 1188989886728962057) (lf 1080962877555081268) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16376103093) (lf 130852689133604) (lf 16376103093) (lf 16376103093)) (node (lf 137453853434058) (lf 8781713106670514438158) (lf 137453853434058) (lf 137453853434058)) (node (lf 3309863) (lf 16375513138) (lf 3309863) (lf 3309863))) (node (node (lf 7674638256168252833928) (lf 1144034163059310682) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107757) (lf 639585920856735752) (lf 8389107757) (lf 8389107757)) (node (lf 139104396091621) (lf 82465922514966) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473761) (lf 130849266352178) (lf 3473761) (lf 3473761))) (node (node (lf 85837127663781805736230924) (lf 95668786282536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468220762355195970) (lf 891787499989942280) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1144050111280234678) (lf 84666959052826) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 918823943845543952)) (node (node (lf 59926672416805) (lf 9372063002007264231514) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071978771065159878) (lf 1107963581577723918) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1056881) (lf 6979878948) (lf 1056881) (lf 1056881)) (lf 1080953531370700830))) (node (node (node (lf 15944059559947) (lf 1144014371850010678) (lf 15944059559947) (lf 15944059559947)) (node (lf 135252682408119) (lf 17248600134) (lf 135252682408119) (lf 135252682408119)) (node (lf 8523603999) (lf 84665750994964) (lf 8523603999) (lf 8523603999)) (node (lf 3391797) (lf 130855172161606) (lf 3391797) (lf 3391797))) (node (node (lf 87421443301523) (lf 7379454313390888255504) (lf 87421443301523) (lf 87421443301523)) (node (lf 8523341883) (lf 675614717875765256) (lf 8523341883) (lf 8523341883)) (node (lf 17114734831) (lf 82468875321366) (lf 17114734831) (lf 17114734831)) (node (lf 3342703) (lf 135247849734212) (lf 3342703) (lf 3342703))) (node (node (lf 105014032031887) (lf 9298239969427482083368) (lf 105014032031887) (lf 105014032031887)) (node (lf 13960290502) (lf 76968230027276) (lf 13960290502) (lf 13960290502)) (node (lf 68727731871803) (lf 891797393312727066) (lf 68727731871803) (lf 68727731871803)) (lf 810737553325326360)) (node (node (lf 91277957943850287122137102) (lf 1157533965012746248) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712273) (lf 9529769998) (lf 1712273) (lf 1712273)) (node (lf 3350935) (lf 1126010965704917028) (lf 3350935) (lf 3350935)) (lf 11275624488))) (node (node (node (lf 112711552835717) (lf 981894680869027912) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416639129) (lf 141303082745906) (lf 12416639129) (lf 12416639129)) (node (lf 1712289) (lf 409620) (lf 1712289) (lf 1712289)) (node (lf 3178821) (lf 16778215506) (lf 3178821) (lf 3178821))) (node (node (lf 101165808427158) (lf 6715425574329711493144) (lf 101165808427158) (lf 101165808427158)) (node (lf 9371806279240076607646) (lf 1107960283042971656) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16577896691) (lf 909809593067388950) (lf 16577896691) (lf 16577896691)) (node (lf 3424633) (lf 1071967769371230282) (lf 3424633) (lf 3424633))) (node (node (lf 1319065) (lf 131953475846196) (lf 1319065) (lf 1319065)) (node (lf 119860459299010) (lf 891789696731234316) (lf 119860459299010) (lf 119860459299010)) (node (lf 2072701) (lf 9076707896060143026202) (lf 2072701) (lf 2072701)) (lf 756694358065217564)) (node (node (lf 3288670225) (lf 10805690382) (lf 3288670225) (lf 3288670225)) (node (lf 47834326425623) (lf 137448483930126) (lf 47834326425623) (lf 47834326425623)) (node (lf 3457297) (lf 13556596774) (lf 3457297) (lf 3457297)) (lf 963864889196724268))) (node (node (node (lf 95668115996815) (lf 16107462768) (lf 95668115996815) (lf 95668115996815)) (node (lf 138001394393243) (lf 1157560357721391178) (lf 138001394393243) (lf 138001394393243)) (node (lf 1621357445551554600) (lf 5503483924) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3293515) (lf 6979878962) (lf 3293515) (lf 3293515))) (node (node (lf 102815008792731) (lf 102265050841116) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105521) (lf 9127657480) (lf 2105521) (lf 2105521)) (node (lf 1135043461982748852) (lf 9076707893861119770646) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3383707)) (node (node (lf 31338833174565) (lf 9298239987019668127816) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027415751) (lf 76971317280780) (lf 14027415751) (lf 14027415751)) (node (lf 115457138711704186097745982) (lf 852004) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 1144003926019784732)) (node (node (lf 1378133375436873762) (lf 141303082745876) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 8120901705) (lf 8781541969884674048014) (lf 8120901705) (lf 8120901705)) (node (lf 3473693) (lf 135247849619494) (lf 3473693) (lf 3473693)) (lf 981891932828155950))))))
set_option maxRecDepth 524288 in
private def p26894 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x118c7d1860c9ec305947dc493d8b4a16844b1899f08ee24f27a8c459083d266e2d385a312c6266c29c896c9e0b0c1c7b08ef893330c1c7b38ef88d771b5c35d46ed9dfe1982354c6a91ea1152e2a58f050dd925f60b48f2a9273169c2d2897d133211ec49c498d82d2263278cc5a70b4a168c78c4f0f814204e4067468f860e3c3a1e8c68f07a1186630c817692cb296417f82ed05f60bd451589651f011ac635884629e33268449f847b12fd25a62a2853f1329259e2d1822112d214dc4b346ab8d563c62784c1671edd250e2318f090639175e4bc8943093225da2d8c12d00ee000c2d885d69f97005c0ed80490bb9133e2cf81e108f2133a7e4c44b07dd3f1e15a8574899b167c2664fc5878e026a094c15d02513f0e15085649f83180c2fa4fbf818a097c06f4fbd88920eec23045df88aa177c09b4c758416084c63a4f5b89c6155a310c62102ed182e7ad860a9f7706ac1bd84b0932b168c2d089949f371b242f0c6a30bc129fe0f183b7010d29de0ce806a8c031be4351860094d7137c2374311860a0594188460b8b4616842ac45c78b8e182a4eac9d506ca29aa539c47704ae25d67b884ce9253258c2d285a112ea11dc4944a01835612b24d2c2f505da0a12312c6c70c49268e17180d70caa17de37085f68603117418082ff00f602724b1c5a70b42168c4d285a513460bec17a821712c613a427c8a0094cb1954171412586020bd407e812494bf263c27c46a18d420b8a50ecf9b05c517760ab80d9011617dc37085dc8c831bfc32049ff86020bec00880e28bfb17f408e46e58dca17e635185f8937728ec51f832d14a1252e06280e08acf13a42b34699929626ec532833114d1177e30186988b87170c2ef46038dfe180a4c8c50f0c6e1b5637586d4931b09dc795494b93760ce44a5495d94e60d8c53f494b865e29da110c2210b42169c4c685a31322257424c8fb1129525761108a5f143a16844c7895d041227fa7dcc31714c205ba2f1c5c70bc50c6e18d8fb79e12118a27cc5a50b4613e24b2c23f045e25927dac65f062d1a9e35384629f6700cc780c4631e020d5a110c22114ae169c2d184710955263e17d82f5042d08862d285a1131e168c4c882fb05ea139c274822112b91b162e186c49f630bfc17a81ac937f16942d08518937726fc4dd832d138119d637184ff8d8e19d227cc4ff08ca13e27d7c011001d189e2e386269f5b028400749658b4225927d5cf1b0cd53ea60f183b7099d159e14d85669f4f1b74379c6f50de50c4618886690c2a05c2530c6130ccf1a5c3334a2189d228065108a01041229827d2c3130cbf118c32f8fa38dd21a9a7d0c309006e0d5a7cfc5a70b4612aa346c3d10b6b000c34686bd0b693e7609c810c8cdb117400883468b931ba42e446218c4219b418f4901842605c247cc5a1089e118247ac8f5052a0a4447c48f591ea0a7c4804f9b8b8219527ccc2ad1f2f05740924f9388aa3e4c2be4f9588aa16047c9c6fd0d3127460ae89d09f23057415382cb06053e3e17b82e703893e36270846e93a3110c23049cf939e274418144dd8b4e1372329c65305c53e2e26484ba9b7f36fc1714f89861a003a7c1c4e30a2d1b7e2e386a48b83170436f45fd88aa17f437a869a82373e0c08d46a18ca618ae37a862a842b0ae410a45c58b8a1a8422a4dbf8ca21bf637f86fc8bdb1bac2f6463f9b96103c6df4215851e091c0fc82e3042a18fc37a86529f0f138c2374f85855608620a3c15b028d3e0e30082e30b8a19627c0ca3514660c0a515ca2714560c0a7bfc2cb050503860af80e09efb19ec3454f7b8c363de636b85d69eef160c28f46438dfe190a2c0c5990b013dd637a85fc9ee7167c2668f7185c61b1436386568b771a3c27685bb0da13dbe30c81749edb1aa42314f6b8c3a17be35e85ee9ed306ec4f14f678c720c72338c6970ce13d9679986169ec716944bd45bf8b7e18827b0c621064219b62df86728b5f16bc183866d06413d7e1858f588bab1bac2ea46398ce21a5c30f45b78c7216dc7aec5b500053d6e22c84209eb30c841e88f578cda1bac344467b8dae19ea7aac3170b57197c2d585a98b52000a7a9c65f0dd218d279cc1671e713d4624184628c2b16fc30a43cf86160f3a7a7cf1b0d0d086e17d82f504353c4e0018f1302e1179637485e482f3059c0bc4f4d845e0f747a24f4b8d2e1a3a356c463079e1ab47a4c6bd0d19186623186190dd61aa27a3c2830aad3d1618583d103fe3d0e34786970c7505e60dd81789e4b3c942ab4f41830605da79fc167045e3cae2318f2b03fd3cf608b80ac9e773bfc31b4f39845e07fa79bc6ad08c53cd631a8f338dd21832798c21709ed3cbe10581fc9e033c0433d4f2d88c607f4795c6ad1e531af431c45b18dae16c2793cf1f06b53c9617a82ed050519fe34b867e9e470c241b183588b670d6433d85b31e4316c40014f1f9e0a19ea33ccf070cf13c7633b8f1b8dd2197a78cc30908c53c5e0bc8f0b9e16186278ac4630d5e16e62dd85b900053c4e30686e90b513c4608b80509e1f0c84786c66d1e1716bc2d6c5ad00053c263548f078dd619b2782c5b31e071aac2314f018dae1aaa77fc6eb0c313bf60b38a2a9df7120c5294ef982ce05e20fdc16903f50f2e18583ca9def0bfc17681c49deb0ecc0f0847909993bce17f82fb03293bc622e8323067d) (q (ReplayFast.packedGroup 6 0x28540b686130cce0c5a272c5a50b4214741118a35142a1ba44fc43f3824a11942d185a7095611741bd84ad00be0c34236800f14be0bd417684e507e60284305c2830c150fce09284650b46169c255845d06f612b402d805f08b20bfc17d83f3064a06541a3903381be009a809c07f07492a16543857b1509267e2d285a1132a267c27481fb1f773d0c1e74fa58c1e3bfc0bb4a8b9e1605da517ceff202528362d385a314030bfc17a8a00824b117434c8459024a0e7a4e0c69914a926ce2d385a308ba0bfc17a8fba93630f7c35e4935865a24c2499cfab0639049609289bb147628fc498c31d123b3fc4335421b865a3e92092c45908ba1a641d3830f0b4e168c17f82f506c212c4255846903560cfc10d8125123a24be50a9033117d247604688bf136228340c28a1a917f22fc4e08183136522fe0c0818b145d1a662d385a1098d086e22e833f0b4e168c1b084b1091e16942d082ff05ea0c3c1a48395095611a423881ab024a22fc04686990436247449a8931126624bc49084b909d22a2a45fc03d08ba0cfc03688bf0d3240ce008802a824b0bfc17d819b00220234032800f024a01fa45fc5a70b4624bc49988bf075e10bc53f83710d06176a818c4c50b2d279e16c814c93cb27944f38460a05f0b4c816c25f047d40ae7a583caa053113c1cf50278de6194a812c22f02ed408e1678282a04308d40bb501f877a137280ec2a30505406e11881fea033148c2405017845e07ea80ac36706c62d72809c22302ed40461978ac6a01f338c1968cda9fcb0f847f2500d87ba0c7a805cdbf0afd402633d8358a00f0c242d586cca00b10141e75003879a400619383d306493ffe1e983209ea73d4c0fe4ffd8aba155415485769ff700440164ff984c214ba7facff500c93fde189824394c205b2120c24305ce09021ecc32d06250cae19583d9063d3fd615881ac9fe708c44be4ab9845e2ae27f8cf1b06253fbe1e6868b0cf60d5a7f6c5ab06251aae1ab867b0d5513661de84d89fd7132423f4fe9821a05742304fe784623f6a7f2c23501791ad619283270d693f8e117850e9fc306040b64fb79f6e0c827efc2351df13f7630482e28c9718243254f0186120d8c78046af9e921aba7edc20b03f53f6612f80ca8a1b143423d81769f970cb418f4fc7811a00aa562c33915893f1629184ea8d8f1b1c231467986ae19e41904fc39eae0f327a6c5b91e6b18ec0fd4f1d827201fa13fc27f1e393cbe10681fa9e3b0a0418146dd856a04a22b1c6dd0de6158a539c18b02d91bfe207832507a60d6c7be86ae8deb3d2c30946e984121ba2375c20d079a3d0c0fd46e983f63cd40b846d78daa1432318c6310b791b3e18580028d9b0d8c18b46c79e960f3235ec3cd1e9e0c5a35ac3570d673c7418946af881e0f2a351c1e114e5046e0aa811a8d2f0ed47e5465d82ce3d32327c59b1f85159e2ce8566862f0c1418b45298b3a14a2293c59d0a4d04760aa811c823f055408f457d8b3215f22bfc5990afd02160ac8084862b0c1418a4313860a0c4a292c59d0a4905b60b2816c863f0c1c18f416f82ca05ba045c1590115021e0ac808681b3055c06c40d782ae035a2b1c59b0ac515962cd856486af0c241ab435986120d621aac30906a90d4e184835286b70c241ad44cb8b3e132a326c65d0c99182635186088007193c001463d8c9e18f22f9c64f0be517ae32785ea8b9b193c2e645f18d2e17c22f4c6970bd1174e34b85d280771b1c01d46858d8e1a12318c6c70c6118b6363862c8d2b1bd434a46838dea1a0a322c6f50c891a4e37f86928d4b1af436745fb8d7a17ea2f3c6bd0bcd174636b85d08d3f1bac35a45cb8dd6172a34ec6e90d991a6e37486b288c71abc23144558d4a115232cc69f08a9195e34e84548b9f1a6c22a42e38cb20b8a2dec65705c500ee2e7803a800716f400143cd86160f32098c153026104ce0a98132826b054c09a412f82a604ba044c15901113cae0b48f2e83fb05a40fe417782ce05da0bac16702e90c861838320826f054c09b44cf89123caa1d9c3b3099d3efe2d18fc69f5305847e24a7f82b229fa77ac59f1f5124060b28900813f058404f409d82c2027204dc1610135048e0ae8122824f0574093414f82b6053a0a5c15b0295136e2d384da89b3169c26c44d78b4e135a370c59f1de90c96186832481c7057c07140dd82be037206fc15f01bd0d7e187835e8aef168c2bb45338b4a14ca2cbc5a10b2d14c62d285308a5f1694297452d8b4a14b20a4c15b029105360ad814c8b2b16842ca45938b42164a2c8c5a10b2115d62d185748ae7168c2b945718b4615c236fc15f1f7d195617186550c471b84311465b85c6115436f865a8ca319441714fd785c6197432d4fd5811a019a7e9c0a10272044a7a0c1671e813f4624684851c953cae2418e6c87530c1c1ee8f2a874706ec6ee41cd8752115c1d141c983920ba40e64a7d8916120c53e4621860e1882317c6ff0c5d3f3e783860e8c43059c3104f5982d23d12795c40d1eb10f460b485a50b42146411184630d5e3cac34b896907a1152e244857b0a953d6e2d185a11eb52a26242848915113f360088fac9f73168c2d0841d09c615527b3c1651ecd16c601a85b08db31af436c417182ca05c27b7cf6f14b13e8e20e85549edf29341ee8a3e83ff05a40ff431d860e0c727b3c1710c1b) (ReplayFast.packedGroup 6 0x2334306c017068e25da1bec9b705ea0bfc02981ad1186236c00b80150cd9088622e83d100a606cc1bc852306fa293452d89a51ea210342d18221130e14e44b3452380a6148c529437d88ca168c2d085550aae0df4082806a8367249c4e6836705da168423281b305ea0bec17f85a31f0215540b48927090e10141848ef686fb16842d184651e4906ce306830903662a1c2468a1b13a605947d941b380a60f4422e837d036621bc52d41b380a60bd417f81b30b46266c4a4486f891a0f44029845d06fa088429b83530cee3ccc02982f505fe06cc1e8845d06fa169c2d28a15133625144a3847702d9183617f82fb05ea0bb43068367139e0d8c306c05313a9066e1e8819b148d13fe0088fd48647059419144599e6605ba191c4e908b1066e0298a5303360c8c537419b89fe13240cd44ff864629a20cdc45d07a2014c1bc89510a46066a22cc60d02dd0c8e52a895106c611741e8805306f225e40cdc32305fe0bec0cd83d100a6169c22e8459128a266c0088fd507490cee20783ce86472954493897910de2a0c18c892707a2119402985a70b4a168c2d0845d134224fc12b89370a02145c191897f1e320ffc53d85270dc613fc19d837913150cee1d68363067524de22e83d10b46169c43785a513422654493805306f2262c4ae8503132e28d477883631e3229a2437ca55124e25e449b85a10b4611942aa8405146a11741e8805306f2249c52a8a7d0a460c242d3886f1ded24de4b18a35061211741e8805306f22a0c4938a5514fa169c2d28939150a24dc184805307a229f42bd8537144625740b28ef69273258c184845d07a2014c1bc85a708b2107c49c8a69150e0d8c29b898492730f4422c841f08ca16842d2851712c61174029837914fa169c49c8537126f29d44b98989126e3bcc23d831292730c8c49c467b8cf600e41ad4ef79e3e0d4a779c86f0cbd2a0e1e8845d08b20e7a540cf3714c73ca40fd4a3587a2291a4a8c0531f610f462d385a107a2254426343d187a229524b2c30b079e1a1c7a48f1b1e6e125418b424384860c521e8ca4d146a249c24184650b4a168417f82fb05ea0bb418583d1146a14d44b243d18a2e0f4c1e88f80946b11942d085a3146a155452d4a3588ca168c2d0845905ea0bb451a8f47084528d62028927090628d45418a63061605a43564a5f9e920f3a51ac4650b4616847d14a0d80b201fa503c56114ad278e4a884c714a926ce4b18979899229424bbc5a70b4625dc24c8978933b120c0dd8f089337294c50a81a31399264e029845d06f125ee094810a92e72a041b18a748bfb055414e804f0bf925be1428970924f014c529452386c628ea029c9270a46014c1cd8ef6927b060c0ba49279ec6014a291c9bb0a4522b6109816e8a47148c528466d9fee2852291c5230cda22b47ad893d14b63bcc493493d8a4619b44568f5b141a3d42456c1690b4a168c2d082f505da09c414284e30aaa145c28c840507a6088c7a28a4c8cdb0bfc17d82f505da3e02291c5a50b46168452688ad0a4611c427085570aaa13dc1388405040228d4305cfbb03f9148e52688ad141a169422e82f505da296452b8523110625ec442833f064619b44c983e1140e3eb430546b982ea16fc35c48ad915a296a49dc3090b6524a6238846e924f249c494466d941a19b44d94929925225a449e49278b4e16942d1893b12d214dc4b8897308ee249a49dc5a3133625bc23b893b0a7224924b7c5a50b46267429c896e915b297c02982ff05da29644568a57038e117419f84711f3e0d845068a47091a0c2417f82fb05ea0bb41cd89e31f4219ec7c081691e0522b65068a47091a0c2402988ad0af6295417f82ed038a3bf41cd846307e628fa456c523141a291c18480530b4a168417f82ed115a118c3388f63038a0e6c18e8a3e9ec70bfc17681c689cb139452a4a5f9ec6297c52b4f6394b2148c7b14a0d92a2014a4dfcfc30641254617f82ed038e0e540e2469985ea0bb47ad8fb905051476096807687e719c418e412586c20c4a029ca0d00a611c452b40538d322954092805307e6168c2d082f50a3a122452c8a5b137e155c7dc8f7e8a3b0fcc0928a1514760c140b285a50b42118c7a58a590a2e29341e983cc824b1a6452a8053024a25441c7851c92a3294429185a512a1283602985a70b4612ac1ba8a0c9ed318ec0ff49c1837605d2497c0350b7122fe7a58667079612c680083148213197c18a40538d32117422c83a513820bfc17d892f0326049450a88bf1ed216842d183f30962155c2aa84590842041c186807f00a604227b4c5a70b4228063e387cd09721eaa497c5a10b460fcc25885570aaa116421081071366049418686990b4e1174008810908d212ac256805b20250426084800e8963296c34c892f14a9014e4d985a70b46014a02ac6f30b9d014e02980550961267e77a8f9b14fd24be29a892f12cb13944b2492f85da0bd417d82ff1f02291c29a828507e616942d185a108b226fc28b841f149a088c1e9840d13363d641e586910c7a07ec100892f133e295c23884f6925f12e449749f982d2118a4a9c40d07950fce1f98a3a925f14e44a943f388ca168c2d384ab07e60dd4500451d85fe0bec17a82ed1ed228aa272ca5b0af629621f9c12508ca168c2d384ab08ba0dec256805b033a0d841f982ff05f613941918195125e))) (q (q (ReplayFast.packedGroup 6 0xaf413e864b026900fe202845b149600fc21088b502c2056c0ae88c500c600140858271142228cc46089f4918b06744b48a110a6e27d22ffc2710c1500fe0b0815b05fa0bac01f81cb872a071c03f403f83960c641ae816102ba117c46a8065002200fa1a0cf57079500fe1a0803f0bfe28e229bc2090a6d072e17c82f305fa0bac51e81cb14552306104860a83970d741c7838d11aa0bf417581cb05f205840ae806900ca0674008819311c623044eb89ef135a06047f08f65138123060b0815f118227644d781bb123e237400a88c49183058447888c1118a06040dd89aa91e3056c0ae815f121e060447988d71216247c481892b11e1243e0ad89ab14aa01bc487490382be235c48f801714a9238e0b0815f14da287c4e181811182235c00b824291b305840af8011005100fe01f80e691ab272c01789de918f0f7c11686ea8083122479b403f82c2057402088c7007e240a31cc6390639233e0c08ff69193290c01c8a08916b272c3a5c033148517fe19789b481cf058407388c88b9717dc532419b887e0b2409a40e793ea28e450889cb002226d40af815b116a23540ae88cf1396066c073806f062a198433485cb0bd6007c05581df053205ac46c805f11c610c41d8811d0bfe021a0cdc0111372057c3a58979033526e60af874b12f226e450c85a90b92007c0c08a2c91e3116c0b0815b08be06d403989e4916b23c44e580111169279603f89e494ab05840ad81b500e201fc4d548f1939600444788015136923c652a82f902ba0bf449588f094ab0be40ae82fd135e005452a88f1832623c252ac9af002a0be417e80a514aa064c4904a5585f20bcc10b4a538b6e07fa495c0a5128922d617c82fd145a26e450c8193030224aa020c16102ba010402288b4934b0efc4d24a51860a16e20d8c411079506be0d782f1036129360168027078e0a2a523c1e3076e133251fc46b08ce13d427d82af04c60a2251dc30d146b11241f74a23861a0fba510c073058a04da50dc30d061e0eec1d04a1588a6053a503c411079d27fe1e689fb9e9e0c524f1c6670d6d265e4cb84db079200aa4eac5c90039274e1ef83cc89af0ef426b49d185ba273e229814c939b0efc04f49bb865e24c24dbc36f126926ce2ba84fc934b07a403d809a93170b6c4c549a18bd602b24cdc3390625265e1e284da8d373a2c1978e7e8c9319ac34d8fea8c5b18b4324499587720e924c9c16502d235d24c7c5330a31165622785949317113c8184987881a261a4c4c32d0629195632a818c930f0d6c4c2cf7d0795260616a80c7089a053a314c62f0c5125fe2f5869092f305a4519497792e20c5a4b9c361062d25c67a783ce92df0f7c7af496985f20bcc17e82eb1f01259e142810a92c70ef426181eb09b52586196847f063a19c435b495d889a05224adc0bd064217cc339495588920a2a4a8c5830a2d253e0028f070b963bfc18f801f02ee0f4c4a6c0d1044603324a3c3091e4d250677f8f07063e141c0bb493f82ce08b45454927811a004427f88a580ca1a661588f968b57098429945a38a2a3fe22d0c2b9048e194a2acc433009e127408e86010ac913e606080de89cb094c274852488c30acc2548574860709b407142ff80d601940f7809c80a7014c7f4427f80a609fa17dc0531f790bd602989d085db014c7c8428b80a61182144c0530605087e14482e50515087610f82ef0439066e2d5831480a7066c02985a30b420bfc17d82f505da293418584e514b23e0427c84050ab209c434c8a3f127e295477d8f3f14551a6652684e514b2169e1ee89be89f3293427284f91ede3d7c51f44f980a6293477e830b127e295477d86ac89cb13e434c819b89f2066c1c68a5b124e121450a8a3f02ca0c1c7b68f0713760c720cdcefd149a0c2c52d80531512118c7a589270336258c4ca849905ea0bb41428a4d14b6014c2d082ff035a0f3c4a08405128d066e0298a530b4e066c27284df140e296a2d3c94d14b625a452a8a4d0616014c54485a70b46294426488a50d59253652a82f505da0a142d385a305fe25c425c81c7129d252601785b88337014c0cd8a52928f16844b485391299169618b86670da1158627683cf1e961b4229bc1710dea0f3a0cdc19b09f2169c2d089e28337296c0cd85610a6e26ca2b0ca5b033625a42d385a305ea0bb44ca8561097225ba2b0c4b50b4e168c17f82ed038e25e44aa419b896a296c2d285a105fe0bec17a82ed033615844ca84e51f02145c4a383d302d2296c24284631e960f2c5264947861629320cdc2f5033616942d182fb1e62295a4a2c31514c205ba49fc38d09f124e61828f1489f3264c4938a470b4e168c4c784f912720d8c4fd8a7114ba08344af849712c124e62d285a313062604510895a926f10fc1648f928aff0b242bf465f8cbe0c5a473c30d08dd23967b6869f1fd5233637e857e919711b42aa81070aad230e046802890df0d3478a466d823a29fc2ffc5c30bfd197e0b2865e8c331334306c6c50dc5148e0b386188a3b06140ba445d86121ab21e8c4cd1f3602221bec22d03f50c067cb806484430c14358419b87a2066c52341b3806a14720cdc1b3147611741e8805306f2148c52985a70b42066c26382ff05ea06b4110801113fe0c044db837d0cda1264472860d119519b62d085a70336131c180845d07a2014c1bc85a311ce) (ReplayFast.packedGroup 6 0x2dc05a88d2973b120c2314b9983d202725cacf51173a08245f54a5782de295c7a88bea97230a940344a8b82de298e5318610950f045403541a98352069c1444a5b8d0e28be7998f1b0d3a05bc4f6c31508f613aa4f5c3cf065a27ea4f0c6671e96277618b8a81079d22962c1851890df103c1ac46cf84160f342dd86871e663c6c0b8849d062d18a64c98f2489230c14231866709221ab2119c8a500cd083e1978314837308cc5df8167037218a43678c111826300c245820e8d9f1b3c4374941864e3dfc19246cf97b21b3c499c16709630c1423186c70cce12c2437c9330d9e21bc5e8493398462ffc60c8f0304162fa2367c48b17a118a60b38305177a2ee45db848b08bb118c358866708ba0c5c1a686ce8423184c0b741b9977e2ecc0dc8bd2841f0c1479b84630d621a943338615062a18a4275816f08f630320dccbdb02ce08cc5418bd909062f5c4778405079e1a243438eff1e662f544f089dd030624f40b7817702da06e4160820f04221a840d2462984262e6a248c40512e508ce5178bb3092208cc3148bce8d0700e400146298c522f743418bdb07a60c9419383150cc21a7c5ea818320311a0e1e98bc7064a0c9c18a86650d4a1a0a314c62912662f6c4a08c0d03062e6c10988ad1e4e3f124a0c1650d8e0f34343869d1efa30145cc82131f8924ce5e38bc3079a1a1c34e8683978a2e447e24629981630540b28f7d0d8d12461198a86865310141af4233976628bc1194243880a3d7a119cbc9065212441198c1b03060cb418a86610d3e2502119c48f096a2f540c1832d1e063d941218a5b042208cc3144491984a30745cf8f02865724cc18a432997b62a2c7a38c1506520cac60743e388d2119c7d7432b87c6199c18b832b042612421f1c3050c261b444b88b9a86570c5c248820b17290ca61a48165060a3cdc231865f0d4a19c43338a5506560c541f183291ea23d6c27689ed13d610bc3414a8b951630841ee8f811f16301c7bec165060a3df41e64f8b9ec62f427c0c3dd02ca0c147db4c2198163d8c6104a8b8b4e0c146108a8b1f02199c18b8491173f084c5cf4f818c261b444b88b9e97932f242d38bc29723084c5c84a558ce20c82517ca5517662f4c5df8bd11f022f540c18165060a21bc246849517be0c5c5368a2f0cc121be0b283050cbe21bc3564f8182ca0c141e983cd0d0e3c6c18b84950d8d3dfe1e986c69efb1a1c78d8495062d16ce20780390b653dde18b834d079d0df6105837c9edf00e42d44f65865a24f437683149ec7121c1b1865e9ec308b453e449384163d6c24883170cd2199430a86a5092605c27adc165060a3cdc358865f0d4a1854276849d02e13d5e4d586b09ea3084c5c94f4782ca2f447928bd69e8b0d444bb449586960d3c2da4491892a12440b88f3189da3c9e35286109e4b0c1478fc48706c63ed278cc40d091a1ab252aca5517a53c0e0c1832d1289295652a8a869517264c5414a5594aa2a2a77ec22314d929562c18efd080a2ecc5e589bf079e0f4c3488a6d0c7a088c52a81fa9dfb23bc77e4a8b97662a2c1af8405079e1a24783831d065a2f524b9c97306bd3bf62328ffc9df70cbc0c089449def09dc2088f589de7108c0874ef1841639fa745c3df137d39fe13b84110c152a2e1b083750cbe2a265ef848517ad2a1e1c68bce950b1a445034a838d5a197c540c40506c20d7a53bc0ad1202045453b462983a218a253ec169150122d624188b48d8f0c2c3634a7b860a3fb237fc0390dfd246e0ab891a91ff056447f468d82d21a3253ac0370d1d24de0a9893691cb120c47245fd886217f2351c59d0d4527d615c89f4930b05644c24a7182d226b22d0c28f0b4129be0b285b88cf300dc33c469788021a5a4ecc3051ec11aee0f186ba93570c1c4d54559853e1562461c0111185180620189d883330edc300419783320bdc0cb44f984be13e2536c4e31eed254627189508c9f10cc32748d585ba235250ac2dd142929a6136853294c309b406f4941865a25042404a5d86720c5252dc32d0c7205da52cc26901bd295e0b78a55841608245ce4a4385d20bdc11e46bb876e021c7cd86008c371aec30d4a2d87fe11d42934a1f83ca071250cc15704a2194a314c1bd0c5206924fac28f048e16f24f7c2d30389279617b82f1042d17d606b82370c8217d24ecc2590a4d268e03683a6930b0a440ed8fd692eb0fb4192491b880609644d14919893e11ba47fc1e3076e25d2341c5cf0d060dc247ecf3d0bca16a237dc0e911f916ee10585bb0799193632686fa8c03078c265411d8c0204722bdc57b0a1d23be1ba835e8b9726141ac410f82b605740878a090b9623fc07b815d02b603c44774907890e3c5247fc8ff02b6246247fc5cb01d6057447f457f887e15fa2e5c96b120e03a40ad891a81b3172c06c490782ba241a4ebc5c30b79270e4d589b98ce60c722dac5b5079d26be22083f086370c1c196831a8137026c7fd809c935b00d400149ab82ce000a4bcc3bb064925c60b289010426118c249c49309d925a615582169253137c494492b856607940d5491f89c61572487c3b906bd242e27085690ab5240e7ae85e71e5202b4479c0f103f90d6e340835a91e306bc3ec48e3800a3e7246ec971062923562298592918b179c308465f860a197a460c44306bd22d678186bb1f151ab618586ac8c97)) (q (ReplayFast.packedGroup 6 0x34a4497861318212fbe4c98931865a24c469749b981423954714898d8b9216fc70b8ccd158e3782498c6a91371172619689b888e712144c644598ab6146c766424384860c645f784730b9211646d045c988e634244988c37132602841218319190217246b0447388e634261218d7704863844498847117de264c1218307041230fc71586b10c2a30460b781831bb52fbe1218d7717de304449882431a1235867408c251d05342661b893117de090c0508c111902264c18c85c99a1217241ba8e2c9a1308241838035120524be183892e9903353c6a98c2586ea3092239c48f08e5304612184711c5a2fbe1218d77048638441838243186e02844988bef1c5624c410482431bb6060c0b7860f18223bfc1e983dd02ee3bf47194bef932638441048e3517f234a24d1c18302dd11661ba88ef08b22fbc1df8443134525ce1ee8972988f0f741178a5502ed310e76384711d8530fe7db8e2c986f090c66382431c5635dc5f0861f1c22309e5638dda94ab295430f4ac78306309a4b9d0170b5f16bc31b493184863182354c3071359192604680628a6f0cb41a084050d520d7a121c24306321924563835f080a23741968537060e32b46c980a11a220f3c53886908b6b3c1c7a1453792e60c643248ac70b6a14dc183816506be10141e78c250d22000c66a8035014234da2dacac7063219240b2830706be101412185b5006a000c338c691200a0d7a2dac8dd065a24c229bc471158e19c418c864906be101446e832d048605941838ccf014214dc01a85b48a6f05946a08d6112ca14da338c165063219241838671006a16b4783831d065a31a2615cc2b014230fa338cac706be0594183824312620cb418e867108e2118c58a8c35814230f258acc35090a2c52121cac704860d7a619c411090a1ab2613c22d02ed2bae2028f58923b0cb448e831e958f1aa4196832f064e0d8418c8649060e30dc6138c3318d22bac18b8abf0cd202845388ac698670cb44c98307201e02846198d40987719cc1904c378d520cb44c98361063219241838c27195a02846888c33806a3d52613c36113611bee37d8d08984308bc3104b27814230d258acc27083a30ea1a0c3df06820c7a575c0050412276418b817b0cd200b42f580d1015524c661980a11885236661b80a1188d19262e48f2711b20e541ba83610c9224c44c9832f065a3ec45954a5f9bca120c6f349618906387246cc5c906c23c9c3248f9f12611bee0508ca28c931924354c361126119261c9832711b21bea2e4cf27072a116452f8471003a36747d98b151d723af43248eba803b11c44b08fb3072a264c0028aeb065e0c743358f070b923ccc354818b00391aa61838eeb0d523ba2575c395164e2ca45928c2103062baa4b0c471072a3ecc4b04b199b2606146b249619b8a2b546e08dc3099225840c28d6a94bf11645cb8e291f562bf24a1cf1b041d1166793839514be11c47d18fb31326250c7dd8fb91d863a0458c818b08b232027dcc3071f713eee57b83311c55250e1838acf1b4636846cf848312853e8e52f84711e4e0d7c4c98fb31f460d7c2028fbb1e5a27ac5954fbb86be1014796835f080a0e544f58fb09f6b060c5514fb19f622cb27d1c4051f453ece0468bee94bf2e5c52f46498662062c324831c88b30c74104845894bf0d7c2028fb31f6a297a7dcc31d1e0e3db47dbc4831c5d3ed67188c2518c1297e7da831d14be19ba7dacacf0662367a7d9c35f080a23741af84051f460cbc1968aad184a2c127d8c48315053eae197832a9f470f3c3438f1b062a3e7e1978f91865a2b5a796c32f11b93c9e5f98bce810300a4013832702f63fda00ec01d010229ca17fc6891eb217b407980bc820700141af8bef077e027417f82f102063e5a22cc4590cd52fce5f9836118172f3449a8bd497f309dc2428f2c92ff0f3c104897f01592fce1af8bef077e0584221828a97df00145d2823297c319c47a14b9798162e5c0468f271749276610489d89783084c7c84ba5800a0d7c0818064972f00f45f78c0b014200f45f981b917c22fe45cb8ba507be1bac1168bc098173e7c6054bef83722fba5f9c03d03722fca481c00312061a441e74f9f9e4e249a7cec3630cc61b327c9ca6f04211bd637a88ac9f2302ac46288ac9f170cbc18e4f818072251a4a1c33112853dfe20780390b693df60d68c049ecb29640154f5b8906395a30dcde11df62bf225dc4bb0c3624f27a8c4890d593d1e2418e3e9e870f7c190497387be25ca040c19d0102019a793c37508e530961af8405079e1a1c2f28f3314ef00141098a7684870f7c12140ef81de02b24b9c3211ebe19ac2028f1b12e5308e196832a8cc740243314c218992258260ec32d18270c547d5831f87be0c7a608c5af0c1d303e0f781ac981700f40dc8bcc980b3e5c0314bff80722eb25f5c6671e962fa6801831497930dfc1454bc787720de25e1c1f103ee019a5dec38b0df52ee619c818b12892ede0ae816100c52e7e221842293a7274c19789fa92b32f442438bd692af3f3c18e49179e860f32489c32f128923ee1bb809700cd23ae182868313711bee1b9828a81d703ac37d88eb01e2245a37dc0f70df503ae47d895901d6244a4aac2a71f2d24564878954922307ec05a80aa91c319a418a48df92ae244405988de8b6f16dc0fe48d391a6245405888e091a7) (ReplayFast.packedGroup 6 0x39f463c82131e0637c24c4c9070b662622615cf49067526260b2821b003a0c1c4c48e7b1efe32aa4c4c165043600744c48c2b08e231dc611821b060e3dfc6714c779d263a5c1098f031bdd30ae10d8ce50142350c10d801d1d2a0c1c7bf49898436007463b8c7b131219947a4833b1855241e6798e8b1846086c74d45b588e23a722d9c5b3043600746c784870b6a1bec01c8d91081e3e746c5435b80721aa41ad45b3803a086c2da85b31cf6241c655ccdb014234f22d9ccab06c6121c685821b0b66385a685c21b16a916ce0b283070b65338e67180a11a8116d62da8cf3843638422daccab0b6a086c70b4cab8436007470a490782ca241a25dc4c9097516d636685b50cc11b9668780a11955086e10d86e51aed2f861838be108c530de0508d168de332940508d0a8dcb30dc0b483070de23dfc3724cef99de11c46794da199b2334c5368cd69aa7332c0508d2c986b30d461446e58dca086c6a7ccc7014234a2688cdf908e237f24f5c9eb1c5932566a984711a9d11f62cf859d08f9320607280a2863f0c7c7254c37843638a2613c4831c991b963728c271202086c6ed4c27843638aa378c21b003a389a372c21b18c1193665480a11a1904260b48108837f18bc0df460182aa055c053431b8c021b9406b421b84360c6c3268c37184e320437880ee91d736042388d848de30cb40b48307041a0c5433486650cce17ac31e86a508c602b40fd81fd09da1234150864f05721bc432188eb04f9320618d8209184e19347818de0984f193472a491d8bd618f4463c0ad01da07f2326cc230c9a0c6c0b48307184e35fc4638c811239231e4638de2984f309c649c4711cc932060508f7f1a61309e10d8e608c9b0c6c10d8169003a0c1c613832d062a19a433286670bd618f47a486a508c60f3c64084711c9e083405681fb03fa13b415082b90a8e03c4327864d04f9320610d801d1c950c6e18d8c6698273ba42388eec863705a46348c130636304c61480a1187a31164c48f4f06750c7e2388e4e86370cb41ef8341063e0d4418d431f860e3c3418f46af87be1aba10dc169043630dc483c039120d31061838a710d023e8261bc01d1826309c6bd82091e06377a613c01d1c91304e00e8c64843705a400e8307184e086c78f8d0c843702846138169003a0c1c61b832d043636d46098ca8986f309c0b4801d1e4a36da613c169003a30dc6988c271a5930de61b832d014205a400e8c271996304c7234c37803a3d8c7244c27860e086e24383630435241e183890697e736842388da481df371c2388dc2803b03bc00e8d7c936332542388c92803b26c4077801d199a0284697803117e60594183800319012e5e228814a92032b1c0c186178c2e3ccc20d401d81de0074714461b8c760824022c1fb045a378200ec61b003a2e5c0b280ef060e01143098e9b0b9217ac001890118f101160b285e90cce16e463c821300892e5e30d80ef17e626e46f04045815a011418b401d8c3600746138b9713722d6a613c01d16e526c6077801d16e1186e5f9861b136203bc70b49b18c3e03bc5638e5b003a11c44d880ef18cd2fce0778e5497df11c45bc49b1841226c25a4c5830ab925c6368861312e103be5a480ef1c212e961098eaa972f00745b448fd8062059410988fc96ab33140508d26969303bc5a3cc231c312cf601880029203084c4808043808602b259dc5e50c6903be59d80ef1aed2cee0778b3d18460c1c7458cad014234440188b3a967b03bc611801d16a92cee0b489b79eaa000c338c3610ce11b861048b4686231b8407cc18f0c4e1b2a077c31101f23d2c2f48169003a0c1c4db82090b7203bc1e749eb88e238c24dbc169060e26dc5a1497f8416082463740f98c760c1c4f58b3b041207f41048169120603b407c897e967700745a18c61006226ac593c5c918d12c562498c6e93d71b4431d8613003a3144104841b136205c40fe81fb144a28a45ad8249091e11c414881d904ee09d408b8de90ca613b44bf86f3085615924dbc0310b7126c6309817107b337940d18b5a86230c4423883d9136238c47158d290142331c4dc8dda93630824745891d014234c47818d1c923b08246678f03196d0f6661a8e8b18510c46188835f080a25bc1ec891d1a6227ac694491d803a02844d88cc716920dbc66843d986220d7c202801d12de31a41ec8b3d188226dc62243d982d2007418380a1164e2c546168b3b08c60dbc1ec4311803a0d8448e8209136234c45a58d29062234ca4d8c209003a02844d88b97198e2d246688311865a068c1884b9787be2f8435e861f184d24766348c3d06c20284614891d18c10f663338be107b230b24d8ce2b1362333a4dcc37d131b3cec56342438c7607f200ec01d048638a200ec243003a385a30dc32d07e5007600e8319131a2e5c1218e5b1afa082c30d498d848635f4121898d17de39524c6c2430142263472a49319f4a106a35cc4c9030a1ae423f41038c2a106a00ecc371372090c714899308e2090c081801d06c20f643338993060e39647ad84628207090c18c8bf312623044081441b841205ba081c35f02062e9420d8097074d37161048d65845a06047d2816e9ac3096c10b4d09806a3c524dcc31913720e547934c818b9238a261bc2431ca930461b08934937326e41218d7c9373090c4dc8e5517de384463082091326)))) (q (q (ReplayFast.packedGroup 6 0x5940c1899c8da303bc18f86fb01de36444c983050da23dfc6c746d181de36444c9838f1a822ed233dc0ef063e2d52092c993135903be18f80ef186a03bc092867b19b6185420d86d1014234c40c18d1c8da30c7c3688cce8dcb167448d46d1824a19ec66d861508360c7c0c18cb68cf703bc33d831f199919ee0508d2e824b049466d8beb0c7a1b4433d820d1e5e13ac290822301de0c7c3728cad014234c2372c6d101de0c7c7e28ca10142346423283ed0a351a8616d84c50b2919ee09280ef063e231c35086e5063e19ec24383630dfe00dc47580a11a0d23ae669839b17451a86092894111d519ee33d80a10d41231e2388c3719651b9665780a11a251a86686838d1a2919ee6588ca8824b03bc18f86e481df05a409280391a7a03bc633421b890e0d8c10d432993a2147a077c12501de0ca410488c71caa28bc18281691edd0ca6077832908e2123c6468c8719b618546f4837d8306106a077c0ef118e35f2077c329091e049401c81691a7a03ba194c12506fa049407283050652323466d8a710cf50df61be88c71cad0df61068039090e0d8c1be86cd0cc619a407889a08653049401c8169200d04966138c451d02049418286a114e20ca2350cc451d0204941c786a1060a2e3a740c6a118c9309e3508c2718d531163508c668b6f05a410683050b6d1a866138c4519b617ac30a863d118e23ac64382090836180479e80ad02e207f40c18189030e046413ac1a504ea28a435048c782d20c1410688c6988b309c7238c8d041a35f46228a2f1ca931161c78169060a2f4c01a85a8824b1a4433483cf024a0f32613cc271d020e3466d830514e204242418c4492cb05c40fe80ad01e22592740cc27071e05a4182838d1cb2120c3588a7117a5309e7238cdb060a29c4084848f184e0e6c4ac4b8f94e22e3a73dc27103fd231e4818beb19b618ec2f588c699630e346584df1860a059c7aa4a53845a3d324f6c6370c7618d477f86670d3a27b40bb4675845a294a1bec20d1ea61b3219ec67506790c7e1be831f1af932461bb828a8977120c25d45b59922324a1bec31f1c2e16d418f8df106fa18dc77f8ac71ca9399624586b09c3f0e3472c4cab81a602aa649c0391c2932461c78bca990f324c730435786c60d5a609c0391e012a1e1b08a86936332ac71e499d9e162702345c399070e0a2a30dc363090e00e435545b5863e385c6f885b51202387a2dac31f1be216d43458363003a321c6488209045a0c7c00281fb0c3618d42f886671e660c4c20d832702f6060419283d3017603440168b248b6b304c4d889010b691a2e18f801d133a1a2c7448e91071e2f92345c99d1be20c7c00e8c870d1608246f8822d063e07ec31b8eff158e3b741c78c0c933b37c418f8305003a39947448e911d360e340c1899d1d3d399618f801d045a321c70f820903f618dc77f8c77158e3b741c68eea9c3f0c7c6334c87990e240476a4dfd8316184c20d43578cfe0d5a646cc8d1cad37e620e88ee8b6b16d47504df1863e3782646c4711cb5309600e8e388d1732341c78b9a863f264c18f8305184a338c3458462984b264c6124dc3977e0e6c6f34c25863e0c146128f549a87059469ec3051a79338e3338f4b1eed309600184950d612f2617481ac8cc7198c18b468b892a3d1233dcd3317ae103c1cd83cf1cd6122c33d868a973b059449c4a839326000a53bc305132634f24afc48b08c521be20e835e89430e5c1c2828a863f2a0c53b84a11af62a0c53b831f09430e3c5d9886f06530e3c23889e117b61b44309821d172a295c2758b9d145e11dc343895f079e12841944b9d871e2f52437c38f10de2f5a53bca8314ee35ec18fc86f19b6385418f863d06fa377a53bca8314ee264c5ce830519b62f24683838d0006360c0178b4f092223bc244841d1b112e764378d8094ef2a0c0b2830519b60e342f58003005e21bc4f08ce300da11c44f08b9d14ee2da46128c5e94ef278431d861306fa31445ad837514ed2e7630f8e6f173a387a671c61f1cd6386c63b8de4950700745418e36995711c47204a83803a384c4378a8308e232ac00e8d79003a278431d8ce29507007471e486f90de121c5418d43184e370c1cd8bd090df18a44378a83003a3a1c6e3c9930961370e4378a831b4b264c6d28e149a8721bc6a14da5806e401a541ca8310de350c1c689609a8700747094a83932612c400e8a831af1350618289ad19b504961e98405064a0d7c1938124979300d418289ad0ce319c47aa4bbd977a10645e44d3d8006336a437c1691e4a21ba68bc3051ea9342e2fd80fa8dff3fbc1e986b48437086c37f8677064e3fc2679c0370d55244635e83170cd217ac31e891099cb3d2c36d4bbd977a0d7a671c37d1bb932ae00e8e40973b2f6c63b8de890df21bc5ce8cab1af5336e348866917d132ae4378b9d003a392471b8beb0c26106c0c18dde973b2e74655838d1282360a655cb9d003a35e24a0c483021305a4182894102112e760b48305003a08244f0863b03f608b46ee838d173a379a63cc3e10d8d31de1168178988b0e3c5ec498984ee3912437cc6918ca264c437838f120e0c1445a8b9303763142483c38d18d921be00e8c628b6700e420784871e45086e01c886e803b086c2d98d91120e16cc10d801d1b1e1bec6c58c451b2516ce2d9898904363a742388ea11d36) (q (ReplayFast.packedGroup 6 0x3e3208ccc51000232346b1820919b617ac30a863d1e7a180405680ab083605c40fe81fb0232092c0ec82748ce305a4182803514e219c25fcc035171d2ed62b484fc974308bc0bc4b8f9e1605e258ac10918e128760b28dc28af710342bd8ce5079516de06980ba892734840508cbc8923103c7c04109801603bc00684910212124c7c3838d12e1124650e81098016003407784931f0e16dc248810919b611bc1c6863d09be2c5410481fb045a2d8258acb15091235b45c78dd496c337b42448de6922312245844493892603bc006800b1222124c50ec4910b6e0c146be82091ec23782488c46f09c624ca249c5b7092203bc006800b021211bc27184df0926244450e8d688927336c31e848d162a082424981fa962b375c5c78d729223082466d89110bd618541b080ad02e2013c5b04a1d971e36ea4fdc20903f618f466d49b1967607ea4b8ce5f091239624b5cdb5091a372a4b2c039006a300a499ce47091a397a2dbc5b718cd16d60b485b491c3394c2448e4c91b33f44736467582d219d22dbc1090b6e1224246890718c916de00580ef001a2ed423744b1841239fa248c0ef001a002c24880a1096211bc27184df1a5e397c13b88d9071e319c72d8bd3006a16da46cc42704ee087c723841312d512c62488975064e03bc006800b08de138c26f84b1071e236449988e11cea083466d83150bd618f433280ad03fa3d2407883ce91c30c145d08a7111c1236605081690c36236469b820d19b60c5431e866503fa3d2435283cf0a7e13b230dc0a11a7512c605084270962186c2088277043e25aa30dc61b1ca512c60508d3b1a5a103446e4491999a32044b084b119b225940b4849092cb122462248d989220e3424488d8896305a466c84b1091a354a4b0c0ef001a002c7c349338822237230dc9fb06750a1e17582f3050e3bca1abc40f1c0d086e2448cd882cb00dc0014045943a1492000c61b071a086c70b861b043601141ab800102ca03bc182800d001612c461984831d5e11bc4f084e112e23ab230dc21b00020594022861b1c291ad665b82311bd5124e1168dec8437086c1ab8045000208240b280ef060a0034005838d0926378472c848314fa2fe41178b148927000402283570412059466d85eb0c2a18f44b2421b8926011400081650436391c35a8c128437000402283570412086c66d8e511bbe18f480b4493800201141ab80e501460fb4331820901de00340058e471cfe3e1c7294045808a24cc70b404580020d5c4998493060a0e340b28e59090601144d84933892624cc1c6896092670d5c66d863d0c2a17ac1c68001000a08240fd8171015a06740d1811512662444116836100d62d6a499cc371266323262dc22d04623822249cc9b1c2e326c62d835700020c14104849319523b7c2418f611c0932a664d8ca918b5298e531841a9953121c1ab800102ca0c14022c0450d61124e64d8e471936124c6544045841218f40224ca987362f4a64dcc5b193632a41cd8961800205944b084b0995332a46d28be29953124c5e54c9b86ae0004104891106c20dbc1b18cdb16c3082400285eb0c2a18f4056817103f604540ce822d00d62d8262dc00102ca3c946a9435786ae317a58ace5f1f0e3972249c363090e00040b28cf286af0d5c6334473806a04b46548f5c86fb394c2708e4e86af0d5c684800101de0034005830506fa08bc249847308de326c637437d86ae3424000816501de0034005830518b60df42378b15193713846394c5b86ae086c632838d18b5192e1f0822f02ca3cfc35884631e6e29f478a85f30b7e3d2c36c82051fca3f7c1e5850f087201d42a2864a86af34240008357186a0f843678c6e86af002c077800d08de34240008165060a138461a823107c20d5c2418f370db215ec6394357801603bc006846f09c20d5c6848c3507c208c40008165060a19dc64d84851fe6118c79b8f4b0db20f2c2a2850e8cef0e3463243579a1230d41f0800102ca0c142438677196610242318357006e0594358863d0be608c480d8a7d017a08143254d0998e2002c077800d08de137c58acb15000132ce206867786c6121c33b467d882209dc01a812d1a163d7233bc3530cee19f478d8f49062640041e54cb189ea0abc10b4caf9a8a02846734ca98bde02f21bec41106f9321e79b86d90af500066be8001071a321c6c14c8d996e028468e432987da0ca2000c0011afa35ec24383630dfe00dc6c1839b17651b3668380a1194100062418d7d060a35ec1b186cd0cce1bfc000895e990f120c6e34c45871a30de69a80a119a5309e2428e72984b171c3824bb589c631ca5c7c22d19b618f47974933890624ca4d8cd2f13430284666499d806e2f4a4a0c1671a11246e01c89388d6b121c7234663890e198a33dc4871ca5198e1b180390d69152e13b8d8886fb09dc2a5431f845a3c5a077c01d063e03bc631431f803a03bc1be831f014234aa1bec01d06fa03bc709437d81de007471d80ef003a198c33d82091c720df44d88a2f0d0e0cec71b48eb841a36c2331c0ef003a198c33d8e3906fb27846ee861306f91b4631a869d1f8919ee00e80ef1af1198e33d8039090e0d8c33180ef1849198e20786628cf700740778e36863f03bc18f801d199116d61828f7e81df19ec07786d1006a16d2368c6d101de385a463c61519b51b466a186d08df7) (ReplayFast.packedGroup 6 0x2fe42f7c5ef1cd2060c49f8035071e2f7a2f7c22d04ee190c0ff8637071e3bfc5638bd485ff391413b8ddd045a07fc4c68e3a81eb0c141ef822d01ea08b41ef81691eba1a342f7867481eb0bfc07a895a8c8705a433e4547871e2efa249c16914a509d6224851e81db04b43ce4041861e003a001c2750dd62d5436781690dd609d400186e90c8603b40208c8c81db03b424983dd079a1a4431e901704121932020c04108ba151c4d5454184123c0a149c5690965000e14982750dd6190c65780030b4e2782149c29304ea1bac64642938dd209d437586cd0d9e150413a86eb0a6a08244ee8efb0bd6185431e80ad0156106c0fd81fd137e0a4c12a822907aa09f406b85f70c8d1ba613a86eb19011b3e4c882758a821b3c13a80ef001a002c7c385a71c411b3e13a8a928cbb08347e245e98ad212b22ddc4e1176909d62a085bb04ea03bc006800b1f0e26fc1ee8d868b77321c13ac65d04ea08242f4854101de003400585bb0d9e0f7435e83cd13fe1a1c193832f0bca27b2367cf871bd516ee13a82090bd205c40ce85bb02d21504077800d00160c1477d8f7f120600d40188afb17a22dbc7c384ff1ca20d841ee86bc8cbb150400180ef001a002c6ee86cf0cb917a630986110bd23d2c79480ad11e60f3a367c5bb04ea08240b48003000a08bc80b86e90c7618f40ce85e90cce010479e80ad062e2a1c5c345bb84ea05a448e4275935a326c1ee8275060a300c632427598961504077800d001609d47c68c6e84eb26b464d83dd04ea1b3c63542758a8203bc13a89ad19360f7407789dd0d7a18541b08c6f041616ec0b8855f1825326e2a080ef001a002c7c38c7098270674259496187be25841a8896e92c305a434746eb9d16000c3758e1288bb0c1422e46eb8a82000c077800d0016190c4d68e4307c208c43758f8d1c8117be2f780f701790bfe1ef82ff079519c61008f3c8cbb3e1c721464392c2150230dc64304f9151e1a8834f12ed150632e85410c36150466c8e8b0a8d188619681830c41151e33885418cba15042a38b5493c334fc0508cdc815305540ab80a88a8f151c2a0865d13263c646a945478a8e19742a086cc8a8f326c6098993060a08244ee89e10bd6185431e81fd08c6151c1e786871e360c5c18a8327065e27b264dc5410cba32060018d2b0142332205cc15302ae02e2363c9930d8d15062a08e8b152531e62468e149527000c70949ed86c20014104841b02e202ac056817b033a013c068811500d600b454945419d16264c00189ed1c8608c41f0854118f127b660989ed1901321e0018d789903000c6ee49ed800603bc006800b190229ac1168e41041a27b47974c81800638ea609c65d132330d474589ac8a83150434486910daa18f4287854303fd15061f083cb0a8e15044c881fe8cbb19746398e2313260c147bf8e531b122476182820913ba247448149dd8cd21a444ee4c038072103c34646718006391232ecc030912123432e86710822264c70a8e1d079e1a441ca86a91795197632e8d630cba2fe62588c508cbb19c420882770cba2fe4077800d0016304c5358d86988b180c09b4c138ce2104413b865d17f2003400584b118061214638892918d5300e20886ad93261ab25fcc67113262fe46018c131cfe08346254b3d860a2cf2609c411060a0f3c7bf86911c9e1aa41ca8bda980710444c98c030d5a39fc244820d18d9300e2088f511cdd2fe62588ef118dd2c562428e3c8ce310441e78f491326000c1828bf9000610441e78f4913260c1458a8003072a384c3388bce97f317b479b4b1586fa3cda4d6c00318c522fe2078e528bdb39142c8c48d1c6d0df672284891c7d081e2088ed282cb15a4255410987c20df2020c3050d2219a435883cf06960c5a001c10901aa081c70a8165015e32040008e1b071e2f2c70e8993060a349c66d8003005e2da44778405083a0f3c7118f49008115ee2258590840f03540b282071b8d0df611a857a82cb03540b2838d1c29059606a8993060a336c1cd81651795042606a810919b60df44c983051c2a0e3c4d68bca86fb03545aa42078916387208cc48d19b1042606a8993060a3dfc5aa40d5840e046406a81091cba08bc6be820903f618d4799841b03063952103c0d51bc1066e2458e588233035463340ed99fe02846af40d586fa0464084830501da02bc11680a301ca03544fd8d8681ab08b40b483e1079a1a2434885ed1dfe1b5431e80031fca02ec7ef81770a1e405c80d8153057a035403a81d30b32066c1038fdc81db05a418288bf0412336c2f5863d015a405c0fe800301da245e66b80a11a7122fe077800d0016361c117846f0d9a336c31e8f391e5e3614270854a8cef085c13384f48c97097411f447385ba165a1becc4b023205a40778305001a002c33b822d162a0f8448b864b18263bdc239803908de0df41c78c0317bd192e33b8c4b162a245c1f08119045a05a407783050c9631bc6328275071a31cc3008c6c8c9731bc3258275091a31ca33bcc4b023205a41828b15045e30d445f867718da31941c78bf9172522fe61a816901de103c248848d18e609d4637820b117e18ec80b491787c2245c7f34c37805a00a4619c1f30329304e1f0823102d23d7434685ef1e5202f407b901a8233042408c8c51015e358c35a89fa980709d45ed46018912321a13ac00d0016))) (q (q (ReplayFast.packedGroup 6 0xa240f681ef004d029e0538a3113e6082450740a7844628c44f9815702aa26c405346ef855a04a235ec25f129504d616281348d6b0c2c2dc450d8daa3bfc78383dd045e1434806464187ba308231fc8d311bd17be2f786018c02103c2088eb68c033b042098eb48bdf35546a5840d1a9115262a48d1b1a1e103468645498c7e104c2088db486af0d5c7058d23082638121abc35708221034690435786ae349213cc64504f114de5cb807e863f0a3c18f450b8792136a18fc24f0ca108de07180c8830f061c0b741639bc2358c6f181630a1611041e989ff080a14dc513846d000e11a41e586871e6608dc27d84f5055e05bc0bd818b15c226e4526423793fe37640b184050a160f4c1e586910c7a07ec0fe86871e6614dc11b84f3063d08de15c82711ac6378c0b1850b088227fc29b8a271bb211b423484fd04ce14c428085110aae37b4139828b083e05bc2858163144a28a46b18187031219443208237015e0dfc4d7450b944e142c2a48ddd12f20a2a2a4c3191bc615242dac3bb067d15266ed832d10b1142e221816286a721d4478834d893221c218fc9ff10250806019836506b1058e0b1835306be377c29b846d08d213d46ed8de1063e0d8c6f285691bda103443d416386a614dc6ec8163064e376c1a6820109e6142c4368875062616d47a9450b869a099c29b84f306a611a46ed835f1bbe0d8c6f2896909650d362368de106a611a46ed835f1bbe14dc6ec8d6309fa0c7c1b18de50ad237b42068548863f0d4c43341639bc20d341e983cd06a60d7c6ef887b081a37b42f78deb069a0f4c29083090a6e11b40b186891e921b5479b850b090e15e418f8de48bdf0d341e983531bb60d7c6ef830902c6378c2f783cb10be1a447a5832d12be28746ee45ef8a6e0d3428883531bb60d7c6ef846d02c610346f685550ad23c946f2434d86a6376c1af8ddf02c60c946ee8de3065a217c42a834d069624e21a9ca2706a6114435e43538c02377c2f7846d001637841a986b51bb2033c065825f047e0b5c16581130aba34746f6840f04ee2122300c90f0bde11b40058de106a61ad46f5830b144e058c485828b08a20e2c1c880cf019637746f3822304be0f7411f8601059615746f6467d85aa08fa1a9c361144e378c1a98ddf121e0a2c1c58ddd126a376a1a9c53708da17bc1a9851f044637646f0830b0cfa15742aa856904e23794243897c8cfb14dc23685ef06a6145c33e8de11bb2358c6f6840d113a13cc2a4c5f310350d4e33e8de106c2289c2bc890b1bbe23cc6f68549081a1234377867f06a51526206848d0a9127fe6ec85f31ac524761518d609217243c47c467d944e3764236800b0abe19f413885b50ab637b413b85391a3a227c08984530d7919f6422855f0cfa37b4485855f0cfa37b4236855505a217bc29b8469123a27fc11f825b04c213da4ffc53708da002c23480cd136e13dc15189b984ca085a4dbc26d0a6124762af867d1bda11b44798554921711b42aa85ef1bc21ad4479c585144e1af61dc828a8d6b32dc6ec8deb04821ad435e467d88da002c2f78de11bb214d410f867d021a0a9c14282d10596147c0678deb0d6a32dc35ec3e1106119f629a846d0a6e11a41678285054613f2312c21f050a0b3c086461d8546085a2f9c20918a117be6ed83611bc20f4c35e45bb889615722dac27108da157c29f855b1bd914de10e8dd91ac637a41058812888f042c2238110868338bc0dd8dda832320043e784991009059e0b3802f171d02ee0dd8e1c817302e429b830502ce26dc05c80bb071a17bc6bc40bb817206444dc80ba84ab0e3c6bc4191860a02e411685b502ce06446bc8d2b1c822b1c30e8eff1e523db40ff837d1e8e09c420e890b1c79064618280b90b6a059c12a838f0b761ac41a08d07176624740c84341860a059c05c86b1090612241a045bb8b7e2b1c33e4341845a060c4808a8b18de31cc635820105ff11c42dd42558172360c4808c6c817702ec6bc4191805e2d3a05dc38f0cfa336a05cc2ff11e60f7c11685b5000630ec2f985bf0c7a02ec05e80b91df205dc0fd81ff04aa04ac16281d304e20a3c5098d070b7a044c312840503220cbc1a0467d8b7e19f2479c3df045a16d40018c3b0be618f405e81fb03fe04ac104827112de101447949ed83f6082455241b9807a06e24f0c3091cc9257e184895e93870c1c2dc468386121a0a346c30b0d1923fe2cf88fe935b0c1c4e149378b3224da4c8c30f1f0d23ee00888fa931b00dc5ff493f80223f1a48ec483091236046fc8d88920700bc5ed46eb84ca086217fcd7f0dd60bfc6f1822d071a2f5473181790b7e336a479c11318790bfe6ee822d05fe2772375c38f1af20e3c6ee89dd045a0e3c17fc63d03f6082463140f585fe307407a45b585fe14dc07ac2ff01ea378a17fc2ff0b691b3e2c183970842247a2dac5b50d9e377a374c2a505051b3e7248d7b1202319218fc5690aa905a60b4831e8d9b0824645464788e23e32321c035179d0bfe32182ff1ac5190e32182ff060a0e3c1c6864702d216b477f867d976631dc6c14647806a2eca321cd7905ff0bfc32186470c9919d601a8bbe8c9b0e3c1828bbf14e22772323c38f060a191c01a803113be2ef4599464782d224fc2dc81830c3e2f5463b838d1cc5190e6ee8e3b0bdf240463142ff860a0bfc2f78ded060a) (ReplayFast.packedGroup 6 0x1d343b7884503ae02940b5859f02ae0852575c44d01920fd256ec133184a15f221fc43d087e225a557cbe106390d4672e835108ba38ca553c20918e1295612f82d7047d25860f381c486a30d444b08a5486a30d442458e71141a390a1a8c351088629e61dd815c86a3397453c83511c8529e624582891ce128361928449070a05724b0ce33065a399a1a8ce210016258466b8a79069e00cc01b803906a221b45bd8bdd1a723d7c09c83d314a628340864a7994aa0c1c17c8a310c26179c7108d87064e001c6388209083602ac0bd801b01a200b45834a55863a19ac78d8a55069e0c4c7194a55935a058a529c00b019640bc06745db861229421d8c3b1085e021c2b286f30bb5292e0cb8007004609a40ca815d03da28fe1dc8066947b004c0c081970f590dce0038373077e019251cc46d08d208741328cb094130f0419f8a0906f128ce3e387c908ea1ee2504c3c1071605724d8c9b10299280e6ca8dd3041a313a312c00b0a92189408849df800e06bc15289de93fb12fc2ca49e9891e068c1b388f093bf303c03249cb9c2238d413b8d28936b0a940d549a7894e06ba4c9c9930412084c7534993992e082c63d48df87fe159e129856709d2237a4c3c2b3094a07c40d64915922a08245d2491598fa082c64c462580161892486c1e5038d242e152811091db23b468348bf917e397a47ccd2d081a34ba1b1cb6b06c62dba47bc0730ec923b65a581a31a65236e024804b0fb1236623481af095607c40d548d184e20442464ce4b06ca38b245ec535050922ee0278b74916f0b3c80e48b395da2cc41178b0e8a4f095c23b85269163078c044485f92f2215e221815c8e9704e4065468b821a0a9c14246898d120f3233dc2b51f2d172e2e58acd15ba083455045cb8b962c441098aa68b97082c1048aae89432cbc56b820b161d117e2718b4888b710344a3436d9fa219ec46c4369806e261a1a3ca5502e90bf642a885708dd0016002890a85f7001448a42f3800a217a175c00519210a2e002868a851300142504287800a2ef20d4c005035109fe0028a3e8397001413f4161800a0bea0afc00511f10576002828a82b700141444151806e2a0a08bc0ef1aed043e246840d0b95039e182831700bf3c6c353405382723c3c065825f01c500fe2438a50800b26d40028a0300be001417982eb05060d74087400580a600fc00288c880a728e402f830506c2294a002c05f08b605840ad815d08be0dec1a38053000a018a034c48308c5017e51c899305e60bf402f803d01ce01a409681ab116101a6143806910de2822073c28700d221bc504806902c2056c17e82eb01ce072c4f440e780d2277c4c980e707be28f2073c06906be101402f80311769017e4e5805f1806039a034c069022e1d2c18282870a6a264c0a8815f06ca0da41b689a7068e22c4541869114f20f341e7843d07ae105a0afc993068e057c45880b301620c145258aeb146522c645988ba82bf05740af88d102c2057c46d8049116122ce0b0815b02ba22cc4768049117922ce0b0815b02ba013c02688b2822f0d1c0348031022e19ce1b28080822f00c40b0815d13fa19cc08b88f7116d0a4e238829280d305840ae8069139523a61828a82917705840ad815d121a23a402588ba930f12344c34287936a0a1a4efc38f13bd2ede30a86b09407056c0ae8bb7021923de02688f69327264c5014c219f8204ba609ceff144d300e0b0815d002201925ffc2f90c3d2ed61858bb497f33d245154be19e0e289a4c9c99314652ede20e828680bf05840ae8bb700be01925dac96707952e5e1048f3c971f00f40d54b8785f23cd2034c34700d1298e1048a62967b06047c94aeb8d1a0be4202863b1cf6043a4dac9b51495299e0c081749423130c0e349939496264c4dac0031471264e525815b02be032406583d3044626d45088992936b056c0ae810b021a09c45754993821e101401f868c92cf2a0c3484287850e056c0ae82f305d6259a143c45b050d19ce0408a668b730c745418672868f16e417e82f3035605840ae806505fa0bcc0d58011147200f4073c45f068e26d407345b98b7228e24a4c99312911ad64c986b488bb264c22e4a9393262cf2545c9931ead24e64c989388443264c110449193261242543c9931e31246e4c9891a93c3264c4f0495f9326257a1adc99306b529ee4c98be094eb264c789492f932624ba354c9930d51294e4c98f549387264c4e1468393261a0a24ac993092929464c98f14949f264c53a48b5932622d24a3c993128d23964c988e49277264c49d46ab93261aaa2d6c9930b5916a64c985a8949b264c7904a3193263d72358c9930d6128ae4c98f368d4f264c35344639326118a513c9931ed916c64c985b08d1f264c3474a1d93262942467c32f119d284617982eb050526d650e89b4919f264c53d45b980be0bf417981aa85f3264c2dc40819326345a02fc05f06c228440ce82f905e60bf41758081145626d44678a1d8672293a040c19d02c2057c0404a0f8006376a4ffc00318c126e6172821693630b5406681488d2b03340a546278a36164a2e7c54f11a9081e2e78d57040e3b3a2e7c5cf1db2104c6ac45cf881e10346ae44178b9e1a5420b418f831e189c37347478e8a1d1c007494b83da06aa479c1ef03551e3e3c6878f001d237e7d3852891a70ab410b485f8562)) (q (ReplayFast.packedGroup 6 0x3ed45504b8385e204a25acca8f152e060c5484a658b320b1c5324b2d8b32402a46bc40111ad2bce135819492330cb455d48cd8302060c57f452f83762e8a278c4ef15e62bc2277c18103062cb224fc4ef0a5e138c24f82f109e224642bb44f18a5e13bc2788f86893f14bc277849f1f0d14be277852f09be15cc17785328dc32d643708b828a5f14bc48c84dd05e215c2297c4f108dd14b60fc8b6889df14bc23784ef0a590afe2cc82bf119a0c7a297c4f1093e0bdc2974cf38aa215d2279c26709e60862672c2c90af9330620c8a78997b115c1f84cbb8066176a659caf91596058c57f81970686060c658c32d0f712c0e35489dc94e70c1c2314a4982c62b2c0cb81830f7124464888b028d3b1a747e24a37877e08ca4f9ca49015302a451b445b92f205721a5c48d08b508861df8a72815327cc05485e70cca0c5c1b080a90bca1a1c2f58221079e0d2c202835f14812b161968ac5161e03d455f4aaf865a2aba657cfff1e1d32a620884131c8d19e61b38678994704ac1e980ce84f70a3c0fc85a10c8a09ea171c1d9052e0b8a64dc44319330ee40ae496792ce0f3264bc40f079e00e418589668da308343689016967707ec59d8caa99230b9417881c4991b117c1ab4b9982260434153812894e701ec5cc49578662255c5394ac5958a0cb48084ac5958a356a1e3c02d004e0f1c19f4b49821a2d240884c8b85e20bdc10c4c11982221ba34ec69d0d4d321e221841e82970b740a54c818182053a63ec1f504ba056a63dc583098d0ece1da8ba4831f11dc0c7852681f30ecc00c847901f131ae00b824b0802035a495c4ab125612ba627c22f126130961878c0f888a107a601c04b014a2a32458ca471f3622c25f0c00d08a211240654a2d82aa10cc02a864e867b11d419e8a2c84a7094c2944bbd8706108224fc49f09b92e9603981d501112e46058824b01ad027e09482f1013d17f6074843d0bf92e3e13680e096930b3c0a74b2f8182052e229814a91c7238c7d64b13854e2e42569c26d0a5d0ebe1d784ca9277144429748b1876e22c23cbcd791c7a068c5b642f587720bd21e8c1bb17bd0d16206893a80af09842368057068a113c224851f0a590d16135826104da0d143a18a790f2e099c1308345101209b402b800704d62b4a1a2c34500ae09ac133826d02ba0eac1df83bb077a2c2c56a85cb0e2e207c1e88479101d0f460ef8aed07a205cc3f54ad594322b543854ac184621f6a55ccb1315722b0258cc00b019211340664b13846208d4589411f823e1d0a586c22f19450f4617b82e71f1e071c03684b507a12c2e0038027078e00b2579ce0d031635b2569c02d0b952a8e1178a3d99ba0f74670463f877e0eec38885dd802e1ee202bc057068b09ac3df40d98f7a1f1c388800708d2019c3d384af009a126c54c405781b2015c295826b04ce0984136824505de0bdc31f834507560efc1dd83bd15a628645518a190fb61c64414883903be100423c8ad702d608243e98b8f0bb90e661048ad6846308c41168af2868b002c0ae8451089203241a287430e6a1d4405b8a3c868b057422484510c4a28f455980150f2e1c641a2839901392ace5598abe947b28f44598ab39566060c55a4a3d95be28f464f8a9b8316330251ec181161918fe00588090e7e2a6c0ae84510892032431f88170a12330c65a8a3d15812a6e1df83bb077a28644078b19103d036602b852b04d6099c130826d048a0b9c06c8a9b077e0eec1de8ad316162864407881f1632202254dc00b02ba057c22884490eb620fc0648625112e2a6c1a2805910ca006c3ed822f15812a6e22887a505ee0b9c1cb8399038e0274403873102e601cc00a8a9a96170b9c122826d04c2099c135852b00ae036422b83bf07760ef45698a19161628342cb8865115220fc58cc47911652c2e02b82e7048a09b4130826704d614ac06c8ad30a560eec1df805704c228645518b2f105103663d887370f5a1f340ab815f089e262c2cb83bf07760e141de87ab0e221ee43e382c103aa100400b8acd0b3e22cc5858209040a0362586c185045e373a56fcb190302062c6f94ad580321d22551caa30fb52b4e136874c95a30d840038469033a05ac026849d00ce12cc5ab4835906a206c0fc88489563060c5694aa3954608bc5588ade95472b241048aa28d132b4456f8ad715aa0f74286868896172c2c1968b0c956308241178ab095cf060c572832d15cd2cbe50c89f1159a08247da8aac959b2b447c88ace8fb71f6c5664b1184ee2c2250cc01500361c72505c44b0aa927c64f8869b0fb5282634d8b0b161a0cb4587469b8d360cc419c8e7893e32b346c683311b251f6e5718183161d1e5e3d8801b1051195622683ee8c4b189441880b10f2d189605980b50f150dee052876e842b01ec7c740599976330c1ee8cbe80af09b4003826b004e099c130824500b208540468f8f00ad047e39b81730e79015e01e8007004e004c41688130f7e1d3443387f502ae074c0b982c1023e1dbc02b87db02d60a5c5058654823f0a640528431023e27c47ba8a18842b09b4003826b005a009c1e3833f02ba0bdc1cc8fa880b71d8c3b3875f0eea05ac3124059800e00b401383c705ee01647d4833f071e0dea02cc46d08d213f4003802d004e0bbc173805b00b202347c78a09094615a414287bf0fea20b440987db10fe) (ReplayFast.packedGroup 6 0x288425c872a86bb10fc0a98f830fba0e5c236851f0a02002c29a835d0aba0b2c14180e5021a22e441288071152093c162859f0266182417187e9095201840d7431f877a00220ecc7eb0f560c7c0f081d91002261c3e7431f8fde0c7c3d5458582661814322827c820b04142c248b9887e0b2456e487d89361274453485b922a280a40cc8190fe5026e3e388610fc6026c40f481d877e00aa40cc7ab0fd61f3c38a8ad110091fd660f8b3906de2fda3eec46d0aae147c23487dd123a13f23eecf830f4b015c299472187120572380c6e9054a041446c81a913bd1616153828289ab0dbc1b142618a02188c2c1885912a2015c2c28325000e099c29a856b0e02135463d81e700561efc3b8826110cd1c060ad82d3203e31ea26ac4d50011188e2808585044611a427082670a6a188c380851309f613d412d856b042d1c0642c886709ae09861d688770e421e5443f888b07f2056421e8ce504c21c041b586c50331188e61f8ebd1d8a368c6fd830b18263d022c2c3250016138429a80cf0c461404536851f0a3616142c3815d077a1e94414879110ba02dc6d047a580ae001c13387b70f4a06bc486806500fe0ac40e6815b10de07b40158b1b16422b1459447b78026065c5c78ad50c7e1cda3d2c00714c200a40cb8acd09e20362311c00708d2188c0cb87a500511ece2cf859d1145188e23486230f4b26dc51c84fa8ee334243b8818b030237da3b8c723162d188e003802b0f7e002c06786228e830e9c46081cc8e730b6c16685568e472b9c56644458ab611142ab470582a6056445c4677859608fa311cad50b1a2b0431287428b1b2b54559458980e63062149c12b07a6189405b874284cf15a423884e109ea0bfc133896905251606165823c88770f8411a883087872a8421d8c4a85270a4c17f856909c2155c15184710ced0a4e238856909c213d414984710ad212b41e1858902b914de1f38e388a572b3c58b818315c913ce221837f02b913760088f88894b1b84106820b167d128e1828aae862311e4188449f811a14da22fc1e705a6071a21dc1810316316213acc2f04ea30e2219c18b132509d61ee8c3084c310ec24f40a7814e24142198982814f10bc218890880b70c3418780790741002602d830f014e00241cb84a5061a0cfc31182610056019c18186dd0945098613082a908be09d429882e7050909d60fb850b02ba0984154845f0ae6016c235852b0b1a345c165827488bf016c311830d067e00241cb84a509e615a426e81f70056117a279c05b0c460c3419f8009072e129453483c708bf2054382885a84c3188c391805b061a0cfc0048397094a1f042b782610a66117c0fb802b1a110986136826109e5117e26e815d0ad2136c02d83970c4612942b7800d061e14c468b858d08be0b5422181130a9221f222fc62300b60e5c235830f0b02117c28f8db71b823744220840d0e7112960f884a509b915be3e087dd02d6205222fc58100b600241cb8723061a0cfc0ae856f09e626dc3a08acd005607dc285858d08bd1d06186833106723662279c009061a0f1c68484f30f5d15be2c0815d0e460e5c02d800d0ee21d042b7875b88a2044a2b7c05b0b0205741cb87230ee21d042238fbf094a11ac61284410ade1d6a223c00d088d1d061878741084e1ce23b8c46b0b12110c2ae475b8a3e1d6a2c4c5850b121d6e29882f709b51d06186830f0e8115be004830d08be26dc1e3875b0e0a15ba3adc00d061a2baa22fc00d08d60c34187851f089a110422f81130e721d062f7832d040d1ce640e884b03f220da2c0c05b00121c8c186833f08d61ce41e3802b04da29a44db81f70a16345c2c785808e730c34504472380b60c3419f885a89e70c346848acd09e61ce2382c30d0fba026c3e0462383ea2bca2b7c7410f5e006c40c800d061a033440580b515ce2afa279c30d0d36006c3db81f90f65128e004802d0ee2216c3a78869102a1f04391801b1805127e2cc8f9480b7016c1cbc2af09e5029e251837880b7057c02d409b82d6342202dc49f014e11b4685857d0a3e034402b800b0a66057402d8d0f1485016e005846d02ba147c068818d130e001c26e84db1a2e15a42b7839705960b5419f83c708860e741c88113013619ec02d82c70f7e10d650c8aa0858f029440940a7893e342c1638a6914c205741f580a6858f127c685898708da0b1c21a85818a3e15f6224815c886b1d6c28085151a1a10ec3a842c7893e0b1c58c815c858f342c02b8515014e14ca0c6c1f50329029e2368d0b0a3e14044c3805702ba10d4686823b1026345c0f581f503ee073c057815d086a261c05387e90f9a201c398875b052e05ac127815909f201fc3d282c5144201cc30189db0ca1029e3fa85991a2e07dc17881cf015e057421a8987058e344c27c80e30026029c03f8d15049e15f445e829702d629947eb86230e0a06342c081bb176522f63c28a210e2515f612785990c06182418f870305c615f445e87d49a2b07d40fb82f1039e1e9c68a87110f02181c03985c3010a00f402481290ebd345e26e856f02b534560fb81f50e2228843c04d1380160574687c4510195343602b8a61047a290c39f875b0e760adc16982d509b606542cc82970e7a1cd425a873703a2054c2c0824f1b7d342e02b85309a132b3c5668339065e36ba567cacf1b3e06146b34aa1955a))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc16d838903210d3604d834d098a07221a6c0a70a6e335c05387dd013611b42c385830a3608f412e825f161616643d582e182c614bc669419188da165c0e38a430a3504ce1df807e814f14dc3ee897910ee026c236800b0a6a02bc06780cb05ae097c11f85830a26029c099855b110e187443d83ab085606444228153085610dc2cd86570b82220c272881283231e843c483fb0536139427485628267243c16b83ab0016001c234854f02260ee41de83bb077e07343d9813300da01fc22f890d038e0b2403384af05e215dc09384e7032210dc1a682e10f261e4438787850f0201341b9c01916b10d3621684290ed90b860a986570bbe170417082bd0a4a213a0c8c79b109221b43f085fd0ee904ce1fd83f910c5029e04d800b019e0b5c065825f047e144c05785370fba115c1d588770a6a15342a98845077204cc08a810b084204c41b983bd077e214c0d787b3014e1e8c42888750bfa1f9a053c115014e064421e87948323055422a8a2d0b8e064445e849d069904ce44388450016033c065825f10ae04cc21e87a10eba1e4c1de83bb11a61e7c3c88789092e11d42b3413388da11a427a800b019e032c12f80af075604cc07283bd10a621643bc8007146e048a3bcc76d0ece1de424b885a90b3002c51c80ca826711b423484f50016001c09988d31f0a042c259806b11da1d8a099c13302a61e52422c3fb110504ce2cd885708aa195c2e385c102661e842728788826704cc15e884490af10bc43345378136002c2808537019e2954065485388d20ee41de84aa8e0701cc5d145378a0209043ee897910ee016429b8703199914de3ee897910ee10ec29b483f865e1ee202cc059107e380c1ef8e08907f0f841f38e00904b08bc11a8a3c8fbb057c04d477f80b22a8c66b476f83e6064a3a0cd01045e338239ec007186d1cd64c587ec8b332acc3a0859885270a4c31287348c471cf4311474183022a6a39ec8cd02c51cc63c380b30e79188e2cc873101661e84311879e8e631d5c3aa862388ee35fa2cccab3193e061465645858f7e10ce2198d0910b110ce1e1846908da13ec2c2880f0866172a2c2c9f10412204a2a8cacb030a35fa21fc43f030a062c5d8443f977606045e240bb8176058a164c2c9038d0c7e048807e817702ec5e542c98132001c0f380f3877600aa04dc795063e225c16480f30aa210fc04d800b0a6a058c1178831048202bc065825f0cee08fc42382e50b32205c147858501ca03a47cb87728b33097c4dc823e863f03cc2a88795087e026c236800b0a6a1cc412080af14a6032c12f8677047e155c2ae82b705ca0ba442f862315a60e5c2b481ad0e821dbc18f87ef0fd60a3c2c280e501d23e5c3b2431f815e0c7c40687d10522161407280e91f2e1d9a18fc0af02c60c7c10287d50b0a03940748f970ec50c7e101859902a60a5c0e8831f0ca206ec622476f9af20f746be4741815e10fc42987e9104a0a5c2c280e501d23e5c3bf462390be02bc21f876f0e82085c311828f0b0a03947cb47418ede002c085874101d21dfc281877a8edf214c281884e8e8334ac1ee8d2e8c37186c32847318aa203cc0b1822f10591c0e1ee83e119911916322820904163222322c8eb1899188e41285031041154607988770aa20f7470b455190ee03cc3ca809b0aa209043038605136e0a4c66246078a06141c41f4605915e142441d4551813611b400580cf0196097c33b855d10be384a171c0371c2903ce04d8e210136002c07982e304c2090441642e38016026c171435186161ad44fc42e38446033c66b822d02c503ce04d800b0f2a03cc11180cf06a20b8c423435183f2335c05880b70ea2205c5308a3881e711b42ae879501363974185884506a2394420e8d3901e6361c5538b8684c30984067435d86a22f74728838f1cba0f7c721431f8406081459642e3816e335a130cfd90ced07661048c6681371e547c1805708da147c280853501360b4c11e80af03b2110c0ae81311116108407288b883b31404236851f1f06015c3ee809b05a608f405785350aba0aa41ae413187020e0c0e4409b9f061f7402b846d0a3e140429a809b05ca0ad4154823d015e076204dc43f0fba3e0c02b846d0a3e14040058535013604c42a882cb050608f40ad80e5021a02bc0e788b9100e1f341628c7d03e604cc45487310c0e01cc1db85c3010e00f436e413181363e0c3ee864508da15742218a79064a05741df807f039a10743df846d0aba110c0ae8c9b1f0629e43ee80570a3e140400585350a6615a409880af0196292c09381d9911622e442280e90edd04c61df83bd00ae001c52187b7032a06b401580d881371f747c1831f1f0611b428f8057026202bc11e82cb0aba110c53c8325056e290c0bd87dd0c8a10fc0a983970a02001c29a826107720efc299802b0ad2188c44581ad0b32339404d86fd09720762130c46d10ae1572098c6051f061f74322826100fe0efc036839700ae11b428f85010a6a1c0c0988857123d04c621f815305960a0c0ad80e503de22e40988825100e22a43f48609049e0b142cf82e28e070efc0044645863e31ea302c46d0a3e140429a832514f2110c2ae82cb06bb0a0c07288b9111509867c187dd063e05ec21f8153072e015c2808535039a0d741af87410aa233041df8533111616641648ce504c21c0c37e860903b2) (q (ReplayFast.packedGroup 6 0xef400a858312f20154003853507720efc4298065035e094c03682790e3e21c443a876d11e2126446d8b7484f3001c03281af04f20d343b188f50efa013418f434d835e02de46d834d016e1f9a1a6c1af11b60a8418f87e3092e2dd218fc1db10fa0ec213cc1af0e561cbc3868713092e22ea129c9d1083a0732122c01919661dc2011c47b15fd00561df80150046015c4bc8007077603cc015821d0b0903ce00380f283bb03fc2ad40f384d203860148196816f21f45ba40b58fc6125c3f3409b877212ba00ac3bd09ce008c02b824505de0bdc22b805508e612d44bc83ab001602dc2b481ad002a1c94395872d0e260fec0ee809b08ee1c4412e82690e32033438580b50efd026e30c8528802b02dc2b480550b9e139c01182ef05ee06b4005805708ae015423984b512f214d4070801504b6099413180cd16162854036809a802b14d425a82ef05ee06b4070815900ae1ecc1228979002a09e41fd825301e620e442687e3103e141c14782b903b60112079c0e1048a015c13c83fb0f660eac0f1834d0a0e149437186e70d8a13340cc847501e61f4418f880c81e7078c0ac80f30faa0a3c15c8fd681e703cc24d8843078221021a6c0070f6209a4188c197077600a213cc7b31076228c42787e501e62082129c279107221343f1881f03f2141c0b58d96802b0bbc17b81ad04ba097c58582530f8e1f8c40f875502d60054565425384be097417782f7035a015c12284b5062209e441087e502d6094a13cc3fb08ee09e4294431196160b2639b863f07720362129c25d04be2c2c02b84b504a61cdc31f8aca84a7094c3ab80150fb61a24564425387f611dc12982798c1a291a070c15900ae1ecc1d588931122211c3ef81e30522038440b80f31062097412f87c316161d4423b816b002a2b5a079c29103c6056415c81f904f21682070c0571126091412d826310621f0c15c84771ee502de011805708ae015423984b512f211b4005846909ee096c1328263019a2c2c50a806d049a026c41880e10f861d4400a8ac08137002c066809b0f921ec439b8507016a335a04dc0590b32026c05b883b01e620e2126c00b019a1c9438c87110e1602d42cc4191905621c442188110b3e063615c827a8047015416e823f0016001c0c88a15019a008c1e483c5031a009601580e28047015416e823f032214c422b847312f2008c43f83bf0a6208fc25a802510761cb44c5880307720eec0f08863049a1f240f68194849b078c0b98249062107863f2872d000e11a44398067095e013424d8797171a0f745c440258a6211b4234802508ee11d41dd8a33032a07b43eb89e5101e0ee442a84af09f6126c42d4025847e20b42838e6680471ecc0058055142a033425a88311126224412681e10f86065c0ca81ed004a008c0e781e70fbe279442e87250ff2205c23a8159148e0b0414b8f7083c3093444884b5075611dc0f084cd05921fe41dd83bf02e62174392831180320c42164c6c30de61b2c02a89d105ba071450f81e90fbe1c941648847063f0ae44c242c980aa14d42a780ff112a1dcc24c864e8323015422b838908e5063e11489d681e711dc7078dcf030222c2070c8930f862244392859908ee004c45840b7845a365c0c18ea8814f3a3c1ef8ea2813702bc21d83e7104a36b476a81830f61015643b8537014e038402a824119ae29841494055814e1f744bc88770136161c2c180b7077a03cc02a81e7038d01561df83bb07720eac234853502660734487854d0aa612ac02a879f0f261e8c24b8cd080ab063c0c880550e061fba02ac43d02a62e8c03987f10fe620141fc829500a906463818800831f10f40a9871f0e3a1cbc38d83f9052a1cac02ac42f0b3e125c02a856481e7029c07087dd12f202dc0798a61161503ce5c783bf0776163439b87110f72005c55f8919157902de04d80e10a26160c2c38057014e1f744bc887705262e3c00982c9063e03cc0128023031a02dc3c387910e1e1e7c1fc859f03aa05641d5800b000e14d41dc81cd0f26243c2a685530f461e3c2178497052a159437b86f90b861b142e28089075e0f941d140b78756054c21e80b70fda20e441487190b3e0fe41d985c30cb20ee40e6882b121e10bc2a6883c81e7001c1dd881c81c3029c3ee8877013611b41a680e10b0e146c11e825d04be2c2c0c780b301e61e020c7cb0b0e6e03ce1de862281c306441a680a70a6e1f7443b809b04820a4c079826901c200940c780b7077a20a441d883908ea399a0c7c78b0f421e441de879f08ea10ac70740f3848210841ae801301e61e2c3d0824d07f610b43c3817303a6063c707879f08f60f143c8442d849a0b6c0e481c50982073c3cf8477031e10ae1168ea881e702dc41d83fb08561cd40098457000e10b414680990b2e0ba44cb883908ee399a04cc0070b16056c04c80f2885b074c16282570b3a054c1d585bd1fae170c3738ba50a4e1c641e488388857054c22b82e705ee0bbc1328f8f0b2e202421587ec86bb0904210845701c20b9c17b82ef04ca3e3c2cb835d02a602dc3f6883b101210ae162842b0fa605ac6c3442b875611a40d581ad091e0ddc26884ab1072153c351828f104d0d763c58787158205cc6b8818b1c1d06461a680a70a6e1f7422b8877013601b409982db032225441ae44218f6202dc3c0434d814e1f7422b809b069a) (ReplayFast.packedGroup 6 0x1cfc14e804906362b540cb8736853b005c08e873b053a06bc46585690f49005e0038123023a029400a8029018e005c14e88cb0f4a01542b481af032e10d43d3429d802a1134091851105ba0f94128ca0d0ca9029600a8057089a0e5c10b88cb05ca14441f2808b941a0fba00bc44d02ba0eac02b80070052055c00b880f10121d9c38b83d50496012400dc9a90115005e02b80e5002e11340ae819d0772013a00bc29704a2001c01482f3053a0c6c00d80170e221c340c980a5039e0a8218dcaf5151e082454642f3852e0944414876b0e3a02940ed82a1938a317c5a08229023504760728123000e00a40638535082a0bcc0cb811c853b1d0c38c87691012029434b418f845a08bc18d411d800e00a40ab87c90f621ee439b87110ebe167412c8017076a022c3d3811d035d022e14e81db0092022c548818f152904762478987094e1f2c3de842f0542193c025811c85e710540918007005211b42348ad516b20bcc215847b0ed61c74025804905fa269c3eb442b8e5a1dec025804910e6269c3f242f38246001c01482f2882b048c0038029018e10842478415000e00a40cb87b10f721cdc3888a330f8e005c77a8aed161e1b2411685f918d510860038029032e06bc21087b90e6e1e9c3888a330ebe005c0248a968843001c014841595aa0fee1b98afe858f001c0148469032e12ac0b284af0ada06ac64581e100aa0f0a091c161002903c6078812280ab0154163876687cb14442cb4387809a0d8c12940c7802a031c226898102ba0e1c1f843d78c8a3a3463a8d8c87330e643ed43d58026006c00b87ad0ede1c5a1e4c07900510ece1d984c6878b096c409415782b2055c38543b388da261c0f881cb0aad0dee0dd8162858f0154163873e86ef013c5bd402380460d7656a87110bba1cda011c5cb10421eb4011880e863f1a6c56f87b884b701541e187be83c3001c01687370f5a1ee45198711002e1282049c0930f7901561bd874c802b0154228801502b905564128058802b0ef41df8014820f13c412d8d6d030a373200ac055002a078402b846d000e14c4299851f05aa08f4060810707720c7c2ab8555020a1c041dd8065009e1cf414f819702aa1cda18fc3b900aa00540f080570a6611b4298851f05aa08f413d89790ad60c7c09c886f03990c7e00a845700aa11b40a69023177a1572167c2f1038d041e23481650bd211b425485570aaa0b3c08386e883230b945e4404f8322013c3ec416588d2059207fc46d020203fc2ae4279800e0eec0148469095e019c0cb82c915aa0c7c13c427b80ae25e422b846d000e11a4263838907020b641dc83bb077e071450f814f00ce12bc0f3802b0a62147c06082c915aa09e413d831f95ae2a5c4f48b2a84f72b5413d872310c10b261dd8007077e00ac164427b95aa11e452441e1802a25e402a846d0a2e09ec18f831106ee131c1c482d907720eec1df81c5143e079c7338a3306ba228c0f0889286ef005402a827b08da145c18f8311077e39c44bc83b907760ddc03e81c886ef0c44236851706ee383c6ff8e03065a219443083a389721fc21bbc31108da145c1d183771b0d0e8e188846d0a2e399a1bbc469000e060c5198269032a07b403384af06ee1e5c6118e3286ef1fa43f184b90f9d0c7e16a902c86230c7c302889284f70efc003831104f50c7e30388970a0a20c213dc3bb1616005413d831f06e70d74451847910c50d7623b847b10c10c7e00a8b0b04f60bce56a8afe84f711b428b87cd0f921c443e1873714661ee42818017166109e65918ab115d1096e56d84ef15e109361dc80670251055631f80d881e31b740ee40938f8e126c3d3401587760052027c191009e1d8a047cc0717ea0d9459b4015877e0054047851300aa25e4049821d000e13e4014819708661c443dc87ad0e6e005c2e54093802a023c289846d08d213ec00a808f0a26096c10b846d08d215ac27a4091877e001c1dc8064811f005402a82dd08ae11b4005851b00ae023c2a6854f012604444e886950122015416e84570016023c2a6854f0126044434a846d002a146c1cb8057077a001c29a80f10566056c1dd827881e3243c07883b9049903c63f187d30ec61f5438987d10fc2167c0f182b902aa03c413d424d88d212bc003806300160444476819116de2da45b8840f106906460c88049063d0646386804d0ed9024e047854d121e00542c18979039a11b400a851b00ae015416e808f056a056c2a683970a9e0ef429a867b01ca04e40948a610772024c03681cf00ae25e41d5800700ce07b41798343049a1edc0ac8089032217642e185e30d260d342cc88770fb620d421b8429082a0f7c1eb89bd08a90d363e387b10f6a1eb42cf89f4816f001c1bb81a900cd023e02a80b703ba27441a6835d011e048a1aec0070772019c091434d80aa1a640eec46d0202077218fc04f0e3d0a7e0bd80070056094c05a85d706e61c7a05ac87d0169094e5b38b5703022a62027c8db009e1c4a048c09101c502de42982530aa600541de85830a6a0ee405b427983da009205bc9790756001c4ef806b077e02dc38f887110d621d43b6886d11e2167c24c88db086e1e5c5c483d5145902de003806b077e243c4bc8279039a01b405b87630efa076c43e804d053e0ec213cc72b0e5e1c343948713092e013c5b78559081e2e22129c46d0ab6))) (q (q (ReplayFast.packedGroup 6 0x1c4a063c09f000e00540b0857d077e00a41348b830329027e00a844902c2001c04f80b70055027e0ac8533002a027c0b281610092005c2348b83031a01fc07882ad056a206425984d9018d03c60b28015089205840248017024e21bc078418d82ca0124236846912c6071c25782e50aee1ce204fc3bf013d05660b2801508920584024801705ce0bdc1778057038e049c43789cd01e311a403f83a5077a064c257808b01e205642bb8bd506f620620b2c015089232620acc2ad0dd5055e1858bd2820f08743f54087802a11b422085ba809301240438107012e048e2be8014820f021c1108087020e005c00a81330af9041e0f783bf0139031e078808b06f62f5204cc00701c1022e1b98a32810f005404381ed032a058407940878132261c00a846d010e022c06382e7032215a47c281610892041c16981c905b6263c14583ee820f001c015810705ce14cc1b9801700fe048c0ab8aff0a9e0b5c1bd81dd15be1fb40fc87ea818f022c0438099130e243400b807f002a001c0b0802b020e031c0ac843f06f61c5400c87f082b32bfc43f815388f20e8c43240c7802a11240ae83ab020e058400b807f0a9a165c1f282fb0a02055c0e6837b0632200438a87f11006006412b83ff0679022e04c82b3130e0124003808b020a287c26380c702be04d61dc8300820b0e74390408b8132261c00a846d05ce162c0c884c70ad20b4c0b084490a661464045408781320acc4c38049007a005c38287110f8e078c04381e5035a123c2b484a9020a1ef425a83af0d761b140368a1f1f1e27bc1668f850699021e3e383b703c6005c3c085350f5601cc04385d90dfa180c0a9854f0a9a1ed43e2843901ee04d20a9ca010afe1f32082c099130e1f1c38880170f02012401e8015091e15a408287ab121a0724173806d0a66267c0b08a32820b1f1c3888073133e05843d28a32813302940ae83bd014a05741dc8049014a05640c8815d075600f400b8015000e14d403282b1035a073c17b81ed03ca026408283e511a6054a082c46d0aaa04142ab4153831a01fc236846909ee063c0d5815302ca21cc408847703b5054e3d9879f11461cac40f88a702a60b1412b80870536275a0b2c46d08d213dc0b288231042125c23b8c1682cb076c23b872d02ca22aa0edcbe71776082c60d41ab8fd62004402871502ca1fca0c7c18f06f605843f58801100a1fcc40187f106e610bc24b88de831f05840784099802e01240528159000e019415881ad03ca07b417b819102ba005400584c718f60e1404c823f046e0fda0c6c7810e221eac3e587bd0f8e1eb403981658536125c1d8415988d20bac2554049835e012425480a50095055e1b980fe814b00542368441141501260d78049130e07c44da846d088a012e429815c80930054224815d035e059423484ab056606ac64581ed039e0ba400b892b014a01fc24783ab02ae1ba4093818f0096076c0ee81df00921c3c38a872b0e2e054c15e837b0b3e0942024c48f002a056402482bd00e61d943f588010532093c0b088ff08f21fc2024c017002a14d43cf87890b3e0584024818d0d7a1e2a0efc24902b2077c3cf87870f12167c1bd82bb04a3093c1478f710995092638780e90e19077e07488f683bb1e3438d80730fdd076e21f8a9c80971e0438887ab0f7a1f1c3d687b50ebe01cc14780e90862012c336418f802a001c0b0802a82af06bc0b2846909560acc0d58c8b03da0bdc00b892b014a005406383b302c2048e03f8007005614cc0788a0106e603fc1bd87eb0fe21c5400c84a081ff10fc54f40f1800e00ac078837309e23732078c07f0f021c443d58a330b11031e00b800b0a9e15340894017802e005422680b7877e0572052c2b311e5005e00a8123002e030c52c801a80472d5c5c0820b1715006e003802b01b9005e0918015089a11b400b801b014a0e5c0ae88b70045006e00381230052065c1ae8015089a057400d83bd07f5006e00a844d02ba02dc0cb80c70f72235c1de801a816f065c3ed8b0f077a28ca00dc1970e6e1ec43e48a3304b2063c5764017802e048c0638015089a11b4234801b056a055c07f82dd01e2076c27d857702ba02dc079826e83b70b7422683e50a2209420c9c0070052065c164837304f1055e00b867b0037005c09181dd0035008e2ab82dd13a20e241f2401b800e00a400a846d08d213f47cb895505e20bbc2ab81931276008a00bc007002e019400a844d1931005e00d821d0036048c1338017072e10844f2901e802f00542268017003622dc23684690aae0b744e884f50e420f9207cc7a501f104760278b428037006c0918055000e00a421a80070052065c08e411f8416244a08ec0070052096c3d640f9800e00a40cb83c303c101260ae83b9058e05943d2401b802e048c003802902ae031c00a844d0a6a1d0c3a4870b0e66006c39d81af091e012439f8247053203e40d589b505de15b43a281930eb20ae439b859b0c9e077c81340f9839e07b40f281f10e6e047c07c875480930aac4f281aa80371d2438583b50e66001c0148157009204740ed873715aa092400d41db84c627940c9411d8e161ccc02481db0e920ed4003802902ae1cfc18d8ad50e6e04740c982e705de015c0a690230eae01b43a2859d010e170c4fa411d85e2408c2968744802f048c0038029023a029400b870b0e66) (ReplayFast.packedGroup 6 0x54e07784650442088c10680ef08ca054c34886d3079a13ac1e985210a0e146c71941538916077407785bf1aee054c6ed42218446083418586ad0d6228ac36384050c7a1a941e981fd09da13ac138855f0a7e14842838458822f076c0f481dd022e088412484870326060c110830903c2078c125cbb70835092608b822101de09240c98183049609340508cef03c222b430a89e1051233c2126c0ef0326060c1108c9503c222b430a839b13c23542125c1e11202078a124c193022e060c110840f01de07844f582458dea0f3a11bc0ef003a33ac0508d46844307741c780ef1c4d07e60778bcc83e729bc30941ef8072176a0f5c30905f2257a0f4c0ef1c51078e0778e1083c303bc63041df8612121c35841dd81de007471241db81de376a0e7cda3071a366a0d5ca310bce32aa0c9c0ef1c55064601b82f8831b0d045e64165802a0c34323415988a226c20abc03517a5054e7158e2703060e3c4e08bcc826707940f48c04824f062c0b74123860e16e208ec24b0be9041e1de82c881ff12341a240538142014a034c30700d103e61878a6a80b7114402d40f185aa320206cc2d5165d031e0f58a10814b02843a5409f855233ca04dc3090929024e1838a8a811f146c2258518810f02840654083835e07b47fa40498616259a00cc51f197a11340ae40178006389a00ac08f00da005c04d8087009200541e9800702c211240ae8267077e0ef41dc8067005600640e487ab0f9e1fcc4008715093601341294019800e0ee41de83bf0056019c1c2838101061e9c3eb87130fc61f643b8801908f213545954083800e00ac03387970106058c4668d811af62d3c24386788107001c01580670f721c4406c834701060cc45b2408f802e026c0438049002a001c0b0844902ba099c1df83b900ce01cc1c08389014901ce1de8007077e00ac03981c90f5620043f8847901fd01ce00383b9077a0efc0158383051601cc3d387d7048a1c4a039c0070056019c3cb808f00e61f1c3dc87110f7a0364198804d133d01ce12988c900e5023e003802b00ce024c039838709361caa039c46908da0bf4122871e802f027c0da809b010e012400b8015000e0584224815d04ce04cc1df83bd0772019c0638bd5011e022c039837f07de14445ec81531401031e00383b9077e012403380170266021c1338381014b2ecc5e88bd713d22cca04fc1b50136021c0248017002a0f4c003809f089205741338161070a0efc1de83b90056019c07884c718f61e5c2bc8163064219bc36c80a519662bda052c35d063e26dc0458fe31ccd027e07c837b010e012400b8007023a057413383bf0772019c078812716ed026e00a8449013e06d404d8017002a0f4c0ae8133014a031c17d8405083a041c5ec84b702ae2f4c5fc83ca820f02ec00a83d306f634d472c80350d1903e61bd8d82818f005c04f81b502ba04cc043804904ce026c00383bf0772019c04780f106f62ddc0938d82811f2ecc07c80c7020e1f64047836706de2fc2083c1a317ad03e660f8c0913d22dda052c017013e0574043804904ce026c07c8107077a06d4099817b000e1e7c3f1870910e20efc03380a50e55041e0da8133132903e6043804904ce057404f809b002e005417d8c9b00e706d40998007077e0ef4033879f0fc61cac4388073009a031c3fa409f810e012400a809f01f20bec20c815d04ce041c1de8800820f057417d87cf000e326c1df87f30e2a019c24d804d16e903e600a84490092027c04d8087002e057413383bf02661e1c4ca87150e0e1f3c0bd800700ce1fcc052c04d16ee01341b18b3716ce01bc5ff89c0813f026c0f38165038d026e00a809b089205741c483bd098e079c7c7819481370054225815d0b060e147e440878092005400380a501360874043844b013e057417b81f3020e018c1dc804f02b1027e052809f002e0054225858b0b0603e204dc09b010f029404f8015010e1124091409b814a027c00b80150896162c2c1809b05ee03e204dc015014a112c04d8049020f001c0ae819505e207cc126409b820e027c052809b023a048a0b2c2e70329048e0ae8389031e0b344b0411d88920052083c0a5013e012400b80150896041a04dc11d010f021c052815d01360bc41778194823b005c04380a5013e012400a81078b16160c0ae800701f207cc03183b9023903e6325800b032a09a40648161141a0fda052c21d002a058409180a505ee059400b800b08ae064411b818c814b03e408382ef014a05740718191800e2072083c015020e056c2be809f0b16026c166818f877a131a083c165013e00545068057020e28d204dc09f009211b423485570aee134404d410788da229207cc165020e002c00b80c901f2056c052818d813e00542368a0d07ee160c4c740a5814a0aa4043410780ae09ba07cc165013e162c0838007005a11b43d2808b098e088428c80f906ba07841cc88b31011041e04f858b05ca005c0b281071f2e0a0426182de82cb001c00a86df005a027c2d187bf141a10ca083c007005a0f1204fc0150892001c0248165013e02dc033409f8092059404f8107134a013c10e811d02b3204c25286e104262d42083c09f002a05942248049002e057423483bf077a04cc02784af16ee031c3e788010fe6126c42d8106818f0dec599409f813e031c0cb4127834639aa078c78500e6)) (q (ReplayFast.packedGroup 6 0x3c12063c163017602cc03982fd045a022400281b5002a0c9c06340738112001403e81b502c602cc00a800b00e60c9c0b080cf0446031e4cc807b851609ba039c005011201ec0d981b502c602cc00a8007051609bc03983d3068e05ec0c0802b026101ce0788005011201f40da806d001611a406782d3018e057408283b908be2434257807281e302cc00a8005051609bc044807b00fa06d40b1800b000e0e7422480cf08be00ac09882a101e104c605980bb002a0522078c0b30176005469882771cd102260028089002a04c421180f10ff904c6044800508860e4c15c40898166063c098800500da005415d81d703ee12d41cd839d072a09bc21181b3037a0b1c319862f12de3d7c2f086090d820f6c09b879b00f21ca41db8a470332022453f81a312ad07de059813105f612e425b82930366005421180b3139607dc1b0865e836702cc05d801503650a4e0028443089e0e4c163889e83ef02cc0c7835f058e1ab2098c131000a07dc0988005002a108c078889883ef110c1c982c7113106ce2a58d0682d70f7c0c74131826211441de815c826304c4002807f03ee142a0a4cb11158504c60828004808b16741058205008903c60c982c68167005410f80b305920b72059c193000b00540028449060e3264211835e800b04c4183816b08a20e44002814901e22eb2002c30702d60e440e484510262001400a821f01660b843f7418f8176005469782771cbd02ce005800701661d1a0b5c307060a05720acc62505261d420a4c1c90262001417e82fb06f60bca098c005001604c418383050af904c60ac80ca8167211c059878e81ef0d7403740f182c602ec00a827705f60bf40d98bde80df022c57f400580de11444e889e70292030c22d800502ba063c0e6400580de274423684510292030c078851f13ce03dc05d8163175a34e4002822f07020c043f6406f852a03dc00a83070262058c5d68d3b000a0efc1c0837f1a6a34ac24481bb0f0e1c54231806f1385001600a8d3b02c6087c0b5800502ba0e4469a81bb05b504c618381c902620e440ae4307802a087c16482dd01ee00544e580151a5a341c69d848d131a2e7215cc2c70ff903de05d8015043e03dc16482b9109209dc7298c971cbd03de05d830502d60c1c13b815d002a2f7c228839103920bec1bd80f70f0d0c1e182816b02c6005410f884902ba0e440e487ef060e10441e88e72860f09e472c4305802a115c211890e81ef058c00a8d3b07a203dc3fe430186f634d217ec0bb002a327413b8cd885f702ec00a8d3504ee39ca179c7310ff10b7e52189ee85bb2124163c015057223e469d42b99952005445f425b87862ab45558cb1155102ee05d816b802a2e7a05dc2c70572005410f835f0176096c16e82df109222346ba8e171bb20f7471082f3052a0054236889f0a2e147c2a185390446227423083970fc2206c0b5852285e7001416342df85720b7c693425b8716116a05dc2c7121e0ae400a821f05e60b741c7838d04b602ea179c3d30572349c16f8f5f1c2d0b7e2088e1685bb0ae400a821f1a7e09bc7448411109102ee2bd80bb03920b6e40387fd0a8a1fba164c01508861092163c2951c220ae463c8d27192623a435842c59362032a15cc0151c450a8619886390a390006001800101aa3a7214ec29514a10a6e28b85ab0a3d0a661f680ce852b0c2c1828e28850309dc0fe41938706064a13ccde103762f4a137c26f1c2509c61e0833e84df26246954267859a0a1212dc3e902b909660c18c4e84af121c2ed424d942a00620c5c52b159e09340c58df684a7068c5b842519cae121472f424d83022b3a0c2c18508fd092624686b0846f134c2634187830e2da2110c039091a2e720c3c18716d506461848190830f061c5f78b74831300dc091418796e62d3c1058a2f0d0e06245b98b4f0442060c5af8b63030e2fa2110cb73169e0884199820b02de18447948f2b0d4a184c3338305062e13ac2768295064614f421785650dee1a141b8834f05f10886105894483132dcc1968315030f2d3c1058b730cd2185431e816f02e2061c7958fdb0306062414882b9034a18ac4e489c70ca507e61ee8c3a836706ec63b8f7b036507ce00a8f8683d3231c20d41e3802201020f0c30d07e1077620083fd1259076e4ad8c3b0b7e26ac03a8ef8839f2354607811283270e4c0ae4153800635f20a8c4510291045e2468a5081df05444f0403f810600aa00ec19303c6076c0f4830b01de007401f8d9903c2045c0fc890102f200d411b403f822e07e40f4830b02a603bc01f8da303c224040bc8cf1006a077201fc1e9071a07cc0f0811703f20c2c07781cf006e05e46d386d1007e2fca0f9c38d022e07e40f4830b01de07cc0f081cf006e05e411080e514a21bc42438bf3041a124a110c11703f200dc0f0838d01de251c1a5848717e636a410685ff0d9d073e08b81f902a603bc0e781831202106c676861301420be401a8d4883e70e340a980ef03c207cc0e78183120224c4676822301420fb453685ee83e7078408b81f903d20c2c0778037081e07cc3788179830605e20f9c1e101de24046bb41dd814235420a9c15303d105e60f9841a82a7078c0f0811703f203bc0a981791bb60c2c08b81f9037622d40c9417998862fcc68881bb0306185c49e4153822e07e407781531e5e18dc77f81791bb5) (ReplayFast.packedGroup 6 0x8d42db8f6b204101be18a89e32031017e14a852280af0a5402f820e80ab0a540c0824a809f0a5453e404d94ba1bb428e404b86721ae201fc295022d008e00281e2803700144944015845e08b467f400b8416317a003cb151c890016026803f000e0014011800b072e01e402b801b00aa05741df8029032e0d74298897504b5002e00280790016012c0028079035e0574002809080170054429800a802b001403c815c8017001400383bd07720efc0338098800b002c027844902ba0ee41de800508d2048415882b5095e02d4026803f000e0efc014819706ba041c5778ad903062caa005c04d007e001c0278449004605741df83b908d2015c00d8005002a11b40058129042e019c29885330a2a032409d84fd035215d2027c04d007e006c0028087027a0404027890f02b9013e0118057009a00fc00d8005010e002c066867d0a2604f40528325074207341de827a809b05840378a78807f006c00280150016001c234807b0892030c0ae83bd07720efc01f80650216013442984af055202ca026c01b00f6030c002800b007e0434085844902ba0ee41df89df013e013c003844902ba0ee41df8065077a022a01fc07b089205741df83b9077a00142368469007e048415882b5055a02d4257804c807f008c03d844902ba0efc1dc8057000e02c40948067007e038a058c12908d2008c03d844902ba0ef41dc84af077e001c02b81a700e6038a03dc07b02ba01be0b5806f054e01e203dc07b002a11b40038469077a0ee41df802b016202dc7df808300ce1bbc05a804d96ea013427e885a809b1c5c3e8804d102102de058800700f60efc015845710a6292c36e40b1800e01ec1df802b07720ef423480650162214c25782b3129502c603d800707720efc032802b077a008c00a81af009e022c2ba82f115e5022e0d7808a8133013c045c0b516e901ee181802280f3006c002800b027a110c086406f8036001400a800b027a05ac06782cb0509009634581128047026400d8005002a11b4011813b027a05741de83bf00de030c06083250c4e146c188807904d2006c04c8005004604f40ae83bd077e01bc1dc80c3064a11b4060851b02760054313831100f2292c012819503da0dda03cc007011600ac6e78e0f1d923b6c5988181107d01be0038029032e03da011c099000a0054236800b000e11a401182f705de01ec0b5810b0226057417a83bd077e02c40378265025213ec033857310a606b2011c099000a002c003802302d6042c0ae83bd077e009401580e300dd009604c8197032a1cf41788a4b0251008e04c801b002a002c011844902ba0ef41dc83bf00f20324012819505d20bc41424025800e0092059c9b505d20a1203cc015000e03141658029050a065c15382a51626022c1ae804f152d008e04c801b002a11b4005800708d2033c1658677050a01e428b82f1054e0a94154815f13fa214c27b83b9077e01940278195016a0a7c01187ac8133006c002846d001605841dd815f02ba145c09e826102d501e600a82a30509006e03c801b016605ac53c40798036058423680790a3e113c53c407980360eec0af8161016e006c1dd816102ba114404c801b077601e205dc2951e1102de68583108133056466b401b8036296400d80dd0036001c01583bf00f305740b5807b01bd006e03c801b1866026403c409d990e044a00dc09d0036015c03d816b00f202c412e801505ce11b428d859306220bdc192819709b602dc0a78159187233d46818cfb1986339c2a08cb4816f05ac00280150016001c1e48395018d027600d805700f605ac03c80b104ba0b9c192819701e6085404e80e081630efc079409d80f60bbc002800b000e04c203cc0790166090404e8007005a006c192800508da002c05880b7022604fc11e80570a2e04dc0458b1f157e3a2c59240b7813a01e4059816b002a064c20f40b182d602dc1ae4079813a01b4003802d00360014072846d01760efc03c81590b321cdc3d8878103ba02c4078815f0a3d03c600d87c30f720c940aa8d03066233ea05dc35d013a006c002801508da052403f813f028202ec078851e81770d74003802d0176058c3d84149813a001c016801b002a11b4350807d12c6147c0ac80bb02922afa04ec007005a006c00a846d013a0d740c781c90d420b7c261851f0176052457f418f831e001c016809d06ba006c1928aff033206cc05d87b10e4620a20ccc35d000e00b455b418f83320ef4059818e8333001c016809d06ba006c192806f15fe015c29881990366144c11e84c705aa0bcc659818c836711b428f8a1502b106661ae8007005a163455e8cb11575027600a83bf013a0ba41788285031f05740b5c0050016110c3ad40e1802a11b41d38627098d006e224801b02b901be1ae8007005a01ba00dc0e1077e006c1ae800700561efc0b1caff02c6060c56540e194b2038205ac469095e02d41a940e1800e11240ae83bf01c1052641487b108f220e209bc015077a12fc26d82e913f902ee55c80bb15c504c61e488c312f503c63908594818f107c08940bb957208c455a40b380f61602058c2c3016230845c8407b802a01ea044cf65005101ee17382ef050901ce0ca802a800b005405d80050166058c04481b500e60bf411680c707a63c1403d40c7818e058c05d80b300e60bf41168089036a0054192826f02d6)))) (q (q (ReplayFast.packedGroup 6 0xc3c4378361050e05547128af91c2606044ec8c62809b01bc0b381b900de026402681679a52059c19541759a560e3469a404d9a562eb4694838d000634d401181bb158601346984099813205d41298d75083a35dc00180b905423282129c06f0132341a0bac099176604ae5a781751aed04a62418a7a813304a404c8253083a0bd46308e11041204ac5cc80a1198e08b41ef85af03f504ae0958139198e08b41ef895a85eb094c04c886f06c210740948003126a2e6409c82db9c3202e4667425382520e3c1298e24854304e45cc4253813204a41c7841d00062e6409c8249999202e47094099849201bc6948c3d1a4e082404c4249825206e6037838f1a5501c619882a1063a01c44ea866a825306e40948b6904a62daa0dcc1b910de0d840948249005e302a124c36104920b1e4d6832d058d09260718669062e38aa0dcc12900de34a45d6802f01c619a418a8167865a34c2094c129049206e4712838d198e38bc5e68b6b045a059a161ccc718ee38ba124c2c304923842161c06f058634a20c6c02f14ed04a603781b905b610740508bcd16d63894017838d025206347bc807702562e6216dcbaf1a8e2d34017838d1aa2063c6a641b983720b0c437836105b607e45a189d903062dca16dcb9313b2060c5ea42c380de34ac1618361175a07e45a541b983723842161c4f306bd06e603781b9049321bc1b08bcb16d207e618b802f049106e65d68b4b02eb27740a4c02f01c501be0a4801f00de35dc0018fab041d052600f82db1aed01be0dc814902ea007c5d9801f006a01bc6bb41758292007c0fc8d768293007c0ba8149050e36620a4c01f05f205d4001801f1766008c2a8814882eb05d417a80f50006007c17c80e505850be66bc838d1b050b0e5d98d79169e32840b38223045e361c27182c285eb007c6ba42db969e2a4c4ee41b9871e06e2025cd7f1596012c6c0406f800601bc107c023159507e65a78d7f152617220dcc01f1af105d66bb801f8326007a0abc41b18cd01be19789ac803f01bc00f815718ce05e472a406f9c2e007e03781b9041e0b6c18c830f05ea065c1a188cd03f2007c6308e2b15ee08241988395124207dc61f808b0439007e46682f9065e0fcc309861f0d6e106c0ba817718d2007c2e685c885f32a942a08afe85eb0c3c0728011011a05640018c611c56060c0fb8395187e0dd411941f983f2311c117863d030227b2179c20912e50b6e10781b900de0be417982f5119a0cbc1f9861308360b6c59342f9979a3184715803502f10bd65818a9c85e70044170c0030081083e0dc806f1c220c3c0018159041e274c60e8afe841f0c3c0ac8319119a331457a869b041e010416ec94f0cc10b6e3548b92803f0b044f98c5f18d22a94112801e837306e45b5806f16d2094e5a182091e062dca0dcc253037238a2129c06f0062094c163ce2b1c220ab60bc8c6084a700c4125c9ab13b906e601881170bce04a42e88c670496395c0dc81611cb5092e018836f04a63c420dcc67105fd06660938e32829f060c0934149806a092a037c2ad071a0e3c1638149055a0b6c16e88cd071e0e3418782e117b22f5454e8339029e2f6c03781b903322f720a7c08b029e2f5a170c03505bd0b761c7838d0046000c163ce2f179a0b1c71542db82920ab416d838f071a0b2435a861f127a038c33481171e922fa40c642db871e0b2453b8e2a859300c401a8b32855b052417082db055a0c3c16482dc85b70524187808b055a0b6c70942e18c86384c71d817918c50ab6156814905be3892130c261079d0b7e07189dc85270a4c0b642dd872a38fa16dce250006056471d8af91c82082c5dc42c99c4a000c0ac8af9030238f471d8339029d0b1e01a818e855b00c45b64149857238e41c7814903320ab46068c1517ca060c6278b9a855b066418780b709c206ec156893d0c3e00d405842ad9dde3a6c776822f17423cec7ed4149871e2f4c01a81bb058e0ab4164893d0292187a164c035164a0604125c24b13810b1e0dd8e55127a187c0d38b7085870ca414c42b99c3e38e215ac2910c350ab600e83e2855340ac53942a3854634a2153c3650d550a8e697809f1a590a7e1968122852b00dc14e41d7806e2e720c2c6d701e1049e77f8f0702ee01161118fff14d9007e0c18331024e007c0c284810806075c02242938c2a041a121c0b104850a2e105860a84f700dc1a542619e92045a12dcf1b01ed092e058861e8493038c3344231852a092210ac2950d3905e614a817884230a547c941f7852a092a0f1c295182506ae14a81aa81df0a540774005800a13720eec00511cd06ce00288e281f3001407c41af852a2e1a0d3c295129105a614a8168808300140204167852a059a0ccc0051321063e14a86fa82d70a544a04125852a04920b1c29514e9058614a88fc82bb0a545384159800a3eba0aac0051f99053e14a88e482930a545374141800a3eb209bc2950b5904c614a85a882530a545264117852a28c2083c2950d61040614a8a2a81ef0a5435340f3852a118a078c295144d038e14a8a8281c30a542d840dd852a3d9a063c0051f11003e002800e81870a544be40c1852a3cfa05bc00508dd02d61ee8bb481670a5459e40b1852a0be204fc45d01363d1404040999e0634c2048c18300bd022e0028646810f060402f407b84162fac108407987c2) (q (ReplayFast.packedGroup 6 0x35ea143c1411bbd09e606082771dc5095e0a08e468443095c4994141828209e404f803901ca08842a4896b128d0a0662d8741197d08861108e5e828309e40a08199092105060a08ec084fb121c6f24279992e095e12b825b809635aa12bc0171bc1074e0e982be84a732147668ecb04b236a2127c48b1bcd09260198b5a848700cc5b541db85ee071a0dec033054d06165a980331b35059e0de820903b504ce0998e4882c7058c6bd40bd845a03040c2805f01e6013c078859d0be23bfc05e8ef9057a074c0b34231838e004402d420186ca1acc100421193a2051c16a851e841f00bc5a540818102080e0178b5a837706ec24480ba83f712245ef41f984120a020f5cf290201078e1048c5483bf00d45e841db841a35ba0decc49041631720dcc17b00bd069e12d8314834b074c15d8167851e093c0b34199891a38d20bcc48b091a39ca0bbc1070c2a295a0b1c48d1b11050634182308267123473440b1891a388a052c48d1bd9016e178813280a70efc02d4021861a05041f68975014a00840294077803e35ea02ec0171aed012e6be801780ee02c400f80171c8e007c025801700ba058c0bc8177054609640c1841b199a04e43078f071262088c72e8299195e38e20bcc01718ce005c00f8e4702c6005c00f817913420a8a0bcc05d02ef00e40bc416380ba2404058c01718cd02a65b5815915ed01de00b8e5480bb385c00bc01700ee017400181631202318203bc07100b9005e00b805d009601b405881770306066401c80a900ed066600e800d186a313c0f9891682ef01740b1c0031c5502c602e8017192e2d5204cc2090485005e00f801700b901de0c182110162080c10286130c3e1adc4af816d127a05dc0e88229037a18bc03b405d834e06e40c1819900ba02645b581631c4a31840fb8c4f0836122c719860f024e38ba0b1c04b003e001457b8c6102c606940bc41b99c56069e04f819980ba007c7138b6f003e392404c8199184638da0ccc00518ca2bec09bc2091771017602e80330132069c4d581370372060c14f89e10a1a066471741b980ba02e471541a78096069c71281b9073638ba0dcc05d006607aa0d3c05d00660d946f8417d873638da063cc4f18c901760be8183007a026400f8535018e319420d88c500b9069601c82a283371abc08b418f80220234819418987ba0aa20bec01f1c91059e31881bc82c708240c08c4f14c635947198223198e04e414c414f87da3c3a098c44903c1031e4f98e271c2a391c522813118c902e6019867280e3000c708404b80e2012c5e6809f17a501c6038804b803e026c0258e27006e0ab4715404b803e012c063809b029e00dc01e8535032218ec0b182090171058e0718163042206bc0fe81df02fa08a414881a50c5a09f20a7c1670a6a29045228e47026308240a786130c76106c0b8817f02fa04c20b3c01f18c9053e3338f4b062e0c541e6814f079d04c60fd81fd04520ad2063c09b018e059c01b8179003e38ac339813082cf026c063801f041204c40d38613134639220a7c43708520fe41d6841682632dac5b7809f16e1031e00f8c650173318404f8c668137385c04cc099013e384204cc01f1c2901de23e865080e3007c5e8406f877a31ea02ecc65172e2dba025c04b17a60174038801f0096391c4b281370a0214d470b8e55029e062452783f9026e17544d586bf033639641ad8c41037601ba02ec01f0096259409b8eff1caa385c02e8e5c80df01dc25e83ad080e24da025c01f0096325c5e8404d87ba1a3a025c071006a1aa43408099003e012c01a8137009a39340378126809714d44f98e510096385204cc40f0132026c1aa40b58446328a025c92f0db618ec30f803507ba02d4205804a8133103c1ad4071803e01c44b28099003e391c12b8e568133007c03889651c72385c72a81830422082c0b28e5a80e3007c038809917a2007c4ac81ee813301c404c8bcf179a2f545e5816517b60cec1058a5a8133007c5e8807180e2007c04c80b9006a30ac08b40b9803e00d408b8f4902623c6c5f48e26813338dc01a80e30d0238f42d98e2480e3007c0388c97006a1ad43098e491c2a268c10581651c9d01c664b8e3680df060c724405d83064092026c18f1c91012e1178ba1204a3ce480b850f02fa0afa00fc01f009635f200fc04b1c52007c026838f10de012c71c836100e1007e0258e290096007c02e8d2f10de0d846fc806f1c7201c649a8e5480df395c1c68e5904f212ec72a405d809638a4025804d10de0d845e981f916e10136025801f1a5d012e0378d7700060264026804b00de21bc1b089bb041d012e0378099009a21bc20e830f00960e3c02e8d991b1a02e4653404b80de35dc037804b1aea02e4650404b80de35dc1878099009a05540378df917660be40dd804a80df0264026886f083a37e4187806f00e20e5402e80c7198e38b40948e2e818f0c3c437841d00ba0d8400189bb02b2059a038c86f06c201c40638bcd198e38440d9c3df045a076a063c93505b501c61878155018e2f3457b81811c5601c416340c790de0d844dd893515fd01be04c804d00de0e3c712830f10de107402e838f049101760a0805d036501be04c804d00de37e40638e25179a38441c682c3187e078a063c06f009a21bc20e8099000609241c58b4900ba031a0b3caf501722ada037c099009a) (ReplayFast.packedGroup 6 0x3c1c0608d87024e01140788eff0186035402740c182023ca40788eff045e06241ee80c1204a405c77c840903a607a206ac1a51df1017600b80770a6a01a4077839b1b05012e02e804b01a9017604f805d01ab0664246809f1cbd02b6139820503f901a66bc80171c89015e0778d6c8003015c6f08de51bb60354034800112ea314466d8327041217ac31e88dd022a02b2000c05700022b8465b8de51bc2376c5148a2518a2082459d8cab044e08ac2f385e50c2219943438171062a0c5c1e783cd033e068419a833706d610dc32d40699bb6378468e815507da198c3268dde800300140008dda80af01a46ee8de715c237946ed848300ad01a60518129177e37740088069054e0732034cde71bca01a44978d1c825337846ee8de7196e04a46f241559a3a32dc07a8dda817f2e7c1af40838106019a051c08d014602fc07e8f1d028b01fc0a2839f0772249a07ec0fd02aa13fc49f83bb06f102fe0468011017e01fc228839f0776022205fc2fb017d05560f380be81fb079405fc1c705ca06b45e384fe81470234008830f0082028c0aa82f500fe02fc0de80fd031f0bc40f68c0481fb06541778f7c8147004402080a30022010404682ff00fe03f432482fd05ee07b40c742fd835a0bbc17e42ff85f6071c17382fd832a063a17dc2f703ce063a17ac05b038e0b947be405180a23812176c19706861eea16dc39d083d0b26078805f1e0e05ec49f832706390b0e20682c2858f1ab454080e68587104469642bf9c52325c69442bd853e000c4b842118422331a15ace2b013e39520b9c7c1105e05cc3fb42ad96fa00bc5ef42a992062de2121c2431c4d0a9e05080408543241c631429998e6123463240b5816a045a143c1991c4d096e73084851cd1083e1078e12839f163c0e7425396d600bc5e6421180063332037c06f0741083e70a838d1c39077e1438035041d059601c81de80ef2ecc6be8d6300ee007c0b28d7a82572574108407780ee058c150829c80ef094c095825b1ac6059403b812b9afa358c6ba812b0542058c1a8412b9aea04ac18781b3053235dc65081551f562b2a150c0371af50a7e71784891c6905660ac8d348233046466540bd817a2bea14ccd89024a341a148cd7b090e3602147ce2d090a38d2145cb75090a2df20fdc1fb17b10a2601a8d2e850f0b245d642579ca2006c72741ff96fa12140c341b196fa12245bb40fb975203d45f840b58bf63ca47a48277082206c40ff80b501f5094e07782f88437086c669424983b2387210ace77091239c2100ce75091239ba0c2c4cf030907ce0778db883d3143c36a80f081ff03fc63241dd80662da20a7c139029d048e19781228133272c01c809918c102c60588e1483b31224711417982f223820dec08d0022009a0d1c30f003506166138e6a82b3122469d410d82260bb408640ef896a03ba092c125150903be0d1815901de2eca0acc18502b235ea0d1cd7502fa0e3c0d18d7b1aee2fac4af41a380a236d20c2c103021e35e46be8dc71aed05f60818d7882a7054c6bb41039afa040c0b2c09f1aed056600f8d62820735ec6b1801f021e040c6bf414f883a2e620a0c86f06c226ea087cd890912360a081c4a31aed03fe0198b42803b014404f801c817b1234584401d817a005c07f8ecd091a0d2400e8b1d030207dc64140ff817a0d2400e822f002e06640438af6817b0144059c09f1bb501466be80511bc20d2400e8afd030202cc4ce8c670412313c5318d651cba088c0a78ccc8167076405940519afa0d24151801d0692378457e80170302109c72f821f082609dc0cb8924807f014401f8e1480e338440018e16807f014401f8071017900fe02880ff020602e408180331b16005c01f8e848207040c186815916a2005c5438b848213103435641039cfa0c340ac8d91002e3a9424681bd16fd03fe0288dd8817b385c028c01d1af600740288e47017a39240c181e918c902f600e8e2680a3377c00ec051013e0072028c01d061a03540ac8b71044232ea00ec01d1c5500861049016803b03fc028801d017a06640798103021e04240c8802117f62cd4019834a821f0c340aa810981e23bfc0878d76817b007402880ff02060c340a080f101e63bfc05e829d030a00cc0c181f7168902f60aa810f194a094c50b8da702120f840c880bc82831234129410f83062b1c0fb8c2c820736747608183091a041c0818c7e81ff017400e4051828234a200ecddb01aa007418680ff02b237841248b5b061a07cc05280511bd903fe6ed8de3061a03540ac8de1021e09245ad8ded06ca03fa087c30d01aa05646f58b5b18a20d9431483171bca199435281650cba37a2028c40d06ca0804800810e803b050400e8de1000a05f480a8051090e007400282490dfd014680a8487003a347c5ae8d670066068c629820902e2184c30885d30cfe3ca40288359022b07f408a840511a105f66ed817d09160a246f3417d803a0c340ac81bd030d05ae10682148283050470a828f04ae05040b582871c4e077400b8e5304ee10441458e4f09be394411789fb18c905ae0b582870282095c7138d7b002e0db42388e4f00f6082c0c18e7f1dc905ae147828702820a4418c816b02fa2f42148c14104ae005c072821f0522082c73f8e528523005c07284271c9a393c729847104ee10447248e4b09ae13244b6428f8282))) (q (q (ReplayFast.packedGroup 6 0x40c0e2809503ce40ca081c00d08d60c34169858f05b2147c4d78112813b06d4006830f0062040c085810f022a04fc04e411585f6071a087c2cd059e0a12085c00d061e00440e081c305b6056c090890b0c91040e0da8031001a11ac1868017021e040c2c181c10386056c0e5823d02420064085410f861a35e2084c30f0546109c10f884b143a1802018c30f054603e40108031007204240b48ccc8213087c1878427081e212c06a89ca81f30c341878c930062385c662819b1c2503d60038b9c81df097c12e81bc81bb099413181bc81ab001c48d40d385a60b5403f40c7800e371a061c007127102fe00380f0817b3ccc058c00701ed020600380f280f7001c06e4079800e07ba020c01700ed002e14e8007801637846ed809f000d00c66658e151c4e03d47234007800e01e40058de105be376a003c00b1bbe002c020800700f637640188df902aa3782018c07b001600c203dc00b16c20e340208cb71bba01ec1018395177d01ee005800711de10144b78de08063080c5ad8bbf0062020468e40799bbe002e03c800b002e0a6403d800b002e01e45c98395026501ee03c8041185201e403d8c6318ce06cc62f407b8016005c03c838d026501e603c800b80f6002c0b180a5804235d2005c0ef00160be46bb89d31af901ee0208ca080f3010403d801700f2002c0c08007199a336408a8cd508e203e466b8c4f198901ee03d800b00f20d2400b81d9041e385c4e98e1080f737140054079802e24cc03c8287013e394a03cc01700f617b41868933001606040208007091a046403c80d31782095a03dc0171266002c020811913a60a1a025ce05002e36d2020c041014a377c03d8041014a34b46328e270016012c6bd80171ca602c42c88e4705860e6c0b28260816335ec00b8e53128618d40fc8e1480d301a46ee40a580f60afc04f80410441012e0258041024d012e025804103e6005c0bc40418162376c0528041021202c602080b106be01ec2028395071a12d400580bd017e00d41448f2d02e902fe0058bd31e5a2f3a05ec00b05be3eac71c40b180820e54020838d016238e4003837500f6077c1b088cf001502c6052804106c201ec00589bb071a2f3c69581251c890106052807b001601040fd829f02b200d4071866901620d844cd80d48083029414f800b057a0104058836116c2043c0c080bd071e0df205ec00b065e0b7418940b1814a01ec05f40a580f6007c6f08dd91a3a376c4ee812302ba151c6ee4081803e0e3c061407b801602c40408007017a04a4052828700960604499811f0bda0c3403d80c704ad047e005818100960a1c1978641023e0a1c005832f06320604003801305da095a094c0b10042020405940bd82c600846b140818252020403b810304a902060038137003e21bc6fc8361017a02046ed4137816204a4005829f01aa04dc099412981620e5403b800b071a12d40948e251c7604dc150412980160e3409480bd1f560422094c38d1bba048c6ed40bd803e030a058c0b1017a04a41244109800e042471a412981620d2425a820f168e3842093c24f1bbd02c60588d75002e3762091cfab0015030e0058ddb02823772040c38f01022efa052c0a51bbd02f600f8dd8800f048c05e80c3000e007c52f4123817a030c003801f071a3772003c0bd030a0e3400340c38186096c611828e818702f400f8ddb017a007c6f284831bce002c0a08d1d072a002c33a8122817b02f413e8ddf017b0db400b829081370fd4026c05910f1002e061800b0136030c0058021802e007c0228d7a8017049c061800b0041011e633841b1c2d00864998d7d1cbe094463380211cba395412c8e168043319c24482b91afa068c72d82131e063952005c0bd0016043c1ca8076801702f418781270186002c010891116122c1457a838d090a2be4580801b160e08bc1ee862115fd008601081850006008c1ca828b13ba05245444021861e000c02389dd0c7a00841c68395009a390401182a91355013625a89dd0c7a18541a4830f0036013471085a7041d013610489a3202e399a010c201003608540108248808f31bc099830f00360e34001802318c62d0c638804d005e0e545c9400b817a049c061800b008e082c57a404792220e3457c80c3024e3c0c57f400b8252053c00183950046092c15680470426002a023c9dd0c2a05c40ce816112ee15841b080470abe0a2c0ff84b282c3101429d835f09da0d842d2414f829e05640018023036200c40b08261082231ca0a7c00313ba26fc31e89ab07a60f7c10d8023049206c47ed802f04463c3c0fd4129800604a41be8023071e06c40c681fa826731b42448c7282530e340018395179e2774071802f00462db205ec127018602f4094803f0bd904a60b1809f18ca04cc78182090161049e14380c3051e38d414f81099c5235dc63081091c6204540c18e2a822b084c12288ad0a763cc2084c38d1c4a35dc187801b1c660bcc70840d59cc6122473440c381862b846ed80b301aa000c6f040d59bc20e545df8ddb0046080c16f40b39bbe02cc6f040c395c2376c6f08de70186122c1708dde8187379c2458ddf002227745ad80c302922efa061cde70916377c0088b5b16c22774001838f1bba3a2c5498cb7029e3472060c045009636240848d7c808b012c02e80171afa040c50989f3096a01dc036853501e2) (ReplayFast.packedGroup 6 0x12c493805b0772071c1cf902901a6112402bc0cf0a3e0112025c30d061e0734030807d01fa012c046801500ae0034008806500c623ec090839f042e110c089810f0396079c2b74065861a0c3c0e6806101fa01f4025808d001a00440f281a9059a044c221839f077601ca030c30d061e0734046801100fe11441cf83b90776249c78e808880bf078c6f74045861a026a020cbbf196e051c076402d819e32da013c46b047200dc452402180b21e6200ac015061e385470b8d75002e2a1c7114015804e023400a830d061e00b40108041008a028c0a2801100c208ec02f4061801a08c40a180cf07d60bac493405f80b6071a025c2e703b50116046830f1e3a321c0878fd280830414013402d804e023400a830d061e00c406d802d008204e432a804500be005c0258dab1b7a0f74117883280bf001c18782a300be09e4770405f861e0a8c02f8c8f1dce12c46de405f861e109c186822f106620dc1ee8206808b04e418782a3001a00e402f804511aa109c2f7888f114220dc2848ebf016a3b3202fc007061e246c1514041801a0c3451a80ce8063023400681bd17c2288c0668041005b034c11f4027804e0054008802d022a036c4db8031042e023c10e403188d6119c0184041801a036c12e80cc805b010417382f704c609ac13f802c8083009c2358467032a14c41788217006313ec0164027804e0b941738217004e0b9c1748195002a001c15b8077015e0c3c4f980f1020e3bfc34f861501c6059402f82a30306024449e847d02761ebc0b68783048e074414b80751fba04ba016c00700ee0c34187881507ae25fc5ca82e30125009e0188015002200f4016804101ca009c06d815b032a0a34090806b06c2001c03b80f1020e03dc77f869f0c2a3c6c02f8183012224f423e87a90ec20b040e8816f048e046c20d83171c21017e18782b51c91009e0038015006202bc18680110026017c1e3817b032a00dc131802700c220bc03280bb102a22143a782c1036e0a5c3724065800e05dc03b405f802a00c41868011047206541e34041802a017c0328223061e0a8c0b2804100f203ec0848f6880f30c3c03c8e14811f11ac23384fb055e13d2032c00d08d6033c4e7851e80bf001c18782a302ca010418683d301e203cc7838109139603ec1378fcb1c3100b6018808f002a004402f8065005a0fac0a680a701b6031408140a7801a0c341e380c904720652016c00d08d600b416280cb08a60a6a016c007061e010421382a300ee11ac06d8a6902b63e1414d851b05620a9406c8223005a03aa032c19d00620104006830f00c2056c15882a5088e107c0884061802a0c3400880db078e05ec003829300ed017e0188015061a004402f815b01b600dc01383c680bf11ac23382ab056613f2018c04108d6119c17882f70062017c0d482171365017e008809500ce018c01882f705e2010400a800d08d60c342338271005605ec0c7821709fa3efc175813d07d6033c111800700bd00c604a82f10082119c1878011006207b40fa80670ae612b45e34031812a004401583bb05e2004404a802b00620bdc0d481f104320c3c030837900c90186020857100ee018407c4031861a00c2047c30d0022071404a81e503ce00ac018c27100cd009e17b827e802b004400a8031006e11ac013851b011e0782016c0911325009e00a825f002209740138097005a0c3419f4037861a09ac13683c6806b11ac186803501de146c04783f0806b09ac13681bc80630c341fa82410062037c0188241199a001c18683f5006a3374653822f1066013c1048274806b0f7408c8833002e2c32018c031196a005c091403184820c341fa8015006204947478db3045a005c41980a701ba1b344054031800e0c341878ed71dc23a8c75f8dc9045a2e74164803718290056003830d00620fd41208035002a047c09181271dae3a8c11682c8824f0c34721812587be20cc1168e2082470c3c6828d01150e33fa08fc031006a090418683f5061e037c08f811919fa2a1c67b4119861e0f74419822f0232337a08fc007002a00c41868cf90e820b2206fc30d046a20cc1f383e11c710056018803504820c341fa8077002a20cc003830d061e029c06f8ccd07ba0a7467b8037174d037e003830d061e0f9c1f08ecf052a2ff2053c007061e029c06f8c151dc2075c75f40df800e0c3418783df1d6630040eb8ed0814f0c3c5d58d051a0209ec67f4015861e029c06f822f002a08b41408bab06d2341206fc30d061e037c11a874119be337408cc3a919d1037e1878ea31d622fb413d8e98814f0c341878825014e00541168281175609ec68240a7861a029c67340358082005c186810502f900c6235830d061e00c401a80df00ee023403f813f047a00640858583014640a40d488fa81bf00d4018846b061a005c06f808d00fe04fc11e8019021716541c4815e81bf001c008810b0446037c0dc8115861a0f1a085c017006a0034235830d049a042c012846b061e107c61284410a3d042e01882e9020706540b940f9902a21a44448881092e245201ac031013a01dc0208034813b11ac186808d093e01fc069814b003100d607c830f084e0a8c01a821f01f6027442540fb800e09dc1a88e5e81f30c3c07c82a2806b0c3c01a803912ca03ec5f1409d800e0c3c5ce8600806306d404e80411922099c01881c90022)) (q (ReplayFast.packedGroup 6 0xe006801b001200542f580b1001a00140018021004e0c9c1e9801312ea008c04f8943002e004410482230156034400740179c2a006457a4013800200947a483cf005610a401083ad004e10dc1fc80150bd627cc5028cc50cae00bc10485f7006a05fc06b80aa801b31840028009007a000400b89f3002a02fc30a85bf0c7a3c1c63989f71852317c056800d0692006407a802d154a06040188fe114ce089411481d10b7a00ec7c581bb05410036000801718e600947a4808118ca06444a98b9307a6003455280c3006200e41118f0f05450016009800900023a2c0118005154a317c11680308027004c00dc001003e0072009c0091d1600ca004c013002a18540008181008d000e0018e5d0012004e0068afc8013000400a85bf0302409470b40038002005c0018e35002639da001c0030026002400c8b07018e3eac01140138102169c5f58022801300045438e511c2a006c6324003807a00a40098009000500a601480008067031c011402d804a3d24503402995ee007c63040078002002c6308007003e006457b401f806a3842003c19304a500060148ddf0002007c15140018052377c6f080011bca001c016402980523782016ca871bd900a601b8dda8003376c00086291bbd00066f080011bd600a42d380228053031c6f0400180522d6c247802d00460e340008dd8805b00a45ad80191f562b82014c03d091e01046ec4023804638e45438068804738dc71280371c71007e06a8dda803b003457b401b845e0042001c0030151001600180048033000c011400d80060032007c0cd0007003c507800313fe003a001c071000608b40088152801f385c6338003001e08b40088d7c801f35ac62b8e171bc20824001822d0051000e0018211014234bc0018c670006385c0018d7d001e00947948003002e07e472f400f9bc2000e50780031c22006c00e80170032007c632800f1ca5007e108801b003a005c00c80030142026200ecd7b018235d200dc0031aee007c00c800318c238440078e348033000c6a74011841200a2007c01903f1001e007800706320172003c00f0632001c6ec400f801e01746ee400f801e376c00780b31822378a007c0170149001e00e848f1bba0c3400384e3016e061c00d821d02ce00446ef803f032e02e40c58922800f00746ee830d011637a40038ddf007e00b45ae8df518a62b94019820d035632e4050804907a6003a016c01d000e377c05c804b16c5001e4378361005a3774186808b1bd2314c6ff80071bed012e040800b0066338c5ae401d9bba37e46ef804b003a01440638d66809737746fc803f1bbe0c3400d8051032e08740b389230786062c0058ce31ac6378c6fe8ae0808b077470a404187b202f42f9817080230e3c0084007800e05aa01bc007058d00d600380548063001c043402f800e07da016c00701cd00ae003865e8053001c0274027800e1b1a012c0070201008600381a68033001c0f54015800e041a008cbbf005e002a007c1170bce06bc4a680aa801b00440078009800e0054006846b061a0c3c00c82a300420094004806100ee2efc51d802708a2110c22780cf047e0b941658f97042e1574075835700be212c1ad826e8013012c0828025061e0064151802d00960054014802708ae1144221844f098e11ac28b8467061e0a6c004855509fa087c1ab8f9910961e740748776804f0c341878011004d00a6186830f00220fac013c3a1077e0ee4119402580420c3c00c82a3005a012c00a8cb7004a02745df812d005204c4013402988d604ac186830f047a0b5c16584c7077a0e842218c8d0f39009e235830f14da147c21383570b1e0102012c30f00320a8c016804b096a0054186803d00260fd412080590ff60094036808d00550096186805907ea32dc5df812d02a21e62010c30f00320a8c016804b002a0c3417382ef0506009465b849f177e051c096802707ea0082013c30d061e009c221806f084d009e1878c8d00810096173801905de0a0c016804b002a0c3c0088013015e036c0128501047200dc013842706ae226c3ff884b106e1d4c20182bb023900965f0800d006228ec1624019802a0c3418780110032025c04a808d00a60e842248443089e009401a802901b62f8201ac46b006e145a014c30d00990096006846b0051006602d802d009612d400a846b061a00f4009802500da01fc78e813f006a08f401580190b06042a015c30d07ea0164393883303aa021416081bf0bb10096016804b002a0034187802505ce0ba401582d10b16073a015c30d061e003423584c7077a0e842288449088600a60868056804b0c3400880250b6a00ac1348028804b00b40258011004a06a4033806305d60484227823702b50096016804b001a0c341878011008a0e842288443089e0de40128113098e2f0c0e5404580220ee41dd8083005500d601a804480b71fdc016c011005a0c3418782d900a601f42288a1f147e0e82016c01500960034186830f00b6025c04a808d038a0e841668443005a044c151405b8096003402d8065073a110c03b8c9102260b340e28a1f05ee079c10b856e80cb00440308a1b005600a413481e703290186082804a80b7012c008830f061a0054151805b005a04146488135074100b60da800d073a11245df89ef01c200b2025c015001a11ac186830f00220734046806100fa) (ReplayFast.packedGroup 2 0x28003000235fc01080c7065a008a002c0011af9000e6bb8001801600140018007000a000c01b80008007000c02240058002000c0058005048600542f580ff013e08245b7804300f500160008037000d000670b8001002a185472a818302ad))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26894 : (runProg 6 (evenMask 217) (s26894,get4 s26894 0) p26894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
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
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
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
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h42 h50 h51 h57 h67 h69 h74 h82 h83 h85 h89 h98 h103 h105 h108 h110 h115 h116 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u39 := (R u103 Z1977 103)
  have u106 := (R (R (R (R (R Z2184 u74 74) u98 98) u105 105) u108 108) u110 110)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26894 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4406,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1307,(R Z6224 u74 74),Z1307,Z1307⟩,⟨(R u48 Z2260 48),Z7143,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3456,(R (R Z7598 u83 83) u105 105),Z3456,Z3456⟩⟩,⟨⟨Z353,(R (R Z4660 u42 42) u106 106),Z353,Z353⟩,⟨Z1508,Z6628,Z1508,Z1508⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7252 u74 74) u98 98),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3670,(R (R Z7692 u89 89) u98 98),Z3670,Z3670⟩⟩,⟨⟨Z648,Z5146,Z648,Z648⟩,⟨(R u96 Z1657 96),(R (R Z6824 u21 21) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2999,(R Z7381 u105 105),Z2999,Z2999⟩,Z3884⟩,⟨⟨Z992,(R (R Z5799 u42 42) u106 106),Z992,Z992⟩,⟨(R u103 Z2006 103),(R Z6987 u89 89),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z3236,(R (R (R Z7507 u21 21) u82 82) u85 85),Z3236,Z3236⟩,Z4190⟩⟩,⟨⟨⟨Z182,Z4458,Z182,Z182⟩,⟨(R (R Z1359 u74 74) u82 82),(R Z6392 u82 82),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R (R Z2343 u105 105) u110 110),Z7165,(R (R Z2343 u105 105) u110 110),(R (R Z2343 u105 105) u110 110)⟩,⟨Z3506,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z443 65),Z4708,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1535 32),(R (R Z6750 u74 74) u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2772,(R (R (R Z7308 u21 21) u82 82) u85 85),Z2772,Z2772⟩,⟨Z3762,(R (R Z7715 u89 89) u105 105),Z3762,Z3762⟩⟩,⟨⟨Z705,Z5342,Z705,Z705⟩,⟨(R (R (R Z1791 u3 3) u39 39) u51 51),Z6852,(R (R (R Z1791 u3 3) u39 39) u51 51),(R (R (R Z1791 u3 3) u39 39) u51 51)⟩,⟨Z3052,(R Z7415 u83 83),Z3052,Z3052⟩,(R (R Z4022 u42 42) u106 106)⟩,⟨⟨Z1113,Z5869,Z1113,Z1113⟩,⟨(R u103 Z2025 103),(R Z7052 u74 74),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7526 u82 82) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z4242⟩⟩,⟨⟨⟨Z251,Z4514,Z251,Z251⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z6461 u21 21) u85 85),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u112 Z2428 112),(R (R Z7192 u74 74) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3572,(R (R Z7657 u21 21) u85 85),Z3572,Z3572⟩⟩,⟨⟨Z544,(R (R Z4792 u42 42) u106 106),Z544,Z544⟩,⟨(R u32 Z1577 32),Z6777,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2822,(R (R Z7326 u83 83) u116 116),Z2822,Z2822⟩,⟨Z3826,(R (R Z7753 u98 98) u105 105),Z3826,Z3826⟩⟩,⟨⟨Z765,Z5463,Z765,Z765⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z6904 u74 74) u83 83),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z3119,(R (R Z7438 u89 89) u116 116),Z3119,Z3119⟩,Z4072⟩,⟨⟨Z1184,(R Z6008 u116 116),Z1184,Z1184⟩,⟨(R u112 Z2067 112),(R (R Z7097 u83 83) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3333,(R (R (R Z7546 u82 82) u105 105) u116 116),Z3333,Z3333⟩,(R (R Z4288 u42 42) u106 106)⟩⟩,⟨⟨⟨Z293,Z4574,Z293,Z293⟩,⟨(R u96 Z1446 96),(R Z6524 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 (R (R Z2487 u108 108) u110 110) 112),(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),(R u112 (R (R Z2487 u108 108) u110 110) 112),(R u112 (R (R Z2487 u108 108) u110 110) 112)⟩,⟨Z3633,(R (R (R Z7673 u21 21) u85 85) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R Z616 u108 108),Z4985,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u32 Z1628 32),(R (R (R Z6806 u21 21) u83 83) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2924 113),(R (R Z7346 u89 89) u105 105),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3861,(R Z7801 u105 105),Z3861,Z3861⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z5636 u42 42) u106 106),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1924,(R Z6963 u83 83),Z1924,Z1924⟩,⟨Z3163,(R Z7474 u116 116),Z3163,Z3163⟩,Z4128⟩,⟨⟨(R u32 Z1219 32),(R (R Z6123 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2205,(R (R Z7118 u89 89) u98 98),Z2205,Z2205⟩,⟨Z3397,(R (R (R (R Z7571 u21 21) u83 83) u85 85) u105 105),Z3397,Z3397⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4422,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1315,(R (R Z6302 u21 21) u85 85),Z1315,Z1315⟩,⟨Z2306,Z7148,Z2306,Z2306⟩,⟨Z3465,(R (R Z7616 u83 83) u105 105),Z3465,Z3465⟩⟩,⟨⟨Z378,(R (R Z4668 u42 42) u106 106),Z378,Z378⟩,⟨(R (R Z1517 u85 85) u89 89),Z6676,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u49 Z2692 49),(R Z7262 u74 74),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3699,(R (R Z7698 u89 89) u105 105),Z3699,Z3699⟩⟩,⟨⟨Z663,(R (R Z5176 u42 42) u106 106),Z663,Z663⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6828 u21 21) u85 85),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z3018,(R (R Z7400 u82 82) u89 89),Z3018,Z3018⟩,Z3959⟩,⟨⟨Z1004,Z5811,Z1004,Z1004⟩,⟨(R u103 Z2013 103),(R Z7017 u105 105),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z3251,(R (R (R Z7511 u21 21) u82 82) u85 85),Z3251,Z3251⟩,Z4202⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4474,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1371,(R (R (R Z6403 u21 21) u83 83) u85 85),Z1371,Z1371⟩,⟨(R u48 Z2350 48),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3527,(R (R (R (R Z7645 u21 21) u85 85) u98 98) u105 105),Z3527,Z3527⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u42 42),Z4718,(R (R (R Z481 u2 2) u9 9) u42 42),(R (R (R Z481 u2 2) u9 9) u42 42)⟩,⟨(R u96 Z1549 96),(R (R Z6754 u74 74) u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2780,(R Z7312 u82 82),Z2780,Z2780⟩,⟨Z3767,(R (R Z7721 u89 89) u116 116),Z3767,Z3767⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z5372,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1819,(R Z6865 u105 105),Z1819,Z1819⟩,⟨Z3078,(R (R (R Z7424 u21 21) u85 85) u98 98),Z3078,Z3078⟩,Z4030⟩,⟨⟨Z1141,Z5955,Z1141,Z1141⟩,⟨(R u103 Z2029 103),Z7060,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3317,(R (R Z7530 u82 82) u98 98),Z3317,Z3317⟩,Z4256⟩⟩,⟨⟨⟨Z261,Z4534,Z261,Z261⟩,⟨(R u32 Z1418 32),(R (R (R Z6465 u21 21) u85 85) u105 105),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 (R u103 Z2432 103) 112),(R (R (R Z7202 u74 74) u82 82) u83 83),(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,⟨Z3594,(R (R (R Z7661 u21 21) u85 85) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R Z559 u67 67),(R (R Z4861 u42 42) u106 106),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1582 32),(R (R Z6793 u82 82) u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2841,(R (R Z7334 u21 21) u85 85),Z2841,Z2841⟩,⟨Z3831,(R (R Z7757 u98 98) u116 116),Z3831,Z3831⟩⟩,⟨⟨Z772,Z5479,Z772,Z772⟩,⟨Z1871,(R (R Z6920 u21 21) u85 85),Z1871,Z1871⟩,⟨(R Z3126 u57 57),(R Z7445 u98 98),(R Z3126 u57 57),(R Z3126 u57 57)⟩,Z4082⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z6051 u83 83),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u112 Z2076 112),(R Z7105 u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3351,(R (R Z7550 u82 82) u105 105),Z3351,Z3351⟩,Z4302⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4596 u42 42) u106 106),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1456 96),(R (R Z6548 u98 98) u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u113 Z2510 113),(R (R (R (R Z7232 u21 21) u74 74) u85 85) u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3641,(R (R (R Z7677 u21 21) u85 85) u116 116),Z3641,Z3641⟩⟩,⟨⟨Z621,Z5058,Z621,Z621⟩,⟨(R u96 Z1645 96),(R Z6810 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2959,(R Z7352 u89 89),Z2959,Z2959⟩,⟨Z3866,(R (R Z7818 u105 105) u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5723,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1937,(R (R (R Z6971 u21 21) u85 85) u89 89),Z1937,Z1937⟩,⟨Z3189,(R (R Z7493 u82 82) u83 83),Z3189,Z3189⟩,Z4142⟩,⟨⟨(R u96 Z1235 96),(R Z6142 u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2232,(R Z7124 u89 89),Z2232,Z2232⟩,⟨Z3418,(R (R (R Z7575 u21 21) u83 83) u85 85),Z3418,Z3418⟩,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4434,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1325,(R (R (R Z6354 u21 21) u82 82) u85 85),Z1325,Z1325⟩,⟨Z2314,(R Z7154 u105 105),Z2314,Z2314⟩,⟨Z3493,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z3493,Z3493⟩⟩,⟨⟨Z386,Z4678,Z386,Z386⟩,⟨(R u32 Z1521 32),(R Z6718 u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2742,(R (R (R Z7272 u74 74) u105 105) u116 116),Z2742,Z2742⟩,⟨Z3706,(R (R Z7705 u89 89) u105 105),Z3706,Z3706⟩⟩,⟨⟨(R Z669 u69 69),Z5235,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1733 u42 42) u50 50),(R Z6836 u89 89),(R (R Z1733 u42 42) u50 50),(R (R Z1733 u42 42) u50 50)⟩,⟨Z3031,(R (R Z7405 u82 82) u116 116),Z3031,Z3031⟩,Z3986⟩,⟨⟨Z1015,Z5816,Z1015,Z1015⟩,⟨(R u103 Z2017 103),(R (R Z7040 u74 74) u83 83),(R u103 Z2017 103),(R u103 Z2017 103)⟩,⟨Z3258,(R (R (R Z7515 u82 82) u89 89) u105 105),Z3258,Z3258⟩,Z4214⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4490,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1376,(R (R (R Z6449 u21 21) u85 85) u89 89),Z1376,Z1376⟩,⟨(R u48 Z2363 48),(R (R Z7181 u74 74) u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3540,(R (R (R Z7649 u21 21) u85 85) u98 98),Z3540,Z3540⟩⟩,⟨⟨Z518,Z4742,Z518,Z518⟩,⟨(R u96 Z1559 96),(R Z6762 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2784 u117 117),(R Z7316 u82 82),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3774,(R Z7732 u89 89),Z3774,Z3774⟩⟩,⟨⟨Z746,Z5379,Z746,Z746⟩,⟨Z1828,(R Z6872 u116 116),Z1828,Z1828⟩,⟨(R (R Z3103 u108 108) u116 116),(R (R (R Z7428 u21 21) u85 85) u116 116),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩,Z4046⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z5976 u82 82),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u48 Z2045 48),(R (R Z7082 u82 82) u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3321,(R Z7536 u82 82),Z3321,Z3321⟩,Z4266⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4546,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1425 32),(R (R (R Z6472 u21 21) u85 85) u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 (R u103 Z2436 103) 112),(R (R (R (R Z7215 u21 21) u74 74) u83 83) u85 85),(R u112 (R u103 Z2436 103) 112),(R u112 (R u103 Z2436 103) 112)⟩,⟨Z3614,(R (R Z7665 u21 21) u85 85),Z3614,Z3614⟩⟩,⟨⟨Z565,Z4912,Z565,Z565⟩,⟨(R u96 Z1602 96),(R Z6797 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2869,(R (R Z7338 u21 21) u85 85),Z2869,Z2869⟩,⟨Z3848,Z7774,Z3848,Z3848⟩⟩,⟨⟨Z777,(R (R Z5569 u42 42) u106 106),Z777,Z777⟩,⟨Z1891,(R (R Z6948 u82 82) u89 89),Z1891,Z1891⟩,⟨Z3141,(R Z7449 u98 98),Z3141,Z3141⟩,Z4098⟩,⟨⟨(R u32 Z1203 32),(R Z6064 u98 98),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7110 u21 21) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3375,(R (R Z7556 u82 82) u116 116),Z3375,Z3375⟩,Z4318⟩⟩,⟨⟨⟨Z303,Z4606,Z303,Z303⟩,⟨Z1466,(R Z6560 u98 98),Z1466,Z1466⟩,⟨(R u113 Z2553 113),(R (R (R Z7236 u21 21) u74 74) u85 85),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3649,(R (R Z7683 u21 21) u85 85),Z3649,Z3649⟩⟩,⟨⟨Z628,Z5078,Z628,Z628⟩,⟨(R u96 Z1649 96),(R Z6814 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2983,(R Z7358 u98 98),Z2983,Z2983⟩,Z3873⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5748,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1948,(R (R (R Z6975 u21 21) u85 85) u105 105),Z1948,Z1948⟩,⟨Z3206,(R (R Z7499 u82 82) u83 83),Z3206,Z3206⟩,(R (R Z4164 u42 42) u106 106)⟩,⟨⟨(R u96 Z1242 96),(R (R Z6183 u74 74) u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2237 u105 105) u108 108),(R Z7129 u98 98),(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,⟨Z3428,(R (R (R Z7581 u83 83) u89 89) u105 105),Z3428,Z3428⟩,Z4382⟩⟩⟩,⟨⟨⟨⟨Z160,Z4448,Z160,Z160⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z6362 u82 82) u98 98),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2335,(R Z7159 u116 116),Z2335,Z2335⟩,⟨Z3500,(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z398,Z4694,Z398,Z398⟩,⟨(R u32 Z1531 32),Z6726,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2749,(R Z7284 u74 74),Z2749,Z2749⟩,⟨Z3758,(R Z7710 u89 89),Z3758,Z3758⟩⟩,⟨⟨Z677,(R (R Z5261 u42 42) u106 106),Z677,Z677⟩,⟨Z1765,(R Z6843 u98 98),Z1765,Z1765⟩,⟨(R Z3047 u115 115),(R Z7409 u82 82),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4002⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z5863,(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R u103 Z2021 103),(R Z7045 u74 74),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7522 u82 82) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4498,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1396,(R (R (R Z6454 u21 21) u85 85) u98 98),Z1396,Z1396⟩,⟨(R u48 Z2405 48),(R Z7186 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3559,(R (R (R Z7653 u21 21) u85 85) u105 105),Z3559,Z3559⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4768,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),(R Z6768 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2796,(R (R Z7322 u83 83) u98 98),Z2796,Z2796⟩,⟨Z3800,(R (R (R Z7748 u98 98) u105 105) u116 116),Z3800,Z3800⟩⟩,⟨⟨Z761,Z5408,Z761,Z761⟩,⟨Z1834,Z6897,Z1834,Z1834⟩,⟨Z3109,(R (R Z7432 u21 21) u85 85),Z3109,Z3109⟩,Z4060⟩,⟨⟨Z1155,(R Z5990 u98 98),Z1155,Z1155⟩,⟨(R u112 (R u103 Z2058 103) 112),(R (R Z7088 u82 82) u105 105),(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨Z3325,(R Z7542 u82 82),Z3325,Z3325⟩,Z4274⟩⟩,⟨⟨⟨Z288,(R (R Z4562 u42 42) u106 106),Z288,Z288⟩,⟨(R u32 Z1432 32),(R (R Z6488 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2475 112),(R (R (R Z7221 u74 74) u83 83) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3618,(R (R (R Z7669 u21 21) u85 85) u105 105),Z3618,Z3618⟩⟩,⟨⟨Z591,Z4956,Z591,Z591⟩,⟨(R u96 Z1606 96),(R Z6801 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2890,(R (R Z7342 u21 21) u85 85),Z2890,Z2890⟩,⟨Z3855,(R Z7781 u105 105),Z3855,Z3855⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5603,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1896,(R Z6956 u82 82),Z1896,Z1896⟩,⟨(R Z3155 u117 117),(R Z7454 u105 105),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4114⟩,⟨⟨(R u32 Z1212 32),(R Z6114 u82 82),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2197,(R (R Z7114 u21 21) u85 85),Z2197,Z2197⟩,⟨Z3392,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z3392,Z3392⟩,Z4334⟩⟩,⟨⟨⟨(R u103 Z335 103),(R (R Z4652 u42 42) u106 106),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1488 u21 21),(R Z6602 u105 105),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2647,(R (R (R Z7241 u74 74) u89 89) u105 105),Z2647,Z2647⟩,⟨Z3663,(R (R Z7688 u89 89) u98 98),Z3663,Z3663⟩⟩,⟨⟨Z638,Z5100,Z638,Z638⟩,⟨(R u96 Z1653 96),(R (R Z6820 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2995 u106 106),(R Z7363 u105 105),(R Z2995 u106 106),(R Z2995 u106 106)⟩,Z3878⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5759,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1971 u98 98) u110 110),(R (R Z6979 u21 21) u85 85),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z3211,(R (R (R Z7503 u21 21) u82 82) u85 85),Z3211,Z3211⟩,Z4174⟩,⟨⟨Z1255,(R (R (R Z6188 u21 21) u74 74) u85 85),Z1255,Z1255⟩,⟨(R u48 Z2247 48),(R Z7134 u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3437,(R (R Z7592 u83 83) u98 98),Z3437,Z3437⟩,Z4398⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4410,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1309,(R (R Z6246 u21 21) u85 85),Z1309,Z1309⟩,⟨(R u48 Z2261 48),(R Z7145 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3460,(R Z7603 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z354,(R (R Z4662 u42 42) u106 106),Z354,Z354⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6652 u105 105),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u49 Z2682 49),(R (R Z7255 u74 74) u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3672,(R (R Z7694 u89 89) u98 98),Z3672,Z3672⟩⟩,⟨⟨Z651,Z5148,Z651,Z651⟩,⟨(R u96 Z1658 96),(R (R Z6825 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z3005,(R Z7386 u116 116),Z3005,Z3005⟩,Z3885⟩,⟨⟨Z993,(R (R Z5800 u42 42) u106 106),Z993,Z993⟩,⟨(R u103 Z2007 103),(R Z6989 u89 89),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z3248,(R (R (R Z7508 u21 21) u82 82) u85 85),Z3248,Z3248⟩,Z4192⟩⟩,⟨⟨⟨Z184,Z4462,Z184,Z184⟩,⟨Z1360,(R Z6396 u82 82),Z1360,Z1360⟩,⟨(R (R Z2344 u105 105) u110 110),Z7167,(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,⟨Z3510,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3510,Z3510⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4710,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u96 Z1546 96),(R (R Z6751 u74 74) u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2774,(R (R Z7309 u82 82) u89 89),Z2774,Z2774⟩,⟨Z3763,(R (R Z7716 u89 89) u105 105),Z3763,Z3763⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R (R Z5345 u42 42) u106 106),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u103 Z1796 103),(R Z6857 u116 116),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z3054,(R (R Z7416 u83 83) u105 105),Z3054,Z3054⟩,(R (R Z4024 u42 42) u106 106)⟩,⟨⟨Z1114,Z5870,Z1114,Z1114⟩,⟨(R u103 Z2026 103),(R (R Z7056 u21 21) u85 85),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7527 u82 82) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z4246⟩⟩,⟨⟨⟨Z255,Z4518,Z255,Z255⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z6462 u21 21) u85 85),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u112 (R u103 Z2429 103) 112),(R (R Z7196 u74 74) u116 116),(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,⟨Z3589,(R (R Z7658 u21 21) u85 85),Z3589,Z3589⟩⟩,⟨⟨Z545,Z4804,Z545,Z545⟩,⟨(R u32 Z1578 32),(R (R Z6781 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u103 Z2823 103),(R Z7330 u83 83),(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3827,(R (R Z7754 u98 98) u116 116),Z3827,Z3827⟩⟩,⟨⟨Z767,Z5464,Z767,Z767⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z6905 u21 21) u74 74) u85 85),(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨Z3120,(R Z7439 u89 89),Z3120,Z3120⟩,Z4074⟩,⟨⟨Z1194,Z6014,Z1194,Z1194⟩,⟨(R u112 Z2070 112),(R (R Z7100 u83 83) u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3335,(R (R Z7547 u82 82) u105 105),Z3335,Z3335⟩,Z4290⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4578,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1450 96),(R Z6532 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R Z7229 u21 21) u74 74) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3635,(R (R (R Z7674 u21 21) u85 85) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5012,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u32 Z1642 32),(R (R Z6807 u83 83) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2930 113),(R (R Z7347 u89 89) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3862,(R Z7802 u105 105),Z3862,Z3862⟩⟩,⟨⟨Z830,Z5649,Z830,Z830⟩,⟨Z1930,(R (R Z6964 u83 83) u105 105),Z1930,Z1930⟩,⟨Z3181,(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),Z3181,Z3181⟩,Z4130⟩,⟨⟨(R u32 Z1221 32),(R (R Z6124 u21 21) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2206,(R Z7120 u89 89),Z2206,Z2206⟩,⟨Z3399,(R (R (R (R Z7572 u21 21) u83 83) u85 85) u116 116),Z3399,Z3399⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4424,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1316,(R (R Z6351 u82 82) u83 83),Z1316,Z1316⟩,⟨Z2308,Z7150,Z2308,Z2308⟩,⟨Z3467,(R (R Z7617 u83 83) u105 105),Z3467,Z3467⟩⟩,⟨⟨Z379,(R (R Z4670 u42 42) u106 106),Z379,Z379⟩,⟨(R (R Z1518 u85 85) u89 89),Z6692,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u49 Z2693 49),(R Z7263 u74 74),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3701,(R (R Z7699 u89 89) u116 116),Z3701,Z3701⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z5201 u42 42) u106 106),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6829 u89 89) u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7401 u82 82) u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3974⟩,⟨⟨Z1005,Z5812,Z1005,Z1005⟩,⟨(R u103 Z2014 103),Z7028,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z3252,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3252,Z3252⟩,Z4206⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4478,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1372,(R (R (R Z6404 u21 21) u83 83) u85 85),Z1372,Z1372⟩,⟨(R u48 Z2351 48),(R (R Z7177 u74 74) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3528,(R (R (R (R Z7646 u21 21) u85 85) u98 98) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u42 42),Z4722,(R (R (R Z483 u2 2) u9 9) u42 42),(R (R (R Z483 u2 2) u9 9) u42 42)⟩,⟨(R u96 Z1556 96),(R Z6755 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2781 u117 117),(R (R Z7313 u82 82) u105 105),(R Z2781 u117 117),(R Z2781 u117 117)⟩,⟨Z3769,(R Z7724 u89 89),Z3769,Z3769⟩⟩,⟨⟨Z724,(R (R Z5375 u42 42) u106 106),Z724,Z724⟩,⟨Z1820,(R Z6869 u116 116),Z1820,Z1820⟩,⟨Z3082,(R (R Z7425 u21 21) u85 85),Z3082,Z3082⟩,Z4034⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5958,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2030,Z7066,Z2030,Z2030⟩,⟨Z3318,(R Z7531 u82 82),Z3318,Z3318⟩,Z4258⟩⟩,⟨⟨⟨Z262,Z4536,Z262,Z262⟩,⟨(R u32 Z1419 32),(R (R (R Z6466 u21 21) u85 85) u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2433 112),(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3595,(R (R Z7662 u21 21) u85 85),Z3595,Z3595⟩⟩,⟨⟨(R Z560 u67 67),Z4872,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1599 96),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2864,(R (R Z7335 u21 21) u85 85),Z2864,Z2864⟩,⟨Z3832,(R (R Z7758 u98 98) u116 116),Z3832,Z3832⟩⟩,⟨⟨Z773,Z5480,Z773,Z773⟩,⟨Z1879,(R (R Z6934 u21 21) u85 85),Z1879,Z1879⟩,⟨(R Z3131 u57 57),(R (R Z7446 u98 98) u105 105),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4083⟩,⟨⟨(R Z1199 u83 83),(R (R Z6054 u21 21) u85 85),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R (R Z2105 u9 9) u42 42),(R (R (R Z7107 u21 21) u85 85) u89 89),(R (R Z2105 u9 9) u42 42),(R (R Z2105 u9 9) u42 42)⟩,⟨Z3352,(R (R Z7551 u82 82) u105 105),Z3352,Z3352⟩,Z4306⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4598,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1457 96),(R Z6552 u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u113 Z2518 113),(R (R (R Z7233 u21 21) u74 74) u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3642,(R (R Z7678 u21 21) u85 85),Z3642,Z3642⟩⟩,⟨⟨Z622,Z5060,Z622,Z622⟩,⟨(R u96 Z1646 96),(R (R Z6811 u83 83) u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R Z2970 u42 42) u50 50) u57 57),(R Z7353 u98 98),(R (R (R Z2970 u42 42) u50 50) u57 57),(R (R (R Z2970 u42 42) u50 50) u57 57)⟩,⟨Z3868,(R (R Z7819 u105 105) u116 116),Z3868,Z3868⟩⟩,⟨⟨Z894,(R (R Z5733 u42 42) u106 106),Z894,Z894⟩,⟨Z1941,(R (R (R Z6972 u21 21) u85 85) u98 98),Z1941,Z1941⟩,⟨Z3191,(R (R (R Z7494 u82 82) u83 83) u105 105),Z3191,Z3191⟩,Z4150⟩,⟨⟨(R u96 Z1236 96),Z6149,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2234,(R Z7125 u89 89),Z2234,Z2234⟩,⟨Z3420,(R (R (R Z7576 u21 21) u83 83) u85 85),Z3420,Z3420⟩,Z4370⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z4442 u42 42) u106 106),Z141,Z141⟩,⟨Z1327,(R (R (R Z6355 u21 21) u82 82) u85 85),Z1327,Z1327⟩,⟨Z2315,(R Z7155 u105 105),Z2315,Z2315⟩,⟨Z3495,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3495,Z3495⟩⟩,⟨⟨Z389,Z4682,Z389,Z389⟩,⟨(R u32 Z1522 32),(R (R Z6719 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2743,(R (R Z7273 u74 74) u105 105),Z2743,Z2743⟩,⟨Z3733,(R (R Z7706 u89 89) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R Z670 u69 69),Z5236,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z6837 u89 89),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z3032,(R Z7406 u82 82),Z3032,Z3032⟩,Z3990⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R (R Z5840 u42 42) u106 106),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u103 Z2018 103),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z3260,(R (R (R Z7516 u82 82) u89 89) u116 116),Z3260,Z3260⟩,Z4218⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4492,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1378,(R (R (R Z6450 u21 21) u85 85) u89 89),Z1378,Z1378⟩,⟨(R u48 Z2364 48),(R (R Z7182 u74 74) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3542,(R (R (R Z7650 u21 21) u85 85) u98 98),Z3542,Z3542⟩⟩,⟨⟨Z519,Z4751,Z519,Z519⟩,⟨(R u96 Z1560 96),(R Z6765 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2785 u117 117),(R Z7317 u82 82),(R Z2785 u117 117),(R Z2785 u117 117)⟩,⟨Z3793,(R Z7739 u98 98),Z3793,Z3793⟩⟩,⟨⟨Z747,Z5380,Z747,Z747⟩,⟨Z1830,(R (R Z6889 u21 21) u85 85),Z1830,Z1830⟩,⟨(R (R Z3104 u108 108) u116 116),(R (R Z7429 u21 21) u85 85),(R (R Z3104 u108 108) u116 116),(R (R Z3104 u108 108) u116 116)⟩,Z4050⟩,⟨⟨(R Z1147 u82 82),(R Z5980 u83 83),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u48 Z2047 48),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3322,(R Z7537 u82 82),Z3322,Z3322⟩,Z4268⟩⟩,⟨⟨⟨Z285,Z4550,Z285,Z285⟩,⟨(R u32 Z1426 32),(R (R Z6476 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2437 112),(R (R (R Z7217 u74 74) u83 83) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3615,(R (R Z7666 u21 21) u85 85),Z3615,Z3615⟩⟩,⟨⟨Z567,Z4924,Z567,Z567⟩,⟨(R u96 Z1603 96),(R Z6798 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2870,(R (R Z7339 u21 21) u85 85),Z2870,Z2870⟩,⟨Z3849,Z7775,Z3849,Z3849⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5579,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1892 u39 39),(R (R Z6949 u82 82) u98 98),(R Z1892 u39 39),(R Z1892 u39 39)⟩,⟨Z3147,(R Z7450 u98 98),Z3147,Z3147⟩,Z4104⟩,⟨⟨(R u32 Z1206 32),(R Z6080 u116 116),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2189,(R (R (R Z7111 u21 21) u85 85) u105 105),Z2189,Z2189⟩,⟨Z3378,(R Z7558 u82 82),Z3378,Z3378⟩,Z4322⟩⟩,⟨⟨⟨Z308,Z4610,Z308,Z308⟩,⟨Z1473,(R Z6564 u98 98),Z1473,Z1473⟩,⟨(R (R (R Z2574 u82 82) u98 98) u116 116),(R (R (R Z7237 u21 21) u74 74) u85 85),(R (R (R Z2574 u82 82) u98 98) u116 116),(R (R (R Z2574 u82 82) u98 98) u116 116)⟩,⟨Z3651,(R (R Z7684 u21 21) u85 85),Z3651,Z3651⟩⟩,⟨⟨Z632,(R (R Z5081 u42 42) u106 106),Z632,Z632⟩,⟨(R u96 Z1650 96),(R Z6816 u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2985,(R Z7359 u98 98),Z2985,Z2985⟩,Z3874⟩,⟨⟨Z941,Z5750,Z941,Z941⟩,⟨Z1954,(R (R (R Z6976 u21 21) u85 85) u116 116),Z1954,Z1954⟩,⟨(R Z3207 u110 110),(R (R Z7500 u82 82) u83 83),(R Z3207 u110 110),(R Z3207 u110 110)⟩,Z4166⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2238 u105 105) u108 108),(R (R Z7130 u98 98) u105 105),(R (R Z2238 u105 105) u108 108),(R (R Z2238 u105 105) u108 108)⟩,⟨Z3430,(R (R (R Z7582 u83 83) u89 89) u116 116),Z3430,Z3430⟩,Z4386⟩⟩⟩,⟨⟨⟨⟨Z161,Z4450,Z161,Z161⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z6380 u82 82) u116 116),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2336,(R Z7160 u116 116),Z2336,Z2336⟩,⟨Z3501,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3501,Z3501⟩⟩,⟨⟨Z403,Z4700,Z403,Z403⟩,⟨(R u32 Z1532 32),(R Z6735 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2750,(R Z7289 u74 74),Z2750,Z2750⟩,⟨Z3759,(R (R (R Z7712 u89 89) u105 105) u116 116),Z3759,Z3759⟩⟩,⟨⟨Z692,(R (R Z5293 u42 42) u106 106),Z692,Z692⟩,⟨(R (R Z1786 u39 39) u51 51),(R Z6844 u98 98),(R (R Z1786 u39 39) u51 51),(R (R Z1786 u39 39) u51 51)⟩,⟨(R Z3049 u115 115),(R Z7410 u82 82),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4006⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5864,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u103 Z2022 103),(R (R Z7046 u74 74) u105 105),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7523 u82 82) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4234⟩⟩,⟨⟨⟨(R Z218 u21 21),Z4502,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨Z1405,(R (R (R Z6456 u21 21) u85 85) u98 98),Z1405,Z1405⟩,⟨(R u48 Z2407 48),(R Z7187 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3560,(R (R (R Z7654 u21 21) u85 85) u116 116),Z3560,Z3560⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4769,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1574 32),(R Z6769 u98 98),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R Z2810 u39 39) u51 51),(R Z7323 u83 83),(R (R Z2810 u39 39) u51 51),(R (R Z2810 u39 39) u51 51)⟩,⟨Z3821,(R (R Z7749 u98 98) u105 105),Z3821,Z3821⟩⟩,⟨⟨Z762,Z5410,Z762,Z762⟩,⟨Z1839,(R Z6901 u74 74),Z1839,Z1839⟩,⟨Z3113,(R (R Z7433 u21 21) u85 85),Z3113,Z3113⟩,Z4062⟩,⟨⟨Z1167,(R Z5992 u98 98),Z1167,Z1167⟩,⟨(R u112 (R u103 Z2061 103) 112),(R (R Z7089 u82 82) u116 116),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨Z3326,(R Z7543 u82 82),Z3326,Z3326⟩,Z4276⟩⟩,⟨⟨⟨Z289,(R (R Z4564 u42 42) u106 106),Z289,Z289⟩,⟨(R u96 Z1440 96),(R (R Z6492 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2476 112),(R (R Z7223 u74 74) u83 83),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3619,(R (R (R Z7670 u21 21) u85 85) u105 105),Z3619,Z3619⟩⟩,⟨⟨Z599,Z4957,Z599,Z599⟩,⟨(R u96 Z1607 96),(R Z6802 u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2891 u116 116),(R (R Z7343 u89 89) u98 98),(R Z2891 u116 116),(R Z2891 u116 116)⟩,⟨Z3856,(R Z7785 u116 116),Z3856,Z3856⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z5618 u42 42) u106 106),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1897 u39 39),(R (R (R Z6959 u21 21) u83 83) u85 85),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R Z3156 u117 117),(R Z7455 u116 116),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4118⟩,⟨⟨(R u32 Z1215 32),(R Z6115 u82 82),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2200,(R (R Z7115 u21 21) u85 85),Z2200,Z2200⟩,⟨Z3393,(R (R (R (R Z7568 u21 21) u83 83) u85 85) u98 98),Z3393,Z3393⟩,(R (R Z4342 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u103 Z336 103),(R (R Z4654 u42 42) u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1489,(R Z6608 u116 116),Z1489,Z1489⟩,⟨Z2648,(R (R (R Z7242 u74 74) u89 89) u116 116),Z2648,Z2648⟩,⟨Z3665,(R (R Z7689 u89 89) u98 98),Z3665,Z3665⟩⟩,⟨⟨(R Z644 u9 9),Z5116,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1654 96),(R (R Z6821 u21 21) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2996 u106 106),Z7368,(R Z2996 u106 106),(R Z2996 u106 106)⟩,Z3879⟩,⟨⟨Z989,(R (R Z5771 u42 42) u106 106),Z989,Z989⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z6980 u21 21) u85 85),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z3222,(R (R (R Z7504 u21 21) u82 82) u85 85),Z3222,Z3222⟩,Z4178⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R (R Z6196 u74 74) u98 98),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2248 48),(R Z7136 u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3446,(R (R Z7593 u83 83) u98 98),Z3446,Z3446⟩,Z4400⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4414,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1312,(R (R Z6247 u21 21) u85 85),Z1312,Z1312⟩,⟨Z2295,(R Z7146 u116 116),Z2295,Z2295⟩,⟨Z3462,(R (R Z7605 u83 83) u105 105),Z3462,Z3462⟩⟩,⟨⟨Z374,(R (R Z4664 u42 42) u106 106),Z374,Z374⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6668 u116 116),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u49 Z2686 49),(R (R Z7256 u74 74) u98 98),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3675,(R (R Z7696 u89 89) u98 98),Z3675,Z3675⟩⟩,⟨⟨Z654,(R (R Z5158 u42 42) u106 106),Z654,Z654⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6826 u21 21) u85 85),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z3006,Z7397,Z3006,Z3006⟩,Z3886⟩,⟨⟨Z999,Z5807,Z999,Z999⟩,⟨(R u103 Z2009 103),(R Z6991 u89 89),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z3249,(R (R (R Z7509 u21 21) u82 82) u85 85),Z3249,Z3249⟩,Z4194⟩⟩,⟨⟨⟨Z187,Z4466,Z187,Z187⟩,⟨Z1362,(R (R (R Z6401 u21 21) u83 83) u85 85),Z1362,Z1362⟩,⟨(R Z2345 u110 110),Z7170,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3512,(R (R (R Z7643 u21 21) u85 85) u98 98),Z3512,Z3512⟩⟩,⟨⟨Z471,Z4713,Z471,Z471⟩,⟨(R u96 Z1547 96),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2775,(R (R Z7310 u82 82) u98 98),Z2775,Z2775⟩,⟨Z3764,(R (R Z7717 u89 89) u105 105),Z3764,Z3764⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z5368,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6863 u105 105) u116 116),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z3075,(R Z7422 u83 83),Z3075,Z3075⟩,Z4026⟩,⟨⟨(R Z1119 u21 21),Z5871,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u103 Z2027 103),(R Z7058 u98 98),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7528 u82 82) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z4250⟩⟩,⟨⟨⟨Z256,(R (R Z4526 u42 42) u106 106),Z256,Z256⟩,⟨Z1413,(R (R Z6463 u21 21) u85 85),Z1413,Z1413⟩,⟨(R u112 Z2430 112),(R Z7197 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3591,(R (R Z7659 u21 21) u85 85),Z3591,Z3591⟩⟩,⟨⟨Z548,(R (R Z4819 u42 42) u106 106),Z548,Z548⟩,⟨(R u32 Z1580 32),Z6784,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u103 Z2833 103),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3829,(R (R Z7755 u98 98) u116 116),Z3829,Z3829⟩⟩,⟨⟨Z768,Z5477,Z768,Z768⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z6907 u74 74) u98 98),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z3121,(R Z7442 u89 89),Z3121,Z3121⟩,Z4078⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6035 u74 74),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2073 112),(R (R Z7101 u83 83) u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3337,(R (R Z7548 u82 82) u105 105),Z3337,Z3337⟩,Z4294⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4586,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1451 96),(R Z6536 u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u113 Z2508 113),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3637,(R (R (R Z7675 u21 21) u85 85) u116 116),Z3637,Z3637⟩⟩,⟨⟨Z618,Z5025,Z618,Z618⟩,⟨(R u96 Z1643 96),(R (R Z6808 u83 83) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z7348 u89 89),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,⟨Z3863,(R Z7807 u116 116),Z3863,Z3863⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5692 u42 42) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1931,(R (R Z6965 u83 83) u116 116),Z1931,Z1931⟩,⟨Z3182,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3182,Z3182⟩,Z4134⟩,⟨⟨(R u96 Z1229 96),(R Z6130 u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2207,(R (R Z7121 u89 89) u105 105),Z2207,Z2207⟩,⟨Z3412,(R (R (R Z7573 u21 21) u83 83) u85 85),Z3412,Z3412⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4426,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1317,(R (R Z6352 u82 82) u83 83),Z1317,Z1317⟩,⟨Z2312,(R (R Z7152 u105 105) u116 116),Z2312,Z2312⟩,⟨Z3488,(R (R Z7619 u83 83) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z380,Z4674,Z380,Z380⟩,⟨Z1519,(R Z6714 u74 74),Z1519,Z1519⟩,⟨(R u49 Z2698 49),(R (R Z7265 u74 74) u105 105),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3703,(R Z7702 u89 89),Z3703,Z3703⟩⟩,⟨⟨(R Z666 u69 69),Z5213,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6830 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7403 u82 82),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3978⟩,⟨⟨Z1010,Z5813,Z1010,Z1010⟩,⟨(R u103 Z2015 103),Z7029,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z3254,(R (R Z7513 u82 82) u89 89),Z3254,Z3254⟩,Z4210⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z4486 u42 42) u106 106),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1374,(R (R Z6410 u83 83) u98 98),Z1374,Z1374⟩,⟨(R u48 Z2352 48),(R (R Z7178 u74 74) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3531,(R (R (R Z7647 u21 21) u85 85) u98 98),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u42 42),Z4725,(R (R (R Z484 u2 2) u9 9) u42 42),(R (R (R Z484 u2 2) u9 9) u42 42)⟩,⟨(R u96 Z1557 96),(R (R Z6758 u74 74) u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2782 u117 117),(R (R Z7314 u82 82) u116 116),(R Z2782 u117 117),(R Z2782 u117 117)⟩,⟨Z3771,(R Z7727 u89 89),Z3771,Z3771⟩⟩,⟨⟨Z735,Z5376,Z735,Z735⟩,⟨Z1821,(R Z6870 u116 116),Z1821,Z1821⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z7426 u21 21) u85 85),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩,Z4038⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z5962 u74 74),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u48 Z2041 48),(R (R Z7070 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3319,(R (R Z7532 u82 82) u105 105),Z3319,Z3319⟩,Z4262⟩⟩,⟨⟨⟨Z263,Z4538,Z263,Z263⟩,⟨(R u32 Z1420 32),(R (R (R Z6468 u21 21) u85 85) u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2434 112),(R (R Z7206 u74 74) u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3596,(R (R Z7663 u21 21) u85 85),Z3596,Z3596⟩⟩,⟨⟨(R Z562 u67 67),Z4874,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1600 96),(R (R Z6795 u82 82) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2865,(R (R (R Z7336 u21 21) u85 85) u105 105),Z2865,Z2865⟩,⟨Z3842,(R Z7768 u98 98),Z3842,Z3842⟩⟩,⟨⟨Z774,Z5502,Z774,Z774⟩,⟨Z1880,(R Z6936 u98 98),Z1880,Z1880⟩,⟨Z3134,(R (R Z7447 u98 98) u116 116),Z3134,Z3134⟩,(R (R Z4094 u42 42) u106 106)⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R Z6056 u21 21) u85 85),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R (R (R Z2107 u9 9) u42 42) u57 57),(R (R (R Z7108 u21 21) u85 85) u98 98),(R (R (R Z2107 u9 9) u42 42) u57 57),(R (R (R Z2107 u9 9) u42 42) u57 57)⟩,⟨Z3359,(R (R Z7553 u82 82) u116 116),Z3359,Z3359⟩,Z4310⟩⟩,⟨⟨⟨Z300,Z4602,Z300,Z300⟩,⟨(R u96 Z1458 96),(R Z6554 u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u113 Z2519 113),(R (R (R Z7234 u21 21) u74 74) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3644,(R (R Z7681 u21 21) u85 85),Z3644,Z3644⟩⟩,⟨⟨Z626,Z5064,Z626,Z626⟩,⟨(R u96 Z1647 96),(R (R Z6812 u83 83) u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R (R Z2971 u42 42) u50 50) u57 57),(R Z7354 u98 98),(R (R (R Z2971 u42 42) u50 50) u57 57),(R (R (R Z2971 u42 42) u50 50) u57 57)⟩,⟨Z3869,(R (R Z7820 u105 105) u116 116),Z3869,Z3869⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5743,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1942,(R (R Z6973 u21 21) u85 85),Z1942,Z1942⟩,⟨Z3193,(R (R Z7497 u82 82) u83 83),Z3193,Z3193⟩,Z4154⟩,⟨⟨(R u96 Z1238 96),Z6151,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2235,(R Z7126 u89 89),Z2235,Z2235⟩,⟨Z3424,(R (R (R Z7577 u21 21) u83 83) u85 85),Z3424,Z3424⟩,Z4374⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z4444 u42 42) u106 106),Z158,Z158⟩,⟨Z1328,(R (R (R Z6356 u21 21) u82 82) u85 85),Z1328,Z1328⟩,⟨Z2318,(R Z7156 u105 105),Z2318,Z2318⟩,⟨Z3496,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3496,Z3496⟩⟩,⟨⟨Z391,Z4686,Z391,Z391⟩,⟨(R u32 Z1523 32),(R Z6720 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2744,(R (R Z7275 u74 74) u105 105),Z2744,Z2744⟩,⟨Z3735,(R Z7707 u89 89),Z3735,Z3735⟩⟩,⟨⟨Z671,Z5241,Z671,Z671⟩,⟨(R (R (R Z1736 u2 2) u42 42) u50 50),(R (R Z6841 u98 98) u105 105),(R (R (R Z1736 u2 2) u42 42) u50 50),(R (R (R Z1736 u2 2) u42 42) u50 50)⟩,⟨Z3035,(R Z7407 u82 82),Z3035,Z3035⟩,Z3994⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R Z5852 u42 42) u106 106),(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R u103 Z2019 103),(R (R Z7042 u74 74) u89 89),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z3261,(R (R Z7517 u82 82) u89 89),Z3261,Z3261⟩,(R (R Z4226 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4494,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1380,(R (R (R Z6452 u21 21) u85 85) u89 89),Z1380,Z1380⟩,⟨Z2401,(R Z7183 u74 74),Z2401,Z2401⟩,⟨Z3553,(R (R (R Z7651 u21 21) u85 85) u98 98),Z3553,Z3553⟩⟩,⟨⟨Z522,Z4758,Z522,Z522⟩,⟨(R u96 Z1561 96),(R Z6766 u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2787,(R Z7318 u82 82),Z2787,Z2787⟩,⟨Z3794,(R (R Z7741 u98 98) u105 105),Z3794,Z3794⟩⟩,⟨⟨Z748,Z5381,Z748,Z748⟩,⟨Z1831,(R Z6891 u98 98),Z1831,Z1831⟩,⟨Z3105,(R (R Z7430 u21 21) u85 85),Z3105,Z3105⟩,Z4054⟩,⟨⟨Z1148,(R (R Z5982 u21 21) u85 85),Z1148,Z1148⟩,⟨(R u48 Z2048 48),(R (R Z7084 u82 82) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3323,(R (R Z7539 u82 82) u105 105),Z3323,Z3323⟩,Z4270⟩⟩,⟨⟨⟨Z286,Z4554,Z286,Z286⟩,⟨(R u32 Z1430 32),(R (R Z6480 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2471 48),(R (R Z7219 u74 74) u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3616,(R (R (R (R Z7667 u21 21) u85 85) u105 105) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z568,Z4927,Z568,Z568⟩,⟨(R u96 Z1604 96),(R (R Z6799 u82 82) u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2876,(R (R Z7340 u21 21) u85 85),Z2876,Z2876⟩,⟨Z3852,(R (R Z7776 u105 105) u116 116),Z3852,Z3852⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5582,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1893 u39 39),(R (R Z6953 u82 82) u116 116),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R Z3152 u117 117),(R Z7452 u98 98),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4106⟩,⟨⟨(R u32 Z1209 32),Z6084,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2191,(R (R (R Z7112 u21 21) u85 85) u116 116),Z2191,Z2191⟩,⟨Z3384,(R Z7561 u82 82),Z3384,Z3384⟩,Z4326⟩⟩,⟨⟨⟨Z314,Z4614,Z314,Z314⟩,⟨Z1478,(R Z6568 u98 98),Z1478,Z1478⟩,⟨Z2645,(R (R Z7239 u74 74) u89 89),Z2645,Z2645⟩,⟨Z3656,(R (R Z7686 u21 21) u85 85),Z3656,Z3656⟩⟩,⟨⟨Z633,Z5091,Z633,Z633⟩,⟨(R u96 Z1651 96),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2993 u106 106),(R Z7360 u98 98),(R Z2993 u106 106),(R Z2993 u106 106)⟩,Z3875⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5751,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1960,(R (R Z6977 u21 21) u85 85),Z1960,Z1960⟩,⟨(R Z3208 u110 110),(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R Z3208 u110 110),(R Z3208 u110 110)⟩,Z4170⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2239 u105 105) u108 108),(R Z7132 u98 98),(R (R Z2239 u105 105) u108 108),(R (R Z2239 u105 105) u108 108)⟩,⟨Z3432,(R (R (R Z7590 u83 83) u98 98) u105 105),Z3432,Z3432⟩,(R (R Z4394 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4452,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z6384 u82 82),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2341,(R Z7161 u116 116),Z2341,Z2341⟩,⟨Z3503,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3503,Z3503⟩⟩,⟨⟨Z404,Z4702,Z404,Z404⟩,⟨(R u32 Z1533 32),(R (R Z6736 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2754,(R (R Z7295 u21 21) u85 85),Z2754,Z2754⟩,⟨Z3760,(R (R Z7713 u89 89) u105 105),Z3760,Z3760⟩⟩,⟨⟨Z695,Z5330,Z695,Z695⟩,⟨(R (R (R Z1788 u3 3) u39 39) u51 51),(R Z6846 u98 98),(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R (R Z1788 u3 3) u39 39) u51 51)⟩,⟨(R Z3050 u115 115),(R (R (R Z7411 u21 21) u83 83) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4010⟩,⟨⟨Z1095,Z5866,Z1095,Z1095⟩,⟨(R u103 Z2023 103),(R Z7050 u74 74),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7524 u82 82) u98 98) u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4236⟩⟩,⟨⟨⟨Z247,Z4506,Z247,Z247⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z6458 u21 21) u85 85),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2408 48),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3561,(R (R Z7655 u21 21) u85 85),Z3561,Z3561⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4775,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),Z6770,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2813 u39 39) u51 51),(R Z7324 u83 83),(R (R Z2813 u39 39) u51 51),(R (R Z2813 u39 39) u51 51)⟩,⟨Z3823,(R (R Z7750 u98 98) u105 105),Z3823,Z3823⟩⟩,⟨⟨Z763,Z5411,Z763,Z763⟩,⟨Z1843,(R Z6902 u74 74),Z1843,Z1843⟩,⟨Z3114,(R (R Z7434 u89 89) u98 98),Z3114,Z3114⟩,Z4066⟩,⟨⟨(R Z1172 u21 21),Z5995,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u112 (R u103 Z2064 103) 112),(R Z7091 u82 82),(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨Z3327,(R Z7544 u82 82),Z3327,Z3327⟩,Z4278⟩⟩,⟨⟨⟨Z291,Z4566,Z291,Z291⟩,⟨(R u96 Z1444 96),(R (R Z6496 u89 89) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2484 112),(R (R Z7224 u74 74) u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3620,(R (R (R Z7671 u21 21) u85 85) u105 105),Z3620,Z3620⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4972 u42 42) u106 106),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u96 Z1608 96),(R Z6803 u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2892 u116 116),(R Z7344 u89 89),(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z3859,(R (R Z7797 u105 105) u116 116),Z3859,Z3859⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5624,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u103 Z1899 103),(R (R Z6961 u83 83) u98 98),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R Z3157 u117 117),Z7460,(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4122⟩,⟨⟨(R u32 Z1216 32),(R (R Z6121 u21 21) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2203,(R (R Z7116 u21 21) u85 85),Z2203,Z2203⟩,⟨Z3394,(R (R (R Z7569 u21 21) u83 83) u85 85),Z3394,Z3394⟩,(R (R Z4344 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u103 Z346 103),(R (R Z4656 u42 42) u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1490 u21 21),Z6612,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7243 u74 74) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3666,(R (R (R Z7690 u89 89) u98 98) u105 105),Z3666,Z3666⟩⟩,⟨⟨Z645,Z5122,Z645,Z645⟩,⟨(R u96 Z1655 96),(R (R (R Z6822 u21 21) u85 85) u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2997 u106 106),Z7369,(R Z2997 u106 106),(R Z2997 u106 106)⟩,Z3880⟩,⟨⟨Z990,Z5779,Z990,Z990⟩,⟨(R Z1974 u110 110),(R (R Z6981 u21 21) u85 85),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3234,(R (R (R (R Z7505 u21 21) u82 82) u85 85) u105 105),Z3234,Z3234⟩,Z4182⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R Z6202 u74 74),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2249 48),(R Z7138 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3452,(R (R Z7594 u83 83) u98 98),Z3452,Z3452⟩,Z4402⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4418,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1313,(R (R Z6248 u21 21) u85 85),Z1313,Z1313⟩,⟨Z2304,Z7147,Z2304,Z2304⟩,⟨Z3464,(R Z7611 u83 83),Z3464,Z3464⟩⟩,⟨⟨Z377,(R (R Z4666 u42 42) u106 106),Z377,Z377⟩,⟨(R Z1515 u89 89),(R Z6672 u116 116),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u49 Z2687 49),(R (R Z7258 u74 74) u105 105),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3697,(R Z7697 u89 89),Z3697,Z3697⟩⟩,⟨⟨Z660,(R (R Z5173 u42 42) u106 106),Z660,Z660⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6827 u21 21) u85 85),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z3009,(R (R (R Z7399 u21 21) u82 82) u85 85),Z3009,Z3009⟩,Z3919⟩,⟨⟨Z1002,Z5809,Z1002,Z1002⟩,⟨(R u103 Z2010 103),Z7001,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z3250,(R (R (R Z7510 u21 21) u82 82) u85 85),Z3250,Z3250⟩,Z4198⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4470,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1363,(R (R (R Z6402 u21 21) u83 83) u85 85),Z1363,Z1363⟩,⟨(R (R Z2346 u105 105) u110 110),(R Z7173 u74 74),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨Z3515,(R (R (R Z7644 u21 21) u85 85) u98 98),Z3515,Z3515⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4714,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1548 96),(R (R Z6753 u74 74) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2776,(R Z7311 u82 82),Z2776,Z2776⟩,⟨Z3765,(R (R Z7720 u89 89) u116 116),Z3765,Z3765⟩⟩,⟨⟨(R Z721 u110 110),Z5371,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1818,(R Z6864 u105 105),Z1818,Z1818⟩,⟨Z3077,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3077,Z3077⟩,Z4028⟩,⟨⟨Z1137,Z5923,Z1137,Z1137⟩,⟨(R u103 Z2028 103),Z7059,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7529 u82 82) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z4254⟩⟩,⟨⟨⟨Z257,Z4530,Z257,Z257⟩,⟨(R u32 Z1414 32),(R (R Z6464 u21 21) u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2431 112),(R Z7198 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3593,(R (R (R Z7660 u21 21) u85 85) u105 105),Z3593,Z3593⟩⟩,⟨⟨Z557,Z4859,Z557,Z557⟩,⟨(R u32 Z1581 32),(R Z6787 u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R (R Z7333 u21 21) u85 85) u98 98),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3830,(R (R Z7756 u98 98) u116 116),Z3830,Z3830⟩⟩,⟨⟨Z771,Z5478,Z771,Z771⟩,⟨(R (R (R Z1870 u98 98) u108 108) u116 116),(R Z6914 u74 74),(R (R (R Z1870 u98 98) u108 108) u116 116),(R (R (R Z1870 u98 98) u108 108) u116 116)⟩,⟨Z3125,(R Z7444 u98 98),Z3125,Z3125⟩,Z4080⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z6049 u83 83),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u112 Z2074 112),(R Z7104 u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3339,(R (R Z7549 u82 82) u105 105),Z3339,Z3339⟩,Z4298⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4594 u42 42) u106 106),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1452 96),(R Z6538 u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u113 Z2509 113),(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3639,(R (R (R Z7676 u21 21) u85 85) u116 116),Z3639,Z3639⟩⟩,⟨⟨Z620,Z5027,Z620,Z620⟩,⟨(R u96 Z1644 96),(R Z6809 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2946,(R Z7351 u89 89),Z2946,Z2946⟩,⟨Z3864,Z7817,Z3864,Z3864⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5720,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1934,(R Z6966 u83 83),Z1934,Z1934⟩,⟨Z3184,(R (R (R Z7491 u82 82) u83 83) u98 98),Z3184,Z3184⟩,Z4138⟩,⟨⟨(R u96 Z1232 96),(R Z6132 u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2209,(R (R Z7122 u89 89) u116 116),Z2209,Z2209⟩,⟨Z3417,(R (R (R Z7574 u21 21) u83 83) u85 85),Z3417,Z3417⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4430,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1322,(R (R (R Z6353 u21 21) u82 82) u85 85),Z1322,Z1322⟩,⟨Z2313,(R Z7153 u105 105),Z2313,Z2313⟩,⟨Z3489,(R (R Z7621 u83 83) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z383,Z4676,Z383,Z383⟩,⟨(R u32 Z1520 32),(R Z6717 u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2734,(R Z7270 u74 74),Z2734,Z2734⟩,⟨Z3704,(R Z7703 u89 89),Z3704,Z3704⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z5228 u42 42) u106 106),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6833 u89 89) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7404 u82 82) u105 105),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3982⟩,⟨⟨Z1014,Z5815,Z1014,Z1014⟩,⟨(R u103 Z2016 103),(R (R Z7039 u74 74) u82 82),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z3255,(R (R Z7514 u82 82) u89 89),Z3255,Z3255⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4488 u42 42) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1375,(R (R Z6428 u83 83) u116 116),Z1375,Z1375⟩,⟨(R u48 Z2362 48),(R Z7179 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3536,(R (R (R Z7648 u21 21) u85 85) u98 98),Z3536,Z3536⟩⟩,⟨⟨Z512,Z4726,Z512,Z512⟩,⟨(R u96 Z1558 96),(R Z6761 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2783 u117 117),(R Z7315 u82 82),(R Z2783 u117 117),(R Z2783 u117 117)⟩,⟨Z3773,(R Z7729 u89 89),Z3773,Z3773⟩⟩,⟨⟨Z745,Z5378,Z745,Z745⟩,⟨Z1822,(R Z6871 u116 116),Z1822,Z1822⟩,⟨(R Z3100 u116 116),(R (R (R Z7427 u21 21) u85 85) u105 105),(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z4042⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z5974 u82 82),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u48 Z2044 48),(R Z7072 u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3320,(R (R Z7533 u82 82) u116 116),Z3320,Z3320⟩,Z4264⟩⟩,⟨⟨⟨Z267,Z4542,Z267,Z267⟩,⟨(R u32 Z1424 32),(R (R (R Z6470 u21 21) u85 85) u116 116),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 (R u103 Z2435 103) 112),(R (R Z7210 u74 74) u82 82),(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨Z3613,(R (R Z7664 u21 21) u85 85),Z3613,Z3613⟩⟩,⟨⟨(R Z564 u67 67),Z4911,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1601 96),(R (R Z6796 u82 82) u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2866,(R (R (R Z7337 u21 21) u85 85) u116 116),Z2866,Z2866⟩,⟨Z3847,(R Z7769 u105 105),Z3847,Z3847⟩⟩,⟨⟨Z775,Z5540,Z775,Z775⟩,⟨Z1881,(R (R (R Z6947 u21 21) u82 82) u85 85),Z1881,Z1881⟩,⟨Z3135,(R Z7448 u98 98),Z3135,Z3135⟩,(R (R Z4096 u42 42) u106 106)⟩,⟨⟨Z1201,(R Z6062 u98 98),Z1201,Z1201⟩,⟨(R (R (R Z2108 u9 9) u42 42) u57 57),(R (R Z7109 u21 21) u85 85),(R (R (R Z2108 u9 9) u42 42) u57 57),(R (R (R Z2108 u9 9) u42 42) u57 57)⟩,⟨Z3366,(R (R Z7555 u82 82) u116 116),Z3366,Z3366⟩,Z4314⟩⟩,⟨⟨⟨Z302,Z4605,Z302,Z302⟩,⟨Z1463,(R Z6556 u98 98),Z1463,Z1463⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R Z7235 u21 21) u74 74) u85 85),(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,⟨Z3647,(R (R Z7682 u21 21) u85 85),Z3647,Z3647⟩⟩,⟨⟨Z627,(R (R Z5066 u42 42) u106 106),Z627,Z627⟩,⟨(R u96 Z1648 96),(R Z6813 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2973,(R Z7357 u98 98),Z2973,Z2973⟩,⟨Z3871,(R (R Z7821 u105 105) u116 116),Z3871,Z3871⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5744,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1943,(R (R Z6974 u21 21) u85 85),Z1943,Z1943⟩,⟨Z3202,(R (R Z7498 u82 82) u83 83),Z3202,Z3202⟩,(R (R Z4162 u42 42) u106 106)⟩,⟨⟨(R u96 Z1241 96),(R (R Z6178 u74 74) u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2236 u105 105) u108 108),(R Z7128 u98 98),(R (R Z2236 u105 105) u108 108),(R (R Z2236 u105 105) u108 108)⟩,⟨Z3427,(R (R Z7580 u83 83) u89 89),Z3427,Z3427⟩,Z4378⟩⟩⟩,⟨⟨⟨⟨Z159,Z4446,Z159,Z159⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z6361 u82 82) u98 98),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2319,(R Z7158 u116 116),Z2319,Z2319⟩,⟨Z3498,(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),Z3498,Z3498⟩⟩,⟨⟨Z392,Z4690,Z392,Z392⟩,⟨(R u32 Z1530 32),(R Z6725 u116 116),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2748,(R (R Z7280 u74 74) u116 116),Z2748,Z2748⟩,⟨Z3756,(R Z7709 u89 89),Z3756,Z3756⟩⟩,⟨⟨Z676,Z5242,Z676,Z676⟩,⟨(R (R (R Z1737 u2 2) u42 42) u50 50),(R (R Z6842 u98 98) u116 116),(R (R (R Z1737 u2 2) u42 42) u50 50),(R (R (R Z1737 u2 2) u42 42) u50 50)⟩,⟨(R Z3046 u115 115),(R Z7408 u82 82),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3998⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z5858,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨(R u103 Z2020 103),(R (R Z7043 u74 74) u98 98),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z3262,(R (R Z7520 u82 82) u89 89),Z3262,Z3262⟩,Z4230⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4496,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1385,(R (R (R Z6453 u21 21) u85 85) u98 98),Z1385,Z1385⟩,⟨(R u48 Z2402 48),(R Z7184 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3555,(R (R Z7652 u21 21) u85 85),Z3555,Z3555⟩⟩,⟨⟨Z531,(R (R Z4761 u42 42) u106 106),Z531,Z531⟩,⟨Z1572,(R (R Z6767 u21 21) u85 85),Z1572,Z1572⟩,⟨Z2791,(R (R (R Z7320 u21 21) u83 83) u85 85),Z2791,Z2791⟩,⟨Z3799,(R Z7747 u98 98),Z3799,Z3799⟩⟩,⟨⟨Z749,Z5386,Z749,Z749⟩,⟨Z1833,Z6896,Z1833,Z1833⟩,⟨Z3108,(R (R Z7431 u21 21) u85 85),Z3108,Z3108⟩,Z4058⟩,⟨⟨Z1154,(R (R Z5984 u21 21) u85 85),Z1154,Z1154⟩,⟨(R u48 Z2050 48),(R Z7087 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3324,(R (R Z7540 u82 82) u116 116),Z3324,Z3324⟩,Z4272⟩⟩,⟨⟨⟨Z287,Z4556,Z287,Z287⟩,⟨(R u32 Z1431 32),(R (R Z6484 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2474 112),(R (R (R Z7220 u74 74) u83 83) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3617,(R (R (R Z7668 u21 21) u85 85) u105 105),Z3617,Z3617⟩⟩,⟨⟨Z590,(R (R Z4945 u42 42) u106 106),Z590,Z590⟩,⟨(R u96 Z1605 96),(R (R Z6800 u82 82) u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2887 u116 116),(R (R Z7341 u21 21) u85 85),(R Z2887 u116 116),(R Z2887 u116 116)⟩,⟨Z3854,(R Z7780 u105 105),Z3854,Z3854⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5592,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1894 u39 39),(R Z6954 u82 82),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z3153 u117 117),Z7453,(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4110⟩,⟨⟨(R u32 Z1210 32),(R Z6102 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2193,(R (R Z7113 u21 21) u85 85),Z2193,Z2193⟩,⟨Z3385,(R Z7565 u82 82),Z3385,Z3385⟩,Z4330⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u39 39),(R (R Z4650 u42 42) u106 106),(R (R Z326 u3 3) u39 39),(R (R Z326 u3 3) u39 39)⟩,⟨Z1485,(R Z6580 u116 116),Z1485,Z1485⟩,⟨Z2646,(R (R Z7240 u74 74) u89 89),Z2646,Z2646⟩,⟨Z3661,(R (R Z7687 u21 21) u85 85),Z3661,Z3661⟩⟩,⟨⟨Z634,(R (R Z5095 u42 42) u106 106),Z634,Z634⟩,⟨(R u96 Z1652 96),(R (R (R Z6819 u21 21) u85 85) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2994,Z7362,Z2994,Z2994⟩,Z3877⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5757,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1966,(R (R Z6978 u21 21) u85 85),Z1966,Z1966⟩,⟨(R Z3210 u110 110),(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),(R Z3210 u110 110),(R Z3210 u110 110)⟩,Z4172⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z6187 u21 21) u74 74) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2240 u108 108),(R Z7133 u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3434,(R (R (R Z7591 u83 83) u98 98) u116 116),Z3434,Z3434⟩,(R (R Z4396 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4454,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z6386 u82 82),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2342 u105 105) u110 110),Z7163,(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,⟨Z3505,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3505,Z3505⟩⟩,⟨⟨Z405,Z4706,Z405,Z405⟩,⟨(R u32 Z1534 32),(R Z6742 u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2771,(R (R Z7307 u82 82) u83 83),Z2771,Z2771⟩,⟨Z3761,(R (R Z7714 u89 89) u105 105),Z3761,Z3761⟩⟩,⟨⟨Z697,(R (R Z5333 u42 42) u106 106),Z697,Z697⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6850 u116 116),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R Z3051 u115 115),(R (R Z7413 u83 83) u98 98),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4014⟩,⟨⟨Z1108,Z5867,Z1108,Z1108⟩,⟨(R u103 Z2024 103),(R Z7051 u74 74),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7525 u82 82) u98 98) u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4238⟩⟩,⟨⟨⟨Z249,Z4510,Z249,Z249⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z6460 u21 21) u85 85),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2411 48),(R (R Z7191 u74 74) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3564,(R (R Z7656 u21 21) u85 85),Z3564,Z3564⟩⟩,⟨⟨Z539,Z4789,Z539,Z539⟩,⟨(R u32 Z1576 32),(R Z6773 u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u103 Z2821 103),(R (R Z7325 u83 83) u105 105),(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3825,(R (R Z7752 u98 98) u105 105),Z3825,Z3825⟩⟩,⟨⟨Z764,Z5413,Z764,Z764⟩,⟨(R (R (R Z1865 u98 98) u108 108) u116 116),(R (R Z6903 u74 74) u82 82),(R (R (R Z1865 u98 98) u108 108) u116 116),(R (R (R Z1865 u98 98) u108 108) u116 116)⟩,⟨Z3115,(R Z7435 u89 89),Z3115,Z3115⟩,Z4070⟩,⟨⟨Z1173,Z5996,Z1173,Z1173⟩,⟨(R u112 (R u103 Z2065 103) 112),(R (R (R Z7095 u21 21) u83 83) u85 85),(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨Z3328,(R Z7545 u82 82),Z3328,Z3328⟩,(R (R Z4286 u42 42) u106 106)⟩⟩,⟨⟨⟨Z292,Z4570,Z292,Z292⟩,⟨(R u96 Z1445 96),(R Z6516 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2485 112),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3632,(R (R (R Z7672 u21 21) u85 85) u105 105),Z3632,Z3632⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4979,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1624,(R Z6804 u82 82),Z1624,Z1624⟩,⟨(R u113 Z2921 113),(R Z7345 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3860,(R Z7799 u105 105),Z3860,Z3860⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z5634 u42 42) u106 106),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6962 u83 83),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z3158,Z7466,Z3158,Z3158⟩,Z4126⟩,⟨⟨(R u32 Z1218 32),(R (R Z6122 u21 21) u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2204,(R (R Z7117 u21 21) u85 85),Z2204,Z2204⟩,⟨Z3395,(R (R (R Z7570 u21 21) u83 83) u85 85),Z3395,Z3395⟩,Z4346⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z4658 u42 42) u106 106),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1502,Z6624,Z1502,Z1502⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7250 u74 74) u98 98) u105 105),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3668,(R (R (R Z7691 u89 89) u98 98) u116 116),Z3668,Z3668⟩⟩,⟨⟨Z647,(R (R Z5141 u42 42) u106 106),Z647,Z647⟩,⟨(R u96 Z1656 96),(R (R (R Z6823 u21 21) u85 85) u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2998 u106 106),Z7375,(R Z2998 u106 106),(R Z2998 u106 106)⟩,Z3881⟩,⟨⟨Z991,Z5784,Z991,Z991⟩,⟨(R u103 Z2004 103),(R (R Z6985 u89 89) u105 105),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z3235,(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),Z3235,Z3235⟩,Z4186⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R Z6216 u74 74),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2259 48),Z7141,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3455,(R (R Z7595 u83 83) u98 98),Z3455,Z3455⟩,Z4404⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26894 ok26894)
