import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s17339 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 88519812956168) (lf 548875) (lf 548875)) (node (lf 137451705688218) (lf 882787994900512790) (lf 137451705688218) (lf 137451705688218)) (lf 1153058410315186360) (lf 1144030862041055299)) (node (node (lf 5704687641) (lf 84665751052314) (lf 5704687641) (lf 5704687641)) (node (lf 57729259987013) (lf 1044926379994955814) (lf 57729259987013) (lf 57729259987013)) (lf 3211535) (lf 7895918118056491204636)) (node (node (lf 270367) (lf 1157562559697469558) (lf 270367) (lf 270367)) (lf 12765696389844770185298) (lf 3227973) (lf 9371783745845017919518)) (node (node (lf 7583703081) (lf 882787994900283406) (lf 7583703081) (lf 7583703081)) (lf 1974447) (lf 3383707) (lf 7379535397975390371892))) (node (node (node (lf 110510650499205) (lf 1125988426656464904) (lf 110510650499205) (lf 110510650499205)) (node (lf 16980091053) (lf 1044919782924910618) (lf 16980091053) (lf 16980091053)) (lf 8389615677) (lf 702640712747024400)) (node (node (lf 100615985488019) (lf 141300398063652) (lf 100615985488019) (lf 100615985488019)) (node (lf 5436416017) (lf 945863679390826564) (lf 5436416017) (lf 5436416017)) (lf 3473689) (lf 7822230220953321111580)) (node (node (lf 161631296618535) (lf 945830694041993224) (lf 161631296618535) (lf 161631296618535)) (lf 6376054815) (lf 3424599) (lf 7379508369780556333096)) (node (node (lf 134153036562613) (lf 3355738126) (lf 134153036562613) (lf 134153036562613)) (lf 68727597867093) (lf 774708756574732316) (lf 9150666024534118629430))) (node (node (node (lf 1812062219) (lf 141297579147278) (lf 1812062219) (lf 1812062219)) (node (lf 1056831) (lf 1098962979258941466) (lf 1056831) (lf 1056831)) (lf 2105473) (lf 9150485859658302554128)) (node (node (lf 32437673615371) (lf 1125991177113255974) (lf 32437673615371) (lf 32437673615371)) (lf 7852433491) (lf 3162407) (lf 954848888949997596)) (node (node (lf 128104447402121) (lf 7748308127873434304524) (lf 128104447402121) (lf 128104447402121)) (lf 1990819) (lf 3342691) (lf 9150548923247225389096)) (node (node (lf 1515577) (lf 4698030094) (lf 1515577) (lf 1515577)) (lf 9298276040563618513076) (lf 1134993975838007326) (lf 1144016568389943354))) (node (node (node (lf 1215997190170861578) (lf 141297310793750) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 581699) (lf 115454224416804) (lf 581699) (lf 581699)) (lf 3285391) (lf 6641602569237720039448)) (node (node (lf 990895282853224588) (lf 141301337702470) (lf 990895282853224588) (lf 990895282853224588)) (lf 135804116164759) (lf 3227955) (lf 7379508364282998194206)) (node (node (lf 368677) (lf 1107962482066227212) (lf 368677) (lf 368677)) (lf 66527500509225) (lf 3408249) (lf 9298276000423524368428)) (node (node (lf 1531963) (lf 1126015363751493646) (lf 1531963) (lf 1531963)) (lf 135805995245751) (lf 98966985982004) (lf 9372081013107238862932)))) (node (node (node (node (lf 1335443) (lf 1157516372826439688) (lf 1335443) (lf 1335443)) (node (lf 8389107771) (lf 1098960780235522070) (lf 8389107771) (lf 8389107771)) (lf 69827377979451) (lf 139648916504666)) (node (node (lf 1237015) (lf 88521021374490) (lf 1237015) (lf 1237015)) (node (lf 99135754527527676485861384) (lf 9002956955159259398182) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 3457297) (lf 9297870667660967264284)) (node (node (lf 1319071) (lf 74770146246664) (lf 1319071) (lf 1319071)) (lf 8389369947) (lf 3162439) (lf 1080950779504443422)) (node (node (lf 32439284441139) (lf 1098960780235292686) (lf 32439284441139) (lf 32439284441139)) (lf 1974385) (lf 3506559) (lf 9372080995515052818484))) (node (node (node (lf 92919001391241) (lf 88520081571852) (lf 92919001391241) (lf 92919001391241)) (node (lf 8523341883) (lf 747682205236772890) (lf 8523341883) (lf 8523341883)) (lf 139105067245789) (lf 711647912001781776)) (node (node (lf 963870386419859607) (lf 141301337702436) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1522266157712302146) (lf 1126007667170000964) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 3375389) (lf 7379517370382741323804)) (node (node (lf 819750800968704162) (lf 693631310173945868) (lf 819750800968704162) (lf 819750800968704162)) (lf 761945) (lf 3318163) (lf 8855256902879259574312)) (node (node (lf 1499191) (lf 127550328438798) (lf 1499191) (lf 1499191)) (lf 1675405039931916340) (lf 837755297094647836) (lf 7896107285733515526202))) (node (node (node (lf 24740957888523) (lf 10804936718) (lf 24740957888523) (lf 24740957888523)) (node (lf 2105535) (lf 91264163037220) (lf 2105535) (lf 2105535)) (lf 1056881) (lf 6862891440528599253016)) (node (node (lf 10404224882845128286218) (lf 115459526115378) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 1098999269653364932) (lf 3326247) (lf 1144000075715526684)) (node (node (lf 1044936280432255112) (lf 693631311784656908) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 16443547845) (lf 3285391) (lf 9372026945722454507560)) (node (node (lf 3825639449) (lf 107756837699598) (lf 3825639449) (lf 3825639449)) (lf 2023543) (lf 837764093187670060) (lf 9372080998813587701818))) (node (node (node (lf 44533509398537) (lf 882794047717539862) (lf 44533509398537) (lf 44533509398537)) (node (lf 1459212463588810818) (lf 137447141326884) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 3350935) (lf 7896026202248525037592)) (node (node (lf 34636696870927) (lf 141303619682374) (lf 34636696870927) (lf 34636696870927)) (lf 16510541974) (lf 3359031) (lf 9150395795362336374814)) (node (node (lf 11812577420) (lf 1098955282677383180) (lf 11812577420) (lf 11812577420)) (lf 132506789159081) (lf 3506553) (lf 9150404811357684154414)) (node (node (lf 8254906427) (lf 1126035154961088526) (lf 8254906427) (lf 8254906427)) (lf 9372063017957968363702) (lf 837769597188259894) (lf 9372026971011221946454)))) (node (node (node (node (lf 13221601413) (lf 88519813414920) (lf 13221601413) (lf 13221601413)) (node (lf 8389107757) (lf 1044917583901933590) (lf 8389107757) (lf 8389107757)) (lf 139654890217714) (lf 6346364587667236257808)) (node (node (lf 47832447049751) (lf 1044923634571608090) (lf 47832447049751) (lf 47832447049751)) (node (lf 15570903176) (lf 1098986069003108402) (lf 15570903176) (lf 15570903176)) (lf 3277077) (lf 756690505345335324)) (node (node (lf 1368227) (lf 1044909887320080392) (lf 1368227) (lf 1368227)) (lf 8389369885) (lf 3457353) (lf 9150666011339979096094)) (node (node (lf 168229171806259) (lf 84665750994958) (lf 168229171806259) (lf 168229171806259)) (lf 140753663492272) (lf 810737552788455440) (lf 8855274924974350483510))) (node (node (node (lf 756688309946753156) (lf 882794047046451212) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8523341855) (lf 945840589646479386) (lf 8523341855) (lf 8523341855)) (lf 14093889002893577470046) (lf 7822194185559232315408)) (node (node (lf 101165808427158) (lf 137449758998564) (lf 101165808427158) (lf 101165808427158)) (node (lf 117661972979858) (lf 1099005860212703302) (lf 117661972979858) (lf 117661972979858)) (lf 3359007) (lf 7822257242551085383708)) (node (node (lf 1384489) (lf 882782497342078988) (lf 1384489) (lf 1384489)) (lf 1810593) (lf 3490145) (lf 8855274917277769089064)) (node (node (lf 65424633159703) (lf 91262820859918) (lf 65424633159703) (lf 65424633159703)) (lf 139104933028053) (lf 1144000075715338268) (lf 954865381624414266))) (node (node (node (lf 86321394720901) (lf 10805100558) (lf 86321394720901) (lf 86321394720901)) (node (lf 2105533) (lf 4698030116) (lf 2105533) (lf 2105533)) (lf 2105585) (lf 6346391613663047041048)) (node (node (lf 86871888846994) (lf 141304022384690) (lf 86871888846994) (lf 86871888846994)) (lf 1761367) (lf 3244331) (lf 6862945487022662680606)) (node (node (lf 3959808011) (lf 8559982881516640485388) (lf 3959808011) (lf 3959808011)) (lf 15638257831) (lf 3539313) (lf 7822230229749414133804)) (node (node (lf 8120639513) (lf 1107993268392067086) (lf 8120639513) (lf 8120639513)) (lf 69826975031351) (lf 94564040335404) (lf 9298239987019668127816))) (node (node (node (lf 96767761850508) (lf 945844442500841494) (lf 96767761850508) (lf 96767761850508)) (node (lf 15369674949) (lf 1108013059601661988) (lf 15369674949) (lf 15369674949)) (lf 3514795) (lf 900803494398197784)) (node (node (lf 86441664369572614550798358) (lf 1098993768604794962) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 5973385241) (lf 3375425) (lf 9297978755151535980574)) (node (node (lf 1433647) (lf 7748515293456293724172) (lf 1433647) (lf 1433647)) (lf 9150666052579047833768) (lf 3244411) (lf 8855337970971087274030)) (node (node (lf 67623924949019) (lf 8559982887014198624278) (lf 67623924949019) (lf 67623924949019)) (lf 9372058511608756486326) (lf 102265520865338) (lf 9298276037806919712880)))) (node (node (node (node (lf 40133852274697) (lf 1044923633363648520) (lf 40133852274697) (lf 40133852274697)) (node (lf 16980091067) (lf 9076743922658138800150) (lf 16980091067) (lf 16980091067)) (lf 139654823035066) (lf 6346382602065745772560)) (node (node (lf 100615582834835) (lf 1125988427864424474) (lf 100615582834835) (lf 100615582834835)) (node (lf 1810573) (lf 1044950569250865202) (lf 1810573) (lf 1810573)) (lf 3326231) (lf 7379481341585722294300)) (node (node (lf 160532187676709) (lf 74771488604168) (lf 160532187676709) (lf 160532187676709)) (lf 6376087639) (lf 3195219) (lf 9372080983420424912926)) (node (node (lf 7852171315) (lf 1044919782924828686) (lf 7852171315) (lf 7852171315)) (lf 16846348531) (lf 900803493190197272) (lf 9298059833138968330294))) (node (node (node (lf 900812294652559497) (lf 1157562552583929868) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 17114325151) (lf 7748515301152875118618) (lf 17114325151) (lf 17114325151)) (lf 14093889002893308837950) (lf 7822230214356251344912)) (node (node (lf 32437673631771) (lf 141298384814118) (lf 32437673631771) (lf 32437673631771)) (lf 1744981) (lf 3227941) (lf 9150422815860589019164)) (node (node (lf 57727112241161) (lf 5682272791614206427148) (lf 57727112241161) (lf 57727112241161)) (lf 1990885) (lf 3195235) (lf 900812290491220008)) (node (node (lf 855785096552431766) (lf 1098969576328445966) (lf 855785096552431766) (lf 855785096552431766)) (lf 139104664461493) (lf 837756396606275614) (lf 9371909862027747311674))) (node (node (node (lf 11611119757) (lf 141303753916430) (lf 11611119757) (lf 11611119757)) (node (lf 2105521) (lf 945863679390810148) (lf 2105521) (lf 2105521)) (lf 3219847) (lf 8855148807692109463576)) (node (node (lf 1946378253) (lf 1157552660737228868) (lf 1946378253) (lf 1946378253)) (lf 47834326425623) (lf 3359023) (lf 9150359766565317345310)) (node (node (lf 163831125213194) (lf 882782497342259212) (lf 163831125213194) (lf 163831125213194)) (lf 1908841) (lf 3342709) (lf 9150548925446248644652)) (node (node (lf 12416622761) (lf 134148203790350) (lf 12416622761) (lf 12416622761)) (lf 1684415537855774774) (lf 837768497676632116) (lf 9372081006510169096264))) (node (node (node (lf 14161207443) (lf 1107974029086474262) (lf 14161207443) (lf 14161207443)) (node (lf 179225227747394) (lf 91264163135526) (lf 179225227747394) (lf 179225227747394)) (lf 3211529) (lf 6641539521041959993372)) (node (node (lf 855771900802187414) (lf 1157560359734657128) (lf 855771900802187414) (lf 855771900802187414)) (lf 67626206978075) (lf 3522881) (lf 837756398149779486)) (node (node (lf 12819226791) (lf 9076743917160580661260) (lf 12819226791) (lf 12819226791)) (lf 24428642348) (lf 3473789) (lf 9371909855430677545006)) (node (node (lf 137451705696443) (lf 882787994900398102) (lf 137451705696443) (lf 137451705696443)) (lf 113643749955258445145505848) (lf 1144016570873266234) (lf 88521021857818))))) (node (node (node (node (node (lf 17314627594) (lf 725162012505718792) (lf 17314627594) (lf 17314627594)) (node (lf 4094124085) (lf 82468070113302) (lf 4094124085) (lf 4094124085)) (lf 1153058410180968632) (lf 117658683654230)) (node (node (lf 5704687645) (lf 84671052791834) (lf 5704687645) (lf 5704687645)) (node (lf 40136939708425) (lf 1098969576328708134) (lf 40136939708425) (lf 40136939708425)) (lf 3244303) (lf 711654509071548444)) (node (node (lf 270365) (lf 630578715562180616) (lf 270365) (lf 270365)) (lf 12765696389844770185242) (lf 3260741) (lf 900806792933081118)) (node (node (lf 7583703057) (lf 82468069883918) (lf 7583703057) (lf 7583703057)) (lf 2089191) (lf 3408255) (lf 837768492777685044))) (node (node (node (lf 92919001325701) (lf 88520081391628) (lf 92919001325701) (lf 92919001325701)) (node (lf 1564735) (lf 1098962979258662938) (lf 1564735) (lf 1564735)) (lf 8389566557) (lf 6862900443329807499280)) (node (node (lf 118208171532435) (lf 10805100580) (lf 118208171532435) (lf 118208171532435)) (node (lf 7583965201) (lf 1044942872669372484) (lf 7583965201) (lf 7583965201)) (lf 3490073) (lf 810733700873879580)) (node (node (lf 161631833489447) (lf 8560235080896750436360) (lf 161631833489447) (lf 161631833489447)) (lf 8523603999) (lf 3539287) (lf 6863008542915004121128)) (node (node (lf 16376070325) (lf 107756703219726) (lf 16376070325) (lf 16376070325)) (lf 68727597867061) (lf 774704902311346204) (lf 9298239977124063477814))) (node (node (node (lf 122891) (lf 10804822030) (lf 122891) (lf 122891)) (node (lf 96718788214909369626001440) (lf 8560235090792355086362) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1056895) (lf 9298059812248247402512)) (node (node (lf 50029859659787) (lf 1157562554328760358) (lf 50029859659787) (lf 50029859659787)) (lf 7852499029) (lf 3211559) (lf 1080949679992815644)) (node (node (lf 828759099802173576) (lf 9002686724887965515788) (lf 828759099802173576) (lf 828759099802173576)) (lf 133056343867554) (lf 3178861) (lf 1116985074618417192)) (node (node (lf 3825655861) (lf 115454224252942) (lf 3825655861) (lf 3825655861)) (lf 9298276040563618382004) (lf 810742501865848876) (lf 9150666026733141884986))) (node (node (node (lf 1187857) (lf 1157516373765963798) (lf 1187857) (lf 1187857)) (node (lf 680003) (lf 127550328717348) (lf 680003) (lf 680003)) (lf 3293443) (lf 7379472332187444281368)) (node (node (lf 1302559) (lf 127554154201158) (lf 1302559) (lf 1302559)) (lf 16510542034) (lf 3277107) (lf 7822230222052832739358)) (node (node (lf 368653) (lf 882782497342373900) (lf 368653) (lf 368653)) (lf 132506789404873) (lf 3424633) (lf 9372080991117006307372)) (node (node (lf 67624059232283) (lf 1108013059601661966) (lf 67624059232283) (lf 67624059232283)) (lf 140204310323415) (lf 1116991674574110772) (lf 1135024762163773526)))) (node (node (node (node (lf 10872832132) (lf 88519813251080) (lf 10872832132) (lf 10872832132)) (node (lf 4094074909) (lf 882787995034877974) (lf 4094074909) (lf 4094074909)) (lf 68727731871803) (lf 1144046257687216240)) (node (node (lf 30238650343447) (lf 141297579507738) (lf 30238650343447) (lf 30238650343447)) (node (lf 128106595131529) (lf 107756837699634) (lf 128106595131529) (lf 128106595131529)) (lf 3490065) (lf 9371657643955939688476)) (node (node (lf 1319069) (lf 882780298318823432) (lf 1319069) (lf 1319069)) (lf 6241869853) (lf 3211591) (lf 1116979577060278302)) (node (node (lf 1378133375436881971) (lf 1107967979624251406) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 7584161873) (lf 3539327) (lf 7379535399074901999670))) (node (node (node (lf 110511187435657) (lf 141296639705100) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228309023) (lf 9224119719063502241818) (lf 4228309023) (lf 4228309023)) (lf 1153060609606779068) (lf 9297870661063897497616)) (node (node (lf 1253401) (lf 141302814277668) (lf 1253401) (lf 1253401)) (node (lf 1522266157846519874) (lf 9224471022924181962820) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 3391773) (lf 7896026204447548293148)) (node (node (lf 1035923583082487970) (lf 76968229978124) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1056857) (lf 3375457) (lf 9150404808059149271080)) (node (node (lf 30239992635415) (lf 134148203511822) (lf 30239992635415) (lf 30239992635415)) (lf 1675407238955171892) (lf 89620667383836) (lf 900822186095870010))) (node (node (node (lf 24740957921293) (lf 17247387662) (lf 24740957921293) (lf 24740957921293)) (node (lf 1548473) (lf 1044926379994693668) (lf 1548473) (lf 1548473)) (lf 2105599) (lf 7379400274593406222360)) (node (node (lf 87421711769747) (lf 141302814277682) (lf 87421711769747) (lf 87421711769747)) (lf 120960574963908) (lf 3522857) (lf 9372026939125384740892)) (node (node (lf 3959808045) (lf 7231817308207136849932) (lf 3959808045) (lf 3959808045)) (lf 134155989721284) (lf 3457393) (lf 9298275998224501112872)) (node (node (lf 8120639541) (lf 945863679390810126) (lf 8120639541) (lf 8120639541)) (lf 69827109511255) (lf 954857689941966892) (lf 8855401035659521736776))) (node (node (node (lf 82209907429036952849072140) (lf 1157532866440626198) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 178126521409602) (lf 1044950569250865188) (lf 178126521409602) (lf 178126521409602)) (lf 3416479) (lf 7379535382582227583000)) (node (node (lf 52228882915343) (lf 141303753916486) (lf 52228882915343) (lf 52228882915343)) (lf 5973401685) (lf 3522871) (lf 9297969747952281223198)) (node (node (lf 103365905588364) (lf 1107962482066341900) (lf 103365905588364) (lf 103365905588364)) (lf 136904835670185) (lf 3539321) (lf 837765194242801710)) (node (node (lf 67624193450011) (lf 693636809342795798) (lf 67624193450011) (lf 67624193450011)) (lf 9372063017957968232630) (lf 100066497609782) (lf 9372081014206750490710)))) (node (node (node (node (lf 107761535877253) (lf 141296371548168) (lf 107761535877253) (lf 107761535877253)) (node (lf 8389107741) (lf 1098960780235685910) (lf 8389107741) (lf 8389107741)) (lf 1144052860663513274) (lf 7379382255796850196496)) (node (node (lf 1252030385236410391) (lf 1098966830100152346) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 127556839309448) (lf 1126007667169984562) (lf 127556839309448) (lf 127556839309448)) (lf 3293461) (lf 6641602571436743295004)) (node (node (lf 29140078370853) (lf 1098953083653832712) (lf 29140078370853) (lf 29140078370853)) (lf 1810645) (lf 3490121) (lf 9298239963929923944478)) (node (node (lf 1482805) (lf 882790193923571726) (lf 1482805) (lf 1482805)) (lf 16577896691) (lf 774708756306296856) (lf 9150422830154240180278))) (node (node (node (lf 900803498022609028) (lf 88520081850380) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12819325087) (lf 1044919782925025306) (lf 12819325087) (lf 12819325087)) (lf 14093889002893577470014) (lf 774698306785083408)) (node (node (lf 101165808427144) (lf 141304022384676) (lf 101165808427144) (lf 101165808427144)) (lf 1089988771796639890) (lf 3408159) (lf 7896044218846057807900)) (node (node (lf 26940786663461) (lf 76970511679500) (lf 26940786663461) (lf 26940786663461)) (lf 17181671584) (lf 3514795) (lf 9150422822457658785832)) (node (node (lf 93696104730989123407757334) (lf 882796790993436686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 139104933028021) (lf 774708756708950046) (lf 963872580879171642))) (node (node (node (lf 10537279629) (lf 17247551502) (lf 10537279629) (lf 10537279629)) (node (lf 1515681) (lf 127550328553508) (lf 1515681) (lf 1515681)) (lf 3162371) (lf 6862900447727854010392)) (node (node (lf 102265185861787) (lf 107762944622660) (lf 102265185861787) (lf 102265185861787)) (lf 48934106587207) (lf 3260715) (lf 756691604856963102)) (node (node (lf 1342104577880981514) (lf 9002704739286475030540) (lf 1342104577880981514) (lf 1342104577880981514)) (lf 2023655) (lf 3178869) (lf 9371765739143089799212)) (node (node (lf 12416639145) (lf 1126007667169984526) (lf 12416639145) (lf 12416639145)) (lf 1684415537923154006) (lf 1135001675037114412) (lf 9372026963314640552008))) (node (node (node (lf 96767761850504) (lf 1044923634303172630) (lf 96767761850504) (lf 96767761850504)) (node (lf 14295801989) (lf 1108019656671526948) (lf 14295801989) (lf 14295801989)) (lf 3547567) (lf 9372026936926361485336)) (node (node (lf 86441664369572614550798350) (lf 1108000967859552338) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 8120901705) (lf 3408193) (lf 7379535385880762466334)) (node (node (lf 3154436111) (lf 945832893065248780) (lf 3154436111) (lf 3154436111)) (lf 9150666052578913616040) (lf 3375485) (lf 9150485876150976970798)) (node (node (lf 8254873627) (lf 9002704744784033169430) (lf 8254873627) (lf 8254873627)) (lf 2039929) (lf 102260621729850) (lf 9372063014101892137072)))) (node (node (node (node (lf 40134926082057) (lf 1157552656710696968) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685058221) (lf 84665751076890) (lf 12685058221) (lf 12685058221)) (lf 2072701) (lf 6862891436130552741904)) (node (node (lf 118207768879251) (lf 1157562553523453978) (lf 118207768879251) (lf 118207768879251)) (node (lf 14832672909) (lf 1098993765584617522) (lf 14832672909) (lf 14832672909)) (lf 3375385) (lf 783712103109607452)) (node (node (lf 1368103) (lf 945830694041829384) (lf 1368103) (lf 1368103)) (lf 8523604059) (lf 3277139) (lf 7379481348182792060968)) (node (node (lf 7852171301) (lf 1098962979258581006) (lf 7852171301) (lf 7852171301)) (lf 16577880275) (lf 1143997876692082712) (lf 7896161326730020814902))) (node (node (node (lf 1006739467) (lf 88520752545806) (lf 1006739467) (lf 1006739467)) (node (lf 516157) (lf 9224254827052323602458) (lf 516157) (lf 516157)) (lf 17114816759) (lf 837748701568385040)) (node (node (lf 50029859676187) (lf 1157540564095877158) (lf 50029859676187) (lf 50029859676187)) (lf 64327403610195) (lf 3260709) (lf 9297996768450533867548)) (node (node (lf 57727112224777) (lf 675616912335618060) (lf 57727112224777) (lf 57727112224777)) (lf 1876131) (lf 3228003) (lf 9298059825442386935848)) (node (node (lf 1107989974287311014) (lf 1107976775717404686) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 139104664330421) (lf 89620801601566) (lf 1080966172667232314))) (node (node (node (lf 774704907479523460) (lf 141304022384654) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 2105505) (lf 1044942872669356068) (lf 2105505) (lf 2105505)) (lf 3227907) (lf 9150296712871999160344)) (node (node (lf 6241361947) (lf 1157559257807093828) (lf 6241361947) (lf 6241361947)) (lf 65426781003799) (lf 3506479) (lf 6862972508620426952734)) (node (node (lf 163831125229578) (lf 76970511859724) (lf 163831125229578) (lf 163831125229578)) (lf 66528037642313) (lf 3211639) (lf 9298122878036193493036)) (node (node (lf 16711622837) (lf 137447141326862) (lf 16711622837) (lf 16711622837)) (lf 140204444672215) (lf 900818886352986164) (lf 1135023662652145748))) (node (node (node (lf 14161240211) (lf 1157560354231730198) (lf 14161240211) (lf 14161240211)) (node (lf 1468220762355195970) (lf 1098969576328544294) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 3178765) (lf 6862900449926877265948)) (node (node (lf 104464343359642) (lf 1126027460996972648) (lf 104464343359642) (lf 104464343359642)) (lf 67626341195859) (lf 3547567) (lf 8855274911780210950174)) (node (node (lf 104465417232550) (lf 82465788182542) (lf 104465417232550) (lf 104465417232550)) (lf 17114734823) (lf 3506557) (lf 9150666020136072118318)) (node (node (lf 1126004373065261210) (lf 82468069998614) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 113643749955257345633878072) (lf 1144016568389754938) (lf 141302814277665))))) (node (node (node (node (node (lf 1204357) (lf 725164211529007112) (lf 1204357) (lf 1204357)) (node (lf 4094124077) (lf 945838390623223830) (lf 4094124077) (lf 4094124077)) (lf 2056315) (lf 1135024764781297750)) (node (node (lf 151738242203672) (lf 141297579343898) (lf 151738242203672) (lf 151738242203672)) (node (lf 57729259986953) (lf 1107976775717666854) (lf 57729259986953) (lf 57729259986953)) (lf 3293455) (lf 8855148809891132719132)) (node (node (lf 270361) (lf 693629111150690312) (lf 270361) (lf 270361)) (lf 1810525) (lf 3293509) (lf 954849988461625374)) (node (node (lf 11879702697) (lf 945838390622994446) (lf 11879702697) (lf 11879702697)) (lf 2089135) (lf 3441023) (lf 9298239976024551850036))) (node (node (node (lf 110511187370117) (lf 725162012774154252) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228341815) (lf 1107970178647621658) (lf 4228341815) (lf 4228341815)) (lf 8389566525) (lf 7379409277394614468624)) (node (node (lf 819742003801809042) (lf 17247551524) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 50033618231379) (lf 1098986069003124804) (lf 50033618231379) (lf 50033618231379)) (lf 3522841) (lf 9371756723147742019612)) (node (node (lf 161631833538599) (lf 9224470989938833129480) (lf 161631833538599) (lf 161631833538599)) (lf 778329) (lf 3359067) (lf 7379517376979811090472)) (node (node (lf 16376103093) (lf 4697915406) (lf 16376103093) (lf 16376103093)) (lf 66528305913909) (lf 810737553593761820) (lf 9372026953419035902006))) (node (node (node (lf 221195) (lf 17247272974) (lf 221195) (lf 221195)) (node (lf 1564861) (lf 9002956948562189631514) (lf 1564861) (lf 1564861)) (lf 1056893) (lf 9372080975723843518480)) (node (node (lf 50031738740763) (lf 107762944606258) (lf 50031738740763) (lf 50031738740763)) (lf 7852433477) (lf 3227943) (lf 1116978477548650524)) (node (node (lf 1044936280432255142) (lf 693631310845132812) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 16443580645) (lf 3244397) (lf 9150666016837537234984)) (node (node (lf 3825655833) (lf 134148203626510) (lf 3825655833) (lf 3825655833)) (lf 9298262528114529304756) (lf 810742495423397932) (lf 9372026955618059157562))) (node (node (node (lf 9346855575561) (lf 88520752775190) (lf 9346855575561) (lf 9346855575561)) (node (lf 1613893) (lf 134148203790372) (lf 1613893) (lf 1613893)) (lf 3318163) (lf 7379508360984463310872)) (node (node (lf 17044242358287) (lf 141302814277702) (lf 17044242358287) (lf 17044242358287)) (lf 14430126230) (lf 3309875) (lf 810734800385507358)) (node (node (lf 3020201997) (lf 945832893065084940) (lf 3020201997) (lf 3020201997)) (lf 136905372803273) (lf 3449251) (lf 7379508373079091216430)) (node (node (lf 4228341811) (lf 1108019656671526926) (lf 4228341811) (lf 4228341811)) (lf 140204310192311) (lf 1135006073083625524) (lf 1144031961552732246)))) (node (node (node (node (lf 9463472261) (lf 882794046778015752) (lf 9463472261) (lf 9463472261)) (node (lf 8389107765) (lf 7748515298953851863062) (lf 8389107765) (lf 8389107765)) (lf 69827243499579) (lf 1144052854756982908)) (node (node (lf 47830836387863) (lf 945844442769276954) (lf 47830836387863) (lf 47830836387863)) (node (lf 15570903236) (lf 945863679390810162) (lf 15570903236) (lf 15570903236)) (lf 3522833) (lf 6862945485923151052828)) (node (node (lf 1319065) (lf 74771488423944) (lf 1319065) (lf 1319065)) (lf 8389369941) (lf 3293511) (lf 1134993975838195742)) (node (node (lf 168228903354419) (lf 84664811470862) (lf 168228903354419) (lf 168228903354419)) (lf 7584161841) (lf 94568939282476) (lf 7896044233139708969014))) (node (node (node (lf 110512261177481) (lf 747686058225090572) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228243487) (lf 882790193923768346) (lf 4228243487) (lf 4228243487)) (lf 1153060609204125884) (lf 6641602564839673528336)) (node (node (lf 1677910025) (lf 141303619682340) (lf 1677910025) (lf 1677910025)) (node (lf 133605092909203) (lf 1044950569250865222) (lf 133605092909203) (lf 133605092909203)) (lf 3440925) (lf 819740900128636956)) (node (node (lf 1035927981128999074) (lf 747674506507698188) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 106390194915959185433296928) (lf 3408225) (lf 7379535391378320605224)) (node (node (lf 65424633258023) (lf 135247849357326) (lf 65424633258023) (lf 65424633258023)) (lf 139104664576213) (lf 85767947313180) (lf 8855337977568157040698))) (node (node (node (lf 1206988890464952330) (lf 107762944606222) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 1548465) (lf 1098969576328445988) (lf 1548465) (lf 1548465)) (lf 2105597) (lf 7895909108658213191704)) (node (node (lf 102814874558611) (lf 141303619682354) (lf 102814874558611) (lf 102814874558611)) (lf 134155184283858) (lf 3162411) (lf 9372080982320913285148)) (node (node (lf 3154485259) (lf 693631313126834188) (lf 3154485259) (lf 3154485259)) (lf 1908967) (lf 3482023) (lf 9372062974519473537064)) (node (node (lf 3825541145) (lf 1044942872669356046) (lf 3825541145) (lf 3825541145)) (lf 69827109511223) (lf 963864889196724268) (lf 9150548940839411433544))) (node (node (node (lf 82209907429036952849072136) (lf 88520752939030) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 14295834821) (lf 1098993765584617508) (lf 14295834821) (lf 14295834821)) (lf 3449251) (lf 837753099614896152)) (node (node (lf 52231030431771) (lf 141304022384710) (lf 52231030431771) (lf 52231030431771)) (lf 5973401625) (lf 3391803) (lf 6863008537417445982238)) (node (node (lf 12617883788) (lf 1125976880844259340) (lf 12617883788) (lf 12617883788)) (lf 9150666052579048063176) (lf 3187075) (lf 9297996778346138517550)) (node (node (lf 3959840795) (lf 7231817313704694988822) (lf 3959840795) (lf 3959840795)) (lf 9150697582724241866934) (lf 954865386523361338) (lf 1144046255204073562)))) (node (node (node (node (lf 1122313) (lf 945844441561317384) (lf 1122313) (lf 1122313)) (node (lf 12685107381) (lf 8560235088593331830806) (lf 12685107381) (lf 12685107381)) (lf 139654890217658) (lf 7822104113566684741648)) (node (node (lf 1252047979033116695) (lf 1107974029354909722) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1810629) (lf 115454224416818) (lf 1810629) (lf 1810629)) (lf 3326229) (lf 774704903854850076)) (node (node (lf 160531650773029) (lf 1125974681820708872) (lf 160531650773029) (lf 160531650773029)) (lf 2072797) (lf 3539273) (lf 9372026940224896368670)) (node (node (lf 3557187621) (lf 84667093172238) (lf 3557187621) (lf 3557187621)) (lf 16846332147) (lf 810737553325326360) (lf 8855337975369133785142))) (node (node (node (lf 900812294115631236) (lf 945844441829752844) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 17114325179) (lf 1125984577425653786) (lf 17114325179) (lf 17114325179)) (lf 115457138711704186634616894) (lf 9297933711458680799248)) (node (node (lf 1269787) (lf 141298384650278) (lf 1269787) (lf 1269787)) (lf 133055135768722) (lf 3178789) (lf 837755298638151708)) (node (node (lf 22542605918217) (lf 945832893064790028) (lf 22542605918217) (lf 22542605918217)) (lf 2900034) (lf 3539297) (lf 9371783751342576058408)) (node (node (lf 105015642742935) (lf 91264163037198) (lf 105015642742935) (lf 105015642742935)) (lf 136905641074869) (lf 810737553727979550) (lf 9150548933142830039098))) (node (node (node (lf 10537246853) (lf 141301337702414) (lf 10537246853) (lf 10537246853)) (node (lf 2105529) (lf 134148203626532) (lf 2105529) (lf 2105529)) (lf 3187075) (lf 7379409281792660979736)) (node (node (lf 102265051635858) (lf 141300398080068) (lf 102265051635858) (lf 102265051635858)) (lf 65426915254355) (lf 3309867) (lf 6862963501421172195358)) (node (node (lf 163831125229612) (lf 9224065668171392303116) (lf 163831125229612) (lf 163831125229612)) (lf 1892519) (lf 3277173) (lf 837764094731173932)) (node (node (lf 12416639129) (lf 115454224416782) (lf 12416639129) (lf 12416639129)) (lf 1684415537923153974) (lf 1144008871808360492) (lf 9298276015816687157320))) (node (node (node (lf 792721505079361672) (lf 1157552657650221078) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 125908377182341) (lf 1126034055449444388) (lf 125908377182341) (lf 125908377182341)) (lf 3383707) (lf 9372080980121890029592)) (node (node (lf 86441664369572614550765582) (lf 1157562557281550418) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 5973286937) (lf 3473729) (lf 7822257243650597011486)) (node (node (lf 11142112670088899641358) (lf 8560235083095773691916) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 8389533741) (lf 3391869) (lf 8855401021365870575662)) (node (node (lf 94905178124558541550665754) (lf 9224065673668950442006) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 66528440393833) (lf 1135009371618508858) (lf 9372081028500401651824)))) (node (node (node (node (lf 1188989886728962057) (lf 1098966828892192776) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12685058205) (lf 882790193923653658) (lf 12685058205) (lf 12685058205)) (lf 8389615733) (lf 7379400270195359711248)) (node (node (lf 100615985504407) (lf 17247387684) (lf 100615985504407) (lf 100615985504407)) (node (lf 14765555852) (lf 1108000964973576242) (lf 14765555852) (lf 14765555852)) (lf 3408153) (lf 6862999529118679597084)) (node (node (lf 30239724216359) (lf 882780298453483528) (lf 30239724216359) (lf 30239724216359)) (lf 6376087583) (lf 3293523) (lf 8855220874082240544808)) (node (node (lf 12617973941) (lf 1125984577425457166) (lf 12617973941) (lf 12617973941)) (lf 16846315731) (lf 734173611149213724) (lf 8855401025763917086774))) (node (node (node (lf 1812045835) (lf 141297310679054) (lf 1812045835) (lf 1812045835)) (node (lf 516153) (lf 945840589646643226) (lf 516153) (lf 516153)) (lf 17114783935) (lf 7822320286348798918672)) (node (node (lf 50029725442059) (lf 1157552658723962918) (lf 50029725442059) (lf 50029725442059)) (lf 64327135158341) (lf 3309861) (lf 9371783744745506291740)) (node (node (lf 57727649128457) (lf 675616913275142156) (lf 57727649128457) (lf 57727649128457)) (lf 1990887) (lf 3260771) (lf 9371846801737359360040)) (node (node (lf 1107989974287310998) (lf 1125991174495322126) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 134705544077493) (lf 1080953531370700830) (lf 1116994970223067194))) (node (node (node (lf 17043571204107) (lf 725164212468531222) (lf 17043571204107) (lf 17043571204107)) (node (lf 9445588753034933305504) (lf 1098986069003108388) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 3252619) (lf 9297870665461944008728)) (node (node (lf 85837127663781805736280076) (lf 1157562556342026308) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 65426780905495) (lf 3162419) (lf 783713202621235230)) (node (node (lf 1417261) (lf 945832893064970252) (lf 1417261) (lf 1417261)) (lf 66528037642281) (lf 3252619) (lf 9371909854331165917228)) (node (node (lf 16711622825) (lf 1044950569250865166) (lf 16711622825) (lf 16711622825)) (lf 140204444672183) (lf 954862087988478004) (lf 9298239993616737894484))) (node (node (node (lf 3557007385) (lf 1125988427595989014) (lf 3557007385) (lf 3557007385)) (node (lf 179226167271490) (lf 882796791127900198) (lf 179226167271490) (lf 179226167271490)) (lf 3244301) (lf 7379409283991684235292)) (node (node (lf 104464343359638) (lf 1157562558757945448) (lf 104464343359638) (lf 104464343359638)) (lf 67626341195803) (lf 3178821) (lf 9150422816960100646942)) (node (node (lf 3288719377) (lf 747680004065902606) (lf 3288719377) (lf 3288719377)) (lf 2089201) (lf 3539325) (lf 9372026949020989390894)) (node (node (lf 1126004373065261210) (lf 1098960780235407382) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 136905775554793) (lf 116559172026452) (lf 137449759055994))))) (node (node (node (node (node (lf 1335429) (lf 88519813136392) (lf 1335429) (lf 1335429)) (node (lf 4094124061) (lf 1044917583901769750) (lf 4094124061) (lf 4094124061)) (lf 69827377979483) (lf 138549404860506)) (node (node (lf 151738242203676) (lf 882794047985975322) (lf 151738242203676) (lf 151738242203676)) (node (lf 57729259970569) (lf 1125991174495584294) (lf 57729259970569) (lf 57729259970569)) (lf 3440913) (lf 9150296715071022415900)) (node (node (lf 270353) (lf 74769206722568) (lf 270353) (lf 270353)) (lf 6241869909) (lf 3342661) (lf 963857187716382750)) (node (node (lf 16174686377) (lf 1044917583901540366) (lf 16174686377) (lf 16174686377)) (lf 139654084739246) (lf 3473791) (lf 9372026952319524274228))) (node (node (node (lf 110512261111941) (lf 725164211797442572) (lf 110512261111941) (lf 110512261111941)) (node (lf 4228341791) (lf 1125984577425539098) (lf 4228341791) (lf 4228341791)) (lf 114852675792889672658288700) (lf 7895918111459421437968)) (node (node (lf 963870386017198226) (lf 115459526115364) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1522263958689046594) (lf 1107993268392083524) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 3244315) (lf 6863008536317934354460)) (node (node (lf 100617059377319) (lf 675616911396028428) (lf 100617059377319) (lf 100617059377319)) (lf 778321) (lf 3391835) (lf 7896026211044618059816)) (node (node (lf 134153036562613) (lf 115454224138254) (lf 134153036562613) (lf 134153036562613)) (lf 68727329169461) (lf 837759151358033948) (lf 9372080996614564446262))) (node (node (node (lf 1155085) (lf 141298384551950) (lf 1155085) (lf 1155085)) (node (lf 1564833) (lf 9224317877447106904090) (lf 1564833) (lf 1564833)) (lf 1056889) (lf 5829873772398985314328)) (node (node (lf 50031738707979) (lf 17247551538) (lf 50031738707979) (lf 50031738707979)) (lf 134704470319301) (lf 3309863) (lf 1134992876326567964)) (node (node (lf 8560118009301034123400) (lf 6125012663782550487052) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15638241477) (lf 3342701) (lf 9298239969427482083368)) (node (node (lf 8120639543) (lf 137447141163022) (lf 8120639543) (lf 8120639543)) (lf 9298276040562678857908) (lf 837764099630121004) (lf 9372062984415078187066))) (node (node (node (lf 44531361898509) (lf 141297310908438) (lf 44531361898509) (lf 44531361898509)) (node (lf 178125716103234) (lf 135247849635876) (lf 178125716103234) (lf 178125716103234)) (lf 3326211) (lf 7822230218754297856024)) (node (node (lf 34636696870935) (lf 134151224066118) (lf 34636696870935) (lf 34636696870935)) (lf 135254360342678) (lf 3326259) (lf 8855247890182446678046)) (node (node (lf 12617908397) (lf 1044912086343630860) (lf 12617908397) (lf 12617908397)) (lf 136905372803241) (lf 3473785) (lf 7896026214343152943150)) (node (node (lf 4228341787) (lf 1126034055449444366) (lf 4228341787) (lf 4228341787)) (lf 9372063017957968363734) (lf 1144013272338382900) (lf 9150666042126304673878)))) (node (node (node (node (lf 13221568645) (lf 1157532865501102088) (lf 13221568645) (lf 13221568645)) (node (lf 4094009373) (lf 945838390623387670) (lf 4094009373) (lf 4094009373)) (lf 1702429936701104186) (lf 1144052852273938499)) (node (node (lf 47832447000599) (lf 1157540563290570778) (lf 47832447000599) (lf 47832447000599)) (node (lf 13490487432) (lf 1044942872669356082) (lf 13490487432) (lf 13490487432)) (lf 3178773) (lf 7379454319987958022172)) (node (node (lf 1319057) (lf 945830694041534472) (lf 1319057) (lf 1319057)) (lf 6241820701) (lf 3342663) (lf 1144001175227154462)) (node (node (lf 168229171789875) (lf 747682203089190926) (lf 168229171789875) (lf 168229171789875)) (lf 13577380161131920359472) (lf 116559171977283) (lf 837769592289312822))) (node (node (node (lf 110512261243017) (lf 88520081686540) (lf 110512261243017) (lf 110512261243017)) (node (lf 8523341871) (lf 84667093368858) (lf 8523341871) (lf 8523341871)) (lf 2089087) (lf 6862963493724590800912)) (node (node (lf 84628054252200188107210760) (lf 141303753916452) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 133055269994707) (lf 1098993765584617542) (lf 133055269994707) (lf 133055269994707)) (lf 3490077) (lf 7379535384781250838556)) (node (node (lf 1035927981531652258) (lf 76969169502220) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 2105565) (lf 3440993) (lf 837761895707918376)) (node (node (lf 65424633258007) (lf 137447141048334) (lf 65424633258007) (lf 65424633258007)) (lf 139104664576181) (lf 1134996726765027356) (lf 9150485882748046737466))) (node (node (node (lf 1206988891270258698) (lf 141300398063630) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1548449) (lf 107756703334436) (lf 1548449) (lf 1548449)) (lf 2105593) (lf 702645110793535512)) (node (node (lf 837756402579759250) (lf 141303753916466) (lf 837756402579759250) (lf 837756402579759250)) (lf 134155184283844) (lf 3195179) (lf 6346436652957855711262)) (node (node (lf 3959791627) (lf 7748326142271943819276) (lf 3959791627) (lf 3959791627)) (lf 16577798375) (lf 3506545) (lf 9372080988917983051816)) (node (node (lf 8120639529) (lf 1098986069003108366) (lf 8120639529) (lf 8120639529)) (lf 66528440148023) (lf 94568939470892) (lf 1117002666804461640))) (node (node (node (lf 82209907429036952849055752) (lf 141297311072278) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 125908377215173) (lf 1126015363751493668) (lf 125908377215173) (lf 125908377215173)) (lf 3482023) (lf 7896107267041817853976)) (node (node (lf 52228882882575) (lf 1044950573076250706) (lf 52228882882575) (lf 52228882882575)) (lf 8120901717) (lf 3350935) (lf 819741999640264734)) (node (node (lf 103365905588364) (lf 882782497476739084) (lf 103365905588364) (lf 103365905588364)) (lf 9150666052579048063144) (lf 3219847) (lf 9371783754641110941742)) (node (node (lf 8254873651) (lf 693636810684973078) (lf 8254873651) (lf 8254873651)) (lf 9372063017957162926262) (lf 963872585778118714) (lf 1144052852273938522)))) (node (node (node (node (lf 22541666230281) (lf 1157540562082611208) (lf 22541666230281) (lf 22541666230281)) (node (lf 12685107357) (lf 9002956946363166375958) (lf 12685107357) (lf 12685107357)) (lf 138555311407290) (lf 7895891089861657165840)) (node (node (lf 87421443301523) (lf 1157560354500165658) (lf 87421443301523) (lf 87421443301523)) (node (lf 1613965) (lf 134148203790386) (lf 1613965) (lf 1613965)) (lf 3211543) (lf 6862972507520915324956)) (node (node (lf 160532187643941) (lf 882780298319003656) (lf 160532187643941) (lf 160532187643941)) (lf 1810589) (lf 3162451) (lf 9298275992726942973982)) (node (node (lf 64324987412517) (lf 945840589646282766) (lf 64324987412517) (lf 64324987412517)) (lf 16443662547) (lf 837759151089598488) (lf 9150485880549023481910))) (node (node (node (lf 900812294652502148) (lf 1107974028415385612) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 17114325175) (lf 882790194058133530) (lf 17114325175) (lf 17114325175)) (lf 14093889002893577273406) (lf 7379508356586416799760)) (node (node (lf 17044376608779) (lf 882796797234806822) (lf 17044376608779) (lf 17044376608779)) (lf 133055269986450) (lf 3195173) (lf 8855274910680699322396)) (node (node (lf 57727112241189) (lf 1098955282677088268) (lf 57727112241189) (lf 57727112241189)) (lf 1892581) (lf 3162467) (lf 7896107275837910876200)) (node (node (lf 135801968320663) (lf 945847186716147726) (lf 135801968320663) (lf 135801968320663)) (lf 139104664461525) (lf 837759151492251678) (lf 9298122885732774887482))) (node (node (node (lf 11610988677) (lf 141302814277646) (lf 11610988677) (lf 11610988677)) (node (lf 1450145) (lf 107756837699620) (lf 1450145) (lf 1450145)) (lf 3195139) (lf 711652310048292888)) (node (node (lf 102265185853586) (lf 1044942876494856260) (lf 102265185853586) (lf 102265185853586)) (lf 65426781003847) (lf 3326251) (lf 774706003366477854)) (node (node (lf 163830319906826) (lf 76969169682444) (lf 163830319906826) (lf 163830319906826)) (lf 16577781927) (lf 3309941) (lf 963864884297777196)) (node (node (lf 16711622839) (lf 127550328717326) (lf 16711622839) (lf 16711622839)) (lf 1684412239320891446) (lf 819754099167117364) (lf 9372062992111659581512))) (node (node (node (lf 10403111059) (lf 1098966829831716886) (lf 10403111059) (lf 10403111059)) (node (lf 1026937276696404100) (lf 882796790993535014) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 3178761) (lf 6346391615862070296604)) (node (node (lf 87971601793174) (lf 1157559260223012968) (lf 87971601793174) (lf 87971601793174)) (lf 8120901657) (lf 3506497) (lf 7896044219945569435678)) (node (node (lf 11879702695) (lf 9002956940865608237068) (lf 11879702695) (lf 11879702695)) (lf 24428544044) (lf 3416479) (lf 9150548926545760272430)) (node (node (lf 104466222637210) (lf 82466727821334) (lf 104466222637210) (lf 104466222637210)) (lf 113643749955258445950812216) (lf 1135009369000796218) (lf 9372081032898448162936)))) (node (node (node (node (lf 92918464454789) (lf 1157559253780561928) (lf 92918464454789) (lf 92918464454789)) (node (lf 12684992669) (lf 84667093254170) (lf 12684992669) (lf 12684992669)) (lf 68727732084797) (lf 7822122127965194256400)) (node (node (lf 118208171548823) (lf 107762944606244) (lf 118208171548823) (lf 118208171548823)) (node (lf 7583965257) (lf 1099005860212703282) (lf 7583965257) (lf 7583965257)) (lf 3424537) (lf 7379508363183486566428)) (node (node (lf 1324087980348211239) (lf 7748515291257270468616) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 8523604055) (lf 3359063) (lf 9150368779262130241576)) (node (node (lf 134153036562613) (lf 91262015537166) (lf 134153036562613) (lf 134153036562613)) (lf 2007157) (lf 711654507528044572) (lf 9150548930943806783542))) (node (node (node (lf 106507) (lf 88521021014030) (lf 106507) (lf 106507)) (node (lf 516145) (lf 1044919782925189146) (lf 516145) (lf 516145)) (lf 1153061709118619838) (lf 900799096351686672)) (node (node (lf 50031738724379) (lf 1157560355305472038) (lf 50031738724379) (lf 50031738724379)) (lf 5704933445) (lf 3326245) (lf 900805693421453340)) (node (node (lf 89464347826477860678565896) (lf 7231799293808627335180) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1892515) (lf 3309923) (lf 8855401018067335692328)) (node (node (lf 9076653869361651826838) (lf 107756703334414) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9298276040563618513108) (lf 1134996726899245086) (lf 1135009369000984634))) (node (node (node (lf 25840603766799) (lf 88520752660502) (lf 25840603766799) (lf 25840603766799)) (node (lf 565315) (lf 1107993268392067108) (lf 565315) (lf 565315)) (lf 3260675) (lf 7379454317788934766616)) (node (node (lf 990895282853224602) (lf 115459526115398) (lf 990895282853224602) (lf 990895282853224602)) (lf 103367511432038939215151126) (lf 3195187) (lf 6862999530218191224862)) (node (node (lf 3020201997) (lf 1098955282677268492) (lf 3020201997) (lf 3020201997)) (lf 62129453998121) (lf 3375481) (lf 9372026947921477763116)) (node (node (lf 16711622809) (lf 1098993765584617486) (lf 16711622809) (lf 16711622809)) (lf 136905775308983) (lf 963869287243235380) (lf 9372026969911710318676))) (node (node (node (lf 5704491033) (lf 88521021095962) (lf 5704491033) (lf 5704491033)) (node (lf 1646665) (lf 945847186716409894) (lf 1646665) (lf 1646665)) (lf 3326221) (lf 7822131141761518780444)) (node (node (lf 1318945) (lf 1157562559563251828) (lf 1318945) (lf 1318945)) (lf 67626072694811) (lf 3195205) (lf 9297996769550045495326)) (node (node (lf 3288670225) (lf 82466727706638) (lf 3288670225) (lf 3288670225)) (lf 17114734767) (lf 3359103) (lf 9372062977818008420398)) (node (node (lf 137451571470490) (lf 1107967979624366102) (lf 137451571470490) (lf 137451571470490)) (lf 1153058410315284664) (lf 1135023665269669972) (lf 725156514947497992))))))
set_option maxRecDepth 524288 in
private def p17339 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfda051c13d0896114404b8673089e028c1ab83e907260e6c24ec44b08a20cbc12a825103420b3427540a381461d4a235c07d0d95028e228844b0c16028c00581fb84a209540ce8787012e19cc03e80550d95028e225844f08a21fcc12d824903f60f3c3f480a305ce01ec07c41fb8896114404b867303f601dc03d887b05ce236a0fdc25b049207ec07c40cb865e096c12880cb01bd07ee044813d0236112c22784510fe6025c33981d105ee11343fa8441065e096c12882490d4a037c1cf86cb07ee0c44109855f0ac211d423584e90aea06cc2138225080a07ec3e2413d88a2112c305844f0fe61df424f800b00ee04f438a80a101461d4c3f483eb079e225c46784d10a3624040f887c4827b113422584510fea094424f877d0c16002c03b832f04b6037c3658213012e19cc352839f0112113c3f981d105ee0414220825904aa0924255846b093a13cc2b080af07f60fdc00a83590792051c0dd87490ea604f446a44ab889a112c22887f504a2127c3be860b001601dc197825b01be1b2c1098311012e19cc08280470956037405d87ec8d4b112c228832f04b60954128807900ee068416680df0d4a1f7a46dc08f0fd11df604b825904aa00340088143051e2d42275c7df01021e1a24fc49f0896114404b867304b6095412480fd0e2a022c0dc8752893f218c228844b04b2092441e817b02e61df204dc451163d026624f8565090d025e46c8b6108a2112c22787f3012e236c04d809900ee1c5436587e90ea60fac1e788970172146c3e244738ad606cc23984ea96c32d4c228844b0c16002a5acc58109d12d4e12d8255001a02ca46dc32f04b6094446c807701bd236612d82550161207e40f828311b523561158242901f2d4c40788d5050a236239ec45108961cf41ad8b588e7b1144225873d0fa52d7e2c084b087b30f6426f855b8ade156a5aec44f089a112c1c983e707d20f0416881a903260a9c576818c96b7113c226833b06820f025a9c80f050e2d4a5acc3610e91006e3a7835b00351cf61ae873c96af0b941f34b55889e113422587f7079e1faa5a9c28311c92d46228844f06e2112c3f986730e921f4c1b0801b8036206a571c8cf15c622fa5a7c451089e096412a8143051e0d441b64b4d84aa09440ce4b4b9656045a5a4c451089e0d440a0836e891b11cc2464ac395860cd25a3c44f089a0cbc1e083c3072e0b2a03ac25b04b200b403a4b458ace0fea5a1c4fd04d514de29b833488df11bc2a54b41873e069a59fc25904a2002c409c00d02dd0dce228844f06de00bc1b6437186e60cdc1b8480f9026203c140881a878f0fec14485670a9a14421e1c3c706720f0a352c08100fe1a9259ec00d00152cee12c825502891e9603c800a8ea7112c22887a5089a1e9c3a98b3984b209440b34b3780ee002a3a9c3750ea52cd656885089667060c151806e96631584597c5770ae92cb628384bf02312cae25e85058a521412466c8cd032a22b2594c47309492c2e5858560964f099c27ec33509fa2c962b685368a37094412484d103f5117e001851b0a92117a580c011001a0a4a23bc56d08ed13262648b0104f52ba60d58ae8964701ec0054b218336046258fc44b070d0336066800a963b042c06f47a9865a10d42bf852a8f171e2c04887a896370e541a14b1984da0a3a1c8c45107212c5e279824295730cd455c815687df2c5c12143eb87d60cf41f7453188e614d2236c46d0ac511c6238853106592c5e278857f8b0215fa24bc56f092d129e2ae84a69143228444f825c962b0d1c13b4b1386d6100a414c82b10520972588c26d059122c645888b304b92c3e1cc8342833f086c0cf44d38a92134a586c3530685120e2ae848287e310ec1a983f08873110c21c4b0b8aee12aa27ac449071e090c2a5854d09e915c62ae85708a3f160428f4b09899a150e2b685428987130c09045398a720cd21f6c35307d91cce197800b001e1cc6006829c8e5b114422787330e5a0d6c398450d8a5214323f3cadd0981135e228844f0fcd11a623484d6960f118c26a4b0588d21322581c4c904fa2c06234850e8a170e64208445988b20984285827c8557098c15544818ade1202574cae902491346124844d089609442684aff82422bf62868529098d2bee1a6836c88c3138c2308af988be000a57bc00f00151e86228844f06be0d843d047e786be0d843f342ab84fa0aac57ac50b0ade1462268c1f7082912e6135845589fa1154229c45300051176268811508ba12e225fc469097d0aa613182a895e72b74266451795a2145a578c25504a20682565c00315960462247c56d091d1476294851c95df152428d44c3866a130c2b7853895db147429484e495ab0cd456a819095d700440054ae98986116426f819095cf03640434ae5956a137a571c1ab10f52b860d681908a7b14f419a4adf89ba2b762b684b495b72b6456a833495b3065c0c7447b8ada11ea56bc199066a063c56ac53d15a71524271477f957605621e8c3d10efd116e22d800295a315b427e4acf824a115e22b84c288cb0cd429f846388ca118c0014acd80062b2e25a856d08a52b2606c804e958f01140ad4ac584fa142c22bc45908ae000a561c539158315bc2854abf866a2ae40ad4abd8aba134229dc53b06692aee19a8ab989a2157429d4ab7899e2ad62b784c295670a7c0c0835f071d) (ReplayFast.packedGroup 6 0x2d12028c05101121134225844f0fee1f641798097053e0054220810503a202bc25184a50a6613ec2b4851507f60a2403ac26500d7006c226844b089e1fdc197825504a2069c1678789074a1f82028c44b089a236433a87d9002a0144226844b089e1fdc0e8801b012e1104197825504a2069c3c4819b078e0994040802480a3112c22688d90cea092412d80fd0e321f6400a801b115a218442280ef02021134225844f0fee0bcc04b835b053e006c220832f03a202343f582e907920fe42b185670aca15342978511065a0a241618265004b0b3c3f040218a66122a00fc183054601aa00dc05106b2006c1cf844d0896113c3fb84510882096c197825504a2092405180151692008401280e10d9a040c00f867503a20bdc1fd85630ad215942998487094602bc04480cb00ea0dbc1a782e9037e19ca065c103002a025c226844b04b2094432281830546032a00fc44d08960cbc12d805101460084145801f0036113c306825501620dcc19e813d077d009602880a3004200541ac844d0896025c2208047004a19d40158645020e060c151806f091614cc0a4c54f071d009602380a3002a01441ac839f089a112c22787f7012e110408281d105ee0fec2b18565090e00945998644804b1134225844f0fee0bdc0e880a3002a04141cf805106b211041fd85690a66128c05780890042006c228825b049200b407e836f0e320d3c046802385d21faa010c01b00a2113c2288afa803f028c00a805106b20e7c226844b089e1fdc306809708a2110412d832f04a2001400680e10d9a040c01087d906e20a7c1798023003e19d432281d103060fec2b18565090e01bc0258b3f0ec50086226844b04a20cbc12d800d01c21b34081801500a20d641cf844f0fee025c2208259004a008433a864503a20bdc0c182a307f6158c2b28487019701bc025816f0ec5028e00d825504a2032c051413d8f4a0b2a065c0cb04da1134225825b04aa02cc33a813d065e09443f0807f0d9a037c03b8272827b032c226844b04b609540598675051e07ec172844f089604f40a4839307cd0526226844b04aa09240a440cb889e0954028801b08a209641b8836d06a2050a028c44d0896113c3fb860d012e096c197825504a20ef406f80e107d602cc33a80cb0fb20d6c40d8019015a191443a8051166d032e226844b089e096c1f58251065e0ef407080df003618341498b0103f6002c06580770e3215d41c9826d077d0fae128832f04b60ef407080df016a0e7c226844b089e1fdc306844104aa003400580cd00f6032c03b87c90e321fbc0588575044e040418e86750792074417b83f70abe160425880f1011a0faa1dec44d08960ef45a6878887d70b943f543bd889a112c366801b073e113c3fb80970882096c12a819303962d1c132807d0cea02cc00a83c7077a1f621e3c29f06b60bcc1e343bd80362d1c226844f04da0f0a00dc44d0896006c59c8762829306f4339401b8896113428d83bd0f120d14345801b07d60d24306825b065e09440a486bd0d4b2c8c06f4149889a112c22787f704b209540a482930e9e1cf435246bd8d160d1400d815d00b6113422586cd0a360ef43c4844f0fee025c35e87d906b622ac089807d0e9e00a433a46bd868a1134225844f0fee025c016851b0e9e0ef41ae87890d4b044c455468b869213aa00dc44d0896113c3fb809704b209545808b53001a1f6433a81490035146e1288255089a113c28d44ab82c222aa1f5c349089a113c197825504a20b2c28d413d889e113422582e5027a1e9c1f584aa8ce712ac3d3460b87260d141a783428aeb1134225844f0fee095412482e7037a1fac3a983cf012221ea279c341001509ce227844d04aa0944279800b04e6146e0ce83c289e70954128819d16b513ae197829c83f70d240fd44ab889a112c5aa84ab0fd513a62bd84af8a6612ba268c393068512ae047887a893f09cc14e449d86920d0a1e0c3c10d921af4062868a87830f0438080bb0f8111d6136829c88d711ac0f981ed11a111ae44d81ef11090f8604b844f08961f1c1ae8734878302fc05c870e858f07cc0ac41b9917a23e40d688ca827b095412481b906ae06f2050c2130622109c59883f6812f025c228844b04b20954128824902de1d7c0508161105102862258451012e094412c816f02c61d7a04bc44b08a2025c3398b4d0f0e11ac163813d089611440508715012e19cc082860b065e096c12880df016a03341e087c50ae6089c23a87ed09620c7407843c1889a112c22887f5089e1fcc5a687870746083409e860b088203343e287ed0612102c21342c7889a112c228844f169a1e1c09e80a10e2a025c339860b04aa0924044808d01161fa43a981bd07c201f436582c7001601ec24e849f06920f02163c32f04b6094406f41fb889e11341638397077d04f6225845103f5028e0ce8b468143025c228844b0c1611343fa844f0fe6096412a82510492028c09e81bd0142002c0068011033a1e1c1d188cd168e0d14580814916a104f62258451012e182c22687f5089e1fcc12a8251027a002c575800d033a1e1c1d1828f0fa62d444078b4f068a207c474449f889e1134197849d05960f0a09ec44b08a2092412d80a3027a06dc07c80b50792113c3f980970ce6074417b8105008e11343fa8441019601ec365849d0622084c1cf80dd1616)) (q (ReplayFast.packedGroup 6 0x98413e40f5820203d2038c10f00e1007e083801e8137008c04d419f83b2067a039c10f00e503f608480fc81f3042407c40b3821a02ca058c10d016104a60888128825704440954403889a10b2200c44f080504b6088812c825f044409743ff889e10021f5c44f07fd03de08480f681f7042407d43e1889610fa1e7c44d08550dc60c8828902b10d86121832d0a6213e219fc4f104850b0e12184fb09f10a4e0c8815b0513134c27142738b021362137c29702dd06e656084b6836f0fa40db8b568303216416e883c8293003459b413d889a112c28540cb9582137a04bc529090901ae16e827c80a709bc146402984c2098c470402386aa008c1ac8b3b06aa00a4011c2590492008c0bd8255069a0d4c02988bd07d623940dc81bb027e0b4403540298052014e12c8249004605ec1a988bf119e12241498173120207bc161402982920f24124825503760d6412c802302f604f42448293030211ac19f80d701aa032c0148053012e09cc144837100720f3c1e688b910120a14220418180460d641e48293091205241248255037609640bd844f07c2032c13982890e5a0f3c1e6836106be1eba0a4c3c9049209540dd813d067a1144227844d0896094403c807b030207dc209846b02911106227844d0faa101c3e743cf82e6230a1b9c44d089610421b8c451089e1134144811d035a0f343a587450882101c468413d86aa0d4c09e4273889e0dc209ec24904aa06ec1718023067a1134225825902f61224209813d039e0f3c0b9806b058607bc467413d88960cf422680230912104c12c824902f60d3412a81bb05c60dcc1f5848b1676092412a81bb027a09cc0c08077019509ce228844f04e5122e227844b08d61ee43da878d01de0f344804489867a11342258251049210440fc41cf91da073c48043cf879e22fa1b9c34d00d623ac45f848911f10dc61b883730e3e0d6c38d448984c2114422787750eee09f41ae8afe88831d0c1ad8738879f22e416b88ba827b113c09e83ce87d705cc45e43d19582133a029c25b04b2014c03841cf85ae23d209ec44f039e135c09e427984c209e21e7c1cf0f9a0d7439b43c782320ef619a8b25096904fe130813e81df113422580ef01461ee420387b6876f15b425a8114875b0cbc24f40ef889a112c07787b286e311442278370839f11440e7438f85b20b32011c0230527112c19e844d08210606149886315c606bc45a4097812e06021b0c09708a2113c06f84090e5a1f0c1b087ac81bf1144227844d01bd073e39f84d70f95025e227844b012e1cf40e7835f0fad0dce1ae835f0ee50dc63bd871d06c21dc219fc33d056d0bce0d48ad4859b098456242c3889a112c14fc76f0eda101c3b5428988a2113c14487a10f2a0d743cb429395c606b40d8886680470d541a9834d10ae008c429428988a2113c394872b06b61c92011c261108e216442d8451089e0954128824903f2212c0dd81ad03de1e443c9875306ba0d6c1e5802284e71e74393835d0f3d073e227844b0e7a1d320dfc1ab15a901ae227844b00d606fc1e683cb0ecd06fe225844f00d61d4c1e787788303095412481bb03721d4a0a4c7910f260d74391413f9606049209ec35b0e8103be3f184090fc903862a0833481bf1fc43a383610fa1032e19f828d15ee0a42051c40d0816006a046c173157101d61d683b7068501ae3b483d10eed01460d681ef024a2adc0aa402f81fa035a016c449071d00a6086809f01f9009e22681db07660ffa012c10b01c1008e264812280371134225825b04aa008c00d80b300d5006e226844b004e1b3401182970896113412d8255016619d400d832f0049009e226844b0c1a009c02a800a804f113422580270fb2096412d802300e61914002801b089a112c306825b065e095412880b301be19d459b807b00320b3417287ef102e1f8415287ea804f008c147801100361134225860d04b60cbc12a82510166037c33a800b00f60b340d087e101021e22011c44d0896113c3fb860d012e096c197825104920054011835b06ba1f643a78051005e00b401386750c8a04140e882f7054601d403784890a9a1284057808901fa1c6404687eb05ca1a9400d844d08960954128802880eb011c04b844b089a113c3fb802306b61f641ae874f005e01ae33a801b089a112c12d832f04aa09440708029834e1b3403e8788804700a40288023051601d4225844d00d619140838015014614cc245806f008e13aa051c02900460a2c03a8051012e11040a4406b8052008c145844d0896096c12c8071005619d4226844b00360cbc029806a80eb006c226844b012e096c197825905461914038802b00a619d4035c6cd004b01fc01240238052014404b844d0896110412d8259051a008c1c782a30c8a0a5c03840238052006c47b8051002a1134225844f0fee0954128854b0aa2153427d84cb004619d4017874f039e04fc0d3819b0f11008e25085670ff62394226844b089e1fdc22081d105ee0fe405783c905ba02240114051812e1134225818103061d3c01686448053005400d844d0896113c3fb809708821f6414f82f300a219d403588f700ea0a2428985330a9e0e3c55981830e9e00a4322406b889611340288675089e1fdc3ec82f3012e0a7c00d84510882095412883710052069c32287890306072c1a6838f06da152c1a3854d00d6) (ReplayFast.packedGroup 6 0xcba02ac8dd11da098402a88ff066a141414082c504d10156476826106be0cd4282805503f619d41d288dc80ab094412c81670e4623b413083350a3a038424c88d111ea113c22581cf036e015417189010eb20f343ae43a58036113c22683970e4e0efa0e7c8f5036e073a1afc44f08a2008c00d836f026223b413080e1097e0cbe459872302290156227844d020201540c642c984be1192149c32304621ea213ac2bd093d09760cc809a84b71a04045864c84ab01ec06841fd8cee1b5c05f86d4827304e409041b78036008c227844d072610da0c0c161022905ee0d5818c81fb11a40ac40f9959a1492077c16108b9037e3df80b90d8d0336236841281470af4134409b8a7a2b4c0c640738a0a09a200dcb39003500be1af81148037033400d84510896008c1c38853008605c4131853b157a055c0b088a48037008c228844b070e0334017833902f6037c00d809b05ae01ca04dc0cd04c6014e22c8538803700bc19c817b01be0b8c0b8801b019a014c16b88590086055c55e86c90199014e2258171019a098c19c844d0eba10443ab84070136216a00dc02308a2112c1c3844d00a6113c3b0801b019a098c017833902e205ec06f82e30eb60f2c04d885880a7014c0118451089612ac1a3834501460e1a06fc023089e112c0db40a382e20cbc01782c9019a098c19c844d0896096412a82510492058445688a1057a211402184110fb6028c39140538672008c228844b00a60e1c0bd871f052e0d6414680df02c219ca06fc01b0046113c226844b0faa0d7439d812707d203bc3cc4053804611442258387089a113c22887f106b20ce40bd80f9024e037c3a3828d00a60d243ee8af10f0a044c1d288ac81f3113422784510fe2006c011844b07d21e8c077c3cd00e50336017844b0046114442a838702e200a404d81611151026e0218ab880e70584457405583260ae41e1403784c21192017c037065e0ce403d82b504e20a7413a833b04b6092407e802f01a20154066403784ea0dcc19c802308a2113c225803707d206a42358073086a05c404d4097812e018204dc04301360a4c433409b8086056c267848100c20394149888480e700dc227802308960ce41f481a9013621040b880450526212a01bc373049209440fe827501f20ce4197825904aa0ba415b82af000a09c40de846b01622c74167829d068a0a340b3805b006e20f4047878b0cea03bc0c08852806f0ba412480f904b209541288073006e04c41d6825d10de21ac430828102c214fa1d6c24904a207f4047878b01ca19d4445889705ba03ba047c6f70dda023c329427580f20cec005825104920dcc0fc807906760cbc12a82750e560eb43998b1900aa2d4c06a82cf033a11ac1a2880f0f021abc03e866a8e570ce415a4275867209d415a472982ce016a393c2b904d11c960f78ad487af06bc1eb472384b20954128824902c222c238fc16102c620aa38ec00d164514c629883788e3706b409f4715960e1912366c19b022d1a96352818e8d9704dc08a87e702411b26131853a82f70964124817a87a70fd41e94373873a0dca35ec4fd04d1028e0518abe854f2cbc1534437877e0ae421b406580760192352caed0551115e22b81228d1700fc231467591da237414088fc8ce7096412a8251049222ac45082811149191601f81568b030a04284452d966a09e2284c2790a5a14222bbc281164d15d6426884f066513661ce807b05690bce0b884d8829705c40a582f28adf0b5c0ec425d90ea21cc12e456d835204b22b2c17103520a4a179c2f3025d158e0d881228ac30b4415c82b28abb0b4415c82ae8aab06bc0c84553911e223412e454d872a0eec20b454b835a06322a4c9bf050624222a2c2d702090fbe1f784308a430a2c2904541959a045210cc4190822086420141d783ae0faa29fc2671656045229ac1ed15c114ce14082668a63150c29b452f873a0ada296cad104cd14ae22a82668a530b040804527872a0d141a14097812e135223fc47f0a0d149609a81148a43003c58a451b82e6049228ac1970319144e0b981568a23058408c450b835204c409644fb87ea0ea227ccaf5020113de23184e5031913c60cc818c89df1584597842689db10ac26e44eb857e29720c3c1870721139e15f826a89c704ec08a44d9835204ba26bc1310229134e0ca84b488bb04bc0968171026211740ab44cb872a10a420b406580ca116c21f804c8993118c25e84d5094912de0cb84b5831a12c656f8118894b04540ab813102e204aa24ec3950939128e0ca8aca87af14e42ad83d6894311c42c4449f8202145c135402f80f600ba050c445014110de1318b5c886b008c58f43fb889e2c4a135c25f04d50fe622383fa8207111c1fc40dd82060372219c443086910c6221843687ef110c218427b888610ca134c25f04d1099e12f8266820f111c1fb410584c209ea037c10700dd02be08280ae884f1114213400389de000a24cc4ef09cd12562778498892713bc24a447f89de11fa248c5290925122e2b28520891315dc29344858aee13b223ec5810a4911e62a4855488cf152424844418aba151221fc55d08f910b62b78478885715b42a943358a7e0cd2196c5350659104e297832c854f14b4196427d8a560cb2121c4f70485000e23380028203098c15340f1820203c2079c10101e501b6083806c83b3))) (q (q (ReplayFast.packedGroup 6 0xa0adc09702b5112e1ce8437827a006a21ac25f168510b622c8518881f042c086866100fe1a4a124c03f1049062e087810b049e095c3944143807e010c411411385ae0b6443c40cf8662010c2ba40c195fa09e205bc88905062012052c19500e712c40c7405d8506004a00ec41d0a61004e087810902160cc40868005081e004c006801d0c3a184c312807f00fa18f431b82cf076a0eec1cf86410c86074417b82130622034431f80bb01ba221c402887f095a1144236813b07f1015e1098426803b103c002805d00e60434084805d0caa042c325840f0026029405b8005003a034443f401d821a042402e86550216192c2078013014a02dc0068005003a0344402401d821a0174085864b0026094c12780cf04d213fc283842d09260074042811300ae198a052c005001a0294086810b0c961664060808304910306129824f021a0302052c10d0b32203444f80a503c2118c272845308ee00740988135027622dc46b8351025a06a446281950315033e04180c1833a1992052c10d02121954085864b019e19ac05c888680e7043408486550216192c06886710176221a02ec013001a103c002807301822034056886900ba02940ca88c4814b043408480a50352094c12788c5033a176c27b405d800a0424060840f002600340398253049e0cc4462819d032a1b8402e85748183004c002800d018201fc13485070286005c12f835f100103060028013001a050c00b807304a6042c12780c1101505b612f852a828701cc12981090216093c12b810d08a219f4347814302da049c05286a901160674085869f032a21920b6c10b021219f40398253049e1a6402f8849018306740ca869e80e7094c084810b04ae043440380ad002e217c05280730cfa1a3c0a1812701821a62039c10d0212201c056885f014a005c129825700fa01cc39086e10286049c3b280c180be210a039c253049e0672009c40f04a6043c084810b049e095c123883108ba004c312867d092a113a009c45d081e20c412f800504a6043c084810b049e095c123801303c21204067861d104e125406084cf08a5004e22e840f1062043c08580130c3a05b403f882f095601cc272401388ba103c4188253049e095c1238437092a10d44168013089606a408f84cf098110d622e8495081e20c4129810f049e095c123810d089a1ffc01c882908a210d4093844a889b1174207883104be11340b6850908d6139228bc4610321133e26788288a1312ac41744cf95a22b741348081022d12ae03e818a892b043c0868131002e00e43ff445d821a042c22e864a89030014084810b03c202e4067882682db004c002810f021204340d480a5104a12040988039025a1ffc1ab883705d220cc16e816d002e19ba240c40f1062094c1278257048e20a4228845c88d7118c02e882288a301fc03e80548027043c08684510072103c009445d821a042432a80050216034433880bb104d114641680050212043422881a9014a20940d5882e88a304c40878109021a11443098655086e103c4188253049e095c1238829023e131c260850515ba09a4041811688a304c4207883104a6093c12b8247089f01fc03e80551051113600a8253021e042c12b810d0c3a192c00b868f086a112c093814288970434085864b021219f400280a50d52022c41244358216042433e810f086a1872207c00504a6043c084810b04ae043400780110ffe103c30e867d0c9602b400b88250d1e02940a18127086b10dc34c440f801e00443ff84350262103a21ac00f00221ffc0028253021e04241278257021a10d4056807d104a02940ce86370dc21c840a181270eca10de02f8822886b004421b440f8022103c21a8437848e095c129824f105204340ce882f032a199221ac253021e093c03e8017033a18da207c253049e043432f807d033a1c821fdc28705022042126c91f12460a04490416d8c4e022c30b416982d209340b6418583060a8c016409983a20bdc057809900d903d602f822d01e9051e0e98185024e051a1f3c1d1020d0f9615e81010a2e09a21e6c357161d06d60da812e87970b6408043c38926141a1d7c2830a11061e1aa8186875b10541d2c419072a100a153c2a7084d009618b802486e7107420743638506099a1afc04300050aae16c82aa812b02540ec84950a1d0cce1a9843b07cd061e1c38187025509661a6852683bb07741fd41c3844a070c58b409d813a02c20e5c1cb0746041a128c23707ca0f82110c221079d08061c883cf06c607fe2938402834b0ebc1a141a387322c3209ec3130569006e00d8332805307fc12282008047069412581a28037006c0148263027a14e4560802310a615bc42c40238052098c00d853b157a11442258023070e05c422682508053006c1b9802308a2113422580290a762af41c3817110aa0946021815b03c21052014c01b06e600a2124c45504d1006e124801b03de11442258023070e05c4463884b04c2010c29d8abd02ae058444e424988a2112c011838702e2092429d8abd02aa056c0b0804310890926128825902ce092413088a502c207e42e4432f81be1c320fdc0bb0d75073e01d8462836f14742ab4055969609a200dc01b11da09840708469004611442258297107200fc0b1815702e20e1a00dc8ed04c2038425f801b00aa23f200dc01b00461144227836f0262) (ReplayFast.packedGroup 6 0x11c425081d78766100a013c1090172043c314820704a6009c1ff81d709421c341ac839f084e15e42378184840b094c12383dd07fe11640eb41e783ce08120ddc253048e06ea102c01f0172043c0848629040a05f40c186dd07021c22104c4270e19081600f80b9021208243728439021e18a407f806d040e090c01080190e06041c384824f0662081420183bb00fe1c12104c01f00fa10e2102c01f01720424085824f04ae1c340e5c37502ce07f2083c25706d20e4200cc0190542023e06c806e80db042422484470e120d9c385401f8872042c1278331003e1b1c201806d07660ec435180810d8101b6198824f0216007c363840302121a0c113843904ae1b1404783910d86041c036820509561a52036c10b021e1884151818305ee0744223839f01fe0b0c19f82430ad62d7c139802107f20f9c1ad835d0d7e072c085810f0c42042434180eb00da078e00a82908397042c2d680e10216043c310818302121a0c58281cb070a1a6a0e5c0f500be158c0ba41078216007c3638331049e0e941e7408f82160cc412783cf080616ac12c4033848e182c22c401f8212042c3418227021e188421c841b041200cc36281d105ee023c20a801f06b2041c0be81830d360dfc361410785ee0744222810b04a603fc12782c30ad60fe41cf83a303421a8a00fc1d1088a042c087862101fe095c1c886c303060a8c1618243004213d4085825707221b0c1ad86bf0afa043c31082a305ee11142d681090d0601a407f8107084e0cb41d083a301d6038400f849315cd041e085830d0d8209b4146408f888a042c087862102121a0c03480ff04ae091c04783e107820c8c083835907221b0c0c183ee820f0424085868306461114087862101fe041c361818305460b0c1b0856b08460fe2083c10902161a0c1918445021e188407f84310b160b0c0be83810d35023e222810b021e1884034810901fe0f2404783590206157c2b5857f058605f40c1869b0d860dfc13d83c0811f0f2403484450216043c31080ff04ae0e4447d86c303060d741ba82c30d221a542b5810703960e7c0cf86a280670824222841b0212042c3418227021e188421c806904a603fc12b808f082a0f04019839107fe100436183c9073e060c13d85830b162cbc161842703920c3435183b50d8100ce034810b021e18840f186c306ea1a5401988210032005c35f836b0d2100ce0878331021a00cc1b5828b0e6200c2019c10f049e095c08688130065078e085810f0c4204341b383650d22033601c80171041023e20d8253048e023c1f083eb072a105a047c10902161a0c21c8069021a0f741ed86ad0152022c21d887c80d3091c202829f07c203341ee83db00d207cc084810d01520cc41278405079e043c07f810b04ae1be431d87bf0d6a19b43d9878f088a0c44109809105da0c840e2822b083a21dc1fe83910f76060c151836080d3101412383e107920cc412783cf021203fc08682f905fe0bf40f1832f03f6111403480bb095a023c37b82ed0826122c16f4069888a042408780ff021619ec30d86a70d66022c0e2822b05da0b7c291851f08422ca419f827d00d202ba0f1c10902160902066c29f0662093c20283cf0212042c0f180cd0483031405f840b0d110336202824707c20f24087810b09d6090406684ad0176186c151841f86fa1ada066c32f05ee0744198824f080a0f3c0fd844505fa0be408780ff0216095c066847106b215a41c88107083e0d8426780bb0c36060c35b44cf821e042431181830df50906198824f080a0f3c0fd832f048e0f841e484cf048113ae084810b0dfa02ec35c41fb8212042c0fd44cf821e042c25680bb045a186c34b82a306fe1ada256c10f0212188c151837d0df50cbe084810b021a192405d8652848308f412082fd05f203fc17b84710ad212b20f1c405048e0a7c1f083c90662093c1e7810f021203fc12b810d065e0e4428481e30df218ec3df866d0f7a1eec222821303a20bdc0c184cf091a0b0c07481eb81b2007a0f1c10f021203fc0f181eb087202e4385870d0c5213ac3844509821e03fc085810d0d6a1b1c36286210c9e1b0c0f181eb09d711140e882f703060b0c267c56b095b1074083432f880a091c14f83e107920d640f9832e894302e4188870c88730424085810d0cae02e432740cd888e074417b80cd02050cbe087810d0c7619b43de81d105ee040c2b3846f030a0df43dd429f8662093c20283cf021e042408583c1065e12b431d8439030605f43dd8381053d10e608586b50662093c20283cf0f7e0c4410981090df20c8c118810d0cda043c31d844301fe095c25082c30b1615ac21c83c9099e1eec1c8835909d61ef41b287ab05420bd41b044eb8662093c20283cf0f7e043433682f7083a0fe2267c0ff05861544086866d021e18ec12982a3030a0d841ac82f707fe1ef2250c1090df20c8c118810d0cda043c31d844304a603fc0e681c503a20724397878f0f7a1e0c1b387bb0546133c1ff845107920f7c3d884390f660bac25044cf86b20dac01687ab0a9e0bd4238436784ae0d9c1c8432f8212042c2068409065d12b6084810b080e07ee0fd86fe8957093c12b8166892b0b5c2944481810609aa23bc2c109d511ae0af811488bb010c289445984b20f8202cc059004911460ed83b50801113e020800280e70584039444d808a)) (q (ReplayFast.packedGroup 6 0x19e4040867e8043042c084859f08c9007e1dc81a480330054034810f021203fc085824f0662095c197801f0cf6188c2db802d004213ac0e88019064e0a8c15086fb0de60df41c0820107821b6c0fd822f02fa084c1f74019802a0cbc01084eb05ee00b4084810b003e19ec185810f0c4601a407f802707820c6c238832d0b1212340198431047e006403686f3002e041c3684033802a0cbc01084eb05ee03fc084810b003e19ec185802d004e0f0418d84710a9e15ec2c4810f0c4601a412783310df60614054843107ee0f3c11d83f5084e07ea013c02d002a0cbc01084eb05ee0424085801f0cf60c2c07f8027065a1234087862306fa133c01980190de6078c036c48d011d009e00a81090216007c2db824f0662095c18c86f706fa1bec1c18027079e072c0fd40278876093c19882e305d20e7403c8417004e0ad2019c359003e042400a832f004213ac17b81d1021619ec18585b700d2036c0fd821301d60e7c1d1808b0dbd00860168109003e16dc00a810b019a0084036831906361bdc0fe83c0805b042400f85b70216093c19882570892110c22286fb07821bfc1c8803308050086084801f021619ec00a832f05e20bd437a86f301be008422880988043030c26781090df60334087862306b20dac368801700de00842a7802c81bf0cc402384748187095c06140cd8212043c311825705460a8437d86f301870d941c8406d802a0424085801f0cf60c2c07f84710af60054084810b003e19ec185832f00d201b41cf808b013301f436f408b84a6093c0d3406d8212042c33d824f0662015c37f8403076201fc37a401f821e042c00a80bb0c36022c35b82a30306042403683c10886007c18e832f00d2094c07f824f066210c42c3858908de00b41ac80a9079e07ec184847105ee13ac04c84008153093c19883ac81330e7c2c18b2f0b1203fc0858309084e11c410682f10d3a0ed4358408b8212042c03683c10886007c08780150176186c2d3831d065e01a412b810d07220d6406d843103f610542c2858b08da022c275836706ca0334346408b821e042c30d80ff03a20bdc1fc8425058605f41c0869680db042c00a80bb083e007c08580150176169c197806904a60424123810d070a01b4275820503fa1a9c054808b10fa10ec0f3406d821e042c05d861b0d2e017c1518183089216a4061831d065e03fc17b806d08e209f426d854f16be05d401680f506ba022c22b406d8706042c2d3824f06620c2418386bb0d62009e03a8402803f043c08580150176186c2d485a701860cbc0348109047e08c407480e7045a08ac1e086970d4e0dfc10286b709d60a8c04c801708c61a342638127023e230421d81ba802b0424085801f0df200543dd8027046208b41e0837f0ed5009e085801f0d6a042437c85f104ae00543dd839101b6037c109810d0cda009c3de81d100da043c31d806901fe0df41e083230862162c161817d07021daa075c4ef07f1036e1278331079e09642014015821a007c33680270f7a0bdc0e8806d02161ad4087863b02121be407f824f0662095c0c182a301da037c201801501b6083c0b38754802b17c4086866d021e18ec08486f9021608c407480e7045a08ac1e080990ed61e3c0198015002e051c39740db81d60a8c0c180db06c103ae0c180ea81db060c0e8821302de03ae07680eb048600840f5416f84260c44151818305ee07441b0832d01d212340f5402780da007c2f8810d0cda042c35a810f0c76042437c806904a603fc127833103ae009c0e681c503921cbc3c7878306ce08143dd83c105460c8c0b7840307d6077406f83c90f560c4417a829282df0434336810b0d6a042437c80ff073e0ed41d987b101be0c3c17882a680db007c2f881090df201a4085824f0662095c2248443088a1ff43dd83c101be0e441bd81fe804f007c10581d7004e0434336810b0d6a043c31d81090df201a412980ff049e0cc412b8243162e00840bf8b2f0f560824397801700fe1ec403684030802037c1b287bb05460dd40378755008e05ba104c01f0416075c01380690411082e2f881090df2042c118822b078208143c741d78216007c35a81090df2093c198820b04261e0c0eb80de84130434336810b0d6a043c31d81090df203fc1218b17165e05fc3d581dd00da01fc3d8417f80420062036c39f0762037c1888426804f043c31d817f03061cbc1b387ba803f01a4087810901fe042c21c801f0172081c31485bb004e0c94195832905e20bb417a82f70e0a1c1c381870b00da07f41e0820904520b0c0bf81830da6041c3844229821207340e486d30dca0ed40ee420984a604242c5857d08660f241f5839f076208220fec253048e0f6c0f3c3ff08b20faa036c1090b76042c11282290dde08141e040278212007c05c85bb021e18a4103843900d2094c07f810b049e009c369801702fe073403683c106fa1c2422482a303ce089437782050e160d740fe806f00fa121c372846d16820fe20fec1090216093c12b8047009605bc0fe41e7839a05fc00b82430042023a036c439039a043c08480b90c5205fc00b820701fe110c11482c3048603642c5802100de0c9c21840278212007c05c85bb021e18a421c806901fe042c127833100da079c11e81c503a20724377870b0dca0d9c38482a3040a0f0401383c907be1c1c18f84330b12) (ReplayFast.packedGroup 6 0x1ca029c1fd00a507fe0ca80ea83fb09840fdc04308c907ae130833483d306540f3c3370201078e0ca8510824704dc09141d3825e074c09541dd8a1a067a0ecc1ed02b1075e09685650255048e0d5812283ab09ac1af850683a3143c0ec41cd839a286a083c2bd032e041a0e6c07713ed014e029885101bd072e143813b0a7d00be19a853b0a6e14142208add005e099a0e4c195057e041a0e1c52d06c505fe0d783d880a7014c14c83490aea014c0e182610aee09841a2800506762774591817f1331070e13083490386268c4df819502e9070e13084fd09cd06ee56e8032837305840ca8261078d06de0cc808480a70a5c029884d01bd06ce0b084d2817b01144c9408788c6021c05e82a883070a0c15e8182834f2b0c0cf41a583360b1404283c304d500be0178376833f0b640ec418d85b210b41e5405f88aa017a0c2c45f0795060e1348b3505b204120bfc44d01c105f6085810f00b505ee12f86bc82eb14dc56e851082df06e413c411d86720cdc08e405585060152062cb2d04d5014e02980c5086905ae02281ed0efd045e141816c81d307b403940c5818a03a4093825f013606a408b4167842e2c720adc43b0821051e230818e828b07540584117866e04b409883bd022d049e0cd81951389047e27683aa823b10ec1f44101897a13940808116820f09ac28384bf0a210406098856d0319031616289aa80a7014c21a82c513b1014e0628435057e0ae419c8101058a277c02982d105ba0acc03c898880a7097c0294101858a279207fc50504d501d61f9807481eb065c0bd409d813a0382076c161035612da075c1ef00e5031606280eb018710ec06140eb84be03ac4e289ab13ce038425f846902c207bc12f811502aa047439240eb858a10d2062c25f0672267c4dc89b1018a26f40f78ada81d30b144e240e7857e10d2061c3390185037e14c801a81b706dc1d440cd85b2127a063c1f105fe1a92062c43b01870a6410c40b788c6058425e8b20815f010c0ad40a98406070a04ec261000501ae130806a80af0c4402b409983aa0272047c1630c8902061cc83f080eb0e641994059843e0162037c23907c101b60ef80b080d30c541104067857a151416b84f880bf0a1c1344033832a045a016c0af03662d6424d402186ae0d0a00cc53b157a117200ac1090216034c00a8069049e095c0b38033008e008400a81090216034c00c810f0c5e18cc30c831d005a0c2c10380dd080a12a423e83028067042408580d3002a008412b824f02d6209c0b1810f0c5e18cc0168619021a1844129807d00fe18b4318854d034100b6087824f06620f3c44c840b0c690086084810b01a600540348257049e059c084810b01a6005400c802d104e00fc01980210b921dfa019c02d104e174401f883f00be1c52016c10f0216011c14b805b001a009e44380b700270a3c00940218212042c0698015107e0054084810b01a6209c01f8019063a017c033815709aa133428e854306f2102c084810b01a622643fc825301fe093c12b824708360c2420b8303072a0e741cc847d1126154c44a827d05760b54080401f85ae1c6a00cc0150212042c069801f004e00cc00c8331049e100c016802100d3058443f40218876094c1ff80211122094c084824f04ae21fc0b386d906b60d74367814506aa127429f8886804304241278257004100b6127810904ae036c010c87f02ce05842d94019804200641038033085e009c00f81090216034c00a87f904a603fc1278257048e043421d8895082e0cf419c839d072a154c1f5889304c600b444883f5071a0e2c385865b061614e42ad83d507a608940e2831905da0d82016c89307120424086836d011600b432d807d0dd100b6084810d005a197403e86ea805b042419883a307422c4437140198066009c00f83890212042c069801504a610ec44a802d0dfe105c1ba833d06720e5436a83eb11261bf41d183f500321b7a016c027006610ec08485b7003e008400a810b01a6094c06d889107fe1bf41ad86f300d200b44134069852e0a32016c109021e188c025802c806702a4013c1090216034c00a8899004e007c1ba824f04ae00cc20581670dad00ce0848027003e0dd4016c24f04ae059c36a40278212042c069801511320cc412783cf003e00843fc870d0dfe0c2c20682070e32009c0f48109021e18ac0c185c101fe090c25780dd009614c2013c10d021219742df81c503a21bc41028716803f0054084810b01a6093c198801f079e2264013802d0e1a1bfc206837d0e3100b612b81090662093c00f83cf002a042c0698899004e0e44123841d112600cc37c85b7080e00b438040338212091c20584090b761c3c016c60b07c1009e37d870908161c4a00fc0a900420054084824f06620434013837d0cb216f43898383003e100a013c43b0212042c06982530836105c1ca83eb11260df4013401f803e01f4373402784a604241278711074606843734021802a042408580d304ae167433d868300421a141c880db0d12102c44c837d082900860858109049e0cc40108689079e02a41c18331049e100c0858109021a191c2ce802680430e24084810b0d0619ec069801504a6106c2058375113219dc20a843b082e225419e8339072a0fac449868707460fd433c80199122067c1b74015802a006406280bf018e0082013c01f00ea)))) (q (q (q (ReplayFast.packedGroup 6 0x2ad40a8812484f70d3c5874279943e01dc4fd427386a61342094c131025100861c9802084db01141634269881e1d42126c19d03b60efa0ebc009163505060a081d6829f12fc24c8119029e063a063c199018d09060cb80ea8477289403b89fe84630ab41a14229862a0a72029c0e108d2014a0ecc39d068501c60d58ace805f00d40178071041a0afc114823100ee07645174231845200d40178071041a0afc0ec8a02845300d4038822900ee287a114c035005e27ea106c20d00ee01e451e420d93de01ec5074071806a01c40178a0300f2039c54a41d583322992038c1d500e601e410682bf00e1087e26e842b09f501c612f8070841b00d453041d5805e00d403989fa832307840c840c9835613da017c0c9005e039c01a825f14c201ec50f8a51008a07b40d585168297270c03d8990819303240ea802f133e00bc01a8a5100f600bc01a825f0296287a064c1d5008601ec017825f006a287c52881ed01ca113c231845b0a0e139425380c9031d079e584837683ab039c01a802f14c102360b08156805f00bc046804501ff0b14102408d811a039c01a8a2f00f62a52046c08d005d02160568084811b03b4043819701ce00d407f808d145103fe0cb803500f629fc046c1e7058a03fa017c08d005e00d44e0408d811a00be039802f006a0d1452080e7068a00d403d8aae805f00bc01a8a3f01ce00d403d8aac82eb0af40ea408d82c2097c01a833702ea010c0468a78840b097c25c41e983de06420eec3f505b60f5a0eac25f03a9076607f8290837307b4031414b95760cdc029c1ed00a6052c563417582c2097c02184c8805f097c0b0802e82d704dc2a04159850e01ec03c89ea81d3288403d8a6a816f27e403b8a1c813701ec03b8a0c806f038404d84bf006d029651c807913d9021e0b081ed00a60a2456c4053808a076201bc50b006500d601b808700f600d4029803f008a2512043c035010e014c01b803f12b901360b18158807b09840018204806b014c043803d009a09e401a826102e9013601a803d00a609840cb804d00f601e40e6819701d224e2026c035032e00f4043805304c207340cb894100ee03a44a74035807a021c029803504f200fc0af804d00f601e44f58a09068a0d2406c8a07140214cc23f804e809b014c043803d006a09e413e8287009a057c01f85330a0210fc564404d95360d1454c4035807a014c026803500f601e4134828d02be07b4052404d807a021c026815f016e01ec03c8195023212f425d850515a6063c0f68533051502de0af8195023212f425d850515a6063c0f6853304f601dc136404d807a014c130804d00f601e40b58938809b014c043803d04c2250403b816b129d00f6043805304c2013401e8175013a011405b41758336073201ec04d010e014c130833702ea090401f81b908c612f426a846b026204dc0f4807b007a0d240ee8a7a83d30984043804d02ea014c12081b9007e118c25e846b026e04c426a833704e6023c1a4817102562a220bac26103d200fc0af81cd04c2116c21f80030a0e05d20f4c04d010e014c130809d12d211341a2820512cd05d6240804e809b01340cb8174839b00fc126404d80a6098401a807b009a048c13082910476254c1a4894a809b01341308123807e057c251404d806a01ec029804d041a0a04263821f024607a2026c29104c2118c0228953068a08c201ac08700a6098401a822b009900d60438261039a00fc23184bd006a0d1411441cd810e014c0e6820d052312f40f1428d93e60d244f6428b93e60d144f84287940a01dc518427d95360d24546427b942e0d1450a427992ca01e449e403d84c228b401e80d908b6059421f804e84e7021c54641b983720d241a3827900f628cc1398a9e84f306e41a38a9883732a3403d8a2d151e00f41a2845315222b740dc4273833609ca0ddc123026e06ec2604273807a09360b28aca809b25dc1a48970806b09842298ad108b610fc132800502ca05b41b1804d022a09fc01a824c84db290c1a28a44839b25dc1a28974813b252403d8964810f02740d3808700a609844ab803f039a058c06c853708f6013a04ec0e7010e014c04e826102c20ef4590409d84c2090401f809c84d3250c1a4893e84870a5410c424192c60d244b4423f826e11aa0d3c261034d08ae01f846483bb04ac0b8808e83730594590418584c20612066c03f006d021e06680870372098401f838f047e008c115834703b908ae52e89f908ee066403b8a1d03da2b9c0c7848f09b9077601f838f00a609840b4834b048201dc115803f144607b40ee424193fa08ae0cc82c102c608aa11fc03f069227e40b180770a76287455e81d883bb058c3bf40cd810e00fc13082bf0971021e0dc805304c203344ac834912be0cd40ee893b00ee25141608199010d03360298261057e033449d8077128a01c602284b8806301c4018423d8076000a11dc04508c508e656e81e283d307a44a3423184c21a2c4a8422f85820f2a043c51d09220984043422b84e21d4207ac0f515ca048a0aec15d02b108a60f18a6c844313940c7421f808a05b2106c2810a1a09e2064c4810191053e0a78002841712fc0f1420983da06640c7420788c607a2031c17315d100d60988063006905d61308174840b0a04287827880c3120c030416b82c205aa100ca3b03da2a4a039c1ed032a) (ReplayFast.packedGroup 6 0x914125805714ea0b045374057801616942ee8341080e179c02b80b10166026404f852108020b6a048c47714b20b14536407d801617642d285e500ba0d0400485e101aa105c05f840b144d017603e819500fa0c5402e407d801605842e1829902d101be2e580830b4101760cd800b0682002419d8313027a0f1454d8161052a006c54881690465015e03f8594809300240fc400b86820cec189831500460efc0ed80df00ba058c00480b501a6035402e8341027a0c54189833b00460efc182800b0b5e17fc2fa8607041e02fc06e804900ae12a417d82a5081a2d7c302860d07b60b9c1f0806f0112088c07885be801702d4069831300fa002c2f685fd017e102c02b407d801202d406980d50b4e0a640674057801202d406980d500fa0172005c05d04220d0418a83130676008c1df81db060a002c02b819d048a032420584090b76182411380b907c203741ed83dd0952180c2f58b5f0642024407840c986820c54189833b00460efc0ed800b00ae0674122805d042202d406983050be216dc203831d017617e406e83e109520f241ed83dd0a3e17bc2f482a501220bac16f4057801202d406980d506820c54189833b00460efc0ed819d048a03ea005c05d0422002405a80d301aa0d0418a83130676008c1df81db073e0c1402b85730af611f425780dd00fe0674122800b0be202e407d85ba8017002400380bf0176002c10e806d013e17bc18c82a5060101761a08009027a02d4011839f062a017418983050ba616842e785cb042603fc06480d30b8e02fc20580dd09d2015a069c00901a503fe18a834106260cec01183bf03b6037e15d84ca8193064c00480c90b8e034e10a81f88193173c2d0858d001204440f080bf0816035402b8a351456291c2b981e5054a00fc5af85cd019227d403f8593013e16cc18e80f0819f033c4b681ed12a9033e0f981ef129102d61a0831506260cec01183bf03b6079a03ec161144d0176011831504360c4c1a0833b0499016e00480350685013e0d481e88093291c0f78a3080230044161404780220b1a01cc0110559006e00880de802f0044225401380360046008829705fe004c01c826108c61354023801680430d24010404780720132009c013016a013c131803908c61354084810b0026034c0f0804d002f20cc009801705ee20d4131803904de0424085810d05b20b9423184e501a620bc0f081850322063c041825a8073004414b8142804f0e741574015801e0a2a009c24f048e07dc00a401180260bf40084013804e004412a80b50026039c027858111dd009e013826f0022095417280b50026005c129810b0662091c08680e70072013c1658047037a0b7447981af0d5619a403f879a808f004400980e704aa00140c5883506620b2c01c84ab04a6042c127860b05ea0684478826901fe0b1402486a0804f01f4008c027002612ac12f826f06620a74023823d059e05f4002801105da016c02e84b905720afc1628815019e207202dc0050026097c13788111146016c25c82b9057e237c067c3970566182c1744027808a009c01f8826804f01142558047059e009c0be405b8026005c056805d034a239a009c0cf06620a74009801503c2043c084810b08b62af4089888701a200140ae805a8227116c55e801503c2005c42680e502ba005c084810d02fa003444f880d015a0584328404f91be09544444039851e231200bc26f04d60924137826b104a20ec00b886904be013c032880300720be2027c26f04d6051a00bc26f04d6209417c815f04de09ac412810b002e217406c804f087e116c0b685a2802f09bc00b887706920954089827305fb002403e411384de21c4131800310da044c0e842f984de217a167c00d031509ae1378297008e062c17c886c847b001c0be414782c62092045c4d5011d01f6084810b01a1005e00b839f0115005e17e826f028e21a41cf8331021a0b3c03e826b0956141c25f823d104a05f4006885f1006066c36680170ccd08f6137814710d220ec12f823c85fb09bc0a382c510d10be6137882510d2003402e8802828f09bc17e826f10ca0be4137886d04c2051a17fc1e100290be6137883b00760be217ec19910c901f6087810b021a18e430f807d0c290be614b8824828f00540f08146822709bc08982dd10e1004e130825f052e234a008c0470022004a147c0e7119109be00a81090216093c123826f03ed0176147805c85ef093c123801504aa07da02ac2bd00a9064623184e50322005217ac195114d0bc60b984c285bb0b6416e88f284ff117455b851a84df01dc06842558212042c12a425782e61b2a0b6c24f04ae09ba01cc25f021e04340b6845304fe2b7426b803882b70e640ad42ed87f6206414188e2820711cc08142db87da0f82116c4890605002e2cb800a843b16dc00541e7843a0672079c22d01e5031e16080c6836b05e40da415783ce055a16ac39705690b1e19e843685870c4c00d4233857e172a0fcc02903f208cc06842bb842a0672156c29500350aa60b086ca854f0c5c14e42a384be0542150c26108c5029608883cc80430444010409b8136029214fc1110e390a4e0b9804300e10a461aa812a851b0d440888526851704440054289942601dc5204287942201dc51f4281808a118429a412995ba06a4094811484fb141c15e826a82a306ac29c846515aa)) (q (ReplayFast.packedGroup 6 0x1ec07b8a0b139228dc07285b9001a167c06c80ec801b0c5c0b3400b86a20502003c4f3056d0016002800d01460ac2000c03904be098402e80470002001c1c4837702ae151c0b88469139211741488a7c800f098401c825f00162aa402e89c9000e0d4c1aa8aa714fa05cc0288a8a800f00e412f82611392098c550800b15520164217838702e2004c003831700522a2c06f80d103de038c05740598072016412f826104c62a840058aa904a20174023806907c20d4c1708a0b025a018a034c25f04c2000421e8aa7151607bc1b881af035a282c06b8a7c80b3002c02e85d500d2183c01c825f04c609845548aa1083a2a941cb80590b62004430082b500fe008c03c859b00da0efa02ec03904be098402e40478072011a059c1630191011e12f826100162aa40008a8b03de011c1b8805d82c2295a023c25f04c2017450580e904c62a8403c8047035202ca074c25f04c204c453e80e90242131455e808f01db006c4b740e984be09840b989c880bb002c12f826115520174031ca7d04c2097c545825f04c2018c4e440c780f6011a02ec0c706ae044412f826104c62a841cd80df00b9031e04482e88053097c18a80c7005217ec2fb84070be5037e01182308167295c00080ee809705cc154400b81d2012c1ce800b062a1042005c04b073a03a40058218809709841318a6104c2098c06f897300162abc0748a9501660784025841481d310ec171843b002e01e4174400b8016004426c825f04c6098401c8aa08017002c011801700160d24076400b81d20e54065834307c6002c17140ed84be098c1308aa08017032c1ca834301d200e400883e3085e097c13082d101ba01e451b8aa71516282c0f6800a81d3006c01c8395082210a414e40df84be098c13082971541036e2618537029a0eda063c20103e607bc516406383de018a05ec043017902d60218045131902a64df817314ed028e189829c8133057c01f84bf08d21292043c07b002d01d616b81d080d7097c0a740578196068a020c283014500d61d48225038e040a019c03300720d3452d403381ce00cc1a680e880670d3412f8a5306aa0d4c525828114e100be0f0806a804700d40178023008227ec03c8a6104f20d245328a51018e29a405c8263068e298c19b803300a62922019c263013209740198a66808300d40118a51006a00bc011804114c20d24532834714c6037c533805703320b0406d80b514d1015e0178023006a0d240d48a6501720b0427880b509ca1374534851d0856015a020c023005e00d41a48a6501120d1c19b807b143e010452480a903da08242708abd0ae22b1c0b881d3025e061c0de842f08760dcc534404180f600d40118a1f03722692019c1a901b5008e0178035006605841a48a970046066c1e385c5052e05a2019c0750066010407a8197006a058404383c704c6083203ac0330082021c0178347006a0a1c0768041805e0d241a38035156200cc0178349006a01cc0dd8288806701040194057858214a41d482d100e901060f18add02c2134c0d4811f000214da019c195005e0d241a3803515062a041058559006629fc03d807900e6015a019c2c109f60eac542841b083a056c543402f805e01e408780ff028500be017810901f6043a017c10f021604740868263005e00d452b8113037600cc020813c806704dc019411d805e00d453e40db8582020408e82d107e6036c2944143805e00d4505410b821e00d40178aa114ae044c0218263040d00ce566803281f703ec07f810a827b00bc01a8a0b00ee28da08fc33701dd044e01a802f1391043e01780351515042e1a2802f006a282c5528077010e28da07fc02f01fe042c0d581a9005e00d419b8a7d01de010c4e4410d805e00d4550410b8366042601780ff806a295a042caf908ce021207dc02f006a2a8a078c93502be269a05ac1ef083a02d203ec39900f900b60e2802c81bf098c0ee40a986aa02a204cc2c10131017e12f805e81bb0e7415a406f80f601ba06bc355036902c60b080b081a70b041628a8c8197001c00940c982c2257204fc225013d02fe50c81ad140902ee11684b2817306540ea40b5823e063a059c19702ca12c456c40b182c624aa046c043011902a60bc8187046e04ba050c39d069a0d0a04fc203031202a424281f48133066410f854a80d701ac0658554804b035c0688217004902460cb815f0969020e142816f09c501f621d824280df0ce402ec0110569015e4f78a1f147e28bc0dd8a2880970c54009404982c2012a015c16102c6256a005c17f0aa9001e1898315000e0174005834106760f1418b8049005601bc02b8091053605a202bc00906820ad2015c00b00120d0419d83c500ba00ac024816312be04f414d8090809301741a0800b06760f14015804902c60a644af404980160d0419d83c500ba00ac2c78111149a00644d5402b85320c5c024802b02d2058c2e54049800e0e9c04185ae8057001c02e819912ad001e18a8317062601f402484050016001c00485a50bba0d0419d83c50bca01742f082b501220a6c13b81690b8601fc2ca802b01a216d405d804b82c62512015c05d0016044404c802b0bae07040ef85e307420bbc0508a4d035a2952015c05d001602c4059809f0056177c2c882a500962572024c00b001217741a0833b078a179402e80290bc20ad402480d10122) (ReplayFast.packedGroup 6 0x270a003c001000e0024043800d003e272c01280cb004f011c4c24025926a00fc078401f8002001c004800d02e6023411c84cc801b021c5468151138625941a3810302be2a740a6827f019606c405f4009829e000400481490049001e0008265000e007c043800d004e160401d8935130a27740d580e90122277a01dc08702e6010c03880ef1281009e000801f001a021c4ea808701de25ca006c265010e003200fc007029e0004004801f004b027c494401f82e6010c03880ef12710026004801f004a052c494803f02d500960218057013a05aa00fc94f00ae265a004ca2f132a03bc4a640078002001c0048077002e160400f8027004a047449a4027823a25d2012c04300ee005c13280d701d204744bc810f12ed007e132800d82a22594074815f1536034c0cd80c48013053c000800d001201e400b40098012265a006c089029e00040ac8049002e00644cb400784ca00040038077002e02cc14e831701aa03440f080e313aa05cc021809702a50026077894e800f053c0c38089029e00040ac8017147900060038001001a009414b803b1346293c0b9801f01fe297c4fc80e1122e00240138a5a8077000401d803d054601444bd403d800200ec00389a113ee010c1c7403b801a0094003800101c20ebc06080df120d001e00080c101be2692000c00d004a053c01d8297080a046c0008007007a047c16c81ab0556063407f8095063a0c1c0b980bb01e500f64df8a010152067c1e8808c800f160400382a300a2261c08380a30302059a003c149034e25fa000c29701c200f402581350002001a025c149121500f61d78581007a0144488810701ca244a01ec3af0292242201dc00d052e00ec01e8a8b141605840d584d2807b058c1518149130500ee0068025052e00f4025803d01c200ec09a8111028e275a01ec0e1052e00f44e4805d123900f60728163020e057201dc051121900960068297004a053c0738a1c804b003414b814f01ce02f40b48992801b01840068025022624ac0b98957003e03e44b04025801a053c01d8025007e003403082cd05a20b5c01e80d7135900f60308059098e000c006851b035200f201dc00d029e2634006814f02e6251401d80610542022a030c00d02fe2692012c92b12ae010c0b9806100e2038c01280e7016d03a607480d8801b044c07a800d01f6001c02180470002249c09a80cb120503ee0a4892e81f303ec03e400d8226003407c80070086072449840ff83560b6409f40f9925e258c021858100060b344b3827d05ae05ba07ac14f0226052449440d78452056a04fc15f007e03bc02c84bd047e266407281391335015e01f805909aa131c0af840502e6044428d81530266027c076400d829e015c06b800d01ea00ac00c893281eb00ac07c80cb007e03bc4c181ab01ea12dc4eb80e513b1032e03b80ca81f300fc07780f9121903be01f815f021605cc26384d5024a054c0c480ee81af00ac091405780ae055c07389c901fe282a02bc14f01ce28dc03b89c900c2038c012400d929a265402b800d032e28fc0728a4080c3010c0b9806101ad061e0ca805781da2532013c057004e030a01ec1870102297c01e8a70830f020452f80e504fa29ca0c2c1eb030314342b740338066016a0bfc02b003105f64d3895d02e6042c0454179873a016c00b41679312009c4c5411f823e059c4c0416f92d6009c4b440f181e203e4487416d840a1574166416980b205a20b5c52f05a20b320b4c4d502cf05cc046404b9392012c551415d82c205720b1c1610245057600c89d8824700644e0407f832e01fa08ac1230229055e0738a8a82a32a644b2800d138503a619e834f0452105c208823501d1053e0228006829b017448d414982c20062087c1ad032e043a0a3c161039502e605c80ee802707bc09e80128287066c03f414180b2040209ec2f3021904e60cb80ee80530654014409f8312220c440809e826f065407740fb869203ea091c4bf018103f60b080fd018104860ca81ef00b2088208fc4690181036e0578add0301000600080da823b00040914113800208aa07cc00101f1044600082f0810b0004042410f800213da086c001157d032e0658af6821700040e74071800201c2084c001037d040e065827a81ff000414940fb819609ca029c00100a503de06581d88033000400c40f5800205aa077c001159503b600081cc803b000400e40e981961162072c0cb04b10386065814881bf00041af40d98196149a06bc00108b503260008af88183000407040af800214da056c0010a75028e00083348143000429c40038002000a032c00100c9024e065849c80ff00041e3406d80022b5a034c0cb15d5019e0008ad480c7032c1a1405d82c205cc0468af30a490166000846280a300040fd40478002054201bc28300cd00a60008036804f032c305401380021c92008c0cb167900360af825680130a140608138800f0004232400581960282000c25f04c200e4000826315422a2c00280070012008c03c807b146e004c0068011004d004e130825f04c62a841cd8b0c801b097c1308aa903e2247450580ad154e06bc2aa84df092e024c07289c8800f097c01c826104c62a8400080110561001612f8261007200041318aa1000a001c01c825f04c2098c550807b001a097c1308a3703da2a2a006c2610072097c1318aa100f2))) (q (q (ReplayFast.packedGroup 5 0x214010818500ae27a2013c047072e01bc0134007808e002402d8035010e001c01b819700820154029403792260ebc4e740078086001c0218037010e037c026850706c500de04381211555001e06382a1000d00d602d800900a200dc08d805f008200d412089e0806b00d402940418482274a01bc037032e0104083890f00ab0a0c035850704cd01064e580ed126201840c289d0806f244c4ef89cf0506045c133803f09fe24dc560854500c2279201ac283032e015402082bd030600dc1f2813b0a0e140c169849908f22b6401a851480c3030c052405b8116016a02fc9e7024e03aa02dc297016201fc089893680a7090448a404d80860a8425e804d032e1442026c1211249011e023814f00a22642006c00d002d011e0058073120a011c4cd804d00ae2672026c28d133204ec06d404782c201fa015c355073a016c044402786aa018a005c04306aa009a004c00b14a2002453489a503de010c08680c902e22b4c1aa8046802b0124009400b801601444e0400b8012022c0ff89da800b0014497400980160024528400b8012002c0ab8a95002e003454a400b8012021454b8161028500260048059134900260058009001a2984073803914ad0036011806080130034004800a801b058402180b88017010c045800b051a298c0068017052e00445308a5712320afc02f400d86aa02140218053143e0034038400b94ca005c530804d00d20d544ad8043011a29840438a1f03da0054015800b00ca246200ac08d14c203dc00a834a811b299400a804d82ea295a00ac01512b6246402680648117058402181368113018413880dc810b0d54049407782be04e2038c2a701a901b60cc82c109e214a40db808503520b4405580a713fd019e4e180e7137d01861aa80f680130d54004405d82c20de202bc1ef02c20304234815502e2015a02cc20b0181015e057812900cd013e0568abd02c2036c098812b02e219140678154809b0a5c015404b8506028456081050ac205ea024c043007e24aa023c04f025d00f601f804c806700cc051403b83de01b2019c92b007e0a82013c1950281009602889be803f0584136400d83c204f403340098046075a003c1970201001604c80c08003053c0008005001201ec01c8a1d000e287a004c0170001001e1ce85810065000600d8005000205f2002c14f000e002400b802300f60a5c0068995132616040028998801b00040038009001a005c0a7807b052e01e41ce81730086007c038809a803f05b403889ee801b001c0048297002e01ec011814f145a28bc2c0800514650026003814f000200240a48997052e272c4ea83af121e038401340098292) (ReplayFast.packedGroup 4 0x26ac028803b13410016028800501ce268a002c051134a0a5c01940038012001400181fd1341000e002805106aa000c00389af0026039c4d3800b053e0052009c051000a002400183af120d001e028800500120d540038179134d001e00280090006099402883550b0226a406c89ab000e09d416b89ac801700141aa80b50025000e0288005000626bc4d1835500260a5c024400380a200144d18005001200ac02889a7010a26ac08d829700920a8427282090005001e08180c301ad000e0648aef08ce000c0038495058213c411781990a5206dc0d4818f05a20b4c0f28081005a08ec036400780ea01f4539400580a2009c01480070016271c0188991053e031c0024031808a07cc07e4029801a002e02880270016019a013c3550051002e028800b06aa030406d8469026204ac0b8808f00430a5c497400f824e0462005c0210016001c06582970162003c098811480430a5c005835500e624a401f804f00ee02144cd400f86aa003c096812b02ee051401840078012001c0288909007215240e189be800f001c0138051000e00240108035121e0ebc4e54035806a00dc1d7805713a500de0ff8914806b0a3401a8161030a020c4e689e306c6056c280841b0882017201ac90b0b022442010c051000e008404281ff13c1008600380510012)) (q (ReplayFast.packedGroup 3 0xc000400580b20012000c051000e000414b89b2800f044c49640018002039c4db4001800a00044de80c108d2001c00f898e800f031c0378063000226f41cb89b9003a059400d892c800300340008017004601e44be89b101ee00044da839d000e0e0c4dd802f08310026004800b04ca0144033400b8012002c008800f0591004603d82d5057210d2007c043008a2642005c00502c202bc56e8019001d0026012805113820334010400787360d4c031400580a200140018001133d001602889af000a269c00383970006267c4d280391342268c0f780c1021211a44bd803d00f224ac0258011120d001e02889af00a2) (ReplayFast.packedGroup 0 0x50012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17339 : (runProg 6 (evenMask 217) (s17339,get4 s17339 0) p17339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h21 h50 h51 h54 h57 h67 h69 h74 h82 h85 h89 h101 h108 h109 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u117 := (R u119 (R u113 (R u101 Z2719 101) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u102 := (R (R (R u101 (R (R Z1922 u69 69) u97 97) 101) u109 109) u117 117)
  have u103 := (R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u119 (R u103 (R u101 Z2006 101) 103) 119)
  have u99 := (R u119 (R u103 (R u101 Z2015 101) 103) 119)
  have u111 := (R u119 (R u103 (R u101 Z2017 101) 103) 119)
  have u71 := (R u119 (R u103 (R u101 Z2019 101) 103) 119)
  have good : Claims4 f s17339 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5958 u71 71),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7343 u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R Z3103 u108 108),Z4671⟩,⟨⟨(R u10 Z475 10),(R Z6305 u89 89),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1821,(R Z7599 u99 99),Z1821,Z1821⟩,Z3384,Z5067⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6712,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R Z2316 u37 37),Z3635,Z5267⟩,⟨⟨(R u32 Z1219 32),(R Z7058 u71 71),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u119 (R u103 Z2823 103) 119),Z3881,Z5598⟩⟩,⟨⟨⟨Z180,Z6026,Z180,Z180⟩,⟨(R u96 Z1560 96),(R Z7405 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u54 Z3167 54),(R Z4763 u109 109)⟩,⟨⟨Z550,(R Z6364 u82 82),Z550,Z550⟩,⟨(R u48 Z2048 48),(R Z7734 u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3436,Z5120⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6849 u99 99),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u48 Z2408 48),Z3719,Z5342⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R (R Z7084 u71 71) u82 82) u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2958,Z4130,Z5702⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6112 u71 71),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1631 32),(R Z7458 u99 99),(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z3264,Z4865⟩,⟨⟨Z632,Z6446,Z632,Z632⟩,(R u10 Z2146 10),Z3498,(R Z5173 u109 109)⟩,⟨⟨Z1025,Z6925,Z1025,Z1025⟩,(R u113 Z2519 113),Z3774,Z5405⟩,⟨⟨Z1413,(R (R (R Z7119 u71 71) u89 89) u99 99),Z1413,Z1413⟩,Z2994,Z4247,(R Z5746 u109 109)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u39 39),(R Z6240 u82 82),(R (R Z326 u3 3) u39 39),(R (R Z326 u3 3) u39 39)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7532 u82 82) u99 99),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3324,Z4953⟩,⟨⟨(R Z723 u74 74),(R Z6576 u99 99),(R Z723 u74 74),(R Z723 u74 74)⟩,Z2231,Z3557,Z5237⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),(R Z6957 u82 82),(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,Z2648,Z3859,Z5506⟩,⟨⟨Z1466,(R Z7157 u71 71),Z1466,Z1466⟩,Z3041,(R Z4450 u109 109),Z5852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5980,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1523 32),(R Z7350 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z3109,(R Z4706 u109 109)⟩,⟨⟨Z512,(R Z6314 u99 99),Z512,Z512⟩,⟨Z1844,Z7615,Z1844,Z1844⟩,Z3395,Z5071⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6737 u71 71) u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2351 48),Z3642,(R Z5303 u109 109)⟩,⟨⟨Z1255,(R Z7065 u71 71),Z1255,Z1255⟩,Z2840,Z3885,Z5652⟩⟩,⟨⟨⟨Z184,(R Z6046 u82 82),Z184,Z184⟩,⟨(R u32 Z1576 32),(R Z7414 u99 99),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z3190,(R Z4779 u109 109)⟩,⟨⟨(R Z563 u67 67),(R Z6376 u82 82),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z7740 u99 99),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3451,Z5128⟩,⟨⟨(R Z983 u67 67),(R Z6886 u71 71),(R Z983 u67 67),(R Z983 u67 67)⟩,(R u48 Z2461 48),Z3756,Z5359⟩,⟨⟨Z1360,(R (R Z7089 u71 71) u82 82),Z1360,Z1360⟩,(R (R Z2970 u50 50) u57 57),Z4147,Z5711⟩⟩,⟨⟨⟨Z255,(R (R Z6126 u71 71) u89 89),Z255,Z255⟩,⟨(R u96 Z1647 96),(R (R Z7492 u82 82) u99 99),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u48 (R u32 Z3284 32) 48),Z4910⟩,⟨⟨(R Z639 u9 9),(R Z6506 u89 89),(R Z639 u9 9),(R Z639 u9 9)⟩,(R Z2183 u108 108),Z3506,(R Z5186 u109 109)⟩,⟨⟨(R Z1041 u82 82),(R Z6935 u89 89),(R Z1041 u82 82),(R Z1041 u82 82)⟩,(R u113 Z2556 113),Z3823,Z5414⟩,⟨⟨(R u32 Z1425 32),(R (R Z7128 u71 71) u99 99),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2999,Z4327,Z5752⟩⟩,⟨⟨⟨Z372,Z6254,Z372,Z372⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R Z7538 u82 82) u99 99),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,Z3328,Z4996⟩,⟨⟨Z738,(R Z6592 u99 99),Z738,Z738⟩,(R (R (R Z2240 u99 99) u108 108) u111 111),Z3572,Z5244⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z6989 u89 89),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,Z2673,Z3863,Z5529⟩,⟨⟨(R u21 Z1481 21),(R Z7172 u71 71),(R u21 Z1481 21),(R u21 Z1481 21)⟩,Z3047,Z4470,Z5859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z5994 u99 99),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1534 32),(R Z7364 u99 99),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R Z3152 u109 109) u117 117),Z4736⟩,⟨⟨Z531,Z6326,Z531,Z531⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z7694 u89 89),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,Z3417,(R Z5083 u109 109)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6742 u71 71),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u48 Z2364 48),Z3656,Z5307⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7071 u71 71) u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R (R Z2892 u104 104) u118 118),Z3998,Z5659⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6062,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1582 32),(R Z7437 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z3232 u55 55),Z4806⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z6398 u82 82),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R (R Z2131 u97 97) u109 109),(R Z7784 u99 99),(R (R Z2131 u97 97) u109 109),(R (R Z2131 u97 97) u109 109)⟩,Z3460,Z5141⟩,⟨⟨Z989,(R Z6891 u71 71),Z989,Z989⟩,(R u112 Z2480 112),Z3762,Z5369⟩,⟨⟨Z1380,(R (R Z7096 u71 71) u89 89),Z1380,Z1380⟩,Z2984,Z4187,(R Z5733 u109 109)⟩⟩,⟨⟨⟨Z284,(R (R Z6134 u71 71) u99 99),Z284,Z284⟩,⟨(R u96 Z1651 96),(R (R (R Z7513 u82 82) u89 89) u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 (R u96 Z3310 96) 112),Z4922⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z6532 u89 89),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z2189,Z3521,Z5197⟩,⟨⟨(R u21 Z1056 21),Z6940,(R u21 Z1056 21),(R u21 Z1056 21)⟩,(R u113 Z2605 113),Z3832,Z5436⟩,⟨⟨(R u32 Z1432 32),(R Z7135 u71 71),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z3018,(R Z4351 u109 109),Z5784⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u104 104),Z6266,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u102 Z1755 102),(R Z7555 u82 82),(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z3337,(R Z5016 u109 109)⟩,⟨⟨Z747,Z6642,Z747,Z747⟩,(R u48 Z2255 48),Z3614,Z5256⟩,⟨⟨Z1148,Z6994,Z1148,Z1148⟩,Z2679,Z3869,Z5547⟩,⟨⟨Z1485,Z7301,Z1485,Z1485⟩,Z3051,(R Z4534 u109 109),Z5869⟩⟩⟩,⟨⟨⟨⟨Z159,Z6006,Z159,Z159⟩,⟨(R u96 Z1549 96),Z7381,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R (R Z3157 u109 109) u117 117),Z4753⟩,⟨⟨Z541,Z6346,Z541,Z541⟩,⟨(R u102 (R u101 Z1959 101) 102),(R Z7712 u89 89),(R u102 (R u101 Z1959 101) 102),(R u102 (R u101 Z1959 101) 102)⟩,Z3430,Z5105⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6797 u82 82) u99 99),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u48 Z2402 48),Z3699,Z5312⟩,⟨⟨(R u10 Z1317 10),(R Z7076 u71 71),(R u10 Z1317 10),(R u10 Z1317 10)⟩,(R u113 Z2930 113),Z4083,Z5670⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6100,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1608 96),Z7446,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z3236 u55 55),Z4831⟩,⟨⟨Z621,(R Z6416 u99 99),Z621,Z621⟩,Z2136,Z3491,Z5145⟩,⟨⟨Z999,Z6917,Z999,Z999⟩,(R u113 Z2508 113),Z3767,(R Z5377 u109 109)⟩,⟨⟨(R Z1407 u89 89),(R Z7104 u71 71),(R Z1407 u89 89),(R Z1407 u89 89)⟩,Z2990,Z4211,Z5742⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z6164 u71 71),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u96 Z1656 96),(R Z7524 u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z3320,Z4933⟩,⟨⟨(R u10 Z676 10),Z6548,(R u10 Z676 10),(R u10 Z676 10)⟩,Z2204,Z3536,Z5219⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z6949 u82 82),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,Z2628,Z3849,Z5496⟩,⟨⟨(R u96 Z1450 96),(R (R Z7142 u71 71) u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R Z3025 u51 51) u57 57),Z4426,Z5788⟩⟩,⟨⟨⟨(R u65 Z447 65),Z6286,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R Z7579 u89 89) u99 99),(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R (R Z1788 u3 3) u39 39) u51 51)⟩,Z3352,Z5060⟩,⟨⟨(R Z773 u111 111),Z6668,(R Z773 u111 111),(R Z773 u111 111)⟩,Z2305,Z3619,(R Z5263 u109 109)⟩,⟨⟨(R u119 Z1192 119),Z7020,(R u119 Z1192 119),(R u119 Z1192 119)⟩,(R u54 (R (R (R Z2759 u38 38) u50 50) u53 53) 54),Z3877,Z5576⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R Z7310 u82 82),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z3077,Z4550,Z5895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z5966,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1520 32),(R (R Z7344 u89 89) u99 99),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R Z3104 u108 108),(R Z4674 u109 109)⟩,⟨⟨(R u10 Z478 10),(R Z6307 u89 89),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1822,(R Z7602 u99 99),Z1822,Z1822⟩,Z3385,(R Z5068 u109 109)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6713 u71 71),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R Z2319 u37 37),Z3637,(R Z5272 u109 109)⟩,⟨⟨(R u32 Z1221 32),(R (R Z7059 u71 71) u99 99),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u119 (R u103 Z2830 103) 119),Z3882,(R Z5603 u109 109)⟩⟩,⟨⟨⟨Z181,(R Z6030 u71 71),Z181,Z181⟩,⟨Z1572,(R Z7408 u82 82),Z1572,Z1572⟩,(R u54 Z3175 54),Z4773⟩,⟨⟨Z551,(R (R Z6366 u82 82) u99 99),Z551,Z551⟩,⟨(R u48 Z2050 48),(R Z7735 u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3437,(R Z5122 u109 109)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6863,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u48 Z2411 48),Z3724,Z5352⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z7085 u71 71) u82 82),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,Z2959,Z4131,Z5703⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R (R Z6114 u71 71) u82 82),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1642 32),Z7468,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 (R u32 Z3274 32) 48),Z4866⟩,⟨⟨Z633,Z6448,Z633,Z633⟩,(R u10 Z2155 10),Z3500,(R Z5183 u109 109)⟩,⟨⟨(R Z1036 u82 82),Z6929,(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R (R u113 (R Z2521 u97 97) 113) u117 117),Z3810,(R Z5409 u109 109)⟩,⟨⟨(R u32 Z1414 32),(R (R Z7121 u71 71) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2995,Z4318,Z5747⟩⟩,⟨⟨⟨Z353,Z6244,Z353,Z353⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7533 u82 82) u99 99),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3325,Z4956⟩,⟨⟨Z724,(R Z6578 u99 99),Z724,Z724⟩,(R (R (R Z2236 u99 99) u108 108) u111 111),Z3559,Z5240⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),(R Z6982 u89 89),(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,Z2660,Z3860,Z5508⟩,⟨⟨Z1476,(R Z7161 u71 71),Z1476,Z1476⟩,Z3042,Z4458,(R Z5855 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z5986 u89 89),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u32 Z1531 32),(R Z7353 u99 99),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z3115,Z4718⟩,⟨⟨Z518,(R Z6316 u99 99),Z518,Z518⟩,⟨Z1860,(R (R Z7688 u89 89) u99 99),Z1860,Z1860⟩,Z3397,Z5072⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6738 u71 71),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2352 48),Z3644,(R Z5304 u109 109)⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z7066 u71 71),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u54 Z2852 54),Z3886,Z5653⟩⟩,⟨⟨⟨Z185,(R Z6048 u82 82),Z185,Z185⟩,⟨(R u32 Z1578 32),Z7422,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z3208 u118 118),Z4782⟩,⟨⟨Z565,(R Z6380 u82 82),Z565,Z565⟩,⟨(R (R Z2109 u9 9) u57 57),Z7767,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3452,Z5132⟩,⟨⟨(R Z985 u67 67),(R (R Z6887 u71 71) u82 82),(R Z985 u67 67),(R Z985 u67 67)⟩,(R u48 Z2466 48),Z3758,Z5360⟩,⟨⟨Z1374,(R (R Z7092 u71 71) u82 82),Z1374,Z1374⟩,(R (R Z2971 u50 50) u57 57),(R Z4170 u109 109),(R Z5712 u109 109)⟩⟩,⟨⟨⟨Z261,(R (R Z6128 u71 71) u89 89),Z261,Z261⟩,⟨(R u96 Z1648 96),(R Z7495 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 (R u96 Z3300 96) 112),Z4911⟩,⟨⟨Z645,(R Z6512 u89 89),Z645,Z645⟩,(R (R Z2184 u74 74) u108 108),Z3515,Z5189⟩,⟨⟨(R u21 Z1044 21),Z6936,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R (R Z2574 u82 82) u118 118),Z3829,Z5415⟩,⟨⟨(R u32 Z1426 32),(R Z7130 u71 71),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z3005,Z4342,Z5775⟩⟩,⟨⟨⟨Z377,Z6256,Z377,Z377⟩,⟨(R (R (R Z1737 u2 2) u38 38) u50 50),(R Z7546 u82 82),(R (R (R Z1737 u2 2) u38 38) u50 50),(R (R (R Z1737 u2 2) u38 38) u50 50)⟩,Z3331,Z5002⟩,⟨⟨Z739,(R Z6596 u99 99),Z739,Z739⟩,(R u48 Z2243 48),Z3579,Z5245⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6990 u89 89),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,Z2674,Z3864,(R Z5537 u109 109)⟩,⟨⟨Z1482,(R Z7296 u89 89),Z1482,Z1482⟩,Z3048,(R Z4494 u109 109),Z5862⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),(R Z5996 u99 99),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u32 Z1535 32),(R Z7367 u99 99),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z3153 u117 117),Z4741⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z6338,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z7696 u89 89),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z3418,Z5089⟩,⟨⟨Z894,(R Z6745 u71 71),Z894,Z894⟩,(R u112 (R u102 Z2385 102) 112),Z3658,Z5308⟩,⟨⟨Z1307,(R Z7072 u71 71),Z1307,Z1307⟩,(R u113 Z2921 113),Z4062,Z5660⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6066 u99 99),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1601 96),(R Z7438 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z3233 u55 55),(R Z4808 u109 109)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z6400 u82 82),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,(R Z2133 u97 97),Z3462,Z5142⟩,⟨⟨Z990,(R (R Z6892 u71 71) u99 99),Z990,Z990⟩,(R u112 (R (R (R Z2487 u104 104) u108 108) u111 111) 112),Z3763,Z5370⟩,⟨⟨Z1385,(R Z7097 u71 71),Z1385,Z1385⟩,Z2985,Z4194,(R Z5738 u109 109)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z6136 u71 71) u99 99),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u96 Z1653 96),(R (R Z7516 u82 82) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z3317,Z4926⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z6534 u99 99),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z2191,Z3522,(R Z5203 u109 109)⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z6943,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,(R u119 (R u113 Z2612 113) 119),Z3842,Z5453⟩,⟨⟨(R u96 Z1444 96),(R Z7136 u71 71),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R (R Z3020 u51 51) u57 57),Z4362,Z5785⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u104 104),Z6270,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u102 Z1756 102),(R Z7564 u82 82),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z3339,Z5053⟩,⟨⟨Z748,Z6646,Z748,Z748⟩,(R u48 Z2259 48),Z3615,Z5258⟩,⟨⟨(R u21 Z1160 21),(R Z7002 u99 99),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2680,Z3873,Z5548⟩,⟨⟨(R u21 Z1486 21),Z7304,(R u21 Z1486 21),(R u21 Z1486 21)⟩,Z3052,(R Z4535 u109 109),Z5870⟩⟩⟩,⟨⟨⟨⟨Z161,Z6008,Z161,Z161⟩,⟨(R u96 Z1556 96),(R (R Z7400 u82 82) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z3158,Z4757⟩,⟨⟨Z542,Z6348,Z542,Z542⟩,⟨(R u102 Z1968 102),(R Z7715 u89 89),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3432,(R Z5110 u109 109)⟩,⟨⟨Z936,(R Z6832 u89 89),Z936,Z936⟩,(R u48 Z2404 48),Z3703,Z5330⟩,⟨⟨(R u10 Z1327 10),(R Z7079 u71 71),(R u10 Z1327 10),(R u10 Z1327 10)⟩,(R u113 Z2933 113),Z4119,Z5687⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6106 u71 71),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1627 32),Z7452,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u119 Z3248 119),(R Z4854 u109 109)⟩,⟨⟨Z622,Z6424,Z622,Z622⟩,Z2139,Z3493,Z5146⟩,⟨⟨Z1005,(R Z6918 u82 82),Z1005,Z1005⟩,(R u113 Z2510 113),Z3769,Z5380⟩,⟨⟨(R Z1408 u89 89),(R Z7105 u71 71),(R Z1408 u89 89),(R Z1408 u89 89)⟩,Z2991,(R Z4234 u109 109),(R Z5743 u109 109)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6168 u71 71),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1657 96),(R Z7525 u82 82),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z3321,Z4934⟩,⟨⟨(R u10 Z678 10),Z6560,(R u10 Z678 10),(R u10 Z678 10)⟩,Z2205,Z3542,Z5224⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R Z6950 u82 82) u99 99),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,Z2645,Z3852,Z5497⟩,⟨⟨(R u96 Z1452 96),(R (R Z7144 u71 71) u99 99),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z3031,Z4431,(R Z5845 u109 109)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z6288,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z7585 u89 89),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z3372,Z5062⟩,⟨⟨(R (R Z774 u71 71) u111 111),Z6670,(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,Z2307,Z3620,Z5264⟩,⟨⟨(R (R Z1195 u71 71) u85 85),(R (R Z7054 u71 71) u82 82),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,(R u119 Z2818 119),Z3878,Z5581⟩,⟨⟨(R Z1515 u89 89),(R (R Z7311 u82 82) u99 99),(R Z1515 u89 89),(R Z1515 u89 89)⟩,Z3078,Z4551,Z5930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5970,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1521 32),(R Z7346 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z3105,Z4686⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R Z6308 u89 89),(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨Z1828,(R Z7603 u99 99),Z1828,Z1828⟩,Z3388,Z5069⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6733 u71 71),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2348,Z3639,(R Z5293 u109 109)⟩,⟨⟨(R u96 Z1232 96),(R Z7061 u71 71),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u119 (R u103 Z2833 103) 119),Z3883,Z5648⟩⟩,⟨⟨⟨Z182,Z6038,Z182,Z182⟩,⟨(R u32 Z1573 32),(R Z7409 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u54 Z3176 54),Z4774⟩,⟨⟨(R Z559 u67 67),(R (R Z6368 u82 82) u99 99),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z2084,(R Z7738 u99 99),Z2084,Z2084⟩,Z3439,Z5126⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6882,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u48 Z2457 48),Z3733,Z5353⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z7086 u71 71) u82 82) u99 99),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,Z2962,Z4138,Z5704⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R (R Z6116 u71 71) u82 82),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1643 96),Z7471,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 (R u32 Z3280 32) 48),Z4903⟩,⟨⟨Z634,(R Z6494 u89 89),Z634,Z634⟩,(R u10 Z2156 10),Z3501,(R Z5184 u109 109)⟩,⟨⟨(R Z1037 u82 82),(R Z6932 u82 82),(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R u113 Z2550 113),Z3813,Z5412⟩,⟨⟨(R u32 Z1419 32),(R (R Z7125 u71 71) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2997,Z4319,Z5749⟩⟩,⟨⟨⟨Z354,(R Z6250 u89 89),Z354,Z354⟩,⟨Z1712,(R (R Z7536 u82 82) u99 99),Z1712,Z1712⟩,Z3326,Z4981⟩,⟨⟨Z735,(R Z6580 u99 99),Z735,Z735⟩,(R (R (R Z2237 u99 99) u108 108) u111 111),Z3560,(R Z5242 u109 109)⟩,⟨⟨(R u54 Z1114 54),(R Z6985 u89 89),(R u54 Z1114 54),(R u54 Z1114 54)⟩,Z2671,Z3861,Z5511⟩,⟨⟨(R u21 Z1477 21),(R Z7170 u71 71),(R u21 Z1477 21),(R u21 Z1477 21)⟩,Z3044,Z4462,(R Z5856 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5990,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1532 32),Z7355,(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z3121,Z4730⟩,⟨⟨Z519,Z6322,Z519,Z519⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R Z7690 u89 89),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,Z3399,Z5077⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6739 u71 71) u99 99),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2360 48),Z3649,(R Z5305 u109 109)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7068 u71 71) u82 82),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u54 Z2853 54),Z3915,Z5657⟩⟩,⟨⟨⟨Z186,Z6050,Z186,Z186⟩,⟨(R u32 Z1580 32),(R Z7434 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z3210 u118 118),Z4800⟩,⟨⟨(R u10 Z567 10),(R Z6392 u82 82),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z2125,(R Z7776 u99 99),Z2125,Z2125⟩,Z3454,(R Z5133 u109 109)⟩,⟨⟨(R Z986 u67 67),(R Z6888 u71 71),(R Z986 u67 67),(R Z986 u67 67)⟩,(R u48 Z2471 48),Z3759,Z5363⟩,⟨⟨Z1375,(R (R Z7093 u71 71) u82 82),Z1375,Z1375⟩,Z2978,(R Z4171 u109 109),Z5713⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u38 38),(R Z6130 u71 71),(R (R Z270 u2 2) u38 38),(R (R Z270 u2 2) u38 38)⟩,⟨(R u96 Z1649 96),(R Z7498 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 (R u96 Z3306 96) 112),Z4915⟩,⟨⟨Z650,(R Z6524 u89 89),Z650,Z650⟩,(R (R Z2185 u74 74) u108 108),Z3517,Z5192⟩,⟨⟨(R u21 Z1045 21),(R Z6937 u99 99),(R u21 Z1045 21),(R u21 Z1045 21)⟩,(R u119 (R u113 Z2602 113) 119),Z3830,Z5416⟩,⟨⟨(R u32 Z1430 32),(R Z7131 u71 71),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z3006,Z4346,Z5776⟩⟩,⟨⟨⟨Z378,(R Z6258 u99 99),Z378,Z378⟩,⟨(R u102 Z1749 102),(R Z7549 u82 82),(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z3333,(R Z5007 u109 109)⟩,⟨⟨Z740,(R Z6600 u99 99),Z740,Z740⟩,(R u48 Z2249 48),Z3591,Z5247⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z6991 u89 89),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,Z2675,Z3866,Z5540⟩,⟨⟨(R u21 Z1483 21),Z7297,(R u21 Z1483 21),(R u21 Z1483 21)⟩,Z3049,Z4526,(R Z5865 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z141,Z6002,Z141,Z141⟩,⟨(R u96 Z1546 96),Z7377,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z3155 u109 109) u117 117),Z4744⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6342,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u102 (R u101 Z1955 101) 102),(R (R Z7698 u89 89) u99 99),(R u102 (R u101 Z1955 101) 102),(R u102 (R u101 Z1955 101) 102)⟩,Z3420,(R Z5097 u109 109)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6747 u71 71),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u112 (R u102 Z2388 102) 112),Z3660,Z5309⟩,⟨⟨(R u10 Z1315 10),(R (R Z7073 u71 71) u99 99),(R u10 Z1315 10),(R u10 Z1315 10)⟩,(R u113 Z2924 113),Z4070,Z5668⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6074,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1602 96),(R Z7443 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z3234,Z4811⟩,⟨⟨Z618,(R Z6408 u89 89),Z618,Z618⟩,(R (R Z2134 u97 97) u109 109),Z3488,(R Z5143 u109 109)⟩,⟨⟨Z992,(R Z6894 u71 71),Z992,Z992⟩,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z3764,Z5372⟩,⟨⟨Z1403,(R (R Z7098 u71 71) u99 99),Z1403,Z1403⟩,Z2988,Z4202,Z5740⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z6144 u71 71),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u96 Z1654 96),(R (R Z7519 u82 82) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3318,Z4927⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z6536 u99 99),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z2192,Z3524,Z5211⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z6945,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,(R u119 (R u113 Z2614 113) 119),Z3847,(R Z5459 u109 109)⟩,⟨⟨(R u96 Z1445 96),(R (R Z7138 u71 71) u99 99),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R Z3021 u51 51) u57 57),Z4367,Z5786⟩⟩,⟨⟨⟨(R Z405 u104 104),Z6272,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1758,(R Z7565 u82 82),Z1758,Z1758⟩,Z3341,Z5056⟩,⟨⟨Z749,Z6652,Z749,Z749⟩,(R u48 Z2260 48),Z3617,Z5261⟩,⟨⟨(R Z1173 u55 55),Z7016,(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u54 Z2749 54),Z3874,Z5573⟩,⟨⟨Z1489,Z7306,Z1489,Z1489⟩,Z3054,Z4546,Z5871⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6018,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1557 96),(R Z7401 u82 82),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u54 Z3163 54),Z4758⟩,⟨⟨Z544,(R (R Z6360 u82 82) u89 89),Z544,Z544⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z7716 u89 89),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,Z3433,Z5116⟩,⟨⟨Z941,(R Z6839 u99 99),Z941,Z941⟩,(R u48 Z2405 48),Z3704,Z5336⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z7081 u71 71),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,(R u113 Z2936 113),Z4122,Z5694⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6108 u71 71),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1628 32),(R Z7454 u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u119 Z3255 119),Z4861⟩,⟨⟨Z627,Z6428,Z627,Z627⟩,Z2144,Z3495,Z5147⟩,⟨⟨Z1008,(R Z6921 u89 89),Z1008,Z1008⟩,(R u113 Z2512 113),Z3771,Z5381⟩,⟨⟨(R Z1409 u89 89),(R Z7106 u71 71),(R Z1409 u89 89),(R Z1409 u89 89)⟩,Z2992,Z4238,(R Z5744 u109 109)⟩⟩,⟨⟨⟨Z302,Z6234,Z302,Z302⟩,⟨(R u96 Z1658 96),(R Z7528 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3322,Z4935⟩,⟨⟨Z695,Z6568,Z695,Z695⟩,Z2209,Z3553,(R Z5230 u109 109)⟩,⟨⟨Z1095,(R Z6952 u82 82),Z1095,Z1095⟩,Z2646,Z3854,Z5498⟩,⟨⟨(R u96 Z1457 96),(R Z7152 u71 71),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z3032,Z4442,Z5848⟩⟩,⟨⟨⟨(R u10 Z471 10),Z6290,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u51 51),(R Z7588 u99 99),(R (R (R Z1791 u3 3) u39 39) u51 51),(R (R (R Z1791 u3 3) u39 39) u51 51)⟩,Z3375,Z5063⟩,⟨⟨(R (R Z775 u71 71) u111 111),Z6672,(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,Z2311,Z3632,Z5265⟩,⟨⟨(R u32 Z1209 32),(R Z7055 u71 71),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u119 (R u103 Z2821 103) 119),Z3879,Z5583⟩,⟨⟨(R Z1516 u85 85),(R Z7317 u82 82),(R Z1516 u85 85),(R Z1516 u85 85)⟩,Z3080,(R Z4654 u109 109),Z5951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5974 u82 82),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1522 32),(R Z7347 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z3108,(R Z4702 u109 109)⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z6310,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨Z1834,(R Z7604 u99 99),Z1834,Z1834⟩,Z3394,Z5070⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6734 u71 71) u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2349 48),Z3641,(R Z5298 u109 109)⟩,⟨⟨(R u96 Z1245 96),(R Z7062 u71 71),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u119 (R Z2835 u117 117) 119),Z3884,Z5649⟩⟩,⟨⟨⟨Z183,Z6042,Z183,Z183⟩,⟨(R u32 Z1575 32),(R Z7410 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z3181,Z4778⟩,⟨⟨(R Z562 u67 67),(R Z6374 u82 82),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z7739 u99 99),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3445,Z5127⟩,⟨⟨Z967,(R Z6885 u71 71),Z967,Z967⟩,(R u48 Z2458 48),Z3735,Z5357⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R (R Z7088 u71 71) u82 82),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,Z2965,Z4146,Z5707⟩⟩,⟨⟨⟨Z247,(R Z6120 u71 71),Z247,Z247⟩,⟨(R u96 Z1646 96),Z7473,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 (R u32 Z3283 32) 48),Z4904⟩,⟨⟨Z638,(R (R Z6500 u89 89) u99 99),Z638,Z638⟩,Z2170,Z3505,(R Z5185 u109 109)⟩,⟨⟨Z1040,Z6933,Z1040,Z1040⟩,(R u113 Z2551 113),Z3817,Z5413⟩,⟨⟨(R u32 Z1420 32),(R (R Z7127 u71 71) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2998,Z4326,Z5751⟩⟩,⟨⟨⟨Z357,(R Z6252 u89 89),Z357,Z357⟩,⟨(R (R (R Z1735 u2 2) u38 38) u50 50),(R (R Z7537 u82 82) u99 99),(R (R (R Z1735 u2 2) u38 38) u50 50),(R (R (R Z1735 u2 2) u38 38) u50 50)⟩,Z3327,Z4984⟩,⟨⟨Z736,(R Z6590 u99 99),Z736,Z736⟩,(R (R Z2238 u108 108) u111 111),Z3561,Z5243⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z6986 u89 89),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,Z2672,Z3862,Z5526⟩,⟨⟨(R u21 Z1480 21),(R Z7171 u71 71),(R u21 Z1480 21),(R u21 Z1480 21)⟩,Z3046,Z4466,Z5857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5992,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1533 32),(R Z7363 u99 99),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R Z3127 u53 53) u57 57),Z4731⟩,⟨⟨Z522,Z6324,Z522,Z522⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z7691 u89 89),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,Z3412,Z5078⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6741 u71 71),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2361 48),Z3651,(R Z5306 u109 109)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7069 u71 71),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R Z2865 u55 55),Z3947,(R Z5658 u109 109)⟩⟩,⟨⟨⟨Z187,(R Z6058 u89 89),Z187,Z187⟩,⟨(R u32 Z1581 32),(R (R Z7435 u89 89) u99 99),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z3211,Z4802⟩,⟨⟨Z590,(R Z6396 u82 82),Z590,Z590⟩,⟨(R (R Z2130 u97 97) u109 109),(R Z7779 u99 99),(R (R Z2130 u97 97) u109 109),(R (R Z2130 u97 97) u109 109)⟩,Z3456,Z5138⟩,⟨⟨(R Z988 u67 67),(R (R Z6890 u71 71) u89 89),(R Z988 u67 67),(R Z988 u67 67)⟩,(R u112 Z2479 112),Z3760,(R Z5368 u109 109)⟩,⟨⟨Z1376,(R (R Z7094 u71 71) u82 82),Z1376,Z1376⟩,Z2979,Z4182,Z5714⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R Z6132 u71 71),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u96 Z1650 96),(R (R Z7512 u82 82) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 (R u96 Z3309 96) 112),(R Z4916 u109 109)⟩,⟨⟨(R Z665 u69 69),(R Z6528 u89 89),(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z2188 u74 74) u108 108),Z3519,Z5193⟩,⟨⟨(R u21 Z1050 21),Z6939,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u113 Z2603 113),Z3831,Z5417⟩,⟨⟨(R u32 Z1431 32),(R Z7134 u71 71),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z3009,(R Z4350 u109 109),(R Z5780 u109 109)⟩⟩,⟨⟨⟨Z379,(R Z6260 u99 99),Z379,Z379⟩,⟨Z1752,(R Z7551 u82 82),Z1752,Z1752⟩,Z3335,Z5015⟩,⟨⟨Z742,Z6630,Z742,Z742⟩,(R u48 Z2254 48),Z3613,(R Z5253 u109 109)⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R Z6992 u99 99),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,Z2676,Z3868,Z5541⟩,⟨⟨(R u21 Z1484 21),(R Z7298 u99 99),(R u21 Z1484 21),(R u21 Z1484 21)⟩,Z3050,Z4530,(R Z5868 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z158,Z6004,Z158,Z158⟩,⟨(R u96 Z1548 96),Z7380,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R (R Z3156 u109 109) u117 117),Z4745⟩,⟨⟨Z539,Z6344,Z539,Z539⟩,⟨(R u102 (R u101 Z1957 101) 102),(R (R Z7702 u89 89) u99 99),(R u102 (R u101 Z1957 101) 102),(R u102 (R u101 Z1957 101) 102)⟩,Z3424,Z5104⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6796 u82 82),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u112 (R u102 Z2389 102) 112),Z3697,Z5310⟩,⟨⟨Z1316,(R Z7075 u71 71),Z1316,Z1316⟩,(R u113 Z2927 113),Z4078,Z5669⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6094,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1605 96),(R Z7444 u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z3235 u55 55),Z4828⟩,⟨⟨Z620,Z6410,Z620,Z620⟩,(R (R Z2135 u97 97) u109 109),Z3489,Z5144⟩,⟨⟨Z993,(R Z6898 u71 71),Z993,Z993⟩,(R u113 Z2506 113),Z3765,Z5376⟩,⟨⟨Z1406,(R Z7100 u71 71),Z1406,Z1406⟩,Z2989,Z4210,Z5741⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z6148 u71 71),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u96 Z1655 96),(R (R Z7522 u82 82) u99 99),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z3319,(R Z4932 u109 109)⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z6546,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z2203,Z3525,(R Z5217 u109 109)⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R Z6948 u82 82) u89 89),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,(R u113 Z2616 113),Z3848,(R Z5494 u109 109)⟩,⟨⟨(R u96 Z1446 96),(R (R Z7139 u71 71) u99 99),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R Z3023 u51 51) u57 57),Z4422,Z5787⟩⟩,⟨⟨⟨(R u65 Z443 65),Z6282,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1762 u97 97),(R Z7578 u89 89),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z3351,Z5058⟩,⟨⟨(R (R Z772 u71 71) u111 111),Z6664,(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,(R u48 Z2261 48),Z3618,Z5262⟩,⟨⟨(R u119 Z1181 119),Z7019,(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R u54 (R (R (R Z2757 u38 38) u50 50) u53 53) 54),Z3875,Z5574⟩,⟨⟨(R (R Z1513 u85 85) u89 89),(R (R Z7309 u82 82) u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z3075,Z4547,Z5872⟩⟩⟩,⟨⟨⟨⟨Z179,Z6020,Z179,Z179⟩,⟨(R u96 Z1559 96),(R (R Z7402 u82 82) u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z3165,Z4761⟩,⟨⟨Z545,(R Z6362 u82 82),Z545,Z545⟩,⟨(R u48 Z2047 48),(R Z7720 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3434,Z5117⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6841,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R u48 Z2407 48),Z3716,Z5337⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R Z7082 u71 71) u82 82),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,Z2946,Z4123,Z5695⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z6110 u71 71),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1629 32),(R Z7455 u99 99),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z3260 u111 111),(R Z4863 u109 109)⟩,⟨⟨Z628,Z6444,Z628,Z628⟩,(R u10 Z2145 10),Z3496,(R Z5152 u109 109)⟩,⟨⟨Z1015,Z6922,Z1015,Z1015⟩,(R u113 Z2514 113),Z3773,Z5404⟩,⟨⟨Z1411,(R (R Z7118 u71 71) u89 89),Z1411,Z1411⟩,Z2993,Z4246,(R Z5745 u109 109)⟩⟩,⟨⟨⟨Z308,(R Z6238 u82 82),Z308,Z308⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7529 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3323,Z4942⟩,⟨⟨(R Z720 u74 74),(R Z6574 u99 99),(R Z720 u74 74),(R Z720 u74 74)⟩,Z2212,Z3555,Z5236⟩,⟨⟨(R u21 Z1101 21),(R Z6956 u82 82),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2647,Z3858,Z5505⟩,⟨⟨(R u96 Z1458 96),(R Z7155 u71 71),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z3035,Z4446,Z5849⟩⟩,⟨⟨⟨(R u10 Z472 10),(R Z6294 u82 82),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1818,(R Z7598 u99 99),Z1818,Z1818⟩,Z3380,Z5066⟩,⟨⟨Z777,Z6708,Z777,Z777⟩,Z2314,Z3633,Z5266⟩,⟨⟨(R u32 Z1218 32),(R (R Z7057 u71 71) u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u119 Z2822 119),Z3880,Z5585⟩,⟨⟨(R (R Z1517 u85 85) u89 89),(R Z7318 u82 82),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R Z3101 u108 108),Z4666,Z5954⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17339 ok17339)
