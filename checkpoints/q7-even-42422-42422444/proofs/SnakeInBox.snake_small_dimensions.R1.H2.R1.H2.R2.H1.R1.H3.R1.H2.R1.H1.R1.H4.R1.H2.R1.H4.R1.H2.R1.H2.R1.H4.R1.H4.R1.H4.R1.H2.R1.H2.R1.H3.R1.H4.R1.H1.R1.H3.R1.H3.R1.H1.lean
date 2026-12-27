import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s24888 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7379481334988652527632) (lf 1106053) (lf 1106053)) (node (lf 11611185293) (lf 1157532865501102088) (lf 11611185293) (lf 11611185293)) (node (lf 114912858300615) (lf 8781541976481743814682) (lf 114912858300615) (lf 114912858300615)) (lf 7986896979)) (node (node (lf 918828892453707908) (lf 9371765731446508404766) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1499303) (lf 141304022646810) (lf 1499303) (lf 1499303)) (node (lf 14832804037) (lf 8781559997477323096102) (lf 14832804037) (lf 14832804037)) (lf 1144052860663447738)) (node (node (lf 117659959279768) (lf 9150666019036560490540) (lf 117659959279768) (lf 117659959279768)) (node (lf 17114325167) (lf 1157560360137310318) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 1126035162745716846) (lf 8523604059) (lf 8523604059)) (lf 3309863)) (node (node (lf 1315079681447624741) (lf 7896134315027861192776) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1646665) (lf 1126035155900612616) (lf 1646665) (lf 1646665)) (lf 1621357445551554600) (lf 3195245))) (node (node (node (lf 11208302727) (lf 7896134284241535614992) (lf 11208302727) (lf 11208302727)) (node (lf 12819226767) (lf 725164211797442572) (lf 12819226767) (lf 12819226767)) (node (lf 8781650092566125265038) (lf 7453232293481722200100) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139104664461493)) (node (node (lf 927837190414786694) (lf 9298239963929923944478) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416622761) (lf 141304022728740) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 8560181070686570725444) (lf 5973401685) (lf 5973401685)) (lf 9445881521099734106334)) (node (node (lf 6107144219) (lf 7822347324439237607470) (lf 6107144219) (lf 6107144219)) (node (lf 1515697) (lf 6051225685288554807304) (lf 1515697) (lf 1515697)) (lf 778329) (lf 3547567)) (node (node (lf 30239724216359) (lf 9298086866831360507980) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125705) (lf 1126007668377944076) (lf 119310502125705) (lf 119310502125705)) (lf 1958123) (lf 3375481))) (node (node (node (lf 110510650499207) (lf 8043618169236979400728) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174686377) (lf 738678859104550926) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 1126008769500200996) (lf 14027399313) (lf 14027399313)) (lf 69826975260727)) (node (node (lf 114910844559503) (lf 7600959370658021179432) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094124061) (lf 1157552660737228868) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 1126030761880567876) (lf 16711884953) (lf 16711884953)) (lf 3318163)) (node (node (lf 85837127663781805736280076) (lf 8855355988668131672116) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111747322053) (lf 9076536749378697986056) (lf 117111747322053) (lf 117111747322053)) (lf 9445732885817342951584) (lf 3195211)) (node (node (lf 1035927981531652230) (lf 9150548944137946316878) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 181424653697099) (lf 7305793436785970806798) (lf 181424653697099) (lf 181424653697099)) (lf 69826438094895) (lf 878288799225069596))) (node (node (node (lf 1155085) (lf 8043618171436002656284) (lf 1155085) (lf 1155085)) (node (lf 1548469) (lf 747686059164614682) (lf 1548469) (lf 1548469)) (node (lf 51132995625029) (lf 7305793449980110340134) (lf 51132995625029) (lf 51132995625029)) (lf 2039929)) (node (node (lf 98966516727940) (lf 9372026945722454507560) (lf 98966516727940) (lf 98966516727940)) (node (lf 16980091053) (lf 1157555959674814538) (lf 16980091053) (lf 16980091053)) (node (lf 8389369947) (lf 9076743951245441122378) (lf 8389369947) (lf 8389369947)) (lf 3490065)) (node (node (lf 1318945) (lf 9150666024534118629430) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 8781541966586139164680) (lf 47834058006599) (lf 47834058006599)) (lf 16040927463) (lf 3440993)) (node (node (lf 8560118009301034123428) (lf 9372063014101892137072) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 112713566560397) (lf 1125990077131161626) (lf 112713566560397) (lf 112713566560397)) (lf 8855513644349823500462) (lf 6198808649475800924176)))) (node (node (node (node (lf 9463472261) (lf 9371729694952907980816) (lf 9463472261) (lf 9463472261)) (node (lf 846773498580074636) (lf 945844441561317384) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439695047) (lf 1126010967852400666) (lf 122609439695047) (lf 122609439695047)) (lf 64329148440629)) (node (node (lf 43433863553039) (lf 7896107270340352737310) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655861) (lf 1157532867380150308) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003847) (lf 8560235097389424853030) (lf 65426781003847) (lf 65426781003847)) (lf 2072701)) (node (node (lf 1261056277933719577) (lf 7600869301964008489006) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 516145) (lf 141304023400566) (lf 516145) (lf 516145)) (lf 8523604047) (lf 3522857)) (node (node (lf 99517145063557) (lf 8043744296414825070664) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 8781343810401557757964) (lf 40136939708425) (lf 40136939708425)) (lf 128108474212521) (lf 3162479))) (node (node (node (lf 13355835527) (lf 9372026932528314974224) (lf 13355835527) (lf 13355835527)) (node (lf 3288719377) (lf 1157516373094875148) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 9076545771971115532324) (lf 5436448785) (lf 5436448785)) (lf 1135043461982617780)) (node (node (lf 26939175854093) (lf 7379481348182792060968) (lf 26939175854093) (lf 26939175854093)) (node (lf 16711622825) (lf 1157533967026012198) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 9002920942854914785348) (lf 5973385241) (lf 5973385241)) (lf 9445881518900173848766)) (node (node (lf 50031738740763) (lf 9298086850338686091310) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105521) (lf 7748326140072920563720) (lf 2105521) (lf 2105521)) (lf 1827033) (lf 3293509)) (node (node (lf 161631833538599) (lf 9298122895628379537484) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107668906181) (lf 1126035156169048076) (lf 128107668906181) (lf 128107668906181)) (lf 8389533773) (lf 3473785))) (node (node (node (lf 110510650499205) (lf 9372080980121890029592) (lf 110510650499205) (lf 110510650499205)) (node (lf 12483739828) (lf 882794047180668942) (lf 12483739828) (lf 12483739828)) (node (lf 6107603027) (lf 9002920925262728740900) (lf 6107603027) (lf 6107603027)) (lf 13798732086666477846582)) (node (node (lf 7674638256168252833928) (lf 8855355982071061905448) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107765) (lf 141304022990916) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139091) (lf 1126010970805190726) (lf 138003542139091) (lf 138003542139091)) (lf 3482023)) (node (node (lf 14832345243) (lf 8043618185729653817398) (lf 14832345243) (lf 14832345243)) (node (lf 117111478853765) (lf 8560036922513145774088) (lf 117111478853765) (lf 117111478853765)) (lf 1876163) (lf 3162451)) (node (node (lf 57727112241161) (lf 9298239990318203011150) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478226456770) (lf 1126008768023805966) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 132507192090799) (lf 1080971123556745246))) (node (node (node (lf 42334217805837) (lf 9298140883638609985564) (lf 42334217805837) (lf 42334217805837)) (node (lf 2007221) (lf 1157533966220705818) (lf 2007221) (lf 2007221)) (node (lf 12544308438262711230546) (lf 9002893904764476096550) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 113643749955257345633878072)) (node (node (lf 116560313417860) (lf 9371765739143089799212) (lf 116560313417860) (lf 116560313417860)) (node (lf 4228309023) (lf 1044950573076250706) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 1126034060818153546) (lf 6241820701) (lf 6241820701)) (lf 3490073)) (node (node (lf 270353) (lf 7896107285733515526202) (lf 270353) (lf 270353)) (node (lf 179226167279687) (lf 8560199052099731406856) (lf 179226167279687) (lf 179226167279687)) (lf 16577847527) (lf 3539297)) (node (node (lf 8560118009301034107016) (lf 141303619682337) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 990906280989720716) (lf 8781397861293667696666) (lf 990906280989720716) (lf 990906280989720716)) (lf 1974385) (lf 6420178585559972954128)))) (node (node (node (node (lf 1155205) (lf 8043618164838932889616) (lf 1155205) (lf 1155205)) (node (lf 61026049777679) (lf 1157555955245629448) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439694991) (lf 9003056027753991962650) (lf 122609439694991) (lf 122609439694991)) (lf 68727329169461)) (node (node (lf 87420906365063) (lf 9371864810638310735902) (lf 87420906365063) (lf 87420906365063)) (node (lf 8120639541) (lf 1157536165915082788) (lf 8120639541) (lf 8120639541)) (node (lf 14564384967) (lf 9003056034351061729318) (lf 14564384967) (lf 14564384967)) (lf 1153060609204125884)) (node (node (lf 1515673) (lf 7600959373956556062766) (lf 1515673) (lf 1515673)) (node (lf 1564857) (lf 9002641686692668473352) (lf 1564857) (lf 1564857)) (lf 14967070927) (lf 3522871)) (node (node (lf 125906229502117) (lf 9371909869724328706120) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485877828) (lf 7748371178268217606156) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9150666052579048063176) (lf 3457393))) (node (node (node (lf 1122313) (lf 6198808653873847435288) (lf 1122313) (lf 1122313)) (node (lf 7583703081) (lf 1157533965281181708) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 8560172045895129923620) (lf 14027448525) (lf 14027448525)) (lf 2023543)) (node (node (lf 44533509398537) (lf 9371729708147047514152) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685107355) (lf 1157555957258895398) (lf 12685107355) (lf 12685107355)) (node (lf 14564384981) (lf 8781596042767016542276) (lf 14564384981) (lf 14564384981)) (lf 1056889)) (node (node (lf 102265185861787) (lf 9150666020136072118318) (lf 102265185861787) (lf 102265185861787)) (node (lf 1630403) (lf 1125984578364981256) (lf 1630403) (lf 1630403)) (lf 1810641) (lf 3227975)) (node (node (lf 127005875314855) (lf 9298239989218691383372) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560226109437932765320) (lf 8781343811501069385742) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 200119438671948) (lf 3391869))) (node (node (node (lf 110512261177481) (lf 8043492070646436053020) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482805) (lf 1157536164438687758) (lf 1482805) (lf 1482805)) (node (lf 7718232147) (lf 9002956954059747770404) (lf 7718232147) (lf 7718232147)) (lf 136905775308983)) (node (node (lf 14295474329) (lf 8043708250025619996712) (lf 14295474329) (lf 14295474329)) (node (lf 12685107381) (lf 1157555959406379078) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855771) (lf 9076843028238220197958) (lf 138003407855771) (lf 138003407855771)) (lf 3211529)) (node (node (lf 34636696870927) (lf 9371846809433940754486) (lf 34636696870927) (lf 34636696870927)) (node (lf 125907840311429) (lf 7748515291257270468616) (lf 125907840311429) (lf 125907840311429)) (lf 128658297356482) (lf 3490133)) (node (node (lf 101716168335525) (lf 9372081009808703979598) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 1126034056791621646) (lf 1679437) (lf 1679437)) (lf 132507191861423) (lf 1144026468625399884))) (node (node (node (lf 95118293082253) (lf 9150341752166807830558) (lf 95118293082253) (lf 95118293082253)) (node (lf 1396180759832100919) (lf 1157552657918656538) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 121510330785989) (lf 7748524314949199642662) (lf 121510330785989) (lf 121510330785989)) (lf 9445854497302812229816)) (node (node (lf 12282175623) (lf 8043699245025388494892) (lf 12282175623) (lf 12282175623)) (node (lf 8523341855) (lf 1108000964973576225) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 1126030762820091986) (lf 14832853197) (lf 14832853197)) (lf 3440925)) (node (node (lf 1319057) (lf 8855419042361449857082) (lf 1319057) (lf 1319057)) (node (lf 113812943986823) (lf 1126010966644441096) (lf 113812943986823) (lf 113812943986823)) (lf 16577781927) (lf 3260771)) (node (node (lf 12483674284) (lf 1157502079175065608) (lf 12483674284) (lf 12483674284)) (node (lf 44535523106831) (lf 7305793443383040573466) (lf 44535523106831) (lf 44535523106831)) (lf 132507192074449) (lf 8855148803294062952464)))) (node (node (node (node (lf 1613957) (lf 9150485859658302554128) (lf 1613957) (lf 1613957)) (node (lf 131403519221927) (lf 1157560353292206088) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491791) (lf 1126034057596928026) (lf 131406606491791) (lf 131406606491791)) (lf 139104933028021)) (node (node (lf 113811198697607) (lf 9298086841542593069086) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416639157) (lf 1157555957124677668) (lf 12416639157) (lf 12416639157)) (node (lf 14430134471) (lf 9076897053841562697766) (lf 14430134471) (lf 14430134471)) (lf 14093889002893308837950)) (node (node (lf 2080612379) (lf 8855355985369596788782) (lf 2080612379) (lf 2080612379)) (node (lf 1548473) (lf 7453124191697502322696) (lf 1548473) (lf 1548473)) (lf 17114587351) (lf 3440961)) (node (node (lf 1026915284316102788) (lf 9372062992111659581512) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 119310502125765) (lf 9002758782482003574796) (lf 119310502125765) (lf 119310502125765)) (lf 9150666052579047833768) (lf 3277173))) (node (node (node (lf 40134926082057) (lf 7600842268271616311320) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702673) (lf 1157552656979132428) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 7453376408669798318116) (lf 14027432137) (lf 14027432137)) (lf 69827109511255)) (node (node (lf 82209907429036952849055752) (lf 8855256902879259574312) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1532059) (lf 137450094862374) (lf 1532059) (lf 1532059)) (node (lf 14564368585) (lf 8781695121958818873412) (lf 14564368585) (lf 14564368585)) (lf 2105593)) (node (node (lf 119859250970779) (lf 9372062977818008420398) (lf 119859250970779) (lf 119859250970779)) (node (lf 1459212463857270853) (lf 7453223270889304653832) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 2105561) (lf 3457353)) (node (node (lf 819750800968704134) (lf 9372081008709192351820) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1663051) (lf 1125990076325855246) (lf 1663051) (lf 1663051)) (lf 1957999) (lf 3383707))) (node (node (node (lf 7379454313395251101828) (lf 7379454319987958022172) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12416622757) (lf 1157555955648282638) (lf 12416622757) (lf 12416622757)) (node (lf 117661972979906) (lf 1126030759733084196) (lf 117661972979906) (lf 117661972979906)) (lf 1144050661371723958)) (node (node (lf 12147990661) (lf 8855401018067335692328) (lf 12147990661) (lf 12147990661)) (node (lf 12685058221) (lf 141304023007302) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675162) (lf 1126034060549718086) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244303)) (node (node (lf 10671579279) (lf 9371900852629469298742) (lf 10671579279) (lf 10671579279)) (node (lf 8412634141899923931268) (lf 1126007668109508616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443547845) (lf 3539287)) (node (node (lf 97318121808009) (lf 9150666042126304673878) (lf 97318121808009) (lf 97318121808009)) (node (lf 5167947789) (lf 7305649328194964455450) (lf 5167947789) (lf 5167947789)) (lf 131407143362735) (lf 5829855753602429288464))) (node (node (node (lf 774704907479523460) (lf 9150368773764572102686) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416639143) (lf 1107974029354909722) (lf 12416639143) (lf 12416639143)) (node (lf 16443416787) (lf 9076689888258703278118) (lf 16443416787) (lf 16443416787)) (lf 139105067032763)) (node (node (lf 14429905055) (lf 9371864818334892130348) (lf 14429905055) (lf 14429905055)) (node (lf 17114325179) (lf 1157559260223012968) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 1126030764296487016) (lf 16980353237) (lf 16980353237)) (lf 3309861)) (node (node (lf 1315079681447624741) (lf 9372026955618059157562) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 7896134315035445444742) (lf 1126015364691017736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 66528037642313) (lf 3211625)) (node (node (lf 1417261) (lf 738678858701897736) (lf 1417261) (lf 1417261)) (node (lf 61029271330891) (lf 9076680874462378754074) (lf 61029271330891) (lf 61029271330891)) (lf 1153054011731607728) (lf 7379454313390888255504))))) (node (node (node (node (node (lf 1597573) (lf 7600842263873569800208) (lf 1597573) (lf 1597573)) (node (lf 12684992653) (lf 891801246032773128) (lf 12684992653) (lf 12684992653)) (node (lf 131405666967755) (lf 9002902905366661087258) (lf 131405666967755) (lf 131405666967755)) (lf 2007157)) (node (node (lf 1171471) (lf 8043618172535514284062) (lf 1171471) (lf 1171471)) (node (lf 16577388711) (lf 747687708901818404) (lf 16577388711) (lf 16577388711)) (node (lf 16443416773) (lf 9002920926362240368678) (lf 16443416773) (lf 16443416773)) (lf 1144052860663316666)) (node (node (lf 117659959230598) (lf 9298239971626505338924) (lf 117659959230598) (lf 117659959230598)) (node (lf 17114325151) (lf 141304023335022) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 1126035163148370036) (lf 6376054863) (lf 6376054863)) (lf 3326247)) (node (node (lf 99517413531813) (lf 8855365006862502707272) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453701) (lf 6125012663782550487052) (lf 44535120453701) (lf 44535120453701)) (lf 1621361843598065704) (lf 3244397))) (node (node (node (lf 13355786375) (lf 8855364976076177129488) (lf 13355786375) (lf 13355786375)) (node (lf 16040583343) (lf 738678858970333196) (lf 16040583343) (lf 16040583343)) (node (lf 7583965263) (lf 7748380198661611896868) (lf 7583965263) (lf 7583965263)) (lf 134705544077493)) (node (node (lf 927837191354318991) (lf 9372026940224896368670) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622745) (lf 882796797234806822) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 1126008771647684676) (lf 8120901719) (lf 8120901719)) (lf 9445881521099734106302)) (node (node (lf 50031738724379) (lf 7896134300734210031662) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515681) (lf 6125012661583527231496) (lf 1515681) (lf 1515681)) (lf 761945) (lf 3178821)) (node (node (lf 1324087980348211239) (lf 8855392030659290234956) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128106595147913) (lf 8560181039900245147660) (lf 128106595147913) (lf 128106595147913)) (lf 16846250187) (lf 3408249))) (node (node (node (lf 92919001325703) (lf 8043699234030272217112) (lf 92919001325703) (lf 92919001325703)) (node (lf 16174686353) (lf 1157515273717448718) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 7748542328248197529636) (lf 16174948497) (lf 16174948497)) (lf 65428660084791)) (node (node (lf 97316510998665) (lf 7896107275837910876200) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107771) (lf 1157555959272161348) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 9076897070334237114436) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 10478164998020239958028) (lf 9371864822732938641460) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 125907840344261) (lf 1125990075923202056) (lf 125907840344261) (lf 125907840344261)) (lf 2900082) (lf 3244363)) (node (node (lf 1384489) (lf 9298122896727891165262) (lf 1384489) (lf 1384489)) (node (lf 181425459003467) (lf 7453367389375915655182) (lf 181425459003467) (lf 181425459003467)) (lf 1648386740367253582) (lf 878297595452440606))) (node (node (node (lf 24740957921293) (lf 9371783744745506291740) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443220149) (lf 1157516374034399258) (lf 16443220149) (lf 16443220149)) (node (lf 64327135158341) (lf 7453367402570055188518) (lf 64327135158341) (lf 64327135158341)) (lf 66528440393833)) (node (node (lf 116558702772356) (lf 9298275998224501112872) (lf 116558702772356) (lf 116558702772356)) (node (lf 4228341791) (lf 1157559258209747018) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 1126015369120202826) (lf 6241869853) (lf 6241869853)) (lf 3522833)) (node (node (lf 270367) (lf 9372026953419035902006) (lf 270367) (lf 270367)) (node (lf 1468220762757857351) (lf 9002902895471056437256) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 16577798375) (lf 3473761)) (node (node (lf 8560081976655523119240) (lf 9372081028500401651824) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 990906280989769924) (lf 7231871359099246788634) (lf 990906280989769924) (lf 990906280989769924)) (lf 9372026984762365821102) (lf 7379400270195359711248)))) (node (node (node (node (lf 1122437) (lf 7379517363785671557136) (lf 1122437) (lf 1122437)) (node (lf 1433647) (lf 1044923633363648520) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 8560235090792355086362) (lf 131405532717255) (lf 131405532717255)) (lf 68727597867093)) (node (node (lf 43433863667727) (lf 9150485867354883948574) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655833) (lf 891802896977936420) (lf 3825655833) (lf 3825655833)) (node (lf 12618104422856315822162) (lf 9002956955159259398182) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 14020102025498824769596)) (node (node (lf 10330573028833030774792) (lf 7379517380278345973806) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 466993) (lf 7305541231908302716936) (lf 466993) (lf 466993)) (lf 6375989279) (lf 3391797)) (node (node (lf 125906229469349) (lf 8855401035659521736776) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259986953) (lf 1125984578633416716) (lf 57729259986953) (lf 57729259986953)) (lf 136905372803273) (lf 3211631))) (node (node (node (lf 1368199) (lf 9298275985030361579536) (lf 1368199) (lf 1368199)) (node (lf 3288703017) (lf 882794047046451212) (lf 3288703017) (lf 3288703017)) (node (lf 7583965257) (lf 1125991177313894436) (lf 7583965257) (lf 7583965257)) (lf 1117027413064843444)) (node (node (lf 44531361898509) (lf 7600842277067709333544) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711622809) (lf 945847192018108454) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 9076707919149887209540) (lf 8120901705) (lf 8120901705)) (lf 2105473)) (node (node (lf 6107389979) (lf 9371873826633658515502) (lf 6107389979) (lf 6107389979)) (node (lf 2105505) (lf 8559982879317617229832) (lf 2105505) (lf 2105505)) (lf 1827025) (lf 3342661)) (node (node (lf 100617059377319) (lf 8855419052257054507084) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595131529) (lf 6051225688587089690638) (lf 128106595131529) (lf 128106595131529)) (lf 8389533741) (lf 3506553))) (node (node (node (lf 92919001325701) (lf 6420178592157042720796) (lf 92919001325701) (lf 92919001325701)) (node (lf 1491124) (lf 1157532865903755278) (lf 1491124) (lf 1491124)) (node (lf 7718215763) (lf 9076707901557701165092) (lf 7718215763) (lf 7718215763)) (lf 13798705064518622036022)) (node (node (lf 679963) (lf 9298077839840896450600) (lf 679963) (lf 679963)) (node (lf 4094009373) (lf 1157536168196784198) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 9002956972751445442630) (lf 122610245066955) (lf 122610245066955)) (lf 3514795)) (node (node (lf 12684861581) (lf 7896107283534492270646) (lf 12684861581) (lf 12684861581)) (node (lf 125907571875973) (lf 1125991175434846216) (lf 125907571875973) (lf 125907571875973)) (lf 1925351) (lf 3277139)) (node (node (lf 57727112224777) (lf 9372026966613175435342) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053955576194228418) (lf 1126015365093670926) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 140203907735783) (lf 981891932425502760))) (node (node (node (lf 1207006484530069517) (lf 9371927859933582409756) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16443154597) (lf 909815645750247450) (lf 16443154597) (lf 16443154597)) (node (lf 12544308438262711230532) (lf 9076680881059448520742) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 136905775554793)) (node (node (lf 10671562887) (lf 8043618180232095678508) (lf 10671562887) (lf 10671562887)) (node (lf 8523341879) (lf 1157552661676752978) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 1126035160329797706) (lf 8389369933) (lf 8389369933)) (lf 3522841)) (node (node (lf 1319071) (lf 8043681238323460374586) (lf 1319071) (lf 1319071)) (node (lf 179226167328839) (lf 8781559980984648679432) (lf 179226167328839) (lf 179226167328839)) (lf 16040911047) (lf 3162467)) (node (node (lf 12550791341) (lf 17249026081) (lf 12550791341) (lf 12550791341)) (node (lf 1695823) (lf 9002758790178584969242) (lf 1695823) (lf 1695823)) (lf 7584211049) (lf 6641539514444890226704)))) (node (node (node (node (lf 11074117765) (lf 7527172381168909221904) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 1098966828892192776) (lf 11879702695) (lf 11879702695)) (node (lf 131405532717199) (lf 1126027460527063066) (lf 131405532717199) (lf 131405532717199)) (lf 13724918087124272185396)) (node (node (lf 96216999387271) (lf 7896134291938117009438) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825541145) (lf 945846092506480676) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068499) (lf 9076843010646034153510) (lf 135804653068499) (lf 135804653068499)) (lf 2089087)) (node (node (lf 12416393353) (lf 8855337970971087274030) (lf 12416393353) (lf 12416393353)) (node (lf 1564849) (lf 9076428662987640897544) (lf 1564849) (lf 1564849)) (lf 17114587355) (lf 3359035)) (node (node (lf 125905692565637) (lf 9298239987019668127816) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135754527527676485877768) (lf 9002749775282748817420) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9150666052579048063144) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 7526974227183351070744) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703057) (lf 1157536164304470028) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 9002893903664964468772) (lf 14027448521) (lf 14027448521)) (lf 69827109511283)) (node (node (lf 82208726765350394861289480) (lf 8855247895680004816936) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16845873339) (lf 1098969579348983846) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 9002956971651933814852) (lf 14564384969) (lf 14564384969)) (lf 1056881)) (node (node (lf 119857371906203) (lf 9298239972726016966702) (lf 119857371906203) (lf 119857371906203)) (node (lf 1663171) (lf 6125057697579801018376) (lf 1663171) (lf 1663171)) (lf 2105565) (lf 3260743)) (node (node (lf 127004935774343) (lf 9372026965513663807564) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262138234951729288) (lf 1125984578767634446) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 200119438671916) (lf 3416479))) (node (node (node (lf 110512261243017) (lf 8855148809891132719132) (lf 110512261243017) (lf 110512261243017)) (node (lf 11363716799950966136868) (lf 945844441963970574) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7718264915) (lf 9076743930354720194596) (lf 7718264915) (lf 7718264915)) (lf 140204310323383)) (node (node (lf 12147957893) (lf 8855364989270316662824) (lf 12147957893) (lf 12147957893)) (node (lf 12685107373) (lf 1157559257941311558) (lf 12685107373) (lf 12685107373)) (node (lf 138003407790235) (lf 1126027463479853126) (lf 138003407790235) (lf 138003407790235)) (lf 3293449)) (node (node (lf 52228882915343) (lf 9371864823832450269238) (lf 52228882915343) (lf 52228882915343)) (node (lf 125908377182341) (lf 8560172030501967134728) (lf 125908377182341) (lf 125908377182341)) (lf 16443580645) (lf 3539285)) (node (node (lf 128104447402149) (lf 9150666041026793046100) (lf 128104447402149) (lf 128104447402149)) (node (lf 5167996997) (lf 1126035156303265806) (lf 5167996997) (lf 5167996997)) (lf 140203773485263) (lf 1144046259834699888))) (node (node (node (lf 112711552868493) (lf 7527046288075924013086) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639143) (lf 1071945232335880218) (lf 12416639143) (lf 12416639143)) (node (lf 14832804051) (lf 8560181054193896308774) (lf 14832804051) (lf 14832804051)) (lf 9445854497302006923448)) (node (node (lf 14429659271) (lf 8855355984270085161004) (lf 14429659271) (lf 14429659271)) (node (lf 12819325111) (lf 1108000965712068690) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 9076897078030818508882) (lf 16980353243) (lf 16980353243)) (lf 3408159)) (node (node (lf 1351717) (lf 9150566947541339553850) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 8560235080896750436360) (lf 118210990497927) (lf 118210990497927)) (lf 15503777959) (lf 3309923)) (node (node (lf 15704899756) (lf 725157614459142152) (lf 15704899756) (lf 15704899756)) (node (lf 52232104534087) (lf 8560172040397571784730) (lf 52232104534087) (lf 52232104534087)) (lf 132507192074417) (lf 9150296708473952649232)))) (node (node (node (node (lf 13221798021) (lf 8043699229632225706000) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 137449759113224) (lf 12819226791) (lf 12819226791)) (node (lf 8781650092566125297862) (lf 1126035157108572186) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905641205941)) (node (node (lf 113811198828687) (lf 9371873817837565493278) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639145) (lf 1157559255659610148) (lf 12416639145) (lf 12416639145)) (node (lf 16577650899) (lf 1126034058402234406) (lf 16577650899) (lf 16577650899)) (lf 14093889002892771967038)) (node (node (lf 32437673631771) (lf 9150503890549486485550) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548465) (lf 7748272096877392019464) (lf 1548465) (lf 1548465)) (lf 14967038111) (lf 3473729)) (node (node (lf 1026919682362613892) (lf 9372081006510169096264) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128106595147973) (lf 1125991175703281676) (lf 128106595147973) (lf 128106595147973)) (lf 9150666052578913616040) (lf 3211639))) (node (node (node (lf 1188989886728896521) (lf 7379517368183718068248) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879686313) (lf 1157559254048997388) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 7748524313849688014884) (lf 16174948557) (lf 16174948557)) (lf 69827109511223)) (node (node (lf 79724190736521) (lf 9150404808059149271080) (lf 79724190736521) (lf 79724190736521)) (node (lf 2056379) (lf 141304022745126) (lf 2056379) (lf 2056379)) (node (lf 16711885013) (lf 9076843027138708570180) (lf 16711885013) (lf 16711885013)) (lf 2105585)) (node (node (lf 1286173) (lf 9372080992216517935150) (lf 1286173) (lf 1286173)) (node (lf 178125984563269) (lf 7748371176069194350600) (lf 178125984563269) (lf 178125984563269)) (lf 1777825) (lf 3490121)) (node (node (lf 1035927981531660455) (lf 8855392031758801862734) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 50033081294923) (lf 8560036925811680657422) (lf 50033081294923) (lf 50033081294923)) (lf 69826572574799) (lf 3506559))) (node (node (node (lf 7379454317793297612932) (lf 7379472334386467536924) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515701) (lf 1157559254183215118) (lf 1515701) (lf 1515701)) (node (lf 119860996235458) (lf 9076897052742051069988) (lf 119860996235458) (lf 119860996235458)) (lf 1144050661371592886)) (node (node (lf 14295474309) (lf 9150548923247225389096) (lf 14295474309) (lf 14295474309)) (node (lf 12685058205) (lf 945866983227408458) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029609626) (lf 1126035160061362246) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408145)) (node (node (lf 122606218076303) (lf 9371909859828724056118) (lf 122606218076303) (lf 122606218076303)) (node (lf 8412670170696942895236) (lf 7453376393276635529224) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443547813) (lf 3318163)) (node (node (lf 128104984289417) (lf 9298239994716249522262) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912724082885) (lf 8560027925209495666714) (lf 114912724082885) (lf 114912724082885)) (lf 140203773255855) (lf 6862873421732043227152))) (node (node (node (lf 918820095555379332) (lf 9297942726354516951070) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819292327) (lf 137449288507418) (lf 12819292327) (lf 12819292327)) (node (lf 134704738771141) (lf 1126008769634418726) (lf 134704738771141) (lf 134704738771141)) (lf 140204578791611)) (node (node (lf 14429905031) (lf 7896134299634698403884) (lf 14429905031) (lf 14429905031)) (node (lf 12819292335) (lf 1157560359734657128) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 1126034062831419496) (lf 14832803997) (lf 14832803997)) (lf 3326245)) (node (node (lf 160531650773029) (lf 8855355999663247949896) (lf 160531650773029) (lf 160531650773029)) (node (lf 8486430125394151096454) (lf 1126027459319103496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66528037642281) (lf 3309929)) (node (node (lf 3020201997) (lf 747686057956655112) (lf 3020201997) (lf 3020201997)) (node (lf 61028197556239) (lf 1126007669317468186) (lf 61028197556239) (lf 61028197556239)) (lf 1153054011328954544) (lf 8855193839290336739344))))) (node (node (node (node (node (lf 1597575) (lf 8855220860888101011472) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 1157533965012746248) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 9076689881661633511450) (lf 114912858300559) (lf 114912858300559)) (lf 68727597867123)) (node (node (lf 25840603766799) (lf 9371783745845017919518) (lf 25840603766799) (lf 25840603766799)) (node (lf 2023607) (lf 1157516374705487908) (lf 2023607) (lf 2023607)) (node (lf 9003002018649834406084) (lf 9076707902657212792870) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1135045110511911098)) (node (node (lf 117659959279750) (lf 9372026947921477763116) (lf 117659959279750) (lf 117659959279750)) (node (lf 516157) (lf 1157560360539963508) (lf 516157) (lf 516157)) (lf 8523604055) (lf 3424553)) (node (node (lf 95119098552453) (lf 9150512912042392404040) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964805) (lf 7305604284502109274124) (lf 48933166964805) (lf 48933166964805)) (lf 128108608430249) (lf 3309933))) (node (node (node (lf 1171591) (lf 9150512881256066826256) (lf 1171591) (lf 1171591)) (node (lf 16040452239) (lf 1157515273583230988) (lf 16040452239) (lf 16040452239)) (node (lf 5436465169) (lf 8560036937906308562980) (lf 5436465169) (lf 5436465169)) (lf 1135043461982748884)) (node (node (lf 927837191354310790) (lf 7527046293573482151976) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16711622837) (lf 1157532867514368038) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 7748542345840383574084) (lf 5973401625) (lf 5973401625)) (lf 9445881521099733975230)) (node (node (lf 3959676955) (lf 8855364992568851546158) (lf 3959676955) (lf 3959676955)) (node (lf 2105529) (lf 7231817306008113594376) (lf 2105529) (lf 2105529)) (lf 106390194915959185433296928) (lf 3195205)) (node (node (lf 161631296618535) (lf 9371900864724097204300) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107132035269) (lf 1126008767889588236) (lf 128107132035269) (lf 128107132035269)) (lf 2056427) (lf 3424633))) (node (node (node (lf 110512261111943) (lf 9371864807339775852568) (lf 110512261111943) (lf 110512261111943)) (node (lf 12550856885) (lf 747686058359308302) (lf 12550856885) (lf 12550856885)) (node (lf 1728595) (lf 8560199067492894195748) (lf 1728595) (lf 1728595)) (lf 69826975031351)) (node (node (lf 7674638256168252850316) (lf 9150485872852442087464) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094074925) (lf 1157559257807093828) (lf 4094074925) (lf 4094074925)) (node (lf 50033349713947) (lf 1126034060415500356) (lf 50033349713947) (lf 50033349713947)) (lf 3416479)) (node (node (lf 10537361549) (lf 8855392017465150701620) (lf 10537361549) (lf 10537361549)) (node (lf 112713432342661) (lf 7231871349203642138632) (lf 112713432342661) (lf 112713432342661)) (lf 1892581) (lf 3293515)) (node (node (lf 22542605918217) (lf 9371909873022863589454) (lf 22542605918217) (lf 22542605918217)) (node (lf 181425459019851) (lf 7748515294555805351950) (lf 181425459019851) (lf 181425459019851)) (lf 1648386740367253550) (lf 918841536971112478))) (node (node (node (lf 42333143965709) (lf 7527172387765978988572) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482917) (lf 882794047985975322) (lf 1482917) (lf 1482917)) (node (lf 64327403610181) (lf 7748515307749944885286) (lf 64327403610181) (lf 64327403610181)) (lf 113643749955258445950812216)) (node (node (lf 116560313417880) (lf 9372062974519473537064) (lf 116560313417880) (lf 116560313417880)) (node (lf 8523341883) (lf 1157560357721391178) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 9003056054142271029322) (lf 6241820749) (lf 6241820749)) (lf 3408153)) (node (node (lf 270365) (lf 9372062982216054931510) (lf 270365) (lf 270365)) (node (lf 1468220762757857351) (lf 1126008767621152776) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 15638257863) (lf 3490145)) (node (node (lf 8560118005452542083208) (lf 9372081032898448162936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8117504253868195217548) (lf 7305658335394219212826) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9372026984762097385646) (lf 7526974222785304559632)))) (node (node (node (node (lf 11074084997) (lf 9371765723749927010320) (lf 11074084997) (lf 11074084997)) (node (lf 26941189316623) (lf 1157552656710696968) (lf 26941189316623) (lf 26941189316623)) (node (lf 113813078204559) (lf 9002956948562189631514) (lf 113813078204559) (lf 113813078204559)) (lf 68727597867061)) (node (node (lf 1216014783430656015) (lf 9150503881753393463326) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8120639543) (lf 1157533966891794468) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415315) (lf 9076743931454231822374) (lf 135804250415315) (lf 135804250415315)) (lf 1153060609606975676)) (node (node (lf 10330573028833030774792) (lf 7600878309163263246382) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 96718788214909369626001440) (lf 7453115184498247565320) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8523603999) (lf 3424565)) (node (node (lf 125905424130181) (lf 9150548940839411433544) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259970569) (lf 7231862344203410636812) (lf 57729259970569) (lf 57729259970569)) (lf 136905372803241) (lf 3244399))) (node (node (node (lf 1630343) (lf 9372062961325334003728) (lf 1630343) (lf 1630343)) (node (lf 3288702993) (lf 1157532865769537548) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 7453367401470543560740) (lf 5436416017) (lf 5436416017)) (lf 1135041811574325428)) (node (node (lf 26939175854089) (lf 8855220874082240544808) (lf 26939175854089) (lf 26939175854089)) (node (lf 1414164371881811994) (lf 1157540564095877158) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 5973286937) (lf 1126010970670972996) (lf 5973286937) (lf 5973286937)) (lf 1056895)) (node (node (lf 120409073885339) (lf 8855392014166615818286) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445588753034933305504) (lf 8781343808202534502408) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 2105567) (lf 3162439)) (node (node (lf 96218610196615) (lf 9298140910026889052236) (lf 96218610196615) (lf 96218610196615)) (node (lf 8560262142083443769540) (lf 6125012664882062114830) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7583932461) (lf 3187075))) (node (node (node (lf 110511187370117) (lf 6862900449926877265948) (lf 110511187370117) (lf 110511187370117)) (node (lf 1523892) (lf 891801246435426318) (lf 1523892) (lf 1523892)) (node (lf 63228026216531) (lf 1126010968523489316) (lf 63228026216531) (lf 63228026216531)) (lf 13798732086116386258998)) (node (node (lf 10537345157) (lf 9371864816135868874792) (lf 10537345157) (lf 10537345157)) (node (lf 8389107757) (lf 1157540566243360838) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855819) (lf 9076743949046417866822) (lf 138003407855819) (lf 138003407855819)) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 8855337975369133785142) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125908377247941) (lf 7305793433487435923464) (lf 125908377247941) (lf 125908377247941)) (lf 1892547) (lf 3293523)) (node (node (lf 89464347826477860678565896) (lf 9298276019115222040654) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1053962173263995074) (lf 1126027459721756686) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 140203907735759) (lf 1144021519950659638))) (node (node (node (lf 1207006484530167821) (lf 9372026939125384740892) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1499191) (lf 945844442769276954) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 1126007670122774566) (lf 119311307530437) (lf 119311307530437)) (lf 136905775456473)) (node (node (lf 12282224793) (lf 7527172396562072010796) (lf 12282224793) (lf 12282224793)) (node (lf 4228243487) (lf 1071972170840522834) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 9003056058540317540434) (lf 8389369885) (lf 8389369885)) (lf 3375389)) (node (node (lf 1319069) (lf 8043708259921224646714) (lf 1319069) (lf 1319069)) (node (lf 118211393167559) (lf 9002920909869565952008) (lf 118211393167559) (lf 118211393167559)) (lf 16040911015) (lf 3195235)) (node (node (lf 15772115117) (lf 16778535041) (lf 15772115117) (lf 15772115117)) (node (lf 44535523139655) (lf 9076545766473557393434) (lf 44535523139655) (lf 44535523139655)) (lf 7584211025) (lf 6715326490739862650896)))) (node (node (node (node (lf 13221601413) (lf 7600959357463881646096) (lf 13221601413) (lf 13221601413)) (node (lf 11879702671) (lf 1157559253780561928) (lf 11879702671) (lf 11879702671)) (node (lf 122609439662223) (lf 9076870025646728658970) (lf 122609439662223) (lf 122609439662223)) (lf 13724936101522781667380)) (node (node (lf 113809185431687) (lf 8855364983772758523934) (lf 113809185431687) (lf 113809185431687)) (node (lf 8120639529) (lf 1157540563961659428) (lf 8120639529) (lf 8120639529)) (node (lf 14967038163) (lf 1126027461332369446) (lf 14967038163) (lf 14967038163)) (lf 69826975227967)) (node (node (lf 14563877001) (lf 9150485876150976970798) (lf 14563877001) (lf 14563877001)) (node (lf 1564833) (lf 1125976881783472136) (lf 1564833) (lf 1564833)) (lf 14967070879) (lf 3350935)) (node (node (lf 810742502202318980) (lf 9372026963314640552008) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99135754527527676485861384) (lf 1125990076191637516) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8855486620552901755048) (lf 3506545))) (node (node (node (lf 40133852274697) (lf 6198817661073102192664) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702701) (lf 945844441829752844) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 9076680879959936892964) (lf 16174948559) (lf 16174948559)) (lf 66528440377431)) (node (node (lf 82209907429036952849072140) (lf 7379517376979811090472) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107355) (lf 1107976778603741222) (lf 12685107355) (lf 12685107355)) (node (lf 16711885015) (lf 9076743947946906239044) (lf 16711885015) (lf 16711885015)) (lf 2105599)) (node (node (lf 981886983952629915) (lf 9372026949020989390894) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1728707) (lf 7231862342004387381256) (lf 1728707) (lf 1728707)) (lf 1810593) (lf 3293511)) (node (node (lf 127005875364007) (lf 9298276018015710412876) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560262142083443769480) (lf 6125057700878335901710) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 200118633070636) (lf 3441021))) (node (node (node (lf 6198790635083801870468) (lf 9297870667660967264284) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1387172460931514421) (lf 945833995731091470) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 12470512453668972429395) (lf 1126015366570065956) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 135805189939383)) (node (node (lf 14295441541) (lf 9150512894450206359592) (lf 14295441541) (lf 14295441541)) (node (lf 12685107357) (lf 1157560357452955718) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675210) (lf 1126030762014785606) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244301)) (node (node (lf 52231030431771) (lf 7896134305132256542774) (lf 52231030431771) (lf 52231030431771)) (node (lf 8412670172896167502018) (lf 8781532959386884407304) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638241477) (lf 3424599)) (node (node (lf 128105521160359) (lf 9298239993616737894484) (lf 128105521160359) (lf 128105521160359)) (node (lf 42336231399437) (lf 6125057707475405668378) (lf 42336231399437) (lf 42336231399437)) (lf 140203773452495) (lf 1144052856904466556))) (node (node (node (lf 112711552835717) (lf 7379481342685233922078) (lf 112711552835717) (lf 112711552835717)) (node (lf 1515703) (lf 1157555956453589018) (lf 1515703) (lf 1515703)) (node (lf 134704470319301) (lf 8781541983078813581350) (lf 134704470319301) (lf 134704470319301)) (lf 9445854496202495295672)) (node (node (lf 14429905049) (lf 9150503889449974857772) (lf 14429905049) (lf 14429905049)) (node (lf 12819325103) (lf 141304023105618) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 1126034061355024466) (lf 14832853149) (lf 14832853149)) (lf 3178789)) (node (node (lf 29140078370853) (lf 9298140900131284402234) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023109831) (lf 8781596009781667708936) (lf 127008023109831) (lf 127008023109831)) (lf 9076870068535266164902) (lf 3342691)) (node (node (lf 15704998060) (lf 1157503178686709768) (lf 15704998060) (lf 15704998060)) (node (lf 61028197556295) (lf 8781532969282489057306) (lf 61028197556295) (lf 61028197556295)) (lf 132507191877809) (lf 9297870661063897497616)))) (node (node (node (node (lf 9597689991) (lf 9298077826646756917264) (lf 9597689991) (lf 9597689991)) (node (lf 11745419407) (lf 141304022499336) (lf 11745419407) (lf 11745419407)) (node (lf 8191291231262545068174) (lf 7231871364596804927524) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905641074869)) (node (node (lf 783713206245908614) (lf 8855419026968287068190) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416639129) (lf 1157560355171254308) (lf 12416639129) (lf 12416639129)) (node (lf 16577650887) (lf 1126035157913878566) (lf 16577650887) (lf 16577650887)) (lf 140204578889967)) (node (node (lf 50029859676187) (lf 9298077843139431333934) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548449) (lf 9076437670186895654920) (lf 1548449) (lf 1548449)) (lf 17114587343) (lf 3506497)) (node (node (lf 1026919682631049348) (lf 8855365009061525962828) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 110514274869385) (lf 7305793435686459179020) (lf 110514274869385) (lf 110514274869385)) (lf 16846282987) (lf 3252619))) (node (node (node (lf 1188989886728962057) (lf 9371765728147973521432) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879686289) (lf 141304022532108) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 9002902910864219226148) (lf 14027432081) (lf 14027432081)) (lf 66528440148023)) (node (node (lf 97316511015049) (lf 9371765736944066543656) (lf 97316511015049) (lf 97316511015049)) (node (lf 16845856923) (lf 1157533969039278148) (lf 16845856923) (lf 16845856923)) (node (lf 14564368537) (lf 1126027463345635396) (lf 14564368537) (lf 14564368537)) (lf 3187075)) (node (node (lf 33537051025421) (lf 9371765743541136310324) (lf 33537051025421) (lf 33537051025421)) (node (lf 178126521434181) (lf 8560027915313891016712) (lf 178126521434181) (lf 178126521434181)) (lf 2105553) (lf 3539273)) (node (node (lf 1035923583082487942) (lf 8043744299713359953998) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1486237360290627659) (lf 9076545759876487626766) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 69826572574767) (lf 3539327))) (node (node (node (lf 7379454317793767399558) (lf 7527046286976412385308) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16443187381) (lf 141304022548494) (lf 16443187381) (lf 16443187381)) (node (lf 119861130453186) (lf 1126034058268016676) (lf 119861130453186) (lf 119861130453186)) (lf 1117028512710705334)) (node (node (lf 14295670941) (lf 9150666016837537234984) (lf 14295670941) (lf 14295670941)) (node (lf 16980091061) (lf 1157540566511796298) (lf 16980091061) (lf 16980091061)) (node (lf 9224362949183415074970) (lf 8560235117180634153034) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3440913)) (node (node (lf 14966579343) (lf 8855419040162426601526) (lf 14966579343) (lf 14966579343)) (node (lf 8412670172895966150788) (lf 7748524298456525225992) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15369543845) (lf 3375457)) (node (node (lf 128105521160329) (lf 9372026971011221946454) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912724082829) (lf 8781388854094412939290) (lf 114912724082829) (lf 114912724082829)) (lf 9372026984762366017742) (lf 8043465042451602014224))) (node (node (node (lf 918828891648401540) (lf 9371729702649489375262) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1564855) (lf 137449759260698) (lf 1564855) (lf 1564855)) (node (lf 14564368581) (lf 7748542329347709157414) (lf 14564368581) (lf 14564368581)) (lf 140204578660539)) (node (node (lf 100066162573446) (lf 8855364991469339918380) (lf 100066162573446) (lf 100066162573446)) (node (lf 12819292319) (lf 141304023285864) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 1126035162343063656) (lf 16980353229) (lf 16980353229)) (lf 3162407)) (node (node (lf 160532187643941) (lf 9298077857433082495048) (lf 160532187643941) (lf 160532187643941)) (node (lf 8486466154191170060422) (lf 1126030757854035976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129453998121) (lf 3342697)) (node (node (lf 11879686309) (lf 1157516372826439688) (lf 11879686309) (lf 11879686309)) (node (lf 61029271330887) (lf 7748524308352129875994) (lf 61029271330887) (lf 61029271330887)) (lf 7986913395) (lf 9150341744470226436112))))) (node (node (node (node (node (lf 13020217476) (lf 9150368766067990708240) (lf 13020217476) (lf 13020217476)) (node (lf 103915460010125) (lf 1157536164036034568) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858267791) (lf 1126008768829112346) (lf 114912858267791) (lf 114912858267791)) (lf 68727329415253)) (node (node (lf 43432789811215) (lf 7600959365160463040542) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819292327) (lf 882795697723179044) (lf 12819292327) (lf 12819292327)) (node (lf 1761367) (lf 1126010968657707046) (lf 1761367) (lf 1761367)) (lf 1144052309766652090)) (node (node (lf 1253401) (lf 9372080991117006307372) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 141304023384180) (lf 516153) (lf 516153)) (lf 6376054815) (lf 3457321)) (node (node (lf 125905692598437) (lf 9371873840927309676616) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259987013) (lf 7453178237092054122508) (lf 57729259987013) (lf 57729259987013)) (lf 136904835899593) (lf 3342701))) (node (node (node (lf 11208351879) (lf 9371873810140984098832) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715618958) (lf 747686058225090572) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448841) (lf 9002758795676143108132) (lf 5436448841) (lf 5436448841)) (lf 1135043461982748852)) (node (node (lf 9346855575561) (lf 8855211866882985787432) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416524441) (lf 891803996489564198) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 8781560013969997512772) (lf 8120901717) (lf 8120901717)) (lf 9445881521099197104318)) (node (node (lf 6107160603) (lf 9150512897748741242926) (lf 6107160603) (lf 6107160603)) (node (lf 1450145) (lf 7305604282303086018568) (lf 1450145) (lf 1450145)) (lf 1827037) (lf 3227973)) (node (node (lf 161631833489447) (lf 8855401037858544992332) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912455598217) (lf 1126015364959453196) (lf 114912455598217) (lf 114912455598217)) (lf 1925323) (lf 3449251))) (node (node (node (lf 92918464454789) (lf 9372026936926361485336) (lf 92918464454789) (lf 92918464454789)) (node (lf 12483739828) (lf 1157516373229092878) (lf 12483739828) (lf 12483739828)) (node (lf 5839167571) (lf 8781559996377811468324) (lf 5839167571) (lf 5839167571)) (lf 13798732086666477846614)) (node (node (lf 7674638256168252850312) (lf 9371846801737359360040) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094074909) (lf 1157560357318737988) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439179) (lf 1126035159927144516) (lf 121510733439179) (lf 121510733439179)) (lf 3449251)) (node (node (lf 12684861595) (lf 9372026952319524274228) (lf 12684861595) (lf 12684861595)) (node (lf 125908377215173) (lf 7453232278088559411208) (lf 125908377215173) (lf 125908377215173)) (lf 1925349) (lf 3342667)) (node (node (lf 57727112241189) (lf 9150666037728258162766) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416455883) (lf 1126007668512161806) (lf 120410416455883) (lf 120410416455883)) (lf 1648379043718479918) (lf 927848736225869854))) (node (node (node (lf 42334217707533) (lf 9371864809538799108124) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443154597) (lf 891801247240732698) (lf 16443154597) (lf 16443154597)) (node (lf 64327672045637) (lf 8560172046994641551398) (lf 64327672045637) (lf 64327672045637)) (lf 113643749955258445145505848)) (node (node (lf 116560313385092) (lf 9372080988917983051816) (lf 116560313385092) (lf 116560313385092)) (node (lf 4228309039) (lf 141304023040074) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 1126027463748288586) (lf 8389369941) (lf 8389369941)) (lf 3424537)) (node (node (lf 270361) (lf 9372080996614564446262) (lf 270361) (lf 270361)) (node (lf 179225630408775) (lf 7748542312855034740744) (lf 179225630408775) (lf 179225630408775)) (lf 15638257831) (lf 3514795)) (node (node (lf 8560118009301034123400) (lf 141303216980001) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 990906280989769868) (lf 8560036932408750424090) (lf 990906280989769868) (lf 990906280989769868)) (lf 9372022478413690945710) (lf 6198817656675055681552)))) (node (node (node (node (lf 13221568645) (lf 7527109330774125920272) (lf 13221568645) (lf 13221568645)) (node (lf 34637770711055) (lf 1071945231127920648) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491851) (lf 1126015365898977306) (lf 131406606491851) (lf 131406606491851)) (lf 66528305913909)) (node (node (lf 1216014783430770703) (lf 9298077834343338311710) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825639449) (lf 909817295487451172) (lf 3825639449) (lf 3825639449)) (node (lf 14564384979) (lf 1126015366704283686) (lf 14564384979) (lf 14564384979)) (lf 1153060609606779068)) (node (node (lf 1253513) (lf 8043618181331607306286) (lf 1253513) (lf 1253513)) (node (lf 1564861) (lf 7748263089678137262088) (lf 1564861) (lf 1564861)) (lf 14967070935) (lf 3506485)) (node (node (lf 99517413499013) (lf 9298122893429356281928) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 7453223273088327909388) (lf 57729796874249) (lf 57729796874249)) (lf 136904835670185) (lf 3285391))) (node (node (node (lf 13356032135) (lf 9372080975723843518480) (lf 13356032135) (lf 13356032135)) (node (lf 3288670225) (lf 891801246301208588) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 7748515306650433257508) (lf 7583965201) (lf 7583965201)) (lf 9298276040562678857908)) (node (node (lf 44531361898505) (lf 9150368779262130241576) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548475) (lf 1157552658723962918) (lf 1548475) (lf 1548475)) (node (lf 8120901657) (lf 8560235113882099269700) (lf 8120901657) (lf 8120901657)) (lf 1056893)) (node (node (lf 120409073901723) (lf 9371900848231422787630) (lf 120409073901723) (lf 120409073901723)) (node (lf 1614019) (lf 9076491713382424199176) (lf 1614019) (lf 1614019)) (lf 1826977) (lf 3211591)) (node (node (lf 100616656707719) (lf 9150666036628746534988) (lf 100616656707719) (lf 100616656707719)) (node (lf 7969930299079227113608) (lf 7231817309306648477710) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8389238829) (lf 3219847))) (node (node (node (lf 110512261111941) (lf 7600770212876601507868) (lf 110512261111941) (lf 110512261111941)) (node (lf 1523894) (lf 1157533965415399438) (lf 1523894) (lf 1523894)) (node (lf 6107619411) (lf 8560235096289913225252) (lf 6107619411) (lf 6107619411)) (lf 140204444672183)) (node (node (lf 12147990681) (lf 7896134297435675148328) (lf 12147990681) (lf 12147990681)) (node (lf 8389107741) (lf 1157552660871446598) (lf 8389107741) (lf 8389107741)) (node (lf 120410684874907) (lf 1126015368851767366) (lf 120410684874907) (lf 120410684874907)) (lf 3178761)) (node (node (lf 1302559) (lf 9150485880549023481910) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 7453367386077380771848) (lf 117111747289221) (lf 117111747289221)) (lf 1925315) (lf 3391829)) (node (node (lf 97318121824421) (lf 9372062995410194464846) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053962173398212802) (lf 1126030758256689166) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 140203907735727) (lf 981891933633462330))) (node (node (node (lf 95117487743109) (lf 7379454321087469649950) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424767508519) (lf 1044923634571608090) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564368595) (lf 7453376409769309945894) (lf 14564368595) (lf 14564368595)) (lf 136905641238745)) (node (node (lf 14429708441) (lf 7600977387255553949740) (lf 14429708441) (lf 14429708441)) (node (lf 8523341871) (lf 1157555960211685458) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 1126027464285159506) (lf 14832853205) (lf 14832853205)) (lf 3391773)) (node (node (lf 1319065) (lf 8043735281518988918842) (lf 1319065) (lf 1319065)) (node (lf 127007486189767) (lf 9076707886164538376200) (lf 127007486189767) (lf 127007486189767)) (lf 16577781959) (lf 3228003)) (node (node (lf 15772115119) (lf 725156514947497992) (lf 15772115119) (lf 15772115119)) (node (lf 61028331806795) (lf 1125991176642805786) (lf 61028331806795) (lf 61028331806795)) (lf 111225898279995991730552880) (lf 7379409277394614468624)))) (node (node (node (node (lf 1351813) (lf 7896107262643771342864) (lf 1351813) (lf 1351813)) (node (lf 16040468655) (lf 1107974028146950152) (lf 16040468655) (lf 16040468655)) (node (lf 131405532684431) (lf 1126030759061995546) (lf 131405532684431) (lf 131405532684431)) (lf 139104933028053)) (node (node (lf 113811198713999) (lf 9150512888952648220702) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639513) (lf 1157552658589745188) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 1126030759867301926) (lf 135804116164807) (lf 135804116164807)) (lf 14093889002893308969054)) (node (node (lf 1269787) (lf 9298059828740921819182) (lf 1269787) (lf 1269787)) (node (lf 2105535) (lf 6124958618387998687240) (lf 2105535) (lf 2105535)) (lf 14967038159) (lf 3408193)) (node (node (lf 1026919682631073957) (lf 9298276015816687157320) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 114912455614661) (lf 7453232280287582666764) (lf 114912455614661) (lf 114912455614661)) (lf 9150634525732254580904) (lf 3178869))) (node (node (node (lf 40134926016521) (lf 8855193843688383250456) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702697) (lf 1157540562351046668) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 1126007669988556836) (lf 14027448465) (lf 14027448465)) (lf 66528440377399)) (node (node (lf 82209907429036952849072136) (lf 8043600163634562908200) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564859) (lf 1157560355305472038) (lf 1564859) (lf 1564859)) (node (lf 14564384921) (lf 1126015368717549636) (lf 14564384921) (lf 14564384921)) (lf 2105597)) (node (node (lf 119859250954395) (lf 9298276001523035996206) (lf 119859250954395) (lf 119859250954395)) (node (lf 1613893) (lf 7305649318299359805448) (lf 1613893) (lf 1613893)) (lf 1777873) (lf 3342663)) (node (node (lf 127005338427527) (lf 9372062994310682837068) (lf 127005338427527) (lf 127005338427527)) (node (lf 8560262142083443753096) (lf 7453223274187839537166) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 200119438377004) (lf 3359103))) (node (node (node (lf 7379382255801213173892) (lf 9371657643955939688476) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11363716799950966136868) (lf 1157552657113350158) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 120410953392339) (lf 1126027461198151716) (lf 120410953392339) (lf 120410953392339)) (lf 1144050661371723990)) (node (node (lf 14295670937) (lf 8855392010868080934952) (lf 14295670937) (lf 14295670937)) (node (lf 16980091067) (lf 137452242346054) (lf 16980091067) (lf 16980091067)) (node (lf 8191345281055680184474) (lf 9076897071433748742214) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293453)) (node (node (lf 10551960982613844549646) (lf 9150512902146787754038) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 7822338331541218279556) (lf 9076680864566774104072) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638241445) (lf 3490135)) (node (node (lf 128104447402121) (lf 9372026969911710318676) (lf 128104447402121) (lf 128104447402121)) (node (lf 5167996941) (lf 7231862351899992031258) (lf 5167996941) (lf 5167996941)) (lf 140203773452463) (lf 5756068777307456864272))) (node (node (node (lf 112711552966797) (lf 8855220868584682405918) (lf 112711552966797) (lf 112711552966797)) (node (lf 16577405111) (lf 1157559254988521498) (lf 16577405111) (lf 16577405111)) (node (lf 14295916741) (lf 9002902911963730853926) (lf 14295916741) (lf 14295916741)) (lf 140204713140459)) (node (node (lf 12282224775) (lf 9298077842039919706156) (lf 12282224775) (lf 12282224775)) (node (lf 12819325087) (lf 1157555961688080488) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 1126035160866668626) (lf 14832804045) (lf 14832804045)) (lf 3195173)) (node (node (lf 1315079681447624741) (lf 9371927876426256826426) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127007486173319) (lf 9076743914961557405704) (lf 127007486173319) (lf 127007486173319)) (lf 1908841) (lf 3178857)) (node (node (lf 15704998062) (lf 725164211529007112) (lf 15704998062) (lf 15704998062)) (node (lf 43435743043599) (lf 9002893898167406329882) (lf 43435743043599) (lf 43435743043599)) (lf 132506789224625) (lf 9371657637358869921808)))) (node (node (node (node (lf 1122439) (lf 9371864802941729341456) (lf 1122439) (lf 1122439)) (node (lf 16040452263) (lf 725157614727577612) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092566125297806) (lf 7305658340891777351716) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104664461525)) (node (node (lf 927828394321764486) (lf 9371927861033094037534) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16711622839) (lf 137449960644644) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571270) (lf 7748524331441874059332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204310388927)) (node (node (lf 3959660571) (lf 9371864819434403758126) (lf 3959660571) (lf 3959660571)) (node (lf 2105533) (lf 1125977981295116296) (lf 2105533) (lf 2105533)) (lf 17114587295) (lf 3522881)) (node (node (lf 1368103) (lf 9150512914241415659596) (lf 1368103) (lf 1368103)) (node (lf 128107668906183) (lf 7748515293456293724172) (lf 128107668906183) (lf 128107668906183)) (lf 16040943819) (lf 3277175))) (node (node (node (lf 92918464454791) (lf 7527109335172172431384) (lf 92918464454791) (lf 92918464454791)) (node (lf 16174686381) (lf 725164211931660302) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 9076689887159191650340) (lf 16174948553) (lf 16174948553)) (lf 69826975260759)) (node (node (lf 114908697059465) (lf 8043618178033072422952) (lf 114908697059465) (lf 114908697059465)) (node (lf 16845856923) (lf 1157536168062566468) (lf 16845856923) (lf 16845856923)) (node (lf 16711885001) (lf 9076870048736472842308) (lf 16711885001) (lf 16711885001)) (lf 3219847)) (node (node (lf 10478164998020239958042) (lf 8043618184630142189620) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 178126521466949) (lf 9002749773083725561864) (lf 178126521466949) (lf 178126521466949)) (lf 1712289) (lf 3162443)) (node (node (lf 1035927981128999046) (lf 8855401038958056620110) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1486237360290627659) (lf 1125991175837499406) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 62129856700463) (lf 878288798419763216))) (node (node (node (lf 7379454317793767399556) (lf 9371765730346996776988) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12685058213) (lf 738678859909857306) (lf 12685058213) (lf 12685058213)) (node (lf 1744981) (lf 1126035157779660836) (lf 1744981) (lf 1744981)) (lf 1144050110474928310)) (node (node (lf 14295670917) (lf 9298239969427482083368) (lf 14295670917) (lf 14295670917)) (node (lf 12684992669) (lf 1157552661139882058) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956382669815962) (lf 9002956974950468698186) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457297)) (node (node (lf 8191210140627843104910) (lf 9150566945342316298294) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 8560181037701221892104) (lf 1630279) (lf 1630279)) (lf 1099005867796758692) (lf 3408225)) (node (node (lf 6789194545579406164104) (lf 9298276037806919712880) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 121509793849541) (lf 9002749782979330211866) (lf 121509793849541) (lf 121509793849541)) (lf 9372026984762366017710) (lf 5829873768000938803216))) (node (node (node (lf 918828892453732493) (lf 7379517371482252951582) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16577454263) (lf 137449289293850) (lf 16577454263) (lf 16577454263)) (node (lf 134705007206597) (lf 8560199068592405823526) (lf 134705007206597) (lf 134705007206597)) (lf 1144052860663447770)) (node (node (lf 117658348617862) (lf 8855392013067104190508) (lf 117658348617862) (lf 117658348617862)) (node (lf 12819226783) (lf 1157559260625666158) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 1126034063234072686) (lf 14832738461) (lf 14832738461)) (lf 3211559)) (node (node (lf 160532187676709) (lf 9371864833728054919240) (lf 160532187676709) (lf 160532187676709)) (node (lf 8486466157489704943750) (lf 1126034056388968456) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 66527500509225) (lf 3178861)) (node (node (lf 11879686285) (lf 882794046778015752) (lf 11879686285) (lf 11879686285)) (node (lf 61028197523471) (lf 8560181047596826542106) (lf 61028197523471) (lf 61028197523471)) (lf 7852679251) (lf 7379472327789397770256))))))
set_option maxRecDepth 524288 in
private def p24888 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1adc312462f8022001a1b9c70700621ad435c89650d76258c35b89670f9a14f429c8533064a16ac70688e91bfa203431783e9076e0ebc030807500ee15dc42f83730282183449e8da91bb10dce35a86b912ca1f34251895b06e6001a0a0c6b70d6a259c16784ed0d76258c217823302d21ae44b286ab065605020a9c6b70d6a259c16784ed0d76258c217823302d21ae44b286ab0656182c25381418cd21e8c3d286c50d8e1bbc36e8761028202d4292811702a6020c6ea88808c5f1ad435b89671c1a1ae44b286ab066e0d044ac860b094e139c31785770cd21e8c362874f08d518be35b86b512ce0d044ac86b912ca182c1a186bb12c61c1c01885ab11d214f429c8329064a0ed40f481e7005e060c2b981c10c5e2be42f5821f15fd1c1e35a86b912ca1aec4b186b712ce14f429c8329064a1c1c2bb857b117a38641db81e90b5616a42ae88e912a6060c1a0893d0c5e183450a4e198d6a1aec4b186b912ca1c1c2bd88bd009e01143e680069c2f02e470ac6dd0d8e3826373810a8e0f1ad435d89630d6e259c29e85330b5616a447489531c1a1c1c70483e900c201cc03b880d10be05a411984ed059e381436d86c50dde050a706c6b50d76258c35b89670b5623a435c89650f9a0c9414a82970522383445e883d127a37640698e0b8056001a383c6b50d7225944ac86b712ce182c3838a0d142a154c31247078d6a1ae44b28959094e1adc4b3860b0d5619a43d486c90e0e1e9436386dd0d76258c2d489530b5623a429e853306520c7c7058e0507d208241a183ab02e62be40e6862f030622f2702c06100e620340b48e049c270da4708c33d1c1f34943964e0d852a0a5c45e80531079382e1188233117a01444064e098d6a1aec4b186b712ce0d04703c5a912a5381621780b89c071b940844e018f461ec63d987b09bfb14f419583291bf937fe6a685929bfb01cc06446bd8d7a1bd40bf4dfb8df605fa6fccd83034d37de37c8df58eb61ca26f9c5850aa11bae36686ea9be301146f7c04f000d37b627681429bd7150c39185e58f5a1daa2f1c5e50a96178a6f4c2bd049d379e56c83f5160537962ad8d3e9bc70a1432c4de18d6e1ad42ce86809a730f5469c48a58af622926efc53d0a72005400483b69bbb00ec37e86cf8f5a1b3a6bdc7031af60da26edc4991bad376611d818303bd375e198837e9b9b10e46e64db79b6e050a3dcc1e703ca08ec3dc4dbb8a5a1ad46dd4dd5862e14b40af475d8a4a1a643db875c9ba71c2c12b4dd18aae066a6e6c341075d0e6619784330a2237341cc8541078e12e41ae4dcf835a077a516ca2b145a0cb22fdc6bb0bf5373627784f106b9372e1e3841c9b931c5c1864dc78bd6171a1ccc433073215026e2cdc50112021c43a4dc5910e02144884dc383be07a42b381c09b830cbc1ad4dbf830607a21ccc399083936f61988371000d36ee20e84210b3e177a3b4c6cd0ed136e636387a49b6f149437787b30ebd13fe0b684ff00ee05323b2c6cb0eca14923dcc55b03391ede3dc87b69b6b31542628c4c9b67079c01783b49b632a24543832c944b15541ad458f8b1e19d2511ca2514460cb254fca9f15420cb26d7c14304ae1bc43d3870c9b5b159c2a84dab8aba0f8a6d4c02f000d365e1978d969b4f09940704d5b8a86356c0d2408f811e1b643984d99859e36626d2c5a11b4715a42a846d98f3a1b626d0c3330b4e0f3a6cfc69d0ad2197a6cec5a51b391c4e3dc87129b3b0aec0fb4d9b8b3a15426ccc6af09da0c340a187170f661bba38dc6b30bde0c343c887930e35365e23b845a9b2b080403c4b9384ca09a45c94d938ab615423bfc7ad0efd364629e8533003e001c007800907d1363e194831f003600541044d8d8a7a0cac1948073018935ce6b983669b171d6c39a4d8984ca066a6c3c6410a8536160d2817d1b07352437e4d81821e038a4ecc6bb0d7227626bfcd2d06cd1b0e36187029afb1c0c1b58d7b8d861cda6bcc499005a04126bbc3f71a7535d635d86b90b22164c1c081c306ce06946b9c7350eb61c026b8c00f000d35be00b800692c31aec35c857d0afe25824ecc57d0afe27626b6c00f1a3534ee69d85429ad71e743a146fb8d861bea6b4c3331acf16942a84d65866600541f0835c8e9334943a440df81be001a6b1c01f000d1d363ad874c9ac3150c3b8874b8f1e1d2a6afc39b0b2135762a18d5b8dfe1ebc3b64d59838e05f26abc211035135562d28d538d6e1ad46a8c2bb0d01353e00a80069a9b151435d86b90a7a14e42b283af0b35352e23a86249a931eb437a4d478d820f0a686cd0d0e85351602080c69a87158c5804d41850a196a4e7c63d139d34fe35c86b71a7b099c3134d3b8ee61d141e24d398786349e693833a8e8b1d6c3a24d379522071c56f4d359512071c5604d218c0a1b063a285430d821dca35fc6bf0dfe34841274d338052001a698c3f5078a34be1b58d2d95de1d02695c3d31a530f0c19f8d278e7e34963d68722892f1ae435a84970cad348e0e181a49a4309b40d44d1f804a001a68ec6b90d6e09a43134d1b803a001a68cc3d3067d345e2fe85429a2b150c1b58d138eda2bbe3d7872e94eb29d457084c515dd34463b7854292131ae435b8909124e18344944d0f89321172686c79d0edd342e3d786fe9a131aec35a821f0bbd341e2b886589a0b14f429c836d0759) (q (ReplayFast.packedGroup 6 0x24c04a857b075e24ec2f189d1072a16fc57b482d8d6e1ad435d89e306520c7c10487b98b5a241a3dac00500a2000402086bb0d721ad429e832b06520c943da80e9005609ac00f81df005a0094063888110ce16a44f047b5800a014402087b5003e1ee2164c6bb0d6a0b223dcc02b00021ae435b853d06560ca40168025018e1ee42a986268f7314e429e83af0d721ad419287b910ce2664472882d006e0dca433c5390a7a0ebc35d86b510ce0dcc40f88e1006e20a2433c6bb0d6a21162d489948f6b0014028804104d6188c06b801f00561ed240fc57906e62b043e8c389159d1ed635d86b90a7a14e4194832503be1ed46ff83b68f6b0c9419481df0f6716a43d2c6bb0d720e5435a89e1108e23844ca857f085700e450642c98b5216bc48240918aa61ae435b888101ba189a038c6bb0d7214f429c8329064a077c1d785670b2101462418e0c80831ad43da87d1000e254c35d86b513661adc4dc85ab11f2148c0208071103e05a43d285770d7226dc355842b134a129c30582c90cd2250c3d580cf0d962114374810880831ed402886b50d7626cc35b89b90fa2001c29180610f4a1ae44db86ab0a7a0cac194886700f6059427682cf02861bbc01f86c5119a0e5438b82310082031c0498091123e22441768295061910ae3d285770d721ad44db86b713721aac06880dd108a250c25782c8807f14f41958329064a00fc21581de8593183416482550cd21c2c3d987a292a71ae435a89b7052e0a3442280f1008525461d58358927b0cfc474cdf702f922f62a98d1c90bf011c02483948a470ca402886b50d6e26e435d89b3063e148a3dac0510d6a1adc4dc86bb13660ca418f80110a47082429147a580a21ae435a89b70d7626cc194831f0f6a08243d288cd0af6217c6ef800900de25fc5068037103d217e35c86b5136e1aec4d987a5119a15ec0288a970fa2001c0158aaf038a007c50647a580a21ed418f832904121ad43e88793864a07a40f0870d80421b6e004800684a7344c2a1405184ca1ae435a89b70d7626cc12988cd0af6014400986b71372250c0cd860d0ab6155c57c425380a2004c35a86b9136e1adc4dc82530c1a182c4a189a503060374040425380a2004c03081730d721ad44db86b71372094c40f86db10ce020427682cf0306250c14886f182ca36ba36dc0510d6a1adc4dc86bb136601c429142538d6a1adc4dc86bb13661e4c35d86b5136610bc119816900a201840b986b9136e1adc4dc86ab12860b241488253108a095c385870d0d8a1b1c36d87170de202d418687a51bda219a3d2c0830d721adc35a832b028a03446ea86291122054453b42538d721ad44db84af05221adc4dc82c902d205cc12b870b0d8a380a028c1730d721ad44db86bb1366094c2bc857b12fe2334028881f0f4a05a43da81850306061c4a186b90d6a26dc14886b713720b2435d89b30af623342bc897f0fa2095c38586c50dca217c0188053108a12bc086485f8aee14f429c8329064a0edc1da81e706ba15cc24185eb15fe20f62d08d08901b14f429c8329064a01146d947cd805e079a3dac6b50d7626cc35b852313711e9635a86b9136e1aec4d982530af6233435b89b90c1a250c3c9c1830a4716ac47c40518a7a0cac19480510191094e35a825304ca250a129c6b50d6e26e435c89b705220b2430681730d56094c385870d0d8a1b1c3d187b50cd2148c34547919aaa2bf239cc5431a1a0f02384c33b1bee05ea2cdc6c90f2110ae01380c6872b166c2a2859886e7281450083871419054e3c987388283006c00781e880ef0ca419281e103ce003468d40438d6a1aec4b186b712ce054c35a86bb12c61adc4b38e070d6a1ae44b28043107a0a5c0b3837312a212ac35d896300ee0504039880d04663854702414180ee1ad435c89650d6e259c0a0860d127a010c41e82970d76258c1b989510af212ac215853d0a660ca418f83e904120cdc0b98183072a22f439e8231039a1b3438441418d6a1ae44b28043107a0a5c35d896306e625442bc84ab08561adc4b386ab0a7a14cc33485a90f52254c364873900ee0e540a0833707d101de35a8043107a0dcc4a88031006a37f4406404380861ad435d89630d7225941b989510af212ac35b89670d560ca418f87cd0f4a035c068893d10be0b24148866900ee1e8c10486c502e6374a3d2c0430d6a1ae44b286b70f4a259a3e6c6b50d76258c35b815312cd1e9630680d71279054e2d588e88283018435a86bb12c61ae44b2837312a215e4255842b0d560a5c33487a50d8e01dc0b386dd10be01c44068233017101de03086b50d76258c35c896506e625442bc84ab0d6e259c0a085a9101a01cc4a940438d6a1aec4b186b912ca0dcc4a885790d6e259c3e689590c16010c00c835b144a156457c40438d6e1ad44b386b912ca256435d896306e625442bc87cd0a7a14cc19285a912a60fa403085ab11d201cc03a8077101a217c0a98295052e0a4445e883d127a001c021802b1bb10dce35a86bb12c61adc4b383731c0d38362ac870780320d721b9c70700621ad43e6853d0a7214cc1b983411b9a0fa46d4c01112b50dce35a86bb12c61ae44b28373117a15ec14a870700621adc4b387cd0d5614f429c853312b2182c25384e70cd21e8c362874f0b5623a4235833707d20ebc03a895b805a001a440c5530d72) (ReplayFast.packedGroup 6 0x1ad435d805310da036c3e9895b0d761ad4058853300a621b406e89d70dbe036c35c89e1019e211c14b84af007e03bc3e986ab0a7a14e41f483370ab211ac1ad874f076a1b142bb87a30cd1036e35c86b701b2036c31440ab807e1ad435d853d06520cac05880c9105203bc2998a15014e296c055801907d102ae35a86bb0fa6347a01fc0b106561ad435d803f01de28ec29e8329019220a450a80a714b602ac07640ef8d6a1aec029886d0d6e278c35c89e10c1618340b140ab81620c7c35a86bb0fa60ca410480171a3d02a6391833e80a7014c36286ef01521ad435d80b1063e0ca40558209120a14f407787d30656018c4148d91019103be05580b106520c7c0208209059103b61648040815705cc02986c50e161adc35a86bb13c60b3c35c89e1015609944a340af89363502055c60d0522095a054c6b50d761adc4f182cf09da05940a140538d6a1aec0b286b913c21b940298847095e0a5c084405381621ad435d853d06560ca40298829021e0322029c6b50d721aec4f080ef13ba128c3af86f30d6e278c276816501621aac0298307051a010c076810f1146141c2928157015e02ac4f840538f461ad435d8053128e1ae44f080ef13ba128c05487170d6e278c16781650d560c3438886650c7a010c07688a305c609144bc40a98d761ad4185822f045a238448286b50d721aec4f086ab0e22043c054866881df1ad435d8053128e1e8c38b86b713c60b3c0b280b10d722784355853d06560ca407780f51146010c14682e9061a1c4408780d70192275c41484a7045e08b433488e1120a02a62bb889080a71c5c37986e50d6e1ad435d89e3059e059405886b913c21aac29e832b06520a4437388470276148425189dd01de03d4451804305d20c340ab8083018a20a40548052815b0354079800681531aec35a83090152055c07788a280a71ad435d86b913c204ec25589950946277429086e50dce211c14887170de61adc4f182cf02ca02c435580ef01ea228c02182e9061a055c11780ad11c2014c4f8413b8d6a1ae435d89e105221adc4f1860d0d561e8c33486e50dce211c37885770d6a1ae435d89e104a204ec05887d30a7a0cac1948325021e032441480650a461c643d981e703d200ac6b747198a7a14e41db8019068203a2378c5770d6a1ae435d89e105221adc4f1860d059e13b40588329064a1bc4087817313e207a40e588e08dcf0a440b284af021102c635a86bb002202c445e46df8d6e1ad435d89e309da139c43680dd13ad13ae35c86b71a950ff63d386e681a31c6418640b38aaa1642058c0b1004a14f41958329003e031a058c01f01661ad435d88290162211c29e8329064a00b40688995006a10b401284eb0d92079c1b981ad036636ec1fe46c98d761ae435a8329064a15842c885470aae373c2ef44eb93ea281435d86b50a7a14b42108a1107fe272a068c0250d7602cc01685390a7a0ebc4068585000214b4194832501a20ff420e8dbb07c206b403e820103bd0ff605986b50d7620a435c89e10162211c257816700c21adc4f186ab13961d4449a85e3011208a452c8a4f016a0ff41fa86df14a21b241f08763008213ac29247518d761ad41948317035a089c363c5a10bb902ce35a86bb10520004058884702ce01844708033045e007c3d287510d8e1b7405c80b3084a020c4e58dbd01a11d4601986b50d721aec4f08297095e059c70446cb82ce385a0b1c9d701ba251a075c6cb0ea1034635a86bb0a7a0ca419580c7105214e42968425085a10a44e58995008210741f083ae8163018435b86b50d76278c35c89e10d5614f41958329119a03ac00f80f101e6009406888a30086196c4ee80c710da058c14682e90946141c31e882909da0b3c6cc8db701622862466c0110d761ad445ec7d3000d1c4635b86b50d76278c35c89e10c1618344eb80d7128d1b36366871081a31adc35a86bb13c61ae44f080d1019e275c30586b50d721aec4f080f101e6010c32d89dd0c7a2c12374c7670dd11ed62be87b4903f13b429247d1959e2b7c1fa8af686e71f441b98abd07162b023d9c6bb0d6a207c2bc87b2903f1aec35a881f1329224619483251b7d220637387a70ec1212622f80e28f371ebc3cd403f807e152468e48458d721ad442240718502092a01fc05100e2002c01f8006908b127432b47b9821e040a048c00b000d0146197805080e301040488071108a1f4429c853d075e1ee23e8c373071a1f42422c09100e214e429e83af0082280455e8ac107161ee2038c5390a7a0ebc35d86b90d6e154c1ca8d3d00e11ee635d86b70d6a21144cd42c98d761adc35a82c90f72278a048c8bd066200fc02080911092034c00348498d721adc31480d5000d1ece2bf88e08857156c0cd409186620ca4192809104d735bc0f440918a7a14e41db86b90d6e1ad43d285a913ca266c42488e70af210aa01fc00500a2007c048803f019e09ac0208329064a1ecc01581e690cf2b1c1e98ae48f6714f429c83b70f65207e2bd88c6819f1ae435b80d1019e18a23dac03714190246048803e84d700b435b86b50d72279435d89e30a7a14e41d78091103e266a01fc01f007d024e29286691b721d8201fc7b5000a014435c86b7007e09ac2ad8626807f0004020803f00f620b201fc6b70d6a1ae44f286bb13c614f429c832b065200fc06388e70052))) (q (ReplayFast.packedGroup 6 0x15d42a68329064a00940038019002e002c49a40a98152152c498c1f70e330ae406dcaf501962a02054c54d0a6614b4054845908ba24c406d89470572136c2ba80250a9a001c06a89430a9a001c2a5871901fe026c1e549478a9a02a422c824d1277009406f40db8a9a02a422e89310aea009406d49318a961aec35a85330a5a08942f181f708260ae426d40a981522b6206dc94301b5217e6f5833e8e33153435d86b90a7a14cc19483251b220fa41a2801b03be0e5206dc54d000e152c0f98329063e363c1048185001a3532054c52d004a24c42ba89430a9a001c243854b0a7a14cc55d8b0912760ae442f845b015207ac38c841b01b60f3238ccb030a9a152c1e78ae71bce1c624a1c54d000e0ca41928d4f0012004c49ac1df1a9902a622f854d004a001c243854b0a7a14b449a83eb08360dac1e6872d07a20d3c3d680a9159124d62a68025014a03e4478485f890e151435d86b90d6e14cc29684db08ae189458385fd1286217c10585430eda1ebc39786ff06d224d40d2485f8a96217c0f9494387d6345242fc54d0a961aec35c83cb0142217c6fe493b8a961aec35c8329064a0c7c18b81f503ee093c12681f9041609b4128818f03522a7c38086ff0eb61ebc39a86f706d205dc49ac38103860e52498c54d004a001c243854b0d761ad411285e303ee0fac20982b915b21534299852d09b6116c22f8ae706d61cb43d68723003200445648a3d07aa0cfa491c57f138d247e06b8100918b18e44624913959a032c5344911955a032c53148ad8d761ae44564181838e0602431c6bb0d6a218c49149078936196a482c9550c762702477c28111dd21b635d886c91df15340038329064a092c0dc818911dd23e657580cb14e123c606f824a8edf1aec35c86b70edd23666c5836a90db23644ec898a8f671ae435a803f0f6621b42be899891df002c6e148e78af615f448a48ad926222b42bf891291cb133c22e40cd82b200940038131019a03fa470c285049d236e140824e91ab037c22d48cd8c7e150a45dc5a900811dc63b8854291731aec35c88b912c225342bd894e91731aec35c88b9117615e445a48bd8ad61584451c54d0a7a14e41d683b5113f003c6b14891801a358a442c54d01a7001c12580d301f9220646988d50af22302436c6b90d6a1ecc472486b8d761ae449389250af22442431c9c50b7a26fa42bc02502b202923c5c7af0f15211e6be81a8905f15e446d481f8a9a207a416cd5d035120a63b68542903f09340128159100b001c06c81308edf277c46f857f13251d0e0ac813881e72b6457e87410e861ebc3ce872f0ede0d9c079838715911f5669b8d3f15c51f4e0048d628f4b15342a2801506b103ce5848ad91a2e0dac583848901e62bd23d1c5bb100a021c43b4795870e0cea3a8c3d7147916fe2e085bf007d1c6651e853d0a660f9c1eb87188e9f26b44d585ab11e11cf62a18d1306cd1c6602086bb0d6e26742dd88ef0b56268238bc911130e16f44c147119b8a205202fc05f00020172086c1650526043230fc61f0aa11c2e11e80c48de7144c35443b384fa093c17b80fc87630ec429b83b28de310c46e546ef887213c42a046e78d6617ba372c44101891b8e007855512a11b8625985170866150236fc02501391b2600b8dd08d8f0594357881e8a470cd423c845a85930a5c2578525110204220a1c143004a1ad435b85230d8e1f5416480068a471adc35a87d50022148a363c01902861adc35a87d51a3d1b166bd81a68a47001c01281428a4308740fb450784ca01c2059c39b0165125e2b7849689d70a04082446b8022039a1bfcd5d034d0c2e3ba8542835b15842c94143835a050c00c82c9802e14f435b86b50a660fa441689b8851b0f8403d42578dc61c8439e414382861adc35a87d50c5d06b60a186b70d6a1f540034143803e00b401f86b70d6a1ae44f28257133615e429e852d035a295c567814315be10741fb89d0835b1ad435b853d06520cac063882f04ae1aec35c852d062e0e541468421059206b411342c98d6e1ad44e8803f127616fc18541438d6a1adc29e83290656031c417803f0d72279412b899b0af200043ea8a57141a050c1b980a70aba0d641f08a38851b1aec35c86c90729095e35d86b70d6a14f429c852d059220bc14683eb06e2107412b801f076a15846dd820b05921aec35c853d0a720ca419283b5075e15542c981ad03be0dfc23584eb1aea27f40538a2889d728140538a3088d7000410083e100f90dfe5278d75148d0a3635a86b7059220bc35d853d0a720ca418b89d1051a007c016802b076a0c2c11385610d8d0c2e35b86b513a21aec49d85e301122962184c795060f1d9c37042c9865614f41948d44851b1adc35a803f06520c5c2dc85bf127600ac11342578a7a14b41b88420816b08cc21780b48217059c085422d9bbe001a0b1c01906b5055e2a985630aa1050e01f86b70d6a14f429c8329064a07a41da88e70f6a266a09dc019000d04a624c80fe82470cc4007839d06b103ce2ac84ea81df0cc429e853906fe0de4076c565076d036e1a783e8816302c443588630252215a058c0b1110a04744bb40cf84d20932058c1230236227a055c5590aa1014e2f5803f807e007c35a86bb007e002c45e403f81de02c401f80ab147500fe01f80b10a661adc35c853d00a618a424183e880a7) (q (ReplayFast.packedGroup 6 0x15a458440ef8caa035c24c802d0a9607dc05480830a9a0cac15c8dd501de035c2a6837506ee249422c489386b62aea3fec4cf079d195606b854b1aaa02a43fe81f303ee020c2a685450d761ae435b832b0a7a14cc296831f057237544498561072a108448682450c4e195426d83cb09fe23ec493c0f508ae039247dc0d70a9a14e447d8458921b14b429e80a9010610846aa8905121a0ffc56c490d921a248e35c86b5125618ec49348938ffa18c42ba8893122b22f445447fd86b62aec054835b0ffa15841088b0291f7373400f89248ffb0d6c55d832b0152020c2a581f70572375406b89150ad607cc2a6821115ee1ff4016849901df03fc003837908b201341a480ee8ffb02a4108856b0106153435c836f06ee23ec3d980070c7224e43fe81c9038e28440068a98922b0d6c48a8aba8f3f1e3c3cf491586b62bf419580a90106152c0fb82b91baa035c35d86b50c6215d42f181f30a9a1ae429e852d0652248c243845908ba1bc445e87b3129a18e4492801f018e0dcc48a4925800e035407f48718c8a22e23fec871010a1ff2491c0a9010618c42ba854d0a8a1ae435b8923117a249413680f5048a03ec3138007127201746c78373122a198c5698a1503921b1249cc32b0a7a0ca403780c4924b1ecc05480830d720cac29e83291172068431d8871010a1ff4063801f1109248e45e842291571aec35c88ab124e15ec49248b78d721ad44958639124d22c601f89390af622c206bc0a90106035c2b98317065215ac11385650a9a152c19281f31246251c4a5854b0152020c06b8573062e0ca42b5822703ee1594299852d06b60ae426c8da11576084445b83fb15cd252e2a580a90106035c2b98317065215ac11381f30aca1534192836f06ee252c0f08185000d252e054808301ae15cc18b83290ad6089c2b289471296084445488929297367455d492383c2079c0c28922928f035c2b5835b160524c60f081e7001a248e0118006920b355458148fb8aca0dbc1ba842311270d6c57e48219126021441048af8d761ae44df89c1115e233a462c90513890ede02581e881af035c2a583b706b614e429680d70ae2127c29e80a9010615b42108533057213646d082e511f607ac46888c491f714e4296849f11a223be4318b0291531ae4454471781060c5c19482270a5a14f421086bb0d722ac455788ad0e2e1ecc44085bd1245220635d86b91101239e269867e91a32b644b08b08905f20bc55b48c58d761adc4df89c30b5623ea456caa907fe2ac232ac52d0a7a02a404184210a9a152c1e782e512122c1a06bc0a901060c5c19480d70ad2089c296853d0842158c2a5853306b607dc15c84d91b420b944628655103e22b445b48c5928e035a172c2e512ba2b4245bc6bb0d72249449388ab115f15ec57e48ad8a5a14cc26c8abb0a5a14f4041842104222b4457b8a7515c222dc1fb81a111a122a645688e7115e15e445440d781ae0d6c5844891839222a2417caa909122ab240fc54d06520c940f0889103cd108e35c882f103d035e05480830a960ca418b835b01ae089c49842e587f60ffc56540d781ae1584172823108461c66132824c88471514194832503d609140ce8197001a079a1adc54b1aa50b962b0854b01ae02a4041854d0a8a1aec35a853d0a6614b4194832503e607dc6ce85e304020ae420e84d9079a0fa400d82e5048a358c0f3819a85cb035c118c2650495035e29c852d093e02a4041854b0a660ca419283170e32082c11385610bb2078411881f505760ae426c8da101ae09b445e896301520d6c4178acf155e0b9456f435b8a5a14cc26c894f1311035e19580a90106375429685610a72127c2a685450202041445e824b0002007c06b835b06e6258c21148c387a6351a211c6b90d6a252c477899085cb0fdc4234231865202a404183170e32089c2b085d90b72082c29c852d093e15342a5853303f207ac6f0824f04da22f4126825112be13541e58d8d0462258c194832503c220bc5578a97058706a437f87af0dee05fa118c329064a078435c823105ca12245548acf05862a32172c329064a078435c8aeb155a2a54161c7b3038e2312118c6bb0d721adc35a89811322262c4c7898d118625a440b84230af60a5411882e5058605a438d495f9b42257a4b2c137027203dc06c800692bf0ca419281e112be258c4178afc92bf02a44af896395b225862448af492bf260456c83f715cd1c662a581f71b3a1c62436c01f1ac6012c07f482f8d7221b44ec882e922b222c48a8085103125761fb8ae091df18ec322898c8153152c35b86b51aa202a452e481f90da26342bd88c28deb05fc2f2c5430bca1bd21dbc1f7036a093a054c0a9043a009c47740a98a961adc35a8d51015215942a6854b0a7a14e4299852d12ba257c40f84db14ba00a420680070796126422c8379069e002c1db481f8ad6152c1948317103d257e2b5854b0a6614b4194831709b2207e15c81f7103e089a4aec0a90a9a343c054856b01b6152c194831712b30ae40fb8743044d255615c8742916f1aec35c895f12ba15ec45b494f95022bd42628ae68153152c35b86b51aa22974054894f12a70ae447049518c16235a4a7ca5d01b602a424d8946929b15342a28d8f06b1251e35c86b51a811c5e35d86b50e2d250e6b981a88f1b1e743c64935898a26f2054c0a9044a) (ReplayFast.packedGroup 6 0x61422c8487036a058c13282690abd058e02286b50d7616842ef85dd1aa6082c1f5824b04da058a0dac019036714f429c8d63076a0d5a0c2c53d0a5a107419983eb07a21bc422e845b090e117c1a6818515522abc552836b070e1cb46928338830b117c2438185049609b40d488470e022af43ad8729067d061622f825101be099400f8373030a0d945678a8d157a071c49e41858e5a1cd43d6875b0e461c0419c8d35034903be29e8539068e0eb202ec0450d721ad46f1853d0d6a011435d85a10bba14b42ef8225083a0ccc2998d5309b20f341958dd5107a14e41948325093e0174054886d03be155c2a840a9808a1aec35c853d0a7216642c985551b220eba02ec045107a1ad435d85a10bba0fac2ef832b044a37546a98b090a7214b424f80a9122209b410581a90e021d6c39a88d100b9035e0f3818d1ac502a629e853906520c94082801f03ce0ed447c80ef0f6501761b58912809714f429c83430759011602e854d06520c940228567036606c4003824b0312002c0f4404580ba15341948325008a15944984045836e14b429e80a90106108418b8329044e15342a5832b063e0d6c0f981f705723754025804505ca0f2c6c684ff01ae06142b1865507fe2b520c2c81f00b9035e0548083062e0ca4113805d0d761ad431885750aee161406b808710121e8c58140d78d72035c35d86b70d6a1aac3f4887d10ee21ec43a884b085e08cc28487a309561b1c2f7859b0ec5035e43c8087100d011602580a90106152c0db83170652089c0f9835b0a5a14f421080d7120e02a404181b7062e0ca4113805d0a9a151419281e103ce34fc0c181851212001c57c804510d5035e025835b0152020c0db83170652089c0da404b865602a4041854b036e0c5c194822703ee0ae46ea81f30a5a14f4210805d0a9a151435d86b90d6e1ad4192831f00960b944568089011616fc1e5820f041a279c5688d8d09fe0fc43fa87df0fe21fdc3f982cf01ae19540f08d3f03062bfc30687ea81af18c431d85750fda15dc122871b05221faa025c32b0152020c2a581b7062e0ca411381f7057237540f9852d0a7a108402e854d0d761ae4192804b01ae158c0f081e70402061406280070c8201141b08aaf04222bda1b0c361010a20542bc882286c322542bc888681af2adc1088b0080970cac05480830a9606dc18b8329044e07dc15c8dd503e60d6c296853d0842035c2a686b90d6a14cc18f836109b60f2c6c684ff0096091432087030c72249c4104703913602144134641912e0214412404b8152020c0db83170652089c2a581f30a9a07dc15c832b1baa0174192824b1bb2007c6b1804b01f90d860db854b0152020c18b8329044e07cc06b805d0a9a0c9422e845b06c203ec00381850bb3002c0ef4361865602a4041854b036e0c5c194822703ee0ae46ea81f300ba1534192824b1bb2007c6b180d501f906de02e85610ada207a021c6b90d6a06dc4e78042836f18e43228956836b14b429e80a90106108449188b71576058e4238ad8815f0afc340405d86b601742b380af15f9034e0158281110902be02e80d7015e15cc296853d0152020c2b684210a9a152c195837705ca1ff46ea8163036a06dc0694163865602a4041854b0a9a035c02e85730a5a14f42b6842106ee0b943fe8dd507961aec0f988a91b1a022404587f10fde15f43f340af8ae6159c2a6853d0a720eb41da80211ae101764498d550152020c18b8329015e089c2b48b091aaa02a40418317065202bc113856115fa02a40418317065202bc113856b0ac2082c2a6805d0572093c126826d0352228c38187150eea058c21180f901f620120b1c8cd0f65017606b854b0152020c18b8329015e089c2b585610bb2082c2a685450d721adc1958dd5117a0ddc1b0848702c607d4127824d04da03ec07a81a9000e1c0449c875b00ba1cd432083cf1b1e115c1b986250e2e0da43318ad28c83153406b8d550a6614b426d88d482c70d8424380a901060c5c19480af044e176406b854b1aaa22f41bb856b065637542b0820b0a9a151435c86b70c820f2c1e78d9108ae18940b1826d03521c04381875b0e2a1cd43ba8ad906d20e2c68b8a1482c71ae42a2853d0152020c1958329018e1ecc2b585610a9a22e431d871702c60dca320c0a90a8a1ae435b864104da09140d486270e061c543ba87d507ee345c56947d59a2e2b8a320c0d70a9a14cc6aa852d09b6116c22f87b30152092c45c82510c8218ec3ea83f715b11f562a285430eda1dac3d787ad0dfe1e5c0d286130fa90d860548083062e0ca405782270bb2035c2a58d55117a1ecc1bb856b065637542a685330a5a108c22e863909b60f2c05480830a9a1ae4195853d06523644063871706c22b6238bc88b010e20621bbc6bb11020ddc2bf857b13050dde35d86b9138e15f44c240ef90e2108a057c0d70152020c2a6854b0d761ae435a832b03e603bc057856b0aca15bc55b8afb16020844454836f11560fec57283cb0ffa36346ea87a3116102be6aa837701de1c5c05789078ac62c22057c0d70d721ad405785748e2f15842b4891515f50dde07780a90a7a14e41bb8ab70ad2158c38b83ad076a003c2a68d6286ef03bc054821106ee19562b08d4286ef19541bb82850ae90dde077837691f707240d3465581ae03bc35c86b506ee241c2ba43779aaa)))) (q (q (ReplayFast.packedGroup 6 0x191635c867082bf05ac0af46418d6a1a9a31fc6b50d4917be35a86a28b371ad435045858d6e1a3a27fc6b70d1913ae19786e288bb15b441e43b7803e1ee21b0c7a70e090d6e18685250ed21c7a1a4c30d0e421c7a172c159013d08360148dd6836b02ec03e41b38b3a1a1a0c9c1c7034d01de1e9833a80bb117c19e40439aaa06cc03b80430b4e064a021c043008a01dc19a85510aaa14cc29e820d0a5a01740da842107960fa40d980111c15083603b8193036506d61b981b395b206d42d381b2836b011435c80430d7606cc2a385930b2201dc19a805d0a6614b41948317036a089c10684db057209340f8818306b508360d98077008a1ae402186bb0a8e164c0e1859107020cd422e8487041a09b43628aba841b06cc03b83350652011435c80430d76151c2c98591064a092c6f8826503bd06d603b80450d72010c35d85470b26164419a85330a5a0ca419281b509b60ae412680251be2001c0c481de836b011435c80430d76151c2c9859100ee0cd429e853908b600946f8800706920eba0d9c077066a010c022820c81b7007404840779aaa01da066c36701532bbc37b407795b203cc296853300ee169c26a805d0a9e13fc2c2407781e6036c054805d062e0ca4113852d0a7a108429980cd06660f3c03b81f6819b02a402e83170652089c296853d084214e424f8b0311a20b9443140a9808a06cc1db83330a7214b424f8043008a1aec35c853301520ccc15c80cc815313641e680250152001c1b081b50b210d8629e85391be20d821dbc5330a5a135402e89550b09014e3b585428087010c029432b843a009c052404b857207da021c0f309d6169c199804b00ba0114195853d0a5a0c5c6aa8abb008615441b984210ffa057c14083b68087012c6aa8abb00ba2c0c29e852d06e6108452e83ff00850ede015804506520c941db4599866a1172021c5390a5a127c35d86b916122bf446880431382218c4df857b0356233a2c2c53d0a5a106c5738de70b3513ae02584eb1aaa064c6aa8b090b0a012c275853d00ba14b420d8539093e166417288d111de010c0d588ae8b3714b429984d70a72127c5738af511a224d454045998a7214b424f853d00ba106c10e8d9d15ce23446f388ee8b0b017448244eb9aaa2aea211c67f098634ea021c0430d721ad446243b7800e06fc07e818d076d0fc601584ea85cb0b941fa8a5086e701140d9c28101dd064e46d83350a6614b415c84db08b600ac14088f0820b34b41e240ef843a009c0e040db8a7214b424f8045065600ac14081c1020a08746ea80d78572093a03bc2b909b1012e02580539aaa2b62025c0f300a615242a3819f06520c9418f83171aa62c2457e80d70096121c03b87b301b60da439787350f5e1d6c3b687011b0e22e436281a901f6071c1058007153e064c0f940db87160e1c50e889f159101de29e8539075a0d1c0d9404b833e014c02585471aa62c2406b8afd0a920ca4192831f062e116407784230f66191431f85430eda1ebc37f81a70352071c0e4820b153e28740f981931ac5012e02985471aa615240cf805d0a7214cc2968329062e127c46880db009607dc1058227049e09b442380cd07d613641e7404b80a6151c6a98afd00ba15240cf853d0a6614b415c84d91b420f34210804b00ee108a06dc5330a5a135427f80da8367152429e8539075a012c1a581b286cb38441b340d78a920ca419280d703c10afe707833a83db0afc35b86b50d01014e02980f3808a1ae435a8de280a714f402e852d03da169c20d85a506e603cc19a86bb0d721adc27f8ae716062c2457e8de700a617ac4e386390cc626fc58384570c4907b61b9833506c903ce6aa8373066a0114299852d0aa2169c26d845d08b603cc127824d01f6037a079c04506e60cd42a885a70a7a0174296841b1aaa1aec35b81ed15ce2c0c57e8de70bd603cc47e89c90b5e0f021b9c5330a5a0dcc2a785a50b4e13541f884ff8572093c4b2824c87e30dcc2d280da86e7067c1b2833300ba14cc2968329062e354c26a895901b50d96022855086c30d141d7435b86520c946f881de82f31adc35a88e680bb05e44a9805c85230e1c107c463067906d62ab81b482f31ad402286bb0b4217742ef8225107a14b40bc853d083a0ccc1064179808a1ad435d85a10bbe089441e817900ba14f42ee852d083a0ccc15c820f099e093c22e80f90271083e557853d0a7214b41948325093e20bc0c281e7076a108a0bcc0450d6a1aec2d085df044a14f42ee852d083a0ccc41e8179041b08342a841798a7a1ad402286bb0b42177429685df044a107402e82b903ea354c10583eb03f20ccc0228551049e093413682510322083c5678a8d038e06a46c18178841f093c1368333108e121c47288d080bb011429e86b50d7616842ee852d0bbe089420e83330aa220f402e820d8aae15540c281b7808a1aec35c853d0a720ca419281df075e16620dac329064a02a46c881de80bb01142d08d53107a017455d4163870e1cf202ec53d0d6a011435d85a10bba14b42ef8225083a0ccc2a8816300ba06d431182650abd06d62d08d5315b2011435a86bb0b42177c112820b049609b40d487010eb61cd42ee853d0a5a1074199805d07d60d9c1b981858016358a02ec05d08ee058e02286b50d7616842ef82250a7a1774296841d066620f4105805d0aa2) (q (ReplayFast.packedGroup 6 0x229e29e852d08ba087420f4141808605044d58d1d12c505062bc83810aee229c3b780530efe16c41e8814113b91f360228329064a1f32453c57f0af20e042bb893907a216bc45389dd9396010c4d5c3311355272e57383d3159126ae0228d669273351c49c47cd86f6008c3e64939870214f4299893907c6275c4e5845f008a1ae435a866315ca195c243847715ba26266b08454927315fc2bc83810aee011435d86b90d6e26ac464877102821d2c49c8abf071a281c011837d090e277456e849708ae18944c48ae493bb1ae435b845512d2117c3128ae293b300a41bd49d78a7a14cc6e08355002a0f9a453c6bb06b2363c0a088a693a300b41bd414182820d62382c70500a5273e2d085509397120c571414186520c940a049c5890637024e1cd55160d270600c8d1e937f35544b140af8d6e1ad40578962937b071c0d249b987021ae435b876f0afa15e447149b78036001a4d9c5fd0bfe2bec24b8aea935b2b9457185fd0a8507b602184970a6614b426a81ed09ad26961f58846933737ac19c499988c624ba4cac1c702f626466c181a48efb1b0c3be498f84da2636128824a93171a0433f82bd09ad26263318ae28de70cc46de80070de625fa4c3c0230db526162a18df5067e118c57a4983808a1aec35a840b0bb926066c58366804f009c6b7497f86520c5c014802f044d25e629c853308ae12124bbc21103492596198896492d317fc231845492cf008c1be4965804602421b9c045005e06f429e852d12ca0dcc20f4965866201146f7837a92c7258458349278052249a4b0c5fd0bfe2c2424b8af492bf2584584849715ea17fc4af49618bfa257e6f28b0692bb063c12649598f621bfa499c45f125f37ac19e492d8b7624ca324c6490f3e1dc2490c6bb0d6a24bc49685bb1241255e04e841e92ab00bc0ef494f9bf205ea4a6c8290e0e160a4a5c3f5128f35fc1e046dd816e0a5c25786dd07fa042a49ccadf15960e1c55f49358786130c33f48a9898619fc5814377915216fc1bb42bf870e0afa498ce0f06cd0afe15f8366925724ac50681c713f924ae0e281cb155d1e4e1948792924f002c198800685b7053416d80e6924713ec16ac2d50299245627784da9227006c1ac4911805e0702486c2ff02bd24262f588250b69241e5248a4b0a8123f61c0859491f3029404f88f184720322477c48906d5239e14081b891cb12243f448d58a92001a468c3f50781233e34587b11b91233624388c588be116245ec557104d21161e9884491730b6411a832c916f15ac1bd48758d0e1a042798874916328dc51a832c915f198c2c148ad9a460662455c23f0bf11cbe68885431ad6362c397488b8ace222a451c10f01cd226e1fb83c0912f0e24595489389120da2445c1d3037901de1c68076910f099c125488581962eba440cd251a3121f62618599090e1fa243cc45f1a311fae1d587ea90eb0b7433a4871853e1912397c3f70e5e0d9a436c3d310d734442a18d6b1bea21161e184c31089218e2438368908b116c22f833e907b12642cc444986d6121c224482f85521912413c5610aa120963bf805288e311c422d482388ee1162410c47508b11126261859884f334442a18d6b1bea11220eac56703aa09e40df481f87ea1ce240cc43b0bf110d621a85f8902b362c1b4464d8d261932404c5eb0b01201e2a98550900b032c59247fd805606f23fbc56507360dea3f9c1c502f51fb612987e88fd7003c34647b98aca1ee23f4c3f506d50d8e1fa8362878b130c1e247d580320d623dcc39b06f91ece12983688f5f12d432247ad8ac21e9e19785550aa11e8e08787498016016a325c1c51ab5191e1c3836888930cfc22483c285d7192c32386ad05d61d2434d479d87160da23ccc3c107d60dec1c080768f2f0e34593478f81962fc23c1c6630c251de61fb8d2f07811dde1c083688eeb0f4c2628d468ee70fac39c476d814e01aa3b5c2510c551da613487348ecf072c0bd476381962ffa3b0c38106751d7e10585e90bc11d6e69383c081570cbc0554757802a1c823aac59d066215ac6c947498eca1eea39dc55d06b91cd615e824c8e5f0f041c083d106b11ca63a4833e8e47051409b47218662256a38fc3d707811ac600980068cd309440bf42c987ee0daa074c145002203a20b3c16705910436254810c8b1f1ae42c746678d6219a20b2c6b10ccd04fe0b2813e8d331ab434c469b8d5a1a6a34bc6ad0d2d19963588664817305a405c410982ce0422345c6af0d151c763b387568e371d9c39d46d78eb61b5a369c75b0da51c5e3d387548e2b1e3c3cc470b8f3a1e0a36ac79d0da91c1e3d787788da31ebc36847058f5a1e5a381c7ad0eed150e3b985428a4b1d8429246ff8ebe1492186c71d06191bce35d80450d6a1772378c32f1a9d02de0b480b68dcb144437846e38d6a1bca363c1710e151aa60b886e4851b005414640b582d202d2353c32f0e0d1a960168dda8d47011442246a189723732348c2a11bb11a3e0098d948d1b0cbc51240c982e20322063c171018d0d661978358818b05c4062414d82da05321e5c333079517e635d85f886af0cbc1ab435d865e0d7222cc33508b10d56197835486fb0cc41be437986620de21bdc33106f5116e19a845a87930ccc1e443cf86660f3a1e6c333079919d635b86908ce71ae433a46718d6a1aa232ac6b90ce5) (ReplayFast.packedGroup 6 0x1bc451c4093920a03cc35d86b70a7a14cc1f18093008207b42dd89b08127024c29e8533120a1f441fd83eb0086152429c852d06520c9418f831707a60f5c4838ac1145a00a4116837683db241429e80f30a660f8c45d822b0126157c3e883fb0b7e0fac0218547008a1aec35b86b506520c9418f8317119224644bf837b070207b419c8db106761c9c6b5893515410ce629e80f30a660f8c35d86b9135e00fc29c852d038e0b3419d8929120d0b3614a86030e4e37d438585430b6a18cc16681751282188c4d184e7094e1a2c700866483db14f4079853307c61aec35c89af007e151c35b86b515820cec6fa85430c662bf40f68afa812714f4079853307c61f44021822b120a1aec35c85770aa60e541d18381127222ec29e80f30a660f8c1fd83ef07f216fc1f58329064a0c7c18b80931b622a6c1e98836812714f4079853307c61aec19c80931192235c1e98606867300fc29e80f30a660f8c35d86b90d560f4c4d7883706711aae2a380450d6e1ad429e85390a6614b448380291592375c4bc867e81271aec29e85390a6614b404989a312420f4c49640938d761ae435584e70c0e0f4c4d787fb052a129c4f480928c0f2b143fd86070c2216bc37a493987f616fc1f586bb0d6e14f429c85330a5a050c28085bb11be26c41e98a89125b241c50081c512530874552490981e62afc02185390a66117c242833d092e37d44d649018396254446e4377808a0dec4bf8376917716ec45d48ff8bfe17f456e849715c9233e18580530df634940bf8611067920de35d86b9135e0cec3028dea8fa303cc3b9cd5515cd1a8e01781be8d2b37d419e422b81e6155c2ad855d120a08ac56f85eb0d2a2b7c5718abf0d761ae435b853d0a7214cc4ef876f0cc60eb4572849715ba121423189d48d2b03cc2ae8abf0a7a14cc6d5855b15c6155c56f85eb0d460f6451985470d761ae435b86b50b5e2b9c33f869501e6155c56f855b15c6157402286bb0d721ad4331860d0c162b9432b8979128a064447f46a38d761ae43b989af11921814305857f133508ae29e80f30a6636ac2ab855b0aba24142a386bb0d721adc35a822b15f22b041e980410fa226cc3518afb15fa19fc41289b1135e1fec31c8979134d209635a86b70a8e19fc26185bb0d831b041de47d18a7a03cc2998dab0aae156c57c86b90d6e14b420d87d113420f04690899e8457156c2ae80f30d761ae435b85eb04560f4c5628043104a277c33188670a122b22412c32506520c5c1e9855d063e0f5c516855b158a03cc35d86b90b5e272c28488670cc61a5610089008a13151c0798497015908ae2f5803f0a7a03cc2998dab0aae156c2ae80450d761ae435a86ab0a721dcc4d788c9052a15fc4bd83ad104a27a419c89a3094e139c1158b050cca195c3d58d05133a14241f7876484570a5434a863312120b3411588ce86732b1429c853308be121419c84971bea2c143198542904b1aec35c89af0a7214cc33187fb0c0a182c2428053092e349419c8ac683db07b433f47fb8d761ae44d7860b13451dce35d86b90d6e26c4465857b13691bfe0a280808d7b0ca4192802312a91ac62a4862e8cd320942db40f38a8e19a407989048d4b15244ad457d8afa05ea34bc60d0d7919a64c180428c7725fc003450182861aec35b892d125106de10581f282f31c2c2da40f38d6a1adc2a381790cfe06dc280863b01e62c22280c1790a8e1ad435b867f154203cc0bc8547079a0f446d083eb036e1ad435b867f15ea2c2430080531a2234943c6850103f207ec0f98a3d04160f846e38ac915fa0cfc2a98463160d140657a8b090c02242457e85550aa62b244c28b0682f306dc2a380f30a0205e457a8b090c0218ec5508053057207d46a4824d03f219a231dcaf50d761ae429c85330aba156c2ab8ac9090a2c1c57e84630bd6198c4e94501836e14cc2968d5509b1138657e8553160d10b66ae8d5682f3151c0bc4353838a1b120dbc1b7008a1a9402142ef87c20f2a0dbc2ef0a921164182800706a606dc1c7c47908b106de2a48599060a001c26784590a5a0c5c4928017001603540af855f0206103414081b6860b00b402142ef8932010a0a0c3d1128d048e01286b0815b1adc35a85330a5a262a023c0ad008e010c2bc803f028214041c085770d560ca41928d5513d6257c55d812303ce28744dc84e105dd048e57380450046048c3b9837a82470f4409189ca85df0c2c36184ab0afe0e3c3b28d5b034e1eec177863a815b011c02183310af215dc2bf8381008a1aec29e8329064a0784182802906fa1a5c21689d7015a20dc6aa8a1d006a1fec37880c88d2f010c1c083050052011c2bb8329064a078434b800b00b11a5e02183050a7a14cc05d83e7024610b2182c141008e15dc194832503c226e42708043066215e401f85010702011429e852d060a008c1bd89cf083d10b6023857706520c940f0857f0af21aec29e853307c627744644305937215e401f84ab0afe0e0402286bb0d5614f42968329018e1fec0b4842d0dfe1d943d887bb005a0dec20f85b90d361a5c18286630d1509ae1088d5a808f011c0218381008a00bc1bd83310aee0ca419288a704d606f2023c04307020114017837b06fa14f4296845d114e107c0de81c11272011c07c809c927314f4022802f06f614b422e841f0662346a31dc63b0d31))) (q (q (ReplayFast.packedGroup 6 0x3cc29e853307ce1ad42a380450d7600fc2ee83eb0d721adc1928317009e2a7c51e81fb078223dc47a86970e7d013e270831f0652010410480f30a7a14cc1f3803f0d761ae419283170aee2a7c51e81fb08ba23cc47a81e1114901062ae80410ab61ad42a380450d7600fc2ee83eb008602bc39c404186520c9418f831707ae0f4c516403f8a9200fc0208589101a013c0c68006809f0104192803f065216240f4804f101a235203ec28101f9010601f81c301e6010403e81f9030e2a44021822d02f6154c6a4809080fb00fc079853d0a660ca4192807d07c636ac2aa809a80fb010c079804115c200fc0e18547008a01f45198097152207ec0bd8d49016a1af4049837a816b03cc194832503c2154c048c09115c5025e079855d0ab6155c0c58abf15c62b7c1ec85eb02a501f6021803f01e6151c022853d0a5a0ca419281f312fe0dec20f88a7012e02d403e801303bd02d600481b4812323fc02940598e8a1be2020c0590aae154c2aa80f3007e070c2a380450a7a14b4194832500861af41bd841f010601040f9820b043a025c0ef8031120a02445628aa502ca356a048c553138614f407985330aaa0f8c1e9854703e6082c021835f0aae154c2bb86b701be17b41158091150a26fc6ad4091852a23dc4be881d03f612ac05a82570725010602c8557007e010c35e804506f60fac2aa81c30a92151c35b86b506520c940fc809103be010454c8ac302f60f4c37c874511520ef2020c3eb0aae010c35e80f30aaa154c0e188a700822b141e989bf0e7101062ab85530aaa0ca4192831f062e01046d8817b1a92014c2fe814312c5010629e80f30a6615541f186b90d6e0f4c02080df0b7a247448d86050599037e29e80f30a6615541f185490d761adc0a989b101be1fea166c3d30d721adc48e891b00a6182c44042958c1a182c49e422d807e0c7c19482090a921e4a056c5e502f90166056855b00b1026e04d81e084571ae435b89b50b5623d20f6c3d50e7102b601f80ad0a7a03cc0c685490a5a010c3e68d33083d054e35d86b90d6e26c44d7860d128102b601f8329064a07840f480210abe003c46a409b807e03cc2a380430f9a024e45381f280b300fc194832503c207a407980430f9a229c1b9403f81e6151c35d86b9120a054c2f5805907a200fc1ca8adf07a60f5c5608a39002a0d5c23b80ad15f900fe0a98059120a17ac0498043007e0f4c04d8ac106961a9204dc3d30aaa154c562809b02cb25842fe81438a122b1a04dc3d3068e2b2201fc38102a601642d68905007e17ac0498043045603cc35c86b715222b7c2aa8553157e2b8c47f89090a860c2c6fa86fb067a05fc231860f15ba27341b6845880b324140a985eb008603cc35d86b900b22b7c2aa8553072a2afc5718381067623fc6f54059920a00fc0a181530b7a17ac049804301e61ae435b853d0a5a01640f689a1123a232c4da841f06da026c14a89a9111e18e4251850505e205943d087b70d3107b6079853d0a660d0c1f14059807e050c48281530b7a024c02180f30d761ae435b853d0a6614b41ca81ed139a26d44718937132e107c1f1835112fe025c02c87b5105507b635d86b9072a00fc0a1890502a616f402180f30a921adc29e853303da25f448b83e306a218ea0f6c90502a617ac115803f028616f42f6809300860d7c07984ab03da1c6c3d5822d0ab22be44d9882515f908b607986b70a7a14cc1f1855f1196180c14a866683db1adc29e85330a5a0e441c9833707c6268448e88cb083e025c01b881c82a700fc049804306be03cc02286bb0d721adc35a853d0a5a277c4e488df083e0a5401481ed0c62195c1b6839513261dbc2558adf02ca1ea40a9822d059a26c2116c42707a60e420f6c53d01e614b435b86bb007e024c4e4841f008608ac29981ed0ab20f8c4d88d55139507b601480f30d761adc194831f059a26c411681ed00c20f5c1048a9103f6240a116c6b70d721aec4ef814301e6157c43383950c720db44ed41ed80521adc35d88df0d72277c0a18555045a0e741b689db03da18e454e81cb143108b62aa802904590b36079853d0a660f9c1f1834300c21554116c76f03d900fe0498043045603cc02286bb0d7214f4299822d07c61f44166855f072a0e8c1bb803f07de0fe44d788c9133a0db41b889a70c722a7450c81c506722ada1fcc0f307a6219c56285fd068e272a1f7c0450d761ae435a85390a66195c24b836d090a271c4ce89bb07a6182c5624377870216ac6aa8b071592258c4678aa0859b24142a982cd0bd61e42166cd55007e154c29e80f30a6608b41f1822b0d761ae457e8ac913962a844d788c9059a15fc19d422d8ab2270c482822b0086024c2aa822d0f2203cc35d853d0a5a35544b08aa11a221e346e38377004600bc014892b083e234a1bbc20b0a92011435d86b9037a2aec0e388dd0c16183446b80df11650d1e35a86b70a8e108a19cc8a7037908b62ac85550126010c07989050a8e1adc35a85eb0b522b7c57c89b315fa19fc26186c08127010c482804507d61f441fd80930aaa08b419c85eb1176295c1a189d88673024c1f58043008a0ce4014837b0696235219cc22d012615642aa89050fa20fec1f5804304561aec35c8a4314ae296c1bb8347073a24044fa422d812624142df83eb0086151c022850112fe0dec1a586f283db) (ReplayFast.packedGroup 6 0x220c0b086030c3a18644b7809109d212a42bf40d1823e1f3c0b5888302da0c7429f8535064e1acc35686af13da25c405880910cee17e42fd85cb045902e608f88370f6a08bc0b7884102da21840b8881102d6220c29d832302c20c7429a8327061a372406883070dd2042c3d8836112d61a2c45f8033021a25bc30b86750ce602442bb858b039a25c40b9842f0b5602e4475806104111a2e08f88370f6a08bc34548378f9e05ac441816d05e20ba4058864f12911ed60b6811f10c205ac441831d0a6a0b1c167893f0f6a0242345c16f108205b44308171102205ac441853b02c20c346e486e90f62042c4b582dd0c2e25bc254810882171ba4256810a8c2f180c30b809109da1a2a117c171102208bc11988bf0b1a25c23dac6190ce9193e29d852f06460c5432786550f6a21c2415c5a50d09049629f83270b9e17e2085c0350215047e08f81248e2f14bc18a867702ae1ed2092c16b02da049442845258a4a1c5c24546eb8dd604222c6c53f064e16342fd482582e205b418e83270412005403d481d94d60f5c510480d846a08223ffc2b104991fee157824c8fa3153468d47cd870e1eca3dbc5a10bc11ed631f83170ce11ea62d383ca88ff0a9430e8672819308f4064447b88f611fc06f47a78b4208940fb47a586fa10cc6eb47a1879a10c41e747938e0e1bda3c8c39d12cd1e3615c87188ee70ae41f7476f8a3e18fa3aec221042a02ba215c24d0532093a076c5290a56375c0768378883f0bcc0ce841f08550d0e21881870b320d0c22d47518b3e0f3a3a7c0091a351cee2b187a68e3734443c68dc68e1315941cd85550b291bd60fd817a8de7360c0d446ef84ce10aa373c48701fd1b8607e8101005a127a364c025013d1b061c081c30b2d1af6504838b15d11aee0b8816b0052103404f46b98702015a35bc1c513221fca313c1c50e110a56533838913ed04a60b5816f025107861918171064e05bc004805500ae0a540f045d98cd6189a099c16b02da001c099801f13ed0276008809c834704241fe80d0813b0274000807c813b00645158001064605c40b5831d064e0c540b78a270bb2017c4f78017144607143fc886f013a1adc35581a28d6f05b40b787010dfa37d46a4833d02fa1ad622f825101c90276000817102d60272358c17102de22d441d803310151aae13680fc8cf719ec320409d8416021404e8a1e8bb30c8c19380170bb11a9614e81be8d330a8414c81be8d2f0e34331833d0c0a160a332c2650d91195e12582d1049d18f6119842f0dcd18ee259849e885310a4272852489fb0cbc19984fd07c518e614d82370356079a311c623049e18ce17b815f0c1b1254306462385fa03e40af860d8a2a1662305c3e10f49181e25c84b106f9081e27a84d8840b081410380ae8c0b37d43bd45ed881a0f2a2f2c59f08260f2a143c02b050e07022eec1bf05f60a6401f41bd89e616120c4c001031206f22e4c78b0f0116fe10083e88b7b144c33e863e8733169c17d83988b77006c2ae873b079a244c25c851109de10cc06f45a98b4e0f2c6d0837b1bae1176287845c8b1f0f5419d45898a3624322bfc9590d1515062d081f28a7b169c1f781f305ea08dc05745398a36057a299c0a7007514b627b80de8a13066416c819a8a0b1274081450183a6159c0cc8001037d139e25a867289c30e2419d44c18ae62442255c3470b05129e28885170b31128e2668598892f07dc16981f288bb12cc0a944278b4e15cc01781f7037a07cc211c2f3083f0a6c1de43f983ee0ef40f943ef8b4e07d21dec23b05a602ba1d1c1d30ace165a1ccc2f303ed01f60b5816f00f90e4e0b5816d057204c21c8c01702da05bc6d34377857613621b9c01901c50dc60b6816f01c50d2e1c3858106ce0d1e6c5877a868712c419cc51701bd0cb626683cc8653342c57783690c7a069a192c23903e50c7e25a8654862f16742b08806860b126c22c42dd8552163a034c5a703ee07cc169823d0411019e033806500d21ffa033c85b00ce1f8a166c1c90b061df40d342958b1237ca12bc5c90bf108b640386748297052c00880e08457130433941b585ba15442ce8584831b133422d418b83e60bd40fa418789e213dc22d4081810201ec0b2c23d018d00fe01f88b882a700fc3774143807e1b82079c03f0731037e01f8540815f00fc196404587a201061f583ca807f0104199803f008a013e2d38550808f23a419e4043881a0f3a020c30500860cc402080df000d01060278d550082006456440419aaa0ca4192831f062e010400b8a9e808335540088a3d01e6010c35d8329063e05cc0fd8209008223cc023870911da02bc2bd83a315f9011e6aa803f008a1aec35c8381008e164457e40af9aaa00fc02286bb0d72070c2c980ae81e735543b989cb002a1d4206fc53d0a660f9c00a83e2816b1434178875c815f2bf450e81cb1541010635d86b90a7a14cc194831f07ce0824020409b90521c1c404409783920692049c01b033102464ba811b10d100fe6aa80f315ce0c14358803e809f1c840214041845626ba01fcd5500821d4401f80430d6a151c02286bb0bba0fac4af873880831d44299852d01e6010426d831f029a14f41f385470d761ad4022803f0bbe0ca419283170412013c54f8a81147a07ec112885d02be0474439404f8d761adc3a740418ea20c7c19480410412)) (q (ReplayFast.packedGroup 6 0x11a155c6610cb90a5e1c481c5008d0a4e0ff821703e505a60b4842884af156c20f422f8b760f2a116c5fd0f0508ae2ce8da28453109c26040b98ac602e20f2c559003227120f1c1e50642078a10fc0110dfd078611a825683ab168c19641cd8aae14020dac557074506ce2d383cc816b0be405a41a3897611fa094c02d0251060e181876e82cf0aac115416185f216f20aac5a703ed05462ae8912827f00ac0ea404f8666013a09ec3290b0504ce1c6833c825713e42c2412787fe08444234125855e1d7208fc4df0a4e1372086c2850495042e2a5854507b60d64068c433079502d633e85130c8102c60b5816f000203fa055c4130ea1026623a845a812314fc29a8333065e0f8a032cdf510920cfa019c03302d605b409a809103f229f42d281f4806705ac0b6813501220264535807f00ca05c405a8a5f0d1e28840198a7d10561a242db87810f0a342c36b8745078201ac1f5816b010e02c451f832b034a2982019c09102d605b409a809902e202ac03f8065002e042c01987e5101e034440d410b815605ac0b681350122026403f806502de20fc421883301a30b8c27182c1027e0ab438986ec8067070c0b8816f006627dc02a8005026502d60b5816d026a024405a81268173154c3358590816b05cc055816b02da04d4048809914d601fc18e853502de1a242c285b70f0a1e1c6fa86fb016a299468c86b502fd02d62d2882503e902ae0b5816d026a024404c807f02e214fc29a83e707c60cbc00a807903f202ac2ac8a7d0b4a1a1c6b3882b03ee1a4c2eb86890e2e082c53985b714de1e042f5878b0b8902ae0b6853502d604d4048831d0cea049a04cc16b02da04d4048831d0a6a36842d383cd0156026433a816b02da04d4048868514f9026653983d107de07e42d381f704160fac199852f0a7e0264530821d084215cc2a8855314de17ac6e385c90b69026629f832707a2169c0fb83ef066614d418a819f044e1aec04c80b5136e16fa05ac19f03f20ccc0b8816d063a0c9c52f8209051a078453289f7052a189a055c5a703ee36840b5816d026a02442ed81b314f90196048816b02da04d403280b50172034433b80ab0666042c6d085db03ed042e29a831d0cea29cc2f5811e815714d418e80d10cea02e405a806502d605b409a80910a7e01fc0558a730bd629bc0858716815705ac0b68135012202d405c80d100fe19dc05581f903e901fe535817102da0f4440e83d300fe1a3c4128a64815705ac0b68135012202d405c806501a219dc29a831d0cea1a240b8853f021a1a3c52f81f70416175c10f85b7015629843c083e31a161f144de811f8e2e29ba086c69d14f219dc29a831d0cea1a2429d832302d614fc19383e70f8a21cc38b820914de19543aa8d93111a299c2b686690af215ec31a86370d8a2982085c4fd0f89034641580b48173034405ac09102d605b409a8a7c8163082c0b8816b07d60432032c09102d605b409a8a7d01a204940b5816d063a14d40b780650b3a02d405c87c9112a22842ea80b10ce902e60b5853f064e17ec2e687c702162262032c0d1024a02e4048816b02da04d408f8a7302d605c429f83270bf21fc4349816d0b861e243bf85b10b660f4403281f900fe2882092c0b9012205ac0b68135023e03441f5817102d614fc193812b0bf217ec09280a3147e04f43fa808910f504f60b8816b063a14d433a813d01121efc085413d8f860c5a095c3eb02e205ac3f888a10cee04ac43b810d81460432095c535063a05ac450867502e21fc43e4889d02de1a4c0b6820b025629cc2eb80b082570fac0b8816d0b8a1e243bf85b10b660f4403283bb03f20f2403f8b86823f1a2441540b58d1202d205cc09102d605b409a81710a7e0c9c3e087df0172214c2fc85fb021629f434181250b9a047a05cc16b02da04d404880b9024f20ac53e40b982d605b409a8091017229cc2f58a6f0f820c7429a85850cea1c5c068c5a50d0d02e60b6817102d61f7c0488135063a14d405c88550b0a06cc06885d70baa047e42580a3109e04360448a3e81a314d418e85850b3a19d40b6816b0f8205bc058c0b10c3e039205cc16b02da04d4048868914fa02d62ce8684816318840da4091816204ac04840b1812205ac0b680b102422132058c127012305ac0b6811f110602e44b8809105e20bb40588125121d02460b6811f10c205ac44187cf0a7e0c9c05c89710bf217ec0858091059e13b42dc816f108202d44b984af052e03440b8881102c20434058850d0d361eec3de876506921094114896d0ba2243a086c53f064e17e40b8881102d6220c0b081250b9a243c4b682290a1610941ad410b863a14d42c283170ce902e60b7811f108202d44b984af052e03443e7816d10c205c4408816b11060c8c0b0831d0a6a0c9c119842f017202442c28675021a042c16382cb027a24fc47586cb0c4200c401988bf03061a440f485671acd04363e7816f108205c4408816b110605b4178815105da0ba405886dd121e252438b8031006618e445f410b8466068a05cc233095e0a5c16780b902aa068a05cc4ed085e059a05ac0d1023e1f3c0b7884102da21840b8881102d6220c29d832302c20c7429a87b501720a4c145828f117e252449f858d0c9e25c4058842f0a1a042c33a864505ba0244318896b09da12b405a410b82de21040b6886102d6) (ReplayFast.packedGroup 6 0x1af41da81e703921fe443780a7010e28d4460828d08391e160e28a5e8f0707140d2478187361a323bfc00b0d7305c40b7805500ae070c1c086c4875705c40b7800f00aa015c1d586b88ee3007c07f4711942e126c50446c98a5e05ac0b68535006604c426b46bf82d605bc35f41bb83a6159c0dd46bf850a03f2166c38b0cc60b3235cc32302e20c9c0b781c303ce1ae436246b384162692354c01f00ad1a0653085bf81962aaa1f1c0cb1525019603283e30b7e194e00585ca8b7f007c032c3370a7e14d42df831d064e019410445d790de046442c43c782e205ac36440758a5e0c5415d8d9d1ace1a0412785d70ca501961f186b3078e0ccc19b853f0a6a16fc1e88075000e00b41998007004a1c4429f83370a760ebc03286bf0d521dc235fca8b14820e2427084810e4a082c0f586be8ee305b40b781c5109224f2032c1f902da05bc4fc877104a205fc03286f88ee31dc412647118666001c3c08333000e07e40158aa709c21cac37d8a8302fe1aa6128823882c3169c297816b0a7e0c9c0aa86a90cfa058435a86ac87c70cdc29f853507c51ace35980750e221dfa3c0c02b13f51dfe01987718576286a388c3d10666001c6d0802d07d600cc2c282bb15ad1ace19b853f0a6a16fc18e83270411194e3298670890305c40b584808cab0ccc68d44819b8a1204400808b0fdd12060b8816b0e2111f623e848101bd1416016850484b3096412541b18362092a27fc23703820bfc05744f9870e384a273c5130b31137e2b884de899315c41418236897b13fc33a84c909f2116a133c31f0792068c13384e708b10c7e32a831f060508de0df8237038112de25b84bd08b113a668386b3096b12d4274476f85fa040a2d6c0250205149e00f80fc84af332466784c5180d05360af8527029904d611b805481f3099c12b40dd848a166422d80dd01f204d2078c0f1000d0afe0e382bf0b5a0d2a3b5c001115911fe14c84af08fe367216cc54705b21fea3aac27704b6092a38ec45f01cd1c5e07080e709f6053238ac5650aa1108e125824d0336108c0ce4713838a361210bc223042d1bfe5fd8cb7098a32b2376cdb517c11ba62d382b7043607da30acc8f0c2a2fba33fc3610cfd1b762d381f28d9713c426d46b5860a126c142891f02191ab6356811e8d5f09cc01586af0495062610981888d670a0c2b8865e85bf0b7c09846af84ea0a8c07e46ad89b213c43d446a98bce178c2b085fa8d13097c1264189839e07f4344854b0a8e062234dc02b11cd07c615c81f08d170adc15d863e8d1307f410981f28d070004133824b04af095c12641e188b200042ac845c832f074c2ab819b032e00040f0888a886f074c2b381cd03c206ea04ac07b086e025404043078a960c1c1e6467f89620ce2214c59d0851117622e8dc08cef0f541e1445d86ba117422d466f8a22037a296cdc106b212c4296464f87c20d621a9c38906a50e7e2b2839e83ab168c0ea40038aae000a2ecc5530bb112be2d284ae874715941d143498b3e0d22174c56f05d101f6015807c8c6b0ccc6994619828a04c22e5c333000d085e10b80ae8a670e340e585328333005c0058b368313065c0c48198884f155c2e541d78ace075c2134003800600142e5420d881a08322e3c5c715de342c1b38619034916360db8d8b1bea1632315c1f91329189e2cb82410bf118962cf8da28b97159c2e541b78df21c040db46218ac6013a30fc6c3036d187628c859a8c33070c47e45c78bd2171a30bc1c3034d162e128858b0c5518562628c868c1f306c3008c0e8be30f6419d45dd8e02069a2edc5190c810e7e1cf866f0b211756330876a8b8b130c2e245d18cd618aa2e7c2010339173638e870e8b97222c0e9819b0bba06622e4c62d0c4a0a9418f45c587a206ca2e1c545093a19722bdc3d903f615ea2dec3d30b79101e20a840701bd16f66fa87450f3116ee1fd8d3a836f071c0db45878c0a161a082c3f7020a0b222dbc6d70df116ce0fd8dfa8b631a7434345ab8b56014a16fc2df03e916be02a86a900b5023e04783668b5734943ca458587121612020c3d100820d9a2c6c367008a1e522c5c6610b050f3e20987a7044a0f3c33e85e6836f05ec0db89bc8b0f071c404458592621382171c1cb05c515fe1c483668af7150c68880531bea1c2c6a4857b067514363b3850d067505e60bc87268afb0e241b2457b8afa16d22bcc2830cb9156e1c38d491a4a1c0c0bd87950a1b16b42c0450b8a222452280c549130d13f62a382b7049e0bec0fb42d9855e0b640fa44ed879e0f2c28784f109b113a6152867289c737ac099407982da05c403c44df850606ea26ec5cf072912be15d81f4895b07e41f74491850a37a223fc2fb007d0ce61e787a1067110a634e867e884f00840df423982de05b407040c78472031a212c5f108720e5220fc4a708390f762c3865c87930a0c12543bb87120cf21d1c02d073e12441be436189de13dc1e6435b891e11bc22c434988060f741e54343867a383c449432d8712384a195c2bb04990ca60e287f3034a06de0fc81b6861b061458e41d5899a0754183c343079d0c0e25d845885e3004439042ed85720932174c49d005a0df2171c17d0c1e160a16ec7710616217c38a86fb0c2a16bc0bf42cf9bea3462165c44706790b1e1e9885e8583082c4de42ad870e24ba023c1c7070e))))) (q (q (q (ReplayFast.packedGroup 6 0x46c3ee83770fb501e602e83930a5e05c40b5816d0a6a05bc048809d006e00e43eb87d9023a046c3ee87db0576136403c8391151501e602e838900f10276193807d064600c404e839103bd027603d805c812301740e2832700fa0c8c0188173011b077c03dc16b02da05bc03d80351062046441a407b82e205ac0b680b080c705ac0b783aa80bb01f41c9832302e205ac0b6832702de017404680310722077c031801101c601ec048862f005a299c5538a8b0d4207142eb4063864e01f4191808d00620e440ef805d02e205ac0b68063013a027c5178aa71516029c0e280b18fc204643f3409f813a0c8c18e8327062a04a404f80cb1161027e031808d014e05ac0b7802d01fa09b4094809d072201f405885bf038a027a058c12907c5027e6ee81a6813b0234031839100ba01f41c9816b02de29845338a2114be00b405381c501fa00ec13686d30bb9018e02e8393013a299c0318a3e813b0c9c03e8323011a00c41c881df00ba14ec297816b02da14fc0b7809d004a1afc07f8063154e2a2c24f81c506e60ebc2eb4063804a0cc4031409d80ba293409487b080c7018c003408d80ba0234501853b0a5e007c35f816f02d603fc3d0849e811b04a44b2808c80c705ac0b7802d01fe04a419881710a7e14d41e386df06da0dd404e86bb0d9207ac0f780630aa20d441f2408d872601964fb80cb14110176046868102d605bc032826d01fa040424383690e5a3494000853b0a5e1b84293837306e201744ff408d82de1a0429d852f02d6019413686e100fa03f4080848706d21cb46928d4904960944000839106e60dc422f808d067a1e24551408d867a2a1a03cc39106e62a1a032c78500fa0d7c0328aab06e62a8c03c8a45078e1ed41f5836508be063455c4079864e01f4191808d006201941c881df06be14fc29d878515560dcc1d786b1066a01e40b8816b02da027c07d862f05ba289a04fc06500fa1e14555837315460e445418681156a02c422c823908be11e4128816115650196046878502d605bc04f8487016203fc012806514a6116422f823904a20a5a032c16f02d6027c24380ff004a0234018878500fa0c9c18a81a10e6e0d9c1f583f707fe01941a98227024e0dcc35e43538f0a0e4c29785351b3a0dcc26c8aed0ea22b6a032c08d00fa1e1404f848703421cdc1b383f707d605bc0b580ff004a0404058803106be14ec29f8327062a0ebc24082270b420fac018807d06460c9c1c8823903be091435481f5038a2a3c5438065079506860b7816b020202c41c9852f0a6a1b0c0d481a7041607146ce86b30b32136c3cc8154813f0234018878506be14ec29f83690d8a1cdc0e286c30352068404f8353075e0dcc359435382e205ac40b80851111027e04f835314a50686046809f0d020d7c29d852f093e0d4c29d835f0a5e1a0424f83690e6e1b0c0d4820b011a1b1404f803100f205c40b5816d0a7e068407d8373075e120420f85cb013a0b7605387e302321fba0d0c1c3011a00c41af853b0a7e1ac41b983ae824f16843d6408d8f0a1a041af807d0a7605ac29f816f03420cd416e808d0202149c24389fb06d2049c39b8a0f0d8616840d4820b0f0e0ed43d683ae85bb0d7c3408785034201f40b5816f05ba27cc4fd83ab804a1b9c04f42dd866a002c0b7816b003e03fc243807d1a361ae452241a18a7614bc0b5816f093e1dc4504408d8d0205ac0b7808d090e02c407f8459003e117c50b839106e608e423c89f913fe094450981618bfa0b72046c07d06d21cdc361808d0002007c4fd81270352283c10585a10f3207da046c3690e5a3494317835f0a760c7429f8535064e02344f7839106e608241d783e900c5023603e8373011a17c43bf8a26811b1dfc551407980fa0e4c0b5816f14c201e44fb801f0a4e03fc136848707560da435c8a650e5a002469285f1144101e63c2839314da0cd40b5816f00f2121c08080ff04da009451f808d0e02362c1b383f714d6128c53e408d80fa0e4c53088fb034e355c046407980f20e4c03e871114c102360e28a6f14e6297c2d088bc80f30e4c03e8a61013e28fc1b487370d861cc436c872d1a921b3c0b5816f04da092c07e824f04a2000403c8a21014e00ec0e481c5034229bc52f808d0aae0fac1fb83ff0ed629ac53981eb02c2368204fc16b02de0094355809e8f0b1a041af807d072614ec297816b02de111424f86e101fe09b400f80cb14c227dc53c84890e231a3c3624681872605ac0b78631050a0404293868113ee032c388468182d61ad43de86810e5a3524086878504a20e445498789838a05f23c2c16b0d6a1ef4340872d1a921b3c35f8025000204341288393019628fc03c8a21014e00ec347c3910f0901e61c9817102da1a3c03c8a5f03f21e22340c07d07261a023dec16b050a05bc43181008f770ccc0c247b58a5e05c40b5853f078e1b7c112841a8f63032c52947a1866a0612033c00b00cd0d4e1c8837314820d4c524429787220dcc520829714911e6612282388f1307140bb478782e205ac405890b010a21fa359c3911525027e012817102d61b7c359809e8d5305c40b587f9010e21ba033c17102de1aa2031c17102da019c432881300c623b21b9c16d02de11dc1b943bf87ee0b2469683be869f0d3c22d46bd94a62824555835f0a7614bc191817102d605b429f832715d2) (q (ReplayFast.packedGroup 6 0x92a246c559052d0b0e33c82c28727150c1ff88d886fb151432e861b0495079e1c383930c8d05c62aa837d06f6079c2aa817080c7008c031434f8ab211d41aa834f1b8105ae0b58598890b043c293448184ca00ca23fc4b308b111f66b283e10a8e0f2a224c4871045050e00c83b7021e11240a182b50c76370223dc0250de10f96011879107ca0dea236c3d70e711176134810c87e313ec242430184d2092a170c50f09b5092611a8cf483570a040d542358c02340a10cccc50bfe32da0d5c25911b606ac10c82d1049506ae18081ab0ae219c428c851f07e106ae0d5830104b207ac32085db0bde14a41418579039a221c33941eb8576236a0d5c30104b208d403f82e103d600fc4ae8249050606ac37185ef0a12151c342425984e60962114c25b045111263aa8021079215c414184c9049e0b440e044398b3211646eb87a50a2213bc303808c886315bc6eb865f0a3a0be42e9867a82130a2c084442f897e19120b8c51702e1000e2ab80031b590bce198871483370bcc0ce819b053602c2213c3f706cd108e15d8299849a0a64127441f8f721fdc1cd83e58a2e0f9220ec45b08b2131c246808c882b0cbc00c80e701e2092a205c5fd0cc625321ccc56b081602ba14cc29902aa0fbc1cc803e880f15cc35140cd871603343b343f987aa1d6a1f2c01906b23704218816e87c709b430b43c7878e0e1c44b43c78f2e2ffa1dfc01f0f45016e00f800b021e016a1d6c3d910bd016e02d805508820eb21dec59908b2130c22f8d2a87570e942a143a99bf205f21d2cd8b1bea0da41c9c487118a0cf21c8c76113a10dde1e985aa86eb0fd439e43738206059c32e40459b1637d41b3804506750dc61c38370808320a42d58aef00810dc61c68b5c86a700041a9436f8a86362c2248d3a86db1c1430940e385b6038a0d2c54307162052044c1a5011200ea1a9c1450129050e087801f0a8a050c03843518a22000437283570866107419cc459098e024a0b6c59902da116a193c12f0c461ad2192c28109810c8e126842b007d0c766f4815305d9046e016839b0fee1ee41d185170802046c04683df06a90aa62aa87811abe1c2400082a90f5e1ee2184c2f3016102de31e8309016d03e607c888686330ea434640ed875e10540764315804a18ba183c4f708720232039c43d00e502de21780b685f7124c2cc42d185a20bd403f41438d320a04130814301f9027e2cf83e1013d0b7e30082531125058623a816085bb056407e42c388ae18b215ac51b0a4d057e3b7815e8467056409840b7846602da14bc019052b11dc0bb40dd89a237a406e8734848b035c17682b90096096c0fa82fb007d08e628880ec845f00940ac80fe825f1ad424d88e1025e1662114c2b902aa00fc3b94217856a0b7a102c10f01fd07be2ce85b083cf10c41d2835883c31164285859883ab11d40bb41a186320a8438b41918962127a0bbc17708b1063e0e48696806700cc21140f9806603e20c0c0330d0505de019845c82e700cc10b4171806614b20b7c03308f905b6019867e82d700cc19c4161806607820adc033060d054e019847e828700cc27f40038066000a094c033084d04960198406823b00cc0ea411b806611ea08cc033024903ee019820481e700cc3ae40df80660fe2062c0330a7902c601983bc815f00cc2d440a7806608a204fc033045d00fe019803e813b00cc0a940938066050a048c03301e5023601980de80ff00cc057407d87b60f2a03dcde9057a09b4326868680e701cc064407982b623e203ac4890ef1019e06286c70649018e019800f073a12641bc837d0a8a018c6e0883d030e10c4236866e80cb16dc3b640638a8a0dbc1ac405d8aba024a027c00f0ca900e60058654806f002c07140358576093a019c035072605ac0b78033050a1ad42938064806700dc1c98039057600cc127826d00c601746ce804f04161bca02ec52f0a6a0ccc19a84d6809f01f402782bb049a12bc34881f91b3a09442d28037006a0c7429a8327062a001c012822700ba282c0c089f903221bbc33a807480bb01f402782bb049a12bc3488d9d0b4a01741c0853b06460c5c32284dd10e9018e01b80350072013c15d824f04da093412884af1b3a07e40c7820b058627e2027c05d0702019a01cc03500ba0e040338a1a806f00d402e838100fa019c4fd403580fa0e4c01a8a61009e00e401b404f80fa0e4c01a8a610062017419183270722023201cc05d00fa04a41b98aa707122a8a01ac393007200d4347804e806b00c402e807d072614bc0b8853f064e0c540b7812914ce0a541c5806314ca29bc51f812714e6108411383ff042220e401a8802809f00e4018805d072614ec297816b02de01ec53382950716018c5328a6f147e155403c804f02021b84243862114d601fc1df404f872629b41368285034e29e438086fd091218043a68d49009d01e61c9807880f70e4c536805d070205ac0b7802d05d203fc07e8a79090e09b430081a70e021bf43a68d49009e01e62618033057629f2027c39314da05b40b7845508be0e440728a5f04a209140bb84ad0d9100e6018805d00f204a401b807b02d600b4094833100ba0e0403e83930a5e0c8c0b8853f0a6a0c9c0ef81e70aca155c1bd8d6709b200cc027855103de16844ab403780ba0e4c297817102d605b429a816f006e00e43eb87d9023a) (ReplayFast.packedGroup 6 0x17c60e2837e8b1303f42c481028bdf0e2c16f441f805e107a2c5c30b00a624bc37d870308be162c0be419b83361c622eec1c506160dfc37d826d131a13021cdc39b05d1059e24e816702611766007832f1ac50d1e244838b0f3a0d1c4574171805a05c2218c01b01f10bde016841e85631224158420f841e181445741dd83860dfa0edc3bf049612140ee81db04c201fc17b824e8853117c214412b886204ac2ec45db802e03e22ebc3890685175630085d3838a20a40298d0b1a920d760d3898f0f1102d62cc8459016a0a1435a8d9f06b9073625585d5015106ee457879302f9068e0dd81a3039917462b384ac8b932bbc68583690d82069a2e1c26d060113ce0a98c08896b071c1544125824a0de221cc499005a10e21b9c55908ea0264410862d0a1e0b0c27984da85e7154c17942c9871a1642148c5ff10522bbc1b9879d16420b245d5801d0a8637d4148813b17ad0dce243828506e60edc5904373850a121c2ff882915de180c2bb838b06ce0dd41fb8bdd175615a40128372845712d411545bf8a8637d4148453f808a150a249c3eb0a7d10ce05a8598883b1cdc361872d0e06072447d86370b05104615d88e083db0fd40f64401891e023204bc38b1ae6025a1cbc2830ae200ac249437b804a0cc4317436d88c60db21aec60d122901f61cb840100fa0dec1ae42d7883a132c22d412b85ae04aa049c019104611dc049835686bb151c1ac433986ae0d742198338880b101420845b78932208a1bdc0010796152c1bd447f897211fa238c4c708e106ce3d48091036516d62cf83cb079a100c1a0420d841a17b2172c02505c916c601280a08b5300a41bc40c7887a031a2c8c5eb0b21145e021820d8a9608321d3c0df03e6125c1898208818b00542e540bf8026172a058c2990a2e0abc15b80b10189015e007801d074e02fc02b45978ab2172427980988b23025c1ccc77d0731160603f81730bea1782264c56507361554264449f87be127a068c0d106a912f615d824f049a21d413684bc8947128c46845278e8e149a2bcc54307fe26022adc0cb17f51526199880682f305e419d453f812e1d7c1cc434189960d0229ec4630e5225a21ccc1c90b0107460168398830715a40c140b7816e16d20e7c1cf03a201fa28dc2b700fd13662f280ab082613c442b851b02ba1362253c4890591106e2fe824886c3051c21184d88673151c253841b06c20ce422d436186c212e404642d1842a088401f82d103e914762a385450bbe1edc28e863e89f3145c27c453b8ab61bf228fc213055e01fa284c38705bd0fc6005810f07e114163818d49071a072c1718696806f043c01b42a980a60c2c6a486c30551059e142816681531304054879c8687118c1a144ab83960e2c255879c80b7070c02d43f18a8a0fc225ec6930a110fc607380e10c0e0fc20b3c50502ce170a214c00b04d2228a14fc45f1c2506f622d8553049a06f414f42b3870e0e7c19e41e7838e147c1cf873703cd07be0f78429056612f220ac2690829036615e873509a6036409b452181be0adc290453584c21ffa297c4870986041202dc35b00b5053e0a784848a5b1be438083288a53248c070451f8d861bec154431f80560a0428f41478a8e13f40a3429f88b2092c314829f0ca20c7a25ac5490a8a043414284b48a4f1cac422451f8a8a124a28dc02501491466151803e8a2f0a6c150824a86a70d4c317450b856e1d5403f45098cc617f432444ff8ae60e7225ac69d1b3e08ac25a865889f70d8425c84118822023227cc1db00fd13a61f085e489bb0a9c35244d784221c6a268c6fb0c3d132631385908683131c046430987160724383813c860f07141d441ad8be606b2076c30706821a8401480ec833b005c2ab82650e3219941258309033913060e5817c896b186c25a40ed8a5603b2039c5a100e5057e254815e80f314ac03c4481850613a21f2c01709010e761ce83e48237155408d441589061052133c25904cd12fe2678d968213129408442358bfe08d220fc555083d081600f820489770ccc31244b1802a193a235c2af0d1110c62a985d086130a6c1844323882e12c20dec2d703790c1e25c830685271684149413b865e04ea0b8c56502e10bd62d382ee85ab07ec3f942b188c613e20efc0a902f507666ae819283470bd401f40b5850a238424d80b5034507061e482830ae207020d1c24b0b3211640ef865f0ac6068a0a9c03502a60caa0a3c2b900960c8c0fa4131805a0cc414288e10ade10c42a8412d828e0ac409840f584ba098c03f40e5871e09a412580f504d209341c784790a460394235812d09ea0b5204dc381013501061c3804081f701fc07d81d9032912ce15c829880e708940f98073014112c601488b6895f0ae4123439f8e561bec3928d0b0553069c4c7817c851f15941cd85550b220e7c33684bb055105c61cd817083ab15640ea415f851e11a4375875281ff057c07f42fd85fa01fa221cc1d184a0e1c60f41bd8cf206f2121c443048617ec2b085f88253006c09444ad80560a0424944a38e822bbc3f4449f87b60232120c1c70751077e127865d0cb615a405a40b98cd6151c2a580b90b2e09040ef4493849607060e0824e80fb100403e42f98cba196417c85da838308dc0e0869905a1115e2aa8296825b115c09680e4845b17f4382822c833700642ae82650336))) (q (q (ReplayFast.packedGroup 6 0xd721dac3ff09ad0e76128871286ab0e24022852c811307142bf83890111024600a83e105de0f342aa809106b10d0e0c28b62858f168c1e7410b82161514305801507c20bbc04883cc821715143058d6505de042c27d428f838e1bd20efc1db036e064c02b815303be0d7c5f08c0f182e15a460d82c717f62f8460d848918260d54054c1c7071602a44c786c4848308942a041df980e15ac60b41b782a6064c0ed84f3073a09040db8bef0ae2183c1a18c1a836f09041ce84f302a6015c0ed854d0a960a3c60981df17f6071c1da83dd089a1fa46c581b687bb356c1ba8211166235b45d943b583be2fec1da841505f10ed61fa8d3a8483054c60381db0482054c2b98bee857f094426042418326054c02b81db051e09042b78c06848316e40cf85750482183c0e388291a1625dc0298d490a9a174c37a82be8483183c120439d82a6064c6074291852230542b68bec870b0e142b7856918010e1660a856b18090e0e5f8856b17e90d8e1da8be90ae63002148c5710ad22fa2120c5d312ca2caa0f0c2bb019d064e05a81531836076c0a981e105222fbc2b6857309e60f9c02b861b180e305c12083f503262fea148c4f303b607841c18363180a2fb42b6829118290d8e1c181e107ce0a3c0a981db0a8a13cc1b1829717f50d8e029854506c62f941c2838d039614141ce43858c262e142a6870d164d0e0e0f0828f07ce054c02b81db09e615cc5f6838300ea2f8a1c1c0530ae615141c18b23071a072c2828384870715cc01183dc83c3076c2a2829702a62fec0f083e7051e054c27985f9180d07860ed8545052e054c5fd81db02a60e0c01880230ad6305c279854d107a1264261845903c20de422f891507020cf430687250e4e35e46858d6b04da355c33b82be8707054c0ed856b182e0a3c1f384f307062cc21f3c15300ae304a1bac38b06e90f762a686130db62e0a1e2c4d106150ed62b6856b17c90e762c58c02870b162c5f54363870e15342a18613055a362c22f842708b2121c3ce83630c2e15b4591853b17590e0e1c6858700ed015e0ed856300ae13cc0a98c1b0ac2305c2b183830c1e0d0c6074357807e07da02bc1db02a6151414b8561182e13cc1c18bfb07ea153402b835687071594603437d8c020d0e12988e480af0e2402b42f789ba07a2152c64510e20a9412541e58a020e720a0c55909060794353838102810bae23b84590686365a0dec26908f206f20edc4ad006b00d40ed8bee85230fd42a18d3b1b1621f2137c5ff0b7d064e1c3805786ce0d94398845f1ad60f1422d4047865e15646d14035808e176402b819304de011c27982e105220bac20a803516620be42ee42eb9656105460885ff0ba50a465ed8bd9052210545ef416182c20cbc6b8405980b21c7a137c2eb008e09bc17b8be105f20cbc2e98357830a2cc217cc5ff18310bde20a804685d7015c023826f016a303a15fcbb305d62cc20b3c2f9049d011e0ed8bfb00ae0afc0c981db05ee2f846098c1908c604340b38251008e301a17bc45d00ad0afe0ed8bfb03b6064c02b84f305ee154c335810d11c20afc131825d056e05cc03f81ad0476150217bc5f51831064e0ed8193181d0ba614982d909fa01fa098c285093a0ba41ee813085d71d3c5c541df838e077a15fc8e1050a0be20efc38707ea0d9c15f81de85c3059c24e828506fa04c20edc41100ad064e02b80b5893602d20c3c78b0b8d015e02b8bef00ae064c5f681db17d6061c1758be6830f015c0c9826f17dd015e0a98057183501d62db818680af054c170828f0326015c20a807505ee0d56197889f16610bde0e28c19180e0d1c609407582a601d44b28b3080eb0a3c2ea82e080af0b84147815303260bdc2ea8b310fd613ac27b83d1180e13cc03a8bb3021e11ec02b83e685c30a3c0c9815305c20d5430d832f06ae302c60681c708160e0c5fe838b030a2ca21c1c9650ba62ca21abc439030f006423b8d9708b2123c24a84db0a62061c27a83571b020ed21aac19302a60a3c17082410c1e12d4605434f88ea0d3c41083550a1e1b2a170c555052e303a147c15317c102ce38480b3051e20ba120c475104202642cb82e0806b090401a41db8ab2076a1a1c4c3090e34c2175c5a5097909be2aa81db865e359a0c9c15317f6054c60d81530326111427981db0c2a111430788c283b7076c0a981930c0e09bc163cc13180e071c1c3848906861b142e18c1884df13cc60384450c1e122453f8a7b0aee20a416f8aef0f360e141c1836b0fd20fcc163846308c2306417587650aa619843d585c904de199a303c1db02a6064c222860f12ca16f62e98b3083b7054c0c984450c1e13cc37688c28327054c60d819303b514ee19a874f0c262e0a0edc15317dd064e0a981db181e09b40a98be10b7a10e46098193180e071c29d45bd89e6054c30341db82a6076c60784f317c210e460385f9182513861e9889a83b7054c27986210c1e014c69285bd17fa0f4c19d84e10702076c594462189e6181e21c8621066a186c60388070b42181c60b462190da13ca0c9c1931825187e1ea87948c3717f460c45bd8a8600b42de4617965a2e243a78bb0848309b415d824d04a20902309c3d510d518161c086048c0f0f4c46884a30e7e121c692887908b118160e183be8bf7118c16345f987a60e7e0e3839f0f2917d623185ff058d) (ReplayFast.packedGroup 6 0x14fa143c13f0ace169c14380df0ff90e661e98584842f169c15c81590096085c21580f284bb108c18e825c86f30a841d3430f809620343b942278b4e0c3c18d8227092d0dbe1fa83ff176d0d4e1c483aa869b0f542d54323866a0c5215ec3d509450a7e243829e837b06f461942b58e9e2e42146c0cb03bd09e63008c5e84a7094c2bf427787ee0dba106c5fd041905960b2835f0323115c023414386be0a0401081c1021e050c1db82b50321097606581b6845717fc62e422984a607be1ff88ee83c700ac09d408180320ccc1f0814506a60a3404082ef0882151c3ea418d871615e20b2c31f052d058606581e2810f07241a3404f80961dcc111880d045204b407b84ae808f011c1bc8c38809b0ccc193830512760432023c04d009e31140438c43008e30b41c382df189605843e68487050a367c62641618bfe312462680cf057a10e2023cc43008e0584625832f045631320b0c32f02ca3082023c6010bfe312c62480471899021e6228161185a0e1c043818d0865078e26481de831b17f42354161886630840b0833502cb3114106889f1671058662284330bfa31240b088211672121c1c5841d0f39013e0278097884612cc0ea408b8f52038c25b849e809f09e40278c230116110c60e80870666061404b40d98682031e23782d6812f025c0398bb4812f020c1938c29185617f40de8c268117022c2a18323045e2cca045c08b08ea0634615408b984e17f46158c29099a07ba027c7bb009d02161c38086809f013c1cc81e3010a0972043c2770f990216211808500e62ee2042c3b10846020c3118b43071607244378087012e23041058085080615040b287f8810f07241c5808307d6022c04387a901b2031c3fc404f845e013c2cf834d16760e2c0e484490816150c029830b076a314a224c41518a10d36211859f0666150c6c58b43071608341a68da50846317a1dacd8b0e061b0c2b4849306cd0c8e6c584490f39013e2118c55076a0584007804f00de0c8c62f856905320adc157832108ee1d5416b835106b10d361b48367090e0fac22c834d07950ed6039842318aa0ed42fe84f6876b108c20a8c5c8733167c122404d809a0e641da8439819613ca1dac31d18990e66259804d084607560658be082bb23c417240d987162242047c39911f5013606c815d187231146238c43009a2edc1ff8211012e2ce40ea808f185907565db83ff0422025c59c800f03aa31241938c4b0bfa0ed2026cc39188a10e46168387009a2ce40e480b51896102c235c0e5189101360418335009910e6622843916720e2c0e480b5082a312c2058c4888730cd46b64433816a312a0aec15d06f3108c620433987c2005423b833908f905760ae825d88463152117c00f0666358a0aec0d902ba08bc09c415d845e108c12e8c590846057462b434b8aea1542047c387011d0576329842302b909762118c5904ba09e62118c5684ef2334497425d8666036c211812509ce30dc1c381e307622d0c0e485910bd6231c2e0834a82bb05745a1422f804a08bc211801f168508be2118c5702ba3162106c309105105765dc814f87fe084404b411584ee097206ccc21022a03646154125893610ca08acbd5022a047461541158196308a031c0cb00c503b61ea827880c7076c0db8362809b036c5db4001800200a424c8459009a1034106812501da0de2026c49908b2000401483310a02013421c8565093211642cc8153000200a408a404d8932166422c84ef02a60004031804d02b9049624c80010052103428b814f0419045603a81311229013624c800100520cc468f822f022a0134092415d922a0574235450182b224920c4c25904f6062212ec25d049513ee00985ce829f0de4265814e800316dc00044f7864e317a267c4cf0641139e30e84e70b35056e267816c8003056c2d38245005a00042e5415b8872152c122862302a611aa07fc25105d903562fe8ce8800310e40ad84cb0002126422c80d501fd10be2178592893b2f4c2fe8bd088d71264016883d08b2245424e813083130624235807e8993168412244b99936106e2fe8c9c86db004c07c43598b4216021a7c559069d0be62ff836c836706cc1ac42a7855e142a0d0c2a7034108e617c8c0e81a30f6c068421b8436147a076c4b901d904c62878238812b000404a410b802a042a097c565026102d609780b4882f18c420d4323866a001a190c5a702d901f61ed807c82870a040a140498b420122059c5650166132421a83210c8903262b984ac80df17f462e40498ad60cc469984170646089401487b7014207cc21f804900de0322275c3f5089f20a469d8aef089e0daa26ec2790896114c69443a5874a136e0e2835c894723444a584a307c71d041c084871a160f8a26bc5f30411134e1978d6c808f167402344c1870224cc07343e3877e0f8c1db44ab894e180412942c38cc612aa0dec523071e06f4067826905850e961c483a4877b0ef41e984870ef112f62438104893b12641024495838e102a0c3c3ff0422061a23cc2110c950fc601683f080cb07ec03282d488c32bcc292444d804a04ea039c02500e5104623183ac874300b409d41398032172a06cc4d3066603646f482bd000e03dc09c4073882601cc2f2414f87420272047c3ff0422250c047826d029d0fce0c28b5087bb06145a943cf866627021aec6f90e02)) (q (ReplayFast.packedGroup 6 0x32c1228b270ad6076a0dfc5d302c106f62d085690373091417041b18d860ca20d7c3d700c9064602582b9041607d40fc86b6831b0c2c36180531a920ca20b0c19b02c105be0658bb2827715a40e4838b0f3a04ec2c14161889a005209fc1730bc504ee24382aa8087000402140d581aa33aa09cc153036104c60008338820b13a420e40ef846a04c205dc01d0175037e1998d1e809b013405a40dd81de0082048c00107e100560a98bb902a6037400a8c5480f7046c180401580f6078400a407b802a033c15c81d4802b054c00a4035835e369200ac035002a08ac62e85fb186d00561d08015188100d66268015066600d46d48c40806b00d41158c5d186e10445ca4035802a00d41d08c38806b00d40168138806b169c00a8021008e02440658bd900961dcc09d880d009e089a00ac0dd025a00540b2802101be04fc2ce803508ba30a43008489094e041439984c3098a1e7c03d8bd4827f04fc06fc0df0069050e261845481bf0ee40b08164814f032c12281de806b0054010816506be16840238561006a05942b085a10a9100d61228034802b054c00a80dd0042037c62a80a70456050c0b285a1048a30dc23185430d2a0e2406587bb1641050e0b285a1048a050a053c0a718a9037e00a80dd0042315411581650b420d7c219873b008d029e0b28569099200d60658034802b029c00a80dd18aa037c0b2859f00de30d43dd818c81bf122461b80df02de0fac6d087a909860f4429e416f88c60dac39687331a4a1d2c19f85c512d1037e19982df0712061459f40a7802a008406e806f0a861d140538c3509c2312a053c5430e8a05bc3a6816518ba122425580df185a158423180cb12d20eb401a84c3014e2e3a0b7cc2f09c2310a0b1c01907b60f7c0b783190119005606e816500420d7c00a83b9008e1684048813b18aa013c0ea414381962f7a027c5a1009d04761368246802b03746268c5f00de12ac00a8d77028e1bb200ac3f70e721cbc1eb8015172103760a9802101ba04741dc80010321047617580dc811712fc04540f5881e368206ec153000231040a1811d064e050c06e8c35185a09dc2fe81bc81bb050c01080dd01ea09dc610862302c503d60b283bd00020cd407a8317008d06be3aa82e882870c9c0a141ad8772011a0c6c3b11681050e09f802102ca00040a180470992188c61b81650ac216841db806f02c60c84058835b054a16d4212834082c70d4c59c848504da0eac302837e828709dc1c7806e827f008461540f58846312c2fe8c4880df01bc62f40df89560b7c61683871889034e0678c3c819314ac1f4402f8bfa09da015c27b04e606bc0d6807e804303d4010862301a612b2010c02f004207ac5e54021872e00bc0f58cf701920084015802f03d6338c14080df0602105a06fc3f704a6058c0eb40c9805e07ac0648cce80e309a4176402f83c600ae2d384b300560a0414c8071037e00bc15081b8805f03d4140802b0dd206fc06f81b88043050c01081eb196d00860f181430042108c65b40218286008406584b3175d00861cb83a3028600bc211813f031a0084329418d843a086c65d8b57031a32fa10dc229197217bc5aa41a18bfe18046614143805e050c07a85d1065e00ac1408d4f0342152c038824f037e0de434d41bf850200ac10d41a1850200ac11b81bf0032068210dc21b05461622109c60117a5078e06580f5085900be01780c903c62f02017c3a3005d04fe140813f050d029e15c8722805f0e5c01781eb199e029c01781eb04c6335466485bb01ea095a053c02f03c6327c259878e80c7032c593402f814e00bc0f5841f196e03d40658056805f029c0f5802f00c632da0f8c20b03f207c2031c19f01ea018a017c02f0ae60c9407a8281063e084c2c4840709fe0bda09fc13f088502be0658bf8814f00bc2b980f5014e02bc204890d05021abc221c21b049d110638e833c85971cac39b838705960da2219c3f7089d055e5e981571799036606c816c871f0e3c29785228217152c085442f8a8e0a5a216c15303b606dc2b68c16883b167c0484207812a1444103406b83f60f64035440d83960e342a1830b00a637d437d87030a1907a62d98526834306840f4440186361c5a14fc29f08b50ede19a8806876b18042ff8cd6874715b4256439b89d60d1622884531a61075e5bc81d719dd08763008cc6836306dc60b4097812e30ea03cc51100f103be10e82810d3603bc0d8854b05421482170c0cb03b502ee05d800900a909fe065860e84c7180466d4131882e33da097c42f0b2902ce15c824d01ae10ac13f80b2823709b421640f58572236a079c12f05c102ce13180f501e607fc0f8407d805a01f2021c0290b4e103402185ed09da1ab42d48131068a18d203ec7f700fa046c1cd83a3016505760ae885682cb054c0b240f7866a18bc15c80d701ee18620b2c16518b10dbe6cb8477098612f422c435188ae01d2175c29704bb115c0a3807482cb054c04b812502ca0cd461b8c5f01ca061403783531685059604b82eb02ca025a068c3351a3d02662d38098811f17ac047408b803211dc09d84711b2e0d4426582f5011502662ac84750132208423880d10996100204bc09702a6316204bc097025b054c62a4097812e032c0db82b904ba238413c812d089e3132096c2b907d60dbc0ac8857085604b407943b18712) (ReplayFast.packedGroup 6 0x15a42a685610ad602a40438561019605862648bf2810f15342b085690ad6011c054808b02c2005461a808701b62cd20b0c0470ad215342b0856b015206842a583c4827b15340c284c9100902a664f8caf196a32cc054838b07e502a60458c2f092a32ba023c561011615ac2b480470152332c6798ced18a20e1c0a981c70492014c4148703027902a6023856b015215a41da854d0a96022c61e8053061635243618329068502a604585690ac215340b0838701520b7c62d40a982c2054c6818489015206145bf416182a633ea023c1c9008e118c0b081c70566071c2a585b9031e09140658384831f083c264856b0ac215340658185078d0586231808b0ad615a400a826f187e063c59b81990fa1011e2b0808b039215ac2b4856d0a9a07540ee81e5008e078c0e3838719c205844c781ba83cb002c1c3808b03ca33846218663038e160c0dd877b021e09446fa844083cb002c0458655002a078e1c3854b0b190776045856b0ad215340ee41d58116054c07781d503bb30ec66681c7081606141b841d581160e1c0ea82ad08ce11942a18d8b1bea163c0ee82b5002907761c3836707da191c28181c708162bc423041d5870e150c6fa833d0a860e1c6c58df5084e163c02988291a921c0c0ea8b0f062a2c6a0eac08b06120b8c62941c98ac207240a98cee839315ac2b081c909921d8a0e4c5610ad207240a98cfc839315842a6854b0bae031e0658185048a2caa055c073082602ac11282c7003a19f42f182430141023616b80c708e602341a082fa8137072c04d41bf830a2d120dec293037900fe14985a10eaa0a9c0fa81f7049a088c01f40d989760a6415784fd0b4215a43aa80d908060d620dec2410f4e080c28d41b389ae178205bc0f3030d01ae1ec80b700d506c61918014829305245e540fb830a03ea0d7cba70c022ea20cac0b501a9062e13c8c54830f087465b41738c022e020b8c08b051905be1158c5482230444662416381e2336207dc0fb16fd03d626580f482c3338466f8cdd059a2d9a0aec2b903e9056615c80d708560bf209bc2b9026d05262ff8bd0828f168441340d181a20c9a09dc0130aba0a52088c5fd198d042e5e9822d179903ee2fe8b8081e317f466d40df853e166204ac15d087a0b92045c0950e3209941258335002e1e3404582af01e21c5a062c43510321ea204ac01704ca022c07c878d00ea093412582b7055e09b438b829d00fe07f4142819501de0772045c4fb04020b642a38557032a062c0f9824b053603ec31c40798e8600940ac823302921354287820500f102061fa839880eb0aec38c403582a600d2032c3eb0bd21eda027c3d7103d0126238842f07c2024c177403580320cbc68f8035052e051c2aa8001011601d201ac19b082a00641978d1f0032012402785a701de1cec0b0832f012a042c04081e5006a019204ac5a7048a08e40658cef179606bc0e386f715de342c38381a712ee09b467881d1199e33bc077813b030a2de2027c04f009205842d38095061606c45bc4095845e0122040c5a707c20bd41e680c50102081a027c019065e358c02740658b4e0f8417a83cd03661444210853106c1013e00c804901be012402780190b9605840cf8227012a019406585bc812b169c1f082f5079a06cc04a851109ea0d82032c5a7061d013e00c832f1ac601240b080650ba6013c06585a7078a2caa027c0730032172c040804e820b032c60340658032172c03985a7065e15542b0873b020a06cc02783d107be058c2078da10986144c2f3806508be038c08880f10cae05ca032c0650ba6053c2448988829f032c597406580e607445b28bc900ca2e92024c415009101b60908ce2809301b4671806d009204862ff8ce8809301b41978019009205846b18120829b117c2438037029a0812090c32f0032347c2e98b6b163209ac41481c716d215540b88b5b072612240c3856316dd01b6036832f0032347c0248161024203bc6788bcb0bb20434108839d16f10486024806d065e006468f81611ac604840e385d316ea09ac58d41218ba62dcc58d855502e21cbc5ae406d82420cbc00c8d1f009205840b780ef0bfe03cc2ec806d19fe2f440a78b7e82df0cbc0c2816e832309b40ec416f8242058402481c7065e006468f816f16fa09ac58f416f865e006468f816f06ea10cc5e7416f865e006468f83a100d9048619780191a3e01240b081211ac605bc2ff8cfa82df33e45e6847916f5048619780191a3e01240b085d9024205bc07785ff021a33fc5e88b7f04a20844389416f8aaa1cbc2e98b1e8243176400c8171065e347c036ccd5179233645b285ff08f101260248ce300da058402485a102de10e2036c019065e358c024812702c216845b481910871012620a8049024e16840b0832f037a03bc122803504722e9c0d783d703f61be436b874500da04841e141bd82c201242d0818d0bb22de2024c5a10392049c0b08049037d05be02582b9041618ac0fa404982c201240de812703c60cbc00c8d1b0b420c2c36181d502de032c2558c1a83c70cbc00c8d1b08662f320dfc5a1037e0c2c36181b103aa075e0658b30837f06345bd4049882a176402441af99de0a3c5d34049837e333c0b0804916f22f2c17881af174d06fe2ec81be83ab0b0402541b18df606c20dfc5a1037e07262ff8245019630620dfc1bf0b42)))) (q (q (ReplayFast.packedGroup 6 0x321205dc0bb18fe044c63784290559044e63f833100461b6c08940bb990600b405d8c6e820731fc19880f3190a18040818b470fa6044e2bd8b96821702ec6414103881a31fa05dc721000e318c23185ff00222e5c00383ad18c501b6000806d18dd02462a9814680db0394016cc83021601b40168c7c80db01b402d800503f62e5a002c0050fa500b6042802d18fd01b6641810b01221bec0bd81c302fe0944036800b021e13041df40919906042c185406d80da016c63e406d86a62d1a02dcb470712111416f8c85015611740368999190500ce1f28557001900b60038c63000231bc1a98b470016007c08783b3005a0e041df84f90a6a09840a580370a520932016c129000f001c08c8c7c800f00cc6428019088a016c016832f000d00ce08c803318f9016e02d85d9168d016e63e8c6f0912105464185ff00320cbc0d28c7f0aaa150c6c5836b1a3e064405d8103190d00ce0558c86801b066c00685db190500366318c7f0216003463e8001016a31bc6428353070e2d1c02d840a801b042c3018c6318fe118c095810d0226138c5a3800d012200ca095c10b04a208b464280f3055a31ba094cc6300020eac6374119852e054c12e410b8bfe17f464280b518f903f6002874e817702ec63783fb18e902ee1ff83f7190100262a782d102320932002c05d000a03f413a80bb049500162a78005049e093413e835703e90016002854f00120adc157807f018607fc0f9810f026902ee15182a1017502662a682e100bb153c122402b84262f2a010c5630aa6033c1348d690255000e19387a1000602640c840038216000401082590312159c0e980030aae04bc0b381b508fe10fc1d78197086e04a402e825f005622aa0b3c7af0606191204cc1530132127404580150ba6054c58f40998002022c00a815317922c7c0e283a5178e208404c848702ce09441d4817d04da1bdc06b8aef0eee0d3a0b3c2ed06e60932085c10b032200d40cc410b8332054c01082670312006c2ae803304be042c2b8818109020a0c0b3869f039d042e010819900361574019817708be09440c4819302a6042a0ccc199032200841188199050206420c4c0210312221a0ccc153178e022c00a815300022f240f38bcc8327054c5e8419182a62efa0c0c25903820a0c1e484df0302093c0d581a3090101ae0fd806a827f170c4a74113990631fc6318c85056231ba081c0171b35021e1578261049900de087800b08b6021c01b40fd8622007c13a8113020614e407e40f58f42329204ec035169d019e0c9801703b5017e07a829902da02c415780670a6e100c2da809d087a10ec02f832702261a2c09f406782da019c1a080b108fe12dc02f418f806a2d42080c48f04ea04020c5c035169905860c280408143059462040438966010a034c01d044a104c03480a082871b7408c83ee827b032c64540ab892210e2054c1c304a210042d7405980b20b52020c03516b1005e00b8035015201042dc80aa815302a402080cb034102a600b80a90082151430084890a860b7c6c5874d070200641b58dc107d6117c0a18750815316e42b685610ad201040c780ab0152324c63f84ab177502a62dc856d0ad2005c02080a9015615140b08c850bb204f20b0c5b90ada15a400b8041031e02ac0b08bbd019615b42b480410866062c64e85b90ed20a420b0c4ab0bb20582055c0cb0155063e00b854d138102a6054856d0ac2010400b856b0ad2307c6128c29002a180424485431b161e742698b32831718042ff8c9882c317bc58b413d89122d1c1618c8309060732063c0cb17dd02a60cd8016808302a401a8017802e0104057c153196d010600b85690082132405740a782a6328a020c4c9002e058424480410332031c09e854b014d05862dc8017031d04f600b8199011606b461640c7877205c2053c4d10e6e1e7409e4041802e15840b080cb195d005e2b0801702a633bc0cc804102a6005c2b58ccf03c615ac00b81990082054c66785f919c5010600b8199011615a42a68015014e054c0c582b50332022c2b08017189e15ac61d854b00820d3462140a78ad2005c0cc808b18a61584627856b18762cec1848153031620a200bc1990116152c00b8015008e022c05340178332054c06380170ad215842a58cfd09a20b2a063c017033215ac2b485610a9633440458c3f02a6098c1e2401782a615ac0cc808b018e005c620856b0ac2152c0df860103220c020dfc2450ec5031e2a5854d0ac2122430082df07121f3406341ad8332022c2b585610ada06b20ddc15319a506862dc84c90521066605480170ada152c065824503c22fba055c54b048a0d8a054c56d02a6323a023c2250f4e02ac26c40178ada011c00b8c65191602a463e856d0ac232242b58c710ad232342fe8376815315b4023801718ca15b4645856d0ad631c42b08c890ad232342fe854b0081021e27a82da802f15b42b080470ad2151404380a918d231ac633848903320b0c1a38c1d0386005c6c441998ada15340df40a98ad215842b680a91922142464c40a98ad215842b6846304de324c244854d1c260e240c28b48810f15b42b080470ad615a42dc8c6118f631dc63c8c730cc60be412880cb0e6a0d8a023c56b0ad215842a685b9008e02a4043818f8992032c1c14087808e15a42a5854d0ac215ac0548087019609145fb4087808e) (q (ReplayFast.packedGroup 6 0x143098ba4805b00b42a14025809a054c0008025006f03940b14025800e09b406b824b001e174c012800702a6000401a8045006e2d92022cb9d000a2d32016c7451bea21140064025801a001c00086130f42062a009c0d704a209b40bf81f1105900462b084d70bbd003e003808b0002054c0508001000e022c00781531881003e006800701160ee400a87a7056e168411284970482054c0078011002602d428e4013847e0822008c0070116016c00a833501b603946d28147002230cc59a8c35041a30c2008c0070116054c0378353010a2cf2007c007011606c2006c007011600b4028800d002a004c0b2400d800e00d402885a700d2013c003808b001e0034008842301ca011458a802516b101162118b7e801f01441ad80e5024a0a942d3816d098e003c19a81850162001c01a8069084600b40008543009e01245ac804507020e542fb80c480d301440348007011601b4009832680db0494034c0e500a200b400380690192108c19a80fa80d3001c028842301ca017e01a811080a3001c045805102a63132028c05100be001c04e8051000e111401a80f480a3017c003802d00d20aa40e183ab070201440368153000a2dc2036c3bf16190146034802500a101a607281530329017e072800702a6017a028c0e5000e00b40288ce503ce016c654405f832a174a02dc035000d014600380e500a20bb406b825104da0c1c3d08b6c80a30394003802d006a32a41d28b6d066a002c68d808702a60c9c087800501aa0142016c001005a054c6644051806e1c5a016c0e500a2169c00384230116000401a802d01b2016c078804f001a004458580251699016e0008cd8805b108c0008cd90532169c1228423005a000c3198327000e00040788829009e342c02d8001066a06145b0405b9aae09b42428b64805b001c2118001066a036c01680f10ba62d92016c299054e00b40464051800e108c04580011881013e0c680068093022c0cf855f069500be15782b700b500b629b8321098e030410a84050b6100960298d4903f60f641d6817f0c2219a2003c0250a0e001a012c0dd000d008e065809a803701c40db401380e603f403440118b4e01a402f400f86b60d040b5400782a6004c00880b5000e039401640078026000463d8c9d001e31b40088007005e106c0c8861301022e6a007c01b0026000463d83350022001c063800f1a36064200dcb4b0026000463d8011000e029463680c703220cd44e0401380260cbc0088007003601f463d401b8742004e6368c8f01ee004c5a5801980ba0612009c07117360044003801318f6037c07640138022009400340118026004400d801918d9006e00d833301ca013425c8353030a2d2a00cc01908e2365c2178477097e132c07184b7093e024c1e5401b98f60004009cc8f0b4e032c1228bee802300440518c7a8023013c0098c6d0f762d2c00880d101ca12e41a94013802601246474013888a004c1f0875700a2176401140139856004c04f8c8f00da006a04fcc2b015631b404f8130803702ac6368c2b07c205441c0809f192e1574222847b017e31ec218801a817f15e40c840ab985602ac3dd8b4a815702ac05f859f01460ec463d40ab802601b40558c8e817f028c63d80130666325c3dd8b4b0712048c0c883ff0af215f405f806d08be0c14647408181fa02045a540df8c0203cc64e40bf81f212e2055c01306da034409d8c6d017e000463d84b906a6007c5a540a38002013a03cc07100f1026e033813880eb022c0ef404f80ea323a011cb4b005a31ec011804f192901f606380a2804702ac64781cb068e014c64e8d49057e043200dc1d100fa074464b802d0156006c04d800f0046172a04dcc2b192a014c6a48b4b0ece026c0fd81008037006c39040a581022e6c1c48d390986037a040c389077202040c883f701d1020603a8323191d01d6065807117dd00960408c970712040c1f583f7032200941208225014a07e403a85e907a605e2081c3d3128d03a6074875a820312c45cd40c786de0fdc1dc80c70c2a01c45cd8141005a02ac23640c787ee050401680ab1aed01b62ff806c809f115c64780c700e212cc00383a118f609142d08c9707ea013c6478b9b07ae0d1439c404f820201c45cd800118f6133c0938007009e325a080c48d0972049c09240f7818e323a074c3d3000d03262d38354812f025c02380148187005c2ba40bb8f521ab427880c8815717fc64740a39382064203fc225014601d62f181830f6d01c607b82b900e218643b9815503fe080c17f842b00fd01c60a2831d057204dc30c851509aa13bc27880e9043e09840ff8158806f007c08783b30016096c13084f900fe1d2402a8381018624bc22f803680db03e4016405b80fe07fc0a1403388c617fc42f402d805a2fac18e8c9a805b00cc5cc806d18d200b4003805b184e032c645804d0c2612e4195825103d100ce0198c77005a001c0a980cb19160cd40268315097209dc0c8406d827a00b40a9811706a1016e03a8c9a8067000409e402d8846326a006c299055e0adc2d3816d02b60ccc0c28349052601cc1a0807f0c4612dc0804007800e00cc6104007800e318c006806d18f90036006800718c50036006805b02150036006819d184231bc016805b819601c4279400d80b60034610405b8156040c02d8c6e815702ec3008c870156) (ReplayFast.packedGroup 6 0xfdc0038005174e0f541fc889b07c61de200fc00701161804065809b0992054c00f839b12a6340200fc953004d006e18586c300a635242a18df50026001c002801f0016043c00d8023015a070c1df85af07020c4c18d833d029a1eca00cc7bb0023054c00c801116e212cc0eb401182a600640088b15019601c4598401982a600da009c0531a92001c00982ec802f005c26482e08007001c0458153004200a4626800300520094010800702a60064018808b033e136c2e98df50c02048419e8133004e0e0467381150171000e0148021000e0064001800f005a174c30080f3004d00b600c846300520084003808b189209a4176803a80530004010800702a60064001800f011600b42318033002a0dec0144033803200b4003844b0ba500b6003802d059e136a016c0010042001c0a980190006003c045801506f60f4c0198029819601d415c82ed019e2e4c0b780ec804b009400381530032000c007808b005a0054014827900760ae40ae804b0416088418586c3035209b4123851905b900ee010800702e20062016c001004a054c00c824504fe00ae2e98006804b008400380190006003c045856f03710086000800702a60064001800f066200c404581d10b4e010c00a804f0bfe1804122802500422f3c0a4830102ae09b41c6808e8043032c60c8c17004200b46094025800209fa00cc0010006003c0188007004a054c00c85a7009e14b4369804301e603bc01582f319de14cc17881ae805b084416440198002001c01281530032136c6718cef1bea01da00cc00102a6338c1e9802d0006003c2b28025000e006426d402d800e00940e2835d07d61d141e040258002001c045812c80070004003808b06be0e24012802d007e00941c48007038a00ec2bf82530b0a1cb439b84e50d9e3524361803d0f1205ec0d384a90516182416280028077001c01f802500760e24024833b09ca20a437b87890c1207140af803d0da61b3c380872d0f06069c1b482e70512190c2508503008900ee1c48007004a00fc024833b038a2bbc3688d0b06d2022401e803b034e121c2508503020e09b4026816907fa0422026c0010b5a2952024c1c507121c943958df515de1b4468586fb0a860da401e81a70f1205ec30484a10a060a2c32182c50916173412a403f804a0e24003803f065a071449783bb06ca1c9428186d11a1600f43c181a7094a0a2c1738643008b122c13886cd0eb100fe000802507120d7c003808b005b025c00a81651886089400b824103f20f4c0bc80650b0900961c48025125e00941c484511c2500962258389088e1eca011c25102ea039c07081a71246047200dc00b02fe02a40bd40199bea0e42008c3d509b9003e00380350002004400784230b4e0914082400f80460064003808b02a6003c0128cd50196006a012c03f0031008e00c80070116008c065807100ce06dc60040238666006418a85a7000e022c00a804f066612cc0224019814e009400c81531749006601184b30046001c045801918720ae41ea803301a500660118007005a174c076801916b500b60a9895304c5008e003808b005a008a022c0cb030a2c9a016c42302090096000801182a6333a007c15304c50036003800f001a0004008818f0002134c05740118002054c6678001004a054c0458c5502a600b401b8001011603f40a981af07aa0e7c6778011008a33c2008c001002e09042d087a7044a0b4c0d9801108321a2a022c00102a603f415e81ae806f00045bc402d82a600045bc8001010603f45d385431bea344438586d503da187c03540258002054c671400f801a00940078035005a2d3a007c025001a003c01b8045019600e2022c15305721e9c02484d3008901261be8b7c808b0df466040398002022c0cf81db00ae030a01bc025006e134c053403783160096006800f004a03f401b807100c500de300808b09121f34065807107cd0096000800d001e18040458025006e2d6c24481530f9a032c1f382b900f100de01b815316c900de300808b0912032c3e683e702a60ae43d387ed16f90096006800f0c02022c01680370912032c3e6802507cd00de0a98001004a095c6888d6b0cee1dd45c2402d819613cc012c05d01b5003e006800f004a036a013c15319d500962a7854d011606e2007c08b001a020c5b7815302e6026401a8b5701da0092006c00d001e00e410b814e801f000419980db16ed003600683330846036c5b2400d8002003400784230666036c5bc400f8002108c19b83330c02122406d85431b160dac1f58da10f520c5404a80ba801b003401a800f00020ccc06d8b50801f0ccc06d80cb042e2c92006c33301b60ccc1e78b45004e0372001c25508d203ac3874001800200b40038153006a03946624001800e0004007802d001a0cd401b85d304ee184c00180e501b60c54588403781ca00da016c00f008a001c2e9802d02a60cd40b04045805a003400383b90c06054c05a805e805b00b430180378002003c00383a502a600341dc8335016a03ea012c30d01b60c545894001804a00341dc80b5000e00d400081bb008a0944125826d006e003c0ec8006808b00040078007006e174c0298d49008a35646504045801e003400380010c2635645af8005174500de0008153006d0096003804d004a00d40a98001006e001c006800f02a600042f880a716ca))) (q (q (ReplayFast.packedGroup 4 0x1bec003808b002a1dcc0fc800a8013000c0c28b24800b016c004800f000a004400081530006005c10c8018802f000400380030116006c617801702c9006e0008061000e054c001808b038a006c12087a7099207e4157811f0dfe082411d823d047e1f2c03f809107d6033465e401b8002000c003801b194a32c41fa80588037033c15c800c80230024002800f0002001c045804702ca000400381c502a6000c2e981fb027e0862002c0010012003c00381530006022c008804702ca006c5cf85d3000a061a00dc15300062e840008047003600163aa80048037001c045801b02c900460008009000e054c001808b002230bc2e9818708ba086200dc153000608742e940118012001c00781530006022c008821d005605943d380cb057200e2008c00700221d542e98003000e022c0b281bd1719006600381530006022c2e98c36802300040a9800304322e84059800d81960062004c00d0012004200cc003000e022c03381b717e90046003815300060102005c0ff02fd001601782988007000c00880070116001400a800b001a001c04580090029002e003808b124e0052002c011000a25940074005803200441af8005001a0026470801d01fa001c04580db0016043c3aa82a70a9e002405e83a700a9001600081530036007c6718bcb0002) (ReplayFast.packedGroup 3 0xc0058ca50666003c00b8091096a32ba00bc001001e000c0028bc5000e002403d8cb0801f0004001800902a611740c3400b8002000c0a9800b030e1174004400b800200140018bc50772054c007800b0dfe35da005c001000a000c5e280070992035c08d8cb0801300040a9800300b632dc00081530006016c10c800f001200140058bc680230ee44a9800c801700041dc8153000635dc25586ff12a6331a004c0010006016c0048ca5001a0004004800300b600145e18ca502a6086400785431b16254c65581ef0992329a004c001000e022c002801502a6000c02d82190b4e013c199800b0012032c1f9400b8616)) (q (ReplayFast.packedGroup 2 0xc0058005195a12cc2ad40058002054c001800b000a00440c340058012002c003808b000a0054009800c8013002c00280030966221400480070116001400a800f060209b400185d3105a08443dd8b54801f001c04580090666024400280150ba6000c180826d03b20f72005c0010012001c0458005002a) (ReplayFast.packedGroup 1 0x4002805b02a6000c05b805b000a001c0a980030116259461b85d300810016003803502a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24888 : (runProg 6 (evenMask 217) (s24888,get4 s24888 0) p24888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h53 h54 h61 h69 h74 h75 h85 h89 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s24888 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4816,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1127 85),Z5992,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2004,Z7457,Z2004,Z2004⟩,(R u49 Z2907 49)⟩,⟨⟨(R Z298 u69 69),Z5257,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u89 (R u75 Z1400 75) 89),(R Z6348 u61 61),(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u74 Z2180 74),Z7608,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R Z3153 u121 121)⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5503,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1607 96),Z6696,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2404 48),(R Z7851 u61 61),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3505⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5762,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1818,(R Z6883 u61 61),Z1818,Z1818⟩,(R (R Z2651 u50 50) u51 51),Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4877,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1188 85),Z6042,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2028,Z7493,Z2028,Z2028⟩,Z2990⟩,⟨⟨(R Z349 u69 69),Z5308,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1450 96),(R Z6400 u61 61),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),Z7735,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3258⟩,⟨⟨(R u9 Z625 9),Z5559,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1652 96),Z6779,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u48 Z2457 48),Z3620⟩,⟨⟨Z941,Z5794,Z941,Z941⟩,⟨Z1853,(R Z7000 u61 61),Z1853,Z1853⟩,(R u113 (R u85 Z2720 85) 113),Z3858⟩⟩,⟨⟨⟨Z174,Z5007,Z174,Z174⟩,⟨(R u96 Z1245 96),Z6114,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),(R Z7538 u61 61),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3012⟩,⟨⟨Z389,Z5374,Z389,Z389⟩,⟨(R u32 Z1522 32),Z6548,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),(R Z7765 u61 61),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3326⟩,⟨⟨Z695,Z5621,Z695,Z695⟩,⟨Z1749,Z6804,Z1749,Z1749⟩,(R u112 Z2487 112),Z3663⟩,⟨⟨(R Z988 u81 81),Z5825,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7128,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2807,Z4124⟩⟩,⟨⟨⟨Z247,Z5143,Z247,Z247⟩,⟨(R u89 (R u74 Z1339 74) 89),Z6298,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2141,Z7588,Z2141,Z2141⟩,Z3052⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5414,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1560 96),Z6616,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2351 48),Z7801,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3397⟩,⟨⟨Z777,Z5702,Z777,Z777⟩,⟨Z1770,Z6852,Z1770,Z1770⟩,(R u113 Z2602 113),Z3760⟩,⟨⟨Z1037,Z5870,Z1037,Z1037⟩,⟨Z1957,(R Z7410 u61 61),Z1957,Z1957⟩,Z2836,Z4752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1147 u118 118),Z6002,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2014,(R Z7467 u61 61),Z2014,Z2014⟩,Z2956⟩,⟨⟨Z310,Z5271,Z310,Z310⟩,⟨(R u32 Z1414 32),Z6364,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2203,Z7612,Z2203,Z2203⟩,Z3158⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5513,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1629 32),(R Z6712 u61 61),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u48 Z2409 48),Z3515⟩,⟨⟨Z923,Z5774,Z923,Z923⟩,⟨Z1822,Z6942,Z1822,Z1822⟩,Z2670,Z3818⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4900,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1209 32),Z6052,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),Z7499,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z2995 u121 121)⟩,⟨⟨Z356,Z5330,Z356,Z356⟩,⟨(R u96 Z1457 96),Z6416,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),Z7745,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3262⟩,⟨⟨Z634,Z5564,Z634,Z634⟩,⟨(R u96 Z1656 96),Z6786,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2473 112),Z3639⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5805,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1858,(R Z7036 u61 61),Z1858,Z1858⟩,(R u54 Z2748 54),Z3862⟩⟩,⟨⟨⟨Z180,Z5056,Z180,Z180⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z6130,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u9 Z2090 9),Z7543,(R u9 Z2090 9),(R u9 Z2090 9)⟩,(R Z3021 u51 51)⟩,⟨⟨Z405,Z5386,Z405,Z405⟩,⟨(R u32 Z1532 32),(R Z6568 u61 61),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2327,(R Z7775 u61 61),Z2327,Z2327⟩,Z3335⟩,⟨⟨(R u74 Z704 74),Z5658,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1753,Z6812,Z1753,Z1753⟩,(R u113 Z2509 113),Z3697⟩,⟨⟨Z999,Z5833,Z999,Z999⟩,⟨Z1918,(R Z7144 u61 61),Z1918,Z1918⟩,Z2817,Z4240⟩⟩,⟨⟨⟨Z267,Z5185,Z267,Z267⟩,⟨(R u89 (R u74 Z1343 74) 89),Z6316,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R Z2159 u10 10),Z7594,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3078⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5453,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1578 32),Z6630,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),(R Z7816 u61 61),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3437⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5711,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6857,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u113 Z2612 113),Z3764⟩,⟨⟨Z1041,Z5942,Z1041,Z1041⟩,⟨(R Z1976 u118 118),Z7419,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2840,Z4770⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4854,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1167,Z6016,Z1167,Z1167⟩,⟨Z2018,Z7476,Z2018,Z2018⟩,Z2965⟩,⟨⟨Z331,Z5284,Z331,Z331⟩,⟨(R u32 Z1426 32),Z6372,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2224 75),Z7620,(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R Z3210 u118 118)⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5543,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1644 96),Z6728,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2429 112),Z3579⟩,⟨⟨Z927,Z5778,Z927,Z927⟩,⟨Z1839,Z6952,Z1839,Z1839⟩,Z2675,Z3829⟩⟩,⟨⟨⟨Z141,Z4905,Z141,Z141⟩,⟨(R u32 Z1219 32),Z6068,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2058 112),Z7525,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2999⟩,⟨⟨Z372,Z5339,Z372,Z372⟩,⟨(R u89 Z1498 89),Z6436,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2269 112),Z7750,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5581,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6792 u61 61),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u112 Z2478 112),Z3645⟩,⟨⟨Z971,Z5812,Z971,Z971⟩,⟨Z1867,Z7078,Z1867,Z1867⟩,(R u54 (R (R Z2755 u50 50) u53 53) 54),Z3874⟩⟩,⟨⟨⟨Z186,Z5068,Z186,Z186⟩,⟨Z1307,Z6140,Z1307,Z1307⟩,⟨(R u9 Z2099 9),Z7549,(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3035⟩,⟨⟨(R u74 Z498 74),Z5392,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1546 96),Z6588,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2340,Z7785,Z2340,Z2340⟩,Z3352⟩,⟨⟨Z738,Z5671,Z738,Z738⟩,⟨Z1757,Z6841,Z1757,Z1757⟩,(R (R u113 (R Z2521 u81 81) 113) u121 121),Z3713⟩,⟨⟨Z1017,Z5837,Z1017,Z1017⟩,⟨Z1924,(R Z7171 u61 61),Z1924,Z1924⟩,Z2823,Z4620⟩⟩,⟨⟨⟨Z287,Z5205,Z287,Z287⟩,⟨(R (R Z1383 u11 11) u25 25),Z6328,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2167,Z7598,Z2167,Z2167⟩,Z3101⟩,⟨⟨(R u75 Z546 75),Z5476,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u32 Z1582 32),Z6645,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),(R Z7829 u61 61),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3454⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5743,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1798,(R Z6862 u61 61),Z1798,Z1798⟩,(R u113 Z2616 113),Z3771⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5956,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1984,Z7444,Z1984,Z1984⟩,Z2872,Z4780⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4865,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1181,Z6024,Z1181,Z1181⟩,⟨Z2023,(R Z7487 u61 61),Z2023,Z2023⟩,Z2985⟩,⟨⟨Z345,Z5290,Z345,Z345⟩,⟨(R u96 Z1440 96),Z6388,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2230 75),Z7630,(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R Z3234 u61 61)⟩,⟨⟨(R u9 Z619 9),Z5555,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1648 96),Z6740,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2433 112),Z3616⟩,⟨⟨(R Z932 u81 81),Z5787,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1846,Z6968,Z1846,Z1846⟩,Z2679,Z3847⟩⟩,⟨⟨⟨Z161,Z4971,Z161,Z161⟩,⟨(R u96 Z1235 96),Z6080,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2067 112),Z7531,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3005⟩,⟨⟨Z379,Z5359,Z379,Z379⟩,⟨(R u89 (R u85 Z1509 85) 89),(R Z6446 u61 61),(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u112 Z2279 112),Z7755,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5585,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6798,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u112 Z2482 112),Z3656⟩,⟨⟨(R Z983 u81 81),Z5816,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1871,(R Z7094 u61 61),Z1871,Z1871⟩,Z2787,Z3881⟩⟩,⟨⟨⟨Z190,Z5078,Z190,Z190⟩,⟨(R u89 Z1335 89),Z6156,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7563 u61 61),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,(R Z3047 u121 121)⟩,⟨⟨(R u74 Z502 74),Z5404,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1556 96),(R Z6600 u61 61),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2344,(R Z7795 u61 61),Z2344,Z2344⟩,Z3385⟩,⟨⟨(R u75 Z761 75),Z5692,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1761,(R Z6847 u61 61),Z1761,Z1761⟩,(R u113 Z2556 113),Z3724⟩,⟨⟨Z1027,Z5857,Z1027,Z1027⟩,⟨(R u54 Z1943 54),Z7402,(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z2832,Z4734⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5232,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u75 Z1394 75),Z6342,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u74 Z2172 74),Z7603,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3141⟩,⟨⟨(R u75 Z557 75),Z5480,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1602 96),Z6664,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),(R Z7839 u61 61),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3495⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5749,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1813,(R Z6868 u61 61),Z1813,Z1813⟩,Z2645,Z3794⟩,⟨⟨Z1095,Z5974,Z1095,Z1095⟩,⟨Z1991,Z7451,Z1991,Z1991⟩,(R Z2890 u118 118),Z4789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4818,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1129 85),Z5994,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2006,Z7458,Z2006,Z2006⟩,Z2946⟩,⟨⟨Z300,Z5263,Z300,Z300⟩,⟨(R u89 Z1401 89),Z6350,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u74 Z2182 74),Z7609,(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R Z3154 u121 121)⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5504,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1608 96),(R Z6700 u61 61),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2406 48),(R Z7852 u61 61),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3506⟩,⟨⟨Z920,Z5764,Z920,Z920⟩,⟨Z1819,Z6933,Z1819,Z1819⟩,(R (R Z2652 u50 50) u51 51),Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1189 85),Z6046,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u48 Z2038 48),Z7494,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2992⟩,⟨⟨(R Z350 u69 69),Z5309,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1451 96),Z6410,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),(R Z7740 u61 61),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3259⟩,⟨⟨Z628,Z5560,Z628,Z628⟩,⟨(R u96 Z1653 96),Z6780,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u48 Z2461 48),Z3632⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5798,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1854,Z7003,Z1854,Z1854⟩,(R u113 Z2724 113),Z3859⟩⟩,⟨⟨⟨Z175,Z5024,Z175,Z175⟩,⟨(R u96 Z1247 96),Z6116,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),Z7539,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3015⟩,⟨⟨Z391,Z5376,Z391,Z391⟩,⟨(R u32 Z1523 32),Z6556,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,Z7766,Z2295,Z2295⟩,Z3328⟩,⟨⟨(R Z697 u10 10),Z5624,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1750,(R Z6805 u61 61),Z1750,Z1750⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z3665⟩,⟨⟨Z989,Z5826,Z989,Z989⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7129,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R (R Z2808 u51 51) u53 53),Z4200⟩⟩,⟨⟨⟨Z261,Z5147,Z261,Z261⟩,⟨(R u89 Z1340 89),Z6300,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2144,Z7589,Z2144,Z2144⟩,Z3054⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5415,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1575 32),Z6620,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),(R Z7802 u61 61),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3399⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5704,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6853,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u113 Z2603 113),Z3761⟩,⟨⟨Z1038,Z5871,Z1038,Z1038⟩,⟨(R Z1971 u118 118),Z7413,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2837,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4839,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1148,Z6006,Z1148,Z1148⟩,⟨Z2015,Z7468,Z2015,Z2015⟩,Z2958⟩,⟨⟨Z320,Z5274,Z320,Z320⟩,⟨(R u32 Z1419 32),Z6366,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2212 u11 11),Z7615,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R Z3181 u61 61)⟩,⟨⟨(R Z590 u11 11),Z5522,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1636 32),Z6722,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u48 Z2410 48),Z3564⟩,⟨⟨Z924,Z5775,Z924,Z924⟩,⟨Z1828,(R Z6945 u61 61),Z1828,Z1828⟩,Z2671,Z3820⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4901,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u32 Z1212 32),Z6062,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2047 48),(R Z7500 u61 61),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z2996 u121 121)⟩,⟨⟨Z357,Z5332,Z357,Z357⟩,⟨(R u96 Z1458 96),Z6422,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),Z7746,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3264⟩,⟨⟨(R u9 Z637 9),Z5565,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1657 96),Z6787,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2474 112),Z3641⟩,⟨⟨Z967,Z5807,Z967,Z967⟩,⟨Z1860,Z7068,Z1860,Z1860⟩,(R u54 Z2749 54),Z3863⟩⟩,⟨⟨⟨Z181,Z5059,Z181,Z181⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6132,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u9 Z2093 9),Z7544,(R u9 Z2093 9),(R u9 Z2093 9)⟩,(R Z3023 u51 51)⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5388,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1533 32),Z6572,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2332,Z7779,Z2332,Z2332⟩,Z3337⟩,⟨⟨(R u74 Z714 74),Z5666,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1754,(R Z6817 u61 61),Z1754,Z1754⟩,(R u113 Z2511 113),Z3703⟩,⟨⟨Z1005,Z5834,Z1005,Z1005⟩,⟨(R Z1920 u69 69),(R Z7157 u61 61),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2818,Z4296⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5186,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u74 Z1353 74),Z6318,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2162 u10 10),Z7595,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3080⟩,⟨⟨(R u75 Z543 75),Z5459,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u32 Z1579 32),Z6632,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),(R Z7817 u61 61),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3439⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5712,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6859,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u113 Z2613 113),Z3765⟩,⟨⟨(R u85 Z1070 85),(R Z5950 u61 61),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1977,Z7420,Z1977,Z1977⟩,(R u54 Z2841 54),Z4771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1175 85),Z6018,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2019,(R Z7478 u61 61),Z2019,Z2019⟩,(R Z2970 u50 50)⟩,⟨⟨Z332,Z5286,Z332,Z332⟩,⟨(R u32 Z1430 32),Z6374,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2227,Z7621,Z2227,Z2227⟩,Z3211⟩,⟨⟨(R u75 Z599 75),Z5547,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1645 96),Z6729,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2430 112),Z3589⟩,⟨⟨Z928,Z5784,Z928,Z928⟩,⟨Z1843,Z6956,Z1843,Z1843⟩,Z2676,Z3830⟩⟩,⟨⟨⟨Z158,Z4912,Z158,Z158⟩,⟨(R u32 Z1221 32),Z6072,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2061 112),Z7528,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3000⟩,⟨⟨Z374,Z5348,Z374,Z374⟩,⟨(R u89 Z1499 89),Z6438,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2273 112),Z7751,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5582,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6793,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u112 Z2479 112),Z3647⟩,⟨⟨Z972,Z5813,Z972,Z972⟩,⟨Z1868,(R Z7081 u61 61),Z1868,Z1868⟩,(R u54 (R (R Z2756 u50 50) u53 53) 54),Z3875⟩⟩,⟨⟨⟨Z187,Z5069,Z187,Z187⟩,⟨(R Z1329 u25 25),Z6142,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u9 Z2102 9),Z7550,(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3043⟩,⟨⟨(R u74 Z499 74),Z5393,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1547 96),Z6592,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2341,(R Z7786 u61 61),Z2341,Z2341⟩,Z3357⟩,⟨⟨Z739,Z5679,Z739,Z739⟩,⟨Z1758,Z6842,Z1758,Z1758⟩,(R u113 Z2550 113),Z3715⟩,⟨⟨Z1019,Z5847,Z1019,Z1019⟩,⟨(R u54 Z1930 54),(R Z7172 u61 61),(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z2827,Z4720⟩⟩,⟨⟨⟨Z289,Z5213,Z289,Z289⟩,⟨(R u89 Z1388 89),Z6334,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u74 Z2169 74),Z7599,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3103⟩,⟨⟨(R u75 Z547 75),Z5477,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1599 96),Z6647,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),Z7830,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3462⟩,⟨⟨Z883,Z5744,Z883,Z883⟩,⟨Z1800,Z6863,Z1800,Z1800⟩,(R u113 Z2617 113),Z3773⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5958,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1988,Z7447,Z1988,Z1988⟩,Z2873,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4871,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1185 85),(R Z6026 u61 61),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2024,(R Z7488 u61 61),Z2024,Z2024⟩,Z2987⟩,⟨⟨Z346,Z5291,Z346,Z346⟩,⟨(R u96 Z1444 96),Z6392,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2231 75),(R Z7631 u61 61),(R u75 Z2231 75),(R u75 Z2231 75)⟩,(R Z3235 u61 61)⟩,⟨⟨Z621,Z5556,Z621,Z621⟩,⟨(R u96 Z1649 96),Z6741,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2434 112),Z3617⟩,⟨⟨(R Z933 u81 81),Z5788,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1847,(R Z6970 u61 61),Z1847,Z1847⟩,Z2680,Z3852⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4992,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),Z6092,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),Z7532,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3006⟩,⟨⟨Z380,Z5360,Z380,Z380⟩,⟨(R u89 (R u85 Z1510 85) 89),(R Z6448 u61 61),(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2280 112),Z7757,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z671,Z5586,Z671,Z671⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6799,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u112 Z2483 112),Z3658⟩,⟨⟨(R Z984 u81 81),Z5819,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1873,Z7101,Z1873,Z1873⟩,Z2795,Z3885⟩⟩,⟨⟨⟨Z191,Z5092,Z191,Z191⟩,⟨(R u89 (R u74 Z1336 74) 89),Z6160,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7564,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,(R Z3048 u121 121)⟩,⟨⟨(R u74 Z503 74),Z5405,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1557 96),Z6602,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2345,(R Z7796 u61 61),Z2345,Z2345⟩,Z3393⟩,⟨⟨Z765,Z5697,Z765,Z765⟩,⟨Z1762,Z6848,Z1762,Z1762⟩,(R u113 Z2557 113),Z3756⟩,⟨⟨Z1034,Z5858,Z1034,Z1034⟩,⟨Z1951,Z7405,Z1951,Z1951⟩,Z2833,Z4740⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5233,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u89 Z1397 89),(R Z6345 u61 61),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2176,(R Z7604 u61 61),Z2176,Z2176⟩,Z3146⟩,⟨⟨(R u75 Z558 75),Z5482,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1603 96),Z6668,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),(R Z7841 u61 61),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3496⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5757,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1814,(R Z6873 u61 61),Z1814,Z1814⟩,Z2646,Z3799⟩,⟨⟨(R u54 Z1114 54),Z5978,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1993,(R Z7452 u61 61),Z1993,Z1993⟩,(R Z2892 u118 118),Z4795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4822,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1133,Z5996,Z1133,Z1133⟩,⟨Z2007,Z7459,Z2007,Z2007⟩,Z2947⟩,⟨⟨Z308,Z5267,Z308,Z308⟩,⟨(R u89 (R u75 Z1402 75) 89),Z6352,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2183,Z7610,Z2183,Z2183⟩,(R Z3156 u121 121)⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5505,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1627 32),Z6704,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u48 Z2407 48),Z3510⟩,⟨⟨Z921,Z5765,Z921,Z921⟩,⟨Z1820,Z6937,Z1820,Z1820⟩,Z2664,Z3816⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4880,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u85 Z1190 85),Z6048,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u48 Z2039 48),Z7495,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z2993 u121 121)⟩,⟨⟨(R Z352 u69 69),Z5318,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1452 96),Z6412,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),Z7741,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3260⟩,⟨⟨(R u9 Z630 9),Z5562,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1654 96),Z6783,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u48 Z2471 48),Z3633⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5801,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1856,(R Z7008 u61 61),Z1856,Z1856⟩,(R u113 (R u85 Z2725 85) 113),Z3860⟩⟩,⟨⟨⟨Z177,Z5028,Z177,Z177⟩,⟨(R u89 Z1281 89),Z6118,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2083,Z7540,Z2083,Z2083⟩,Z3018⟩,⟨⟨Z403,Z5379,Z403,Z403⟩,⟨(R u32 Z1530 32),Z6560,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2313,(R Z7767 u61 61),Z2313,Z2313⟩,Z3331⟩,⟨⟨(R u74 Z702 74),Z5634,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1751,Z6808,Z1751,Z1751⟩,(R u113 Z2506 113),Z3668⟩,⟨⟨Z992,Z5827,Z992,Z992⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7130,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R (R Z2809 u51 51) u53 53),Z4220⟩⟩,⟨⟨⟨Z262,Z5148,Z262,Z262⟩,⟨(R u89 (R u74 Z1341 74) 89),Z6310,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2150,Z7590,Z2150,Z2150⟩,Z3075⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5416,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1576 32),Z6624,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),Z7805,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3433⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5706,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6855 u61 61),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u113 Z2604 113),Z3762⟩,⟨⟨Z1039,Z5872,Z1039,Z1039⟩,⟨Z1972,Z7414,Z1972,Z1972⟩,Z2838,Z4759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4848,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1154,Z6008,Z1154,Z1154⟩,⟨Z2016,Z7471,Z2016,Z2016⟩,Z2959⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5282,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1420 32),Z6368,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2218,Z7616,Z2218,Z2218⟩,(R Z3206 u118 118)⟩,⟨⟨(R Z591 u10 10),Z5524,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1642 32),Z6723,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2411 48),Z3566⟩,⟨⟨Z925,Z5776,Z925,Z925⟩,⟨Z1834,Z6949,Z1834,Z1834⟩,Z2672,Z3821⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4902,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u32 Z1215 32),Z6064,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),Z7523,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z2997 u121 121)⟩,⟨⟨Z359,Z5336,Z359,Z359⟩,⟨(R (R Z1490 u21 21) u61 61),Z6424,(R (R Z1490 u21 21) u61 61),(R (R Z1490 u21 21) u61 61)⟩,⟨(R u48 Z2260 48),(R Z7747 u61 61),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z654,Z5568,Z654,Z654⟩,⟨(R u96 Z1658 96),Z6789,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2475 112),Z3642⟩,⟨⟨Z968,Z5809,Z968,Z968⟩,⟨Z1865,Z7069,Z1865,Z1865⟩,(R u54 Z2750 54),Z3866⟩⟩,⟨⟨⟨Z182,Z5062,Z182,Z182⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6134,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2095,(R Z7545 u61 61),Z2095,Z2095⟩,(R Z3025 u51 51)⟩,⟨⟨(R u74 Z496 74),Z5389,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u32 Z1534 32),Z6576,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2338,Z7780,Z2338,Z2338⟩,Z3339⟩,⟨⟨Z721,Z5668,Z721,Z721⟩,⟨Z1755,Z6839,Z1755,Z1755⟩,(R u113 Z2513 113),Z3704⟩,⟨⟨Z1015,Z5835,Z1015,Z1015⟩,⟨(R Z1922 u69 69),(R Z7162 u61 61),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2821,Z4512⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5189,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1360,Z6322,Z1360,Z1360⟩,⟨Z2164,(R Z7596 u61 61),Z2164,Z2164⟩,Z3086⟩,⟨⟨(R u75 Z544 75),Z5464,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1580 32),Z6638,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),Z7820,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3451⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5727,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1796,Z6860,Z1796,Z1796⟩,(R u113 Z2614 113),Z3767⟩,⟨⟨(R u85 Z1077 85),(R Z5951 u61 61),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1978,Z7421,Z1978,Z1978⟩,(R u54 Z2843 54),Z4772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1177 85),Z6020,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2021,Z7484,Z2021,Z2021⟩,(R Z2971 u50 50)⟩,⟨⟨Z333,Z5288,Z333,Z333⟩,⟨(R u32 Z1431 32),Z6376,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2228 75),(R Z7622 u61 61),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3229⟩,⟨⟨(R u75 Z600 75),Z5548,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1646 96),(R Z6730 u61 61),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2431 112),Z3613⟩,⟨⟨(R Z930 u81 81),Z5785,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1844,(R Z6958 u61 61),Z1844,Z1844⟩,Z2677,Z3831⟩⟩,⟨⟨⟨Z159,Z4921,Z159,Z159⟩,⟨(R u96 Z1229 96),Z6074,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),Z7529,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3002⟩,⟨⟨Z377,Z5353,Z377,Z377⟩,⟨(R u85 Z1500 85),Z6442,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2274 112),Z7752,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z667 u73 73),Z5583,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6796,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u112 Z2480 112),Z3649⟩,⟨⟨Z980,Z5814,Z980,Z980⟩,⟨Z1869,Z7082,Z1869,Z1869⟩,(R u54 (R (R Z2757 u50 50) u53 53) 54),Z3876⟩⟩,⟨⟨⟨Z188,Z5071,Z188,Z188⟩,⟨(R (R Z1330 u10 10) u25 25),Z6143,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2104 u33 33),(R Z7551 u61 61),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3045⟩,⟨⟨(R u74 Z500 74),Z5394,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1548 96),Z6596,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2342,(R Z7793 u61 61),Z2342,Z2342⟩,Z3375⟩,⟨⟨Z740,Z5681,Z740,Z740⟩,⟨Z1759,Z6844,Z1759,Z1759⟩,(R u113 Z2551 113),Z3719⟩,⟨⟨Z1024,Z5848,Z1024,Z1024⟩,⟨Z1931,Z7398,Z1931,Z1931⟩,Z2830,Z4732⟩⟩,⟨⟨⟨Z292,Z5225,Z292,Z292⟩,⟨(R u89 (R u75 Z1389 75) 89),Z6336,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2170,Z7601,Z2170,Z2170⟩,Z3104⟩,⟨⟨(R u75 Z548 75),Z5478,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1600 96),(R Z6652 u61 61),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),(R Z7831 u61 61),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3488⟩,⟨⟨Z894,Z5745,Z894,Z894⟩,⟨Z1808,Z6865,Z1808,Z1808⟩,Z2626,Z3774⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5960,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1989,Z7449,Z1989,Z1989⟩,Z2876,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1186 85),(R Z6028 u61 61),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2025,Z7491,Z2025,Z2025⟩,Z2988⟩,⟨⟨(R Z347 u69 69),Z5303,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1445 96),Z6396,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2235 75),(R Z7632 u61 61),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3248⟩,⟨⟨Z622,Z5557,Z622,Z622⟩,⟨(R u96 Z1650 96),Z6746,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2435 112),Z3618⟩,⟨⟨(R Z934 u81 81),Z5792,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1848,Z6992,Z1848,Z1848⟩,(R u113 Z2718 113),Z3854⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5001,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),(R Z6100 u61 61),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),Z7536,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3009⟩,⟨⟨Z385,Z5362,Z385,Z385⟩,⟨(R u89 Z1511 89),Z6536,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2281 112),(R Z7758 u61 61),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3318⟩,⟨⟨Z679,Z5597,Z679,Z679⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6800,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u112 Z2484 112),Z3660⟩,⟨⟨(R Z985 u81 81),Z5823,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1892 u33 33) u53 53),Z7105,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z2796,Z3886⟩⟩,⟨⟨⟨Z192,Z5093,Z192,Z192⟩,⟨(R u89 Z1337 89),(R Z6168 u61 61),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7565 u61 61),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,(R Z3049 u121 121)⟩,⟨⟨(R u74 Z504 74),Z5412,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1558 96),Z6604,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2346,Z7797,Z2346,Z2346⟩,Z3394⟩,⟨⟨(R u75 Z768 75),Z5698,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1763,Z6849,Z1763,Z1763⟩,(R u113 Z2558 113),Z3758⟩,⟨⟨Z1035,Z5859,Z1035,Z1035⟩,⟨Z1954,Z7407,Z1954,Z1954⟩,Z2834,Z4746⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5234,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u89 (R u75 Z1398 75) 89),(R Z6346 u61 61),(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u74 Z2177 74),Z7605,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3147⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5484,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1604 96),(R Z6672 u61 61),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),(R Z7842 u61 61),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3498⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5759,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1815,(R Z6880 u61 61),Z1815,Z1815⟩,Z2647,Z3800⟩,⟨⟨(R u85 Z1122 85),Z5980,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1994,Z7454,Z1994,Z1994⟩,(R u49 Z2895 49),Z4796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z4823,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z1138,Z6000,Z1138,Z1138⟩,⟨Z2010,(R Z7460 u61 61),Z2010,Z2010⟩,Z2952⟩,⟨⟨Z309,Z5269,Z309,Z309⟩,⟨(R u75 Z1403 75),Z6362,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2189,(R Z7611 u61 61),Z2189,Z2189⟩,(R Z3157 u121 121)⟩,⟨⟨Z565,Z5508,Z565,Z565⟩,⟨(R u32 Z1628 32),(R Z6708 u61 61),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u48 Z2408 48),Z3512⟩,⟨⟨Z922,Z5767,Z922,Z922⟩,⟨Z1821,Z6938,Z1821,Z1821⟩,Z2668,Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1199,Z6050,Z1199,Z1199⟩,⟨(R u48 Z2041 48),Z7498,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z2994 u121 121)⟩,⟨⟨Z354,Z5323,Z354,Z354⟩,⟨(R u96 Z1456 96),Z6414,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),Z7744,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3261⟩,⟨⟨(R u9 Z631 9),Z5563,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1655 96),Z6784,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2472 112),Z3635⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5803,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1857,(R Z7021 u61 61),Z1857,Z1857⟩,(R u113 (R u85 Z2726 85) 113),Z3861⟩⟩,⟨⟨⟨Z179,Z5053,Z179,Z179⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6120,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u9 Z2087 9),Z7542,(R u9 Z2087 9),(R u9 Z2087 9)⟩,(R Z3020 u51 51)⟩,⟨⟨Z404,Z5381,Z404,Z404⟩,⟨(R u32 Z1531 32),Z6564,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2326,(R Z7768 u61 61),Z2326,Z2326⟩,Z3333⟩,⟨⟨(R u74 Z703 74),Z5649,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1752,Z6810,Z1752,Z1752⟩,(R u113 Z2507 113),Z3670⟩,⟨⟨Z993,Z5832,Z993,Z993⟩,⟨Z1899,(R Z7136 u61 61),Z1899,Z1899⟩,(R (R Z2810 u51 51) u53 53),Z4224⟩⟩,⟨⟨⟨Z263,Z5164,Z263,Z263⟩,⟨(R u89 Z1342 89),Z6314,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2153,Z7591,Z2153,Z2153⟩,Z3077⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5417,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1577 32),(R Z6628 u61 61),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),(R Z7807 u61 61),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3434⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5707,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6856,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u113 Z2605 113),Z3763⟩,⟨⟨Z1040,Z5938,Z1040,Z1040⟩,⟨(R Z1974 u118 118),Z7417,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2839,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4850,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1165,Z6014,Z1165,Z1165⟩,⟨Z2017,(R Z7473 u61 61),Z2017,Z2017⟩,Z2962⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5283,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1425 32),Z6370,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2219 75),(R Z7617 u61 61),(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R Z3208 u118 118)⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5537,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1643 96),Z6724,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2428 112),Z3569⟩,⟨⟨Z926,Z5777,Z926,Z926⟩,⟨Z1837,Z6951,Z1837,Z1837⟩,Z2674,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4903,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1218 32),Z6066,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),Z7524,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2998⟩,⟨⟨Z360,Z5337,Z360,Z360⟩,⟨(R u89 (R u85 Z1497 85) 89),Z6428,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u48 Z2261 48),Z7748,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z660,Z5571,Z660,Z660⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6791,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2476 112),Z3644⟩,⟨⟨Z970,Z5811,Z970,Z970⟩,⟨Z1866,Z7072,Z1866,Z1866⟩,(R u54 Z2754 54),Z3868⟩⟩,⟨⟨⟨Z183,Z5065,Z183,Z183⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6136,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u9 Z2096 9),Z7546,(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3032⟩,⟨⟨(R u74 Z497 74),Z5391,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1535 32),Z6580,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2339,(R Z7781 u61 61),Z2339,Z2339⟩,Z3351⟩,⟨⟨Z724,Z5669,Z724,Z724⟩,⟨Z1756,Z6840,Z1756,Z1756⟩,(R u113 Z2516 113),Z3708⟩,⟨⟨Z1016,Z5836,Z1016,Z1016⟩,⟨(R Z1923 u69 69),(R Z7169 u61 61),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2822,Z4536⟩⟩,⟨⟨⟨Z285,Z5198,Z285,Z285⟩,⟨Z1369,Z6326,Z1369,Z1369⟩,⟨(R u74 Z2166 74),Z7597,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3092⟩,⟨⟨(R u75 Z545 75),Z5473,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1581 32),Z6640,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),(R Z7822 u61 61),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3452⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5733,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1797,Z6861,Z1797,Z1797⟩,(R u113 Z2615 113),Z3769⟩,⟨⟨(R u85 Z1083 85),Z5954,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1980,(R Z7422 u61 61),Z1980,Z1980⟩,Z2865,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4862,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 Z1178 85),Z6022,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2022,(R Z7485 u61 61),Z2022,Z2022⟩,Z2984⟩,⟨⟨Z336,Z5289,Z336,Z336⟩,⟨(R u32 Z1432 32),Z6380,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,(R Z7629 u61 61),Z2229,Z2229⟩,(R Z3232 u61 61)⟩,⟨⟨Z618,Z5549,Z618,Z618⟩,⟨(R u96 Z1647 96),Z6735,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2432 112),Z3615⟩,⟨⟨(R Z931 u81 81),Z5786,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1845,Z6963,Z1845,Z1845⟩,Z2678,Z3842⟩⟩,⟨⟨⟨Z160,Z4948,Z160,Z160⟩,⟨(R u96 Z1232 96),Z6076,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2065 112),(R Z7530 u61 61),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3003⟩,⟨⟨Z378,Z5358,Z378,Z378⟩,⟨(R u89 (R u85 Z1503 85) 89),Z6444,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2275 112),(R Z7753 u61 61),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5584,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1712,Z6797,Z1712,Z1712⟩,(R u112 Z2481 112),Z3651⟩,⟨⟨Z981,Z5815,Z981,Z981⟩,⟨Z1870,Z7087,Z1870,Z1870⟩,(R u54 (R (R Z2759 u50 50) u53 53) 54),Z3880⟩⟩,⟨⟨⟨Z189,Z5072,Z189,Z189⟩,⟨(R Z1333 u10 10),Z6148,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2110,(R Z7556 u61 61),Z2110,Z2110⟩,(R Z3046 u121 121)⟩,⟨⟨(R u74 Z501 74),Z5399,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1549 96),(R Z6598 u61 61),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2343,Z7794,Z2343,Z2343⟩,Z3378⟩,⟨⟨(R Z749 u11 11),Z5684,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1760,Z6846,Z1760,Z1760⟩,(R u113 Z2552 113),Z3722⟩,⟨⟨Z1025,Z5849,Z1025,Z1025⟩,⟨(R u54 Z1934 54),Z7401,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2831,Z4733⟩⟩,⟨⟨⟨Z293,Z5231,Z293,Z293⟩,⟨(R u89 Z1390 89),Z6340,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u74 Z2171 74),Z7602,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3133⟩,⟨⟨(R u75 Z555 75),Z5479,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1601 96),Z6660,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),(R Z7832 u61 61),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3489⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5746,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1810,Z6867,Z1810,Z1810⟩,Z2628,Z3793⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5970,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1990,Z7450,Z1990,Z1990⟩,Z2885,Z4783⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4875,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u85 Z1187 85),Z6030,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2027,Z7492,Z2027,Z2027⟩,Z2989⟩,⟨⟨(R Z348 u69 69),Z5306,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1446 96),(R Z6398 u61 61),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2236,Z7734,Z2236,Z2236⟩,Z3255⟩,⟨⟨(R u9 Z624 9),Z5558,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1651 96),(R Z6747 u61 61),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2437 112),Z3619⟩,⟨⟨Z936,Z5793,Z936,Z936⟩,⟨Z1852,Z6994,Z1852,Z1852⟩,(R u113 Z2719 113),Z3855⟩⟩,⟨⟨⟨Z173,Z5003,Z173,Z173⟩,⟨(R u96 Z1242 96),Z6110,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),Z7537,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3011⟩,⟨⟨Z386,Z5368,Z386,Z386⟩,⟨(R u85 Z1512 85),Z6540,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2285 112),Z7764,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3320⟩,⟨⟨(R Z694 u10 10),Z5603,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6803,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u112 Z2485 112),Z3661⟩,⟨⟨(R Z986 u81 81),Z5824,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7106 u61 61),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z2797,Z3984⟩⟩,⟨⟨⟨Z193,Z5137,Z193,Z193⟩,⟨(R u89 Z1338 89),Z6294,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2136,(R Z7566 u61 61),Z2136,Z2136⟩,(R Z3051 u121 121)⟩,⟨⟨(R u74 Z505 74),Z5413,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1559 96),Z6608,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2347,Z7800,Z2347,Z2347⟩,Z3395⟩,⟨⟨Z774,Z5699,Z774,Z774⟩,⟨Z1765,Z6850,Z1765,Z1765⟩,(R Z2574 u118 118),Z3759⟩,⟨⟨Z1036,Z5869,Z1036,Z1036⟩,⟨Z1955,Z7408,Z1955,Z1955⟩,Z2835,Z4751⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5248,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u89 Z1399 89),(R Z6347 u61 61),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2179,Z7606,Z2179,Z2179⟩,(R Z3152 u121 121)⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5490,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1606 96),Z6692,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),(R Z7850 u61 61),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3500⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5760,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1817,(R Z6882 u61 61),Z1817,Z1817⟩,Z2648,Z3810⟩,⟨⟨(R u85 Z1124 85),Z5990,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1996,Z7455,Z1996,Z1996⟩,(R u49 Z2901 49),Z4803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24888 ok24888)
