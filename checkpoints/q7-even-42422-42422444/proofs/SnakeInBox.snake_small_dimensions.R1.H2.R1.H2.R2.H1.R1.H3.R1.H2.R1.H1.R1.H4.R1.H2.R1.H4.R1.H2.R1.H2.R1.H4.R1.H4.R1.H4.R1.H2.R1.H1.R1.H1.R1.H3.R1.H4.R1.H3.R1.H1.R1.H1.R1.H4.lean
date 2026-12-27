import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s25549 : Store4 := (node (node (node (node (node (node (lf 1335429) (lf 927831143637172248) (lf 1335429) (lf 1335429)) (node (lf 61026049777679) (lf 8855419025868775440412) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432137) (lf 747674508655378444) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955258445145505848) (lf 1108013059601662002) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10035389090458612408332) (lf 837765199141748782) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 16577454263) (lf 9372080988917983051816) (lf 16577454263) (lf 16577454263)) (node (lf 16711885001) (lf 945833992576712718) (lf 16711885001) (lf 16711885001)) (lf 2105597)) (node (node (lf 981886983952629915) (lf 1117010366271782998) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091037) (lf 76970511835148) (lf 16980091037) (lf 16980091037)) (node (lf 17114587295) (lf 738675004639838234) (lf 17114587295) (lf 17114587295)) (lf 3277107)) (node (node (lf 30239724216359) (lf 8043483061248158040088) (lf 30239724216359) (lf 30239724216359)) (node (lf 5839069255) (lf 1157540564095877158) (lf 5839069255) (lf 5839069255)) (node (lf 13503521126143666798638) (lf 8781596025174830497828) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3244399))) (node (node (node (lf 11342585989) (lf 927831143905607708) (lf 11342585989) (lf 11342585989)) (node (lf 7010555477762724118670) (lf 7895981169550786134046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 133055538430163) (lf 9076743917160580661260) (lf 133055538430163) (lf 133055538430163)) (node (lf 13946306040904549089338) (lf 9224444009022999085138) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1243039680132481045) (lf 963869287243235380) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416622761) (lf 9372062982216054931510) (lf 12416622761) (lf 12416622761)) (node (lf 14967070875) (lf 9224317870850037137422) (lf 14967070875) (lf 14967070875)) (lf 3408145)) (node (node (lf 121508719730843) (lf 6346364587667236257808) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819292335) (lf 1157562552718147598) (lf 12819292335) (lf 12819292335)) (node (lf 1810649) (lf 8560054946807259938842) (lf 1810649) (lf 1810649)) (lf 3178821)) (node (node (lf 11342766245) (lf 9150296712871999160344) (lf 11342766245) (lf 11342766245)) (node (lf 1687756) (lf 17247551538) (lf 1687756) (lf 1687756)) (node (lf 16175194345) (lf 945847186716246054) (lf 16175194345) (lf 16175194345)) (lf 3506553))) (node (node (node (lf 42333143965709) (lf 954852741804097566) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703057) (lf 9150422816960100646942) (lf 7583703057) (lf 7583703057)) (node (lf 121510330671253) (lf 693632411296284686) (lf 121510330671253) (lf 121510330671253)) (lf 2072827)) (node (node (lf 14429905055) (lf 927843788759089210) (lf 14429905055) (lf 14429905055)) (node (lf 94905178124558541550600218) (lf 8855365006862502707272) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241755165) (lf 738671707447132180) (lf 6241755165) (lf 6241755165)) (lf 3277083)) (node (node (lf 10551960982613844549646) (lf 6420178585559972954128) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 401441) (lf 88521021210650) (lf 401441) (lf 401441)) (node (lf 62129453998121) (lf 6272640672762163413028) (lf 62129453998121) (lf 62129453998121)) (lf 3195219)) (node (node (lf 1342130966965370923) (lf 7600770212876601507868) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14027432133) (lf 1157555960211685458) (lf 14027432133) (lf 14027432133)) (node (lf 16309199029) (lf 93463186391082) (lf 16309199029) (lf 16309199029)) (lf 3441023))) (node (node (node (lf 43432789811215) (lf 981877088682983464) (lf 43432789811215) (lf 43432789811215)) (node (lf 29140480991253) (lf 9371765736944066543656) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401673) (lf 747675608167006222) (lf 5973401673) (lf 5973401673)) (lf 140204578824383)) (node (node (lf 14563877013) (lf 1135019267223158860) (lf 14563877013) (lf 14563877013)) (node (lf 8389107771) (lf 9372081013107238862932) (lf 8389107771) (lf 8389107771)) (node (lf 6376087583) (lf 9076563777573532024852) (lf 6376087583) (lf 6376087583)) (lf 3326245)) (node (node (lf 1319057) (lf 9297996761853464100880) (lf 1319057) (lf 1319057)) (node (lf 2105505) (lf 882795691481792545) (lf 2105505) (lf 2105505)) (node (lf 16980517037) (lf 882795691481907236) (lf 16980517037) (lf 16980517037)) (lf 3318163)) (node (node (lf 11611234469) (lf 8043600157037493141532) (lf 11611234469) (lf 11611234469)) (node (lf 1071978771065200782) (lf 7231763265011608305676) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 1684415537855774774) (lf 9224317886243199926314) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 954852740864573456)))) (node (node (node (node (lf 1351813) (lf 1080953530968047640) (lf 1351813) (lf 1351813)) (node (lf 131403519221931) (lf 9372026939125384740892) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027399313) (lf 8781415867995595816972) (lf 14027399313) (lf 14027399313)) (node (lf 136905775456473) (lf 1107993268392083524) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 114910844559503) (lf 954858789453594670) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825655833) (lf 7896134300734210031662) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 882783596988366862) (lf 1794139) (lf 1794139)) (lf 3252619)) (node (node (lf 15944730714125) (lf 1117012565295038554) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341791) (lf 725160913396727822) (lf 4228341791) (lf 4228341791)) (node (lf 761945) (lf 8781388854094412939290) (lf 761945) (lf 761945)) (lf 3424565)) (node (node (lf 100617059377319) (lf 6198817661073102192664) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259987013) (lf 1125991174495322145) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507191861423) (lf 9076870031144286797860) (lf 132507191861423) (lf 132507191861423)) (lf 3457393))) (node (node (node (lf 13490266245) (lf 1080953531236483100) (lf 13490266245) (lf 13490266245)) (node (lf 8781505959783715618958) (lf 6862999530218191224862) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 46734814781461) (lf 6124985643284297842702) (lf 46734814781461) (lf 46734814781461)) (lf 139105067032763)) (node (node (lf 117108525703317) (lf 837769597188259894) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622825) (lf 9150485882748046737466) (lf 16711622825) (lf 16711622825)) (node (lf 138003407855771) (lf 9224443971639603740686) (lf 138003407855771) (lf 138003407855771)) (lf 3522833)) (node (node (lf 6936696433977169445004) (lf 7822104113566684741648) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17114325167) (lf 81368558346260) (lf 17114325167) (lf 17114325167)) (node (lf 1777873) (lf 1071941381091901466) (lf 1777873) (lf 1777873)) (lf 3375433)) (node (node (lf 12416524455) (lf 8043618169236979400728) (lf 12416524455) (lf 12416524455)) (node (lf 51132458639373) (lf 137449758998578) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507192074417) (lf 882796791127900198) (lf 132507192074417) (lf 132507192074417)) (lf 3244411))) (node (node (node (lf 1207006484530167821) (lf 1116982328389730334) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16174686383) (lf 9150485867354883948574) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 9224065669270903930894) (lf 1761367) (lf 1761367)) (lf 2072797)) (node (node (lf 117659959279768) (lf 1080966176089964602) (lf 117659959279768) (lf 117659959279768)) (node (lf 138001528610987) (lf 9371909869724328706120) (lf 138001528610987) (lf 138001528610987)) (node (lf 16980353243) (lf 9224110708565712601108) (lf 16980353243) (lf 16980353243)) (lf 3490077)) (node (node (lf 122608365592731) (lf 7526983229984559317008) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564849) (lf 945844442769276954) (lf 1564849) (lf 1564849)) (node (lf 136905372803241) (lf 7748380198661611896868) (lf 136905372803241) (lf 136905372803241)) (lf 3342675)) (node (node (lf 102266259726498) (lf 9150296715071022415900) (lf 102266259726498) (lf 102266259726498)) (node (lf 1695823) (lf 1108013059601661985) (lf 1695823) (lf 1695823)) (node (lf 16980287669) (lf 882798990151155754) (lf 16980287669) (lf 16980287669)) (lf 734170311808974864))) (node (node (node (lf 96217938927759) (lf 1144006675268616232) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685058197) (lf 9150422822457658785832) (lf 12685058197) (lf 12685058197)) (node (lf 8120901717) (lf 9076545759876487626766) (lf 8120901717) (lf 8120901717)) (lf 140204310257855)) (node (node (lf 50031738724379) (lf 1080977171206242382) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094009373) (lf 9298239996915272777818) (lf 4094009373) (lf 4094009373)) (node (lf 8523604047) (lf 882786895523250196) (lf 8523604047) (lf 8523604047)) (lf 3244331)) (node (node (lf 1351717) (lf 9371873810140984098832) (lf 1351717) (lf 1351717)) (node (lf 178125984563269) (lf 945846087204503585) (lf 178125984563269) (lf 178125984563269)) (node (lf 16913399980) (lf 1071946878650040356) (lf 16913399980) (lf 16913399980)) (lf 3473761)) (node (node (lf 11879686309) (lf 7822257242551085383708) (lf 11879686309) (lf 11879686309)) (node (lf 7583965263) (lf 9224011624975863758860) (lf 7583965263) (lf 7583965263)) (node (lf 136905775308983) (lf 9076870034442821681194) (lf 136905775308983) (lf 136905775308983)) (lf 1134996725959720976)))) (node (node (node (node (lf 11074183301) (lf 734173611149213724) (lf 11074183301) (lf 11074183301)) (node (lf 96218744414351) (lf 7379454321087469649950) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618231379) (lf 7748515293456293724172) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445854497302006923448) (lf 9224480030123436720196) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1220629) (lf 1116988376039227438) (lf 1220629) (lf 1220629)) (node (lf 8120639541) (lf 9371765743541136310324) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608357357961242) (lf 9224254820455253835790) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3482023)) (node (node (lf 51129237069837) (lf 1135039058432458864) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341879) (lf 1157516373229092878) (lf 8523341879) (lf 8523341879)) (node (lf 1056849) (lf 747682205236772890) (lf 1056849) (lf 1056849)) (lf 3350935)) (node (node (lf 100067236438178) (lf 6862900447727854010392) (lf 100067236438178) (lf 100067236438178)) (node (lf 14027399365) (lf 882798990016725025) (lf 14027399365) (lf 14027399365)) (node (lf 131957436039342) (lf 765703200816054310) (lf 131957436039342) (lf 131957436039342)) (lf 3211639))) (node (node (node (lf 13490266265) (lf 756694358199435294) (lf 13490266265) (lf 13490266265)) (node (lf 3288719401) (lf 8043591150937750011934) (lf 3288719401) (lf 3288719401)) (node (lf 14564368595) (lf 666610814874189838) (lf 14564368595) (lf 14564368595)) (lf 1144052860663316666)) (node (node (lf 810733705035423876) (lf 954863187500105782) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 67624059232283) (lf 9150512904345811009594) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241869909) (lf 6272586620770541846548) (lf 6241869909) (lf 6241869909)) (lf 3326229)) (node (node (lf 8117414157133615890572) (lf 9150269686876188377104) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516145) (lf 1044916484390002708) (lf 516145) (lf 516145)) (node (lf 1712289) (lf 945840589646643226) (lf 1712289) (lf 1712289)) (lf 3539273)) (node (node (lf 15637815465) (lf 6198817663272125448220) (lf 15637815465) (lf 15637815465)) (node (lf 14027432133) (lf 115459526115398) (lf 14027432133) (lf 14027432133)) (node (lf 2023667) (lf 1071947978161831974) (lf 2023667) (lf 2023667)) (lf 3416479))) (node (node (node (lf 95118293049477) (lf 783718705078321192) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879653521) (lf 8043735266125826129950) (lf 11879653521) (lf 11879653521)) (node (lf 12618104422856315822150) (lf 7231862345302922264590) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 69826975227999)) (node (node (lf 10330573028833030774804) (lf 954873083104755784) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1126004373065261226) (lf 9372081006510169096264) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832803997) (lf 747678906701889556) (lf 14832803997) (lf 14832803997)) (lf 3473695)) (node (node (lf 1318945) (lf 9297870661063897497616) (lf 1318945) (lf 1318945)) (node (lf 1548465) (lf 1157555956453589018) (lf 1548465) (lf 1548465)) (node (lf 136355549880488) (lf 9224119724561060380708) (lf 136355549880488) (lf 136355549880488)) (lf 3359063)) (node (node (lf 24741897609229) (lf 6862963500321660567580) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 1157562559160598638) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554707181748) (lf 9224254835848416624682) (lf 138554707181748) (lf 138554707181748)) (lf 774708755769425936))) (node (node (node (lf 95668115996815) (lf 927836092177694764) (lf 95668115996815) (lf 95668115996815)) (node (lf 65424767508531) (lf 7896134297435675148328) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120901657) (lf 765690006676520974) (lf 8120901657) (lf 8120901657)) (lf 9445881521099197104318)) (node (node (lf 1270064576834273307) (lf 963886879429279828) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685107373) (lf 9372081032898448162936) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 1107966880113016852) (lf 14967070927) (lf 14967070927)) (lf 3391789)) (node (node (lf 160532187676709) (lf 6198808653873847435288) (lf 160532187676709) (lf 160532187676709)) (node (lf 112713432342661) (lf 765703206922960934) (lf 112713432342661) (lf 112713432342661)) (node (lf 1957999) (lf 8781532974780047196196) (lf 1957999) (lf 1957999)) (lf 3162467)) (node (node (lf 12684992653) (lf 9297996768450533867548) (lf 12684992653) (lf 12684992653)) (node (lf 5436448785) (lf 7748326142271943819276) (lf 5436448785) (lf 5436448785)) (node (lf 1144050661371822262) (lf 1107993268392067122) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 756694357796782104)))) (node (node (node (node (lf 581647) (lf 819744752848519196) (lf 581647) (lf 581647)) (node (lf 131403384971407) (lf 6862963501421172195358) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953392339) (lf 945832893065248780) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727732002907) (lf 1108013059601662022) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 46732801187861) (lf 837768497676632116) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 7896134305132256542774) (lf 12416639157) (lf 12416639157)) (node (lf 14967070931) (lf 1107963581578133518) (lf 14967070931) (lf 14967070931)) (lf 3244301)) (node (node (lf 85837127663781805736230924) (lf 1144052854756982908) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325111) (lf 1157540562485264398) (lf 12819325111) (lf 12819325111)) (node (lf 1827033) (lf 9224119719063502241818) (lf 1827033) (lf 1827033)) (lf 3473729)) (node (node (lf 57728185999397) (lf 7822131139562495524888) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638143177) (lf 1107978974740693025) (lf 15638143177) (lf 15638143177)) (node (lf 13577380161132323209264) (lf 9076563787469136674854) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3408249))) (node (node (node (lf 109962438312068) (lf 837759151492251678) (lf 109962438312068) (lf 109962438312068)) (node (lf 3288702993) (lf 7527109338470707314718) (lf 3288702993) (lf 3288702993)) (node (lf 14564368581) (lf 9076464695083194810382) (lf 14564368581) (lf 14564368581)) (lf 1711438235534573660)) (node (node (lf 954862087519248516) (lf 1135007172595253302) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 32439015923739) (lf 9150566947541339553850) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 9076491719979493965844) (lf 6241820749) (lf 6241820749)) (lf 3490073)) (node (node (lf 10551816850933027127310) (lf 8043483056850111528976) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 499745) (lf 738678859909857306) (lf 499745) (lf 499745)) (node (lf 1982626) (lf 8781596019677272358938) (lf 1982626) (lf 1982626)) (lf 3490125)) (node (node (lf 32438747504683) (lf 6715326497336932417564) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679557) (lf 141303216980038) (lf 1679557) (lf 1679557)) (node (lf 16577880275) (lf 9224317884044176670758) (lf 16577880275) (lf 16577880275)) (lf 3539325))) (node (node (node (lf 918828892453732493) (lf 918826693899681832) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 168229171789875) (lf 9298140884738121613342) (lf 168229171789875) (lf 168229171789875)) (node (lf 16577716439) (lf 9224110705267177717774) (lf 16577716439) (lf 16577716439)) (lf 140204578889967)) (node (node (lf 14563877013) (lf 1117002669690388552) (lf 14563877013) (lf 14563877013)) (node (lf 1548349) (lf 9150548944137946316878) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 9224119715764967358484) (lf 1826911) (lf 1826911)) (lf 3195173)) (node (node (lf 270353) (lf 7527109330774125920272) (lf 270353) (lf 270353)) (node (lf 1515681) (lf 747687706754334756) (lf 1515681) (lf 1515681)) (node (lf 8255299691) (lf 7748398213060121411620) (lf 8255299691) (lf 8255299691)) (lf 3490135)) (node (node (lf 11068316686594672459788) (lf 8043564128240474112028) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16040845519) (lf 5682236762817187397644) (lf 16040845519) (lf 16040845519)) (node (lf 69827109511223) (lf 1125993373518839850) (lf 69827109511223) (lf 69827109511223)) (lf 837759150552727568))) (node (node (node (lf 10035244966473436872716) (lf 1116987276527599660) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12416639143) (lf 9371909852132142661672) (lf 12416639143) (lf 12416639143)) (node (lf 14564384921) (lf 9076563774274997141518) (lf 14564384921) (lf 14564384921)) (lf 1056893)) (node (node (lf 120409073885339) (lf 1135023665269669972) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685058205) (lf 725164211797442572) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 9224443974938138624020) (lf 17114587351) (lf 17114587351)) (lf 3522861)) (node (node (lf 774711505958748292) (lf 6862891440528599253016) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 116561655931012) (lf 91264163037217) (lf 116561655931012) (lf 116561655931012)) (node (lf 69826572574767) (lf 1044925280483328036) (lf 69826572574767) (lf 69826572574767)) (lf 3309923)) (node (node (lf 25841409253391) (lf 9298077833243826683932) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448525) (lf 738667309400621068) (lf 14027448525) (lf 14027448525)) (node (lf 2039929) (lf 135247849635890) (lf 2039929) (lf 2039929)) (lf 819744752580083736))))) (node (node (node (node (node (lf 1327236) (lf 954852741401444376) (lf 1327236) (lf 1327236)) (node (lf 91277957943850287122137102) (lf 9150566931048665137180) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948557) (lf 7748380185467472363532) (lf 16174948557) (lf 16174948557)) (node (lf 13872528070709319761976) (lf 1108016358136594482) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 9731956877) (lf 900815593925050414) (lf 9731956877) (lf 9731956877)) (node (lf 16577388711) (lf 8043618180232095678508) (lf 16577388711) (lf 16577388711)) (node (lf 14564270233) (lf 1071934784022134798) (lf 14564270233) (lf 14564270233)) (lf 2105593)) (node (node (lf 119859250954395) (lf 1135024764781297750) (lf 119859250954395) (lf 119859250954395)) (node (lf 1564735) (lf 1044912086343491596) (lf 1564735) (lf 1564735)) (node (lf 778333) (lf 7231862351899992031258) (lf 778333) (lf 778333)) (lf 3309875)) (node (node (lf 3154452519) (lf 8855139800492854706200) (lf 3154452519) (lf 3154452519)) (node (lf 5839118407) (lf 1157552658723962918) (lf 5839118407) (lf 5839118407)) (node (lf 13503584176538449985582) (lf 9224317882944665042980) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3285391))) (node (node (node (lf 13490069637) (lf 954852741669879836) (lf 13490069637) (lf 13490069637)) (node (lf 8781505959783715651750) (lf 8043555122140730982430) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 133055538446547) (lf 9224317869750525509644) (lf 133055538446547) (lf 133055538446547)) (node (lf 140204713140467) (lf 9224480037820018114642) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1243039680132513813) (lf 981883685752750132) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416622745) (lf 9372080996614564446262) (lf 12416622745) (lf 12416622745)) (node (lf 138003676356763) (lf 8781695092272004923406) (lf 138003676356763) (lf 138003676356763)) (lf 3440913)) (node (node (lf 103914386137229) (lf 6420151563962208682000) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 725164212334313492) (lf 12819292319) (lf 12819292319)) (node (lf 1810641) (lf 8781415875692177211418) (lf 1810641) (lf 1810641)) (lf 3293509)) (node (node (lf 128104447402149) (lf 9297870665461944008728) (lf 128104447402149) (lf 128104447402149)) (node (lf 1786060) (lf 127550328553505) (lf 1786060) (lf 1786060)) (node (lf 16175194321) (lf 1071947978161668134) (lf 16175194321) (lf 16175194321)) (lf 3539321))) (node (node (node (lf 42334217707533) (lf 963859941058854942) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702701) (lf 9297996769550045495326) (lf 11879702701) (lf 11879702701)) (node (lf 14832803989) (lf 7231817309306648477710) (lf 14832803989) (lf 14832803989)) (lf 16980599005)) (node (node (lf 12215107736) (lf 954865386523361338) (lf 12215107736) (lf 12215107736)) (node (lf 103916399583387) (lf 9150512912042392404040) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369885) (lf 8560027921910960783380) (lf 8389369885) (lf 8389369885)) (lf 3293467)) (node (node (lf 10671579279) (lf 6641539514444890226704) (lf 10671579279) (lf 10671579279)) (node (lf 96718788214909369626001440) (lf 882794047985975322) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 66527500509225) (lf 747687701452734500) (lf 66527500509225) (lf 66527500509225)) (lf 3227987)) (node (node (lf 102816082665643) (lf 7822131141761518780444) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027432077) (lf 1126015363751493665) (lf 14027432077) (lf 14027432077)) (node (lf 16980582613) (lf 945849385739501610) (lf 16980582613) (lf 16980582613)) (lf 3473791))) (node (node (node (lf 43433863553039) (lf 1080956280485314600) (lf 43433863553039) (lf 43433863553039)) (node (lf 11363464596172608782356) (lf 7379535391378320605224) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8120901719) (lf 7748380186566983991310) (lf 8120901719) (lf 8120901719)) (lf 140204578693311)) (node (node (lf 1269787) (lf 1144026466477916236) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 9372026971011221946454) (lf 4094074925) (lf 4094074925)) (node (lf 6376054863) (lf 9224137730163476873236) (lf 6376054863) (lf 6376054863)) (lf 3408169)) (node (node (lf 1351843) (lf 9371783738148436525072) (lf 1351843) (lf 1351843)) (node (lf 9445588753034933305504) (lf 90164651393057) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16174915757) (lf 90164651507748) (lf 16174915757) (lf 16174915757)) (lf 3375457)) (node (node (lf 12684992683) (lf 9371765730346996776988) (lf 12684992683) (lf 12684992683)) (node (lf 1712209) (lf 7748272099076415275020) (lf 1712209) (lf 1712209)) (node (lf 136905775538359) (lf 8781695107665167712298) (lf 136905775538359) (lf 136905775538359)) (lf 963859940119330832)))) (node (node (node (node (lf 1613957) (lf 1116982327987077144) (lf 1613957) (lf 1613957)) (node (lf 97318524477583) (lf 9372080982320913285148) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948497) (lf 76970511974412) (lf 16174948497) (lf 16174948497)) (node (lf 136905775456441) (lf 1126007667170000964) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11879456909) (lf 963865988708352046) (lf 11879456909) (lf 11879456909)) (node (lf 8120639543) (lf 8855364992568851546158) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978131) (lf 7748515294555805351950) (lf 67626206978131) (lf 67626206978131)) (lf 3350935)) (node (node (lf 33537051025429) (lf 1135026963804553306) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341883) (lf 725164211931660302) (lf 8523341883) (lf 8523341883)) (node (lf 761937) (lf 9224110711864247484442) (lf 761937) (lf 761937)) (lf 3359031)) (node (node (lf 819750800968704162) (lf 6346391613663047041048) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 12101532535098593321030) (lf 1157562554328760358) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 140203773255855) (lf 9224443983734231646244) (lf 140203773255855) (lf 140203773255855)) (lf 3482023))) (node (node (node (lf 11342651537) (lf 1116982328255512604) (lf 11342651537) (lf 11342651537)) (node (lf 8781505959233624260750) (lf 7379508364282998194206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544200349672429731860) (lf 6272559595874242691086) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 140204578660539)) (node (node (lf 117110136316053) (lf 900819991971561526) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622809) (lf 9371846811632964010042) (lf 16711622809) (lf 16711622809)) (node (lf 16846119067) (lf 9224480000436622770190) (lf 16846119067) (lf 16846119067)) (lf 3178773)) (node (node (lf 8117288054694580748428) (lf 7895891089861657165840) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17114325151) (lf 88520618721300) (lf 17114325151) (lf 17114325151)) (node (lf 2105561) (lf 882790194058133530) (lf 2105561) (lf 2105561)) (lf 3424585)) (node (node (lf 128105521160359) (lf 9372026936926361485336) (lf 128105521160359) (lf 128105521160359)) (node (lf 1495245659191222340) (lf 141300398080068) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 16175145169) (lf 8781532975879558823974) (lf 16175145169) (lf 16175145169)) (lf 3342715))) (node (node (node (lf 95118293082253) (lf 1134996726899245086) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686313) (lf 8043699237328807100446) (lf 11879686313) (lf 11879686313)) (node (lf 65427317907539) (lf 6125057700878335901710) (lf 65427317907539) (lf 65427317907539)) (lf 2072765)) (node (node (lf 14362787998) (lf 1116994973108994106) (lf 14362787998) (lf 14362787998)) (node (lf 138001528610971) (lf 9298239987019668127816) (lf 138001528610971) (lf 138001528610971)) (node (lf 14832853149) (lf 6272640663966070390804) (lf 14832853149) (lf 14832853149)) (lf 3359007)) (node (node (lf 12819095695) (lf 7822131135164449013776) (lf 12819095695) (lf 12819095695)) (node (lf 1564833) (lf 1157540563290570778) (lf 1564833) (lf 1564833)) (node (lf 132506789159081) (lf 8560036937906308562980) (lf 132506789159081) (lf 132506789159081)) (lf 3391829)) (node (node (lf 1417261) (lf 9297870667660967264284) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 1157560359734657128) (lf 61028197523471) (lf 61028197523471)) (node (lf 138555110080724) (lf 7748515309948968140842) (lf 138555110080724) (lf 138555110080724)) (lf 734172510832263184))) (node (node (node (lf 113810124972175) (lf 783720904101576748) (lf 113810124972175) (lf 113810124972175)) (node (lf 12148056213) (lf 7600959370658021179432) (lf 12148056213) (lf 12148056213)) (node (lf 5973385241) (lf 9224119712466432475150) (lf 5973385241) (lf 5973385241)) (lf 9445881521099734106334)) (node (node (lf 50031738740763) (lf 1117005968225271886) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107757) (lf 9298276037806919712880) (lf 8389107757) (lf 8389107757)) (node (lf 6375989279) (lf 9224254823753788719124) (lf 6375989279) (lf 6375989279)) (lf 3260715)) (node (node (lf 29140078370853) (lf 9372026932528314974224) (lf 29140078370853) (lf 29140078370853)) (node (lf 178126521434181) (lf 1044925280483049505) (lf 178126521434181) (lf 178126521434181)) (node (lf 16107798700) (lf 1107975676205875236) (lf 16107798700) (lf 16107798700)) (lf 3490145)) (node (node (lf 11879686285) (lf 8043618171436002656284) (lf 11879686285) (lf 11879686285)) (node (lf 5436465169) (lf 666609715362562060) (lf 5436465169) (lf 5436465169)) (node (lf 135805995245751) (lf 9224443987032766529578) (lf 135805995245751) (lf 135805995245751)) (lf 1144003925214478352)))) (node (node (node (node (lf 13221666949) (lf 756694358065217564) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971431) (lf 7600815249972386922526) (lf 131403384971431) (lf 131403384971431)) (node (lf 185823237144659) (lf 8781532961585907662860) (lf 185823237144659) (lf 185823237144659)) (node (lf 2056315) (lf 1071972167417741382) (lf 2056315) (lf 2056315))) (node (node (lf 29139004497941) (lf 1135002774548742190) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825541145) (lf 8043618184630142189620) (lf 3825541145) (lf 3825541145)) (node (lf 12765696389844770185242) (lf 945833992576876558) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3514795)) (node (node (lf 85837127537679366701088780) (lf 1144046257687216240) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228243487) (lf 765690004797399054) (lf 4228243487) (lf 4228243487)) (node (lf 663585) (lf 7748380193164053757978) (lf 663585) (lf 663585)) (lf 3375425)) (node (node (lf 1384489) (lf 7379409281792660979736) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 93463186325537) (lf 14564270277) (lf 14564270277)) (node (lf 1144046262788145326) (lf 7748398214159633039398) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3252619))) (node (node (node (lf 92369178460292) (lf 774708756708950046) (lf 92369178460292) (lf 92369178460292)) (node (lf 3288719377) (lf 6863008537417445982238) (lf 3288719377) (lf 3288719377)) (node (lf 14832804051) (lf 7748299121773691174926) (lf 14832804051) (lf 14832804051)) (lf 1135045111048782010)) (node (node (lf 954848893111279748) (lf 963870386754863158) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 34638576115755) (lf 9371873833230728282170) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241869901) (lf 693635711173345300) (lf 6241869901) (lf 6241869901)) (lf 3375385)) (node (node (lf 1302559) (lf 9297843639466133225488) (lf 1302559) (lf 1302559)) (node (lf 516129) (lf 1157552657516003348) (lf 516129) (lf 516129)) (node (lf 9445732885817342951584) (lf 1071941381092065306) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391821)) (node (node (lf 15637881001) (lf 6346391615862070296604) (lf 15637881001) (lf 15637881001)) (node (lf 1712333) (lf 141301337702470) (lf 1712333) (lf 1712333)) (node (lf 2056435) (lf 1107976775717666854) (lf 2056435) (lf 2056435)) (lf 3441021))) (node (node (node (lf 112711552966797) (lf 819747502097350696) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686377) (lf 8043744273325080887326) (lf 16174686377) (lf 16174686377)) (node (lf 14564384979) (lf 738668408912248846) (lf 14564384979) (lf 14564384979)) (lf 115457138711704186634616894)) (node (node (lf 1261056277933719577) (lf 963880282359513160) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1126004373065261210) (lf 9298113888429124780108) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832738461) (lf 7748380189865518874644) (lf 14832738461) (lf 14832738461)) (lf 3490079)) (node (node (lf 270367) (lf 6862963493724590800912) (lf 270367) (lf 270367)) (node (lf 1548449) (lf 1107974029354909722) (lf 1548449) (lf 1548449)) (node (lf 131957033337000) (lf 765702099962249252) (lf 131957033337000) (lf 131957033337000)) (lf 3408215)) (node (node (lf 33538124898317) (lf 8043555121041219354652) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040730831) (lf 1126035157578367094) (lf 16040730831) (lf 16040730831)) (node (lf 138555109834932) (lf 945849385739665450) (lf 138555109834932) (lf 138555109834932)) (lf 783715955024183312))) (node (node (node (lf 113260302041231) (lf 954857689941966892) (lf 113260302041231) (lf 113260302041231)) (node (lf 34638307680295) (lf 8855364989270316662824) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384981) (lf 7748398200965493506062) (lf 14564384981) (lf 14564384981)) (lf 9445881518900173848766)) (node (node (lf 1270064576834289691) (lf 981901277938794580) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685107357) (lf 88520082333708) (lf 12685107357) (lf 12685107357)) (node (lf 17114587355) (lf 1125981278890934292) (lf 17114587355) (lf 17114587355)) (lf 3440941)) (node (node (lf 99517413531813) (lf 6346382606463792283672) (lf 99517413531813) (lf 99517413531813)) (node (lf 116561924391109) (lf 765703204775477286) (lf 116561924391109) (lf 116561924391109)) (node (lf 62129856929871) (lf 9076680879959936892964) (lf 62129856929871) (lf 62129856929871)) (lf 3195235)) (node (node (lf 6936768500368374268044) (lf 9371783744745506291740) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7583965257) (lf 9224065668171392303116) (lf 7583965257) (lf 7583965257)) (node (lf 1117028513516011702) (lf 115454224416818) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 774708756306296856)))) (node (node (node (node (lf 581671) (lf 837759151358033948) (lf 581671) (lf 581671)) (node (lf 105015105872015) (lf 7379472335485979164702) (lf 105015105872015) (lf 105015105872015)) (node (lf 133605361377491) (lf 1125976880844423180) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727731871803) (lf 1108016358136594502) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1243022086335823893) (lf 900818892459933748) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416639145) (lf 9150512902146787754038) (lf 12416639145) (lf 12416639145)) (node (lf 138003676356819) (lf 1125977980356050958) (lf 138003676356819) (lf 138003676356819)) (lf 3260685)) (node (node (lf 86322065875085) (lf 5756068777307456864272) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325103) (lf 1157552657113350158) (lf 12819325103) (lf 12819325103)) (node (lf 1827025) (lf 7231889373497756303386) (lf 1827025) (lf 1827025)) (lf 3506497)) (node (node (lf 10920724719606218145828) (lf 7895918115857467949080) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1044953874766045380) (lf 1125993376136511530) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 13577380161132323012656) (lf 9224137740059081523238) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3424633))) (node (node (node (lf 109962438312080) (lf 900809546275553310) (lf 109962438312080) (lf 109962438312080)) (node (lf 7583703085) (lf 7822257243650597011486) (lf 7583703085) (lf 7583703085)) (node (lf 119311307415701) (lf 9224038647673139658766) (lf 119311307415701) (lf 119311307415701)) (lf 1711438235534573628)) (node (node (lf 12282224793) (lf 1144014371850010678) (lf 12282224793) (lf 12282224793)) (node (lf 67623924949035) (lf 9298140900131284402234) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369941) (lf 6125057704176870785044) (lf 8389369941) (lf 8389369941)) (lf 3522841)) (node (node (lf 10551960966121102983182) (lf 9371648630159615164432) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 466993) (lf 747686059164614682) (lf 466993) (lf 466993)) (node (lf 1908841) (lf 9076743924857162055706) (lf 1908841) (lf 1908841)) (lf 3359055)) (node (node (lf 1342104577880981547) (lf 6862900449926877265948) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 13758931085) (lf 141303753916486) (lf 13758931085) (lf 13758931085)) (node (lf 16846315731) (lf 9076843010646034153510) (lf 16846315731) (lf 16846315731)) (lf 3359103))) (node (node (node (lf 1171471) (lf 927833893154439208) (lf 1171471) (lf 1171471)) (node (lf 168229171806259) (lf 9371927861033094037534) (lf 168229171806259) (lf 168229171806259)) (node (lf 1108007568621101266) (lf 6272640660667535507470) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 140204578889951)) (node (node (lf 1515673) (lf 1135017068199903304) (lf 1515673) (lf 1515673)) (node (lf 4094124085) (lf 9371909873022863589454) (lf 4094124085) (lf 4094124085)) (node (lf 6376087639) (lf 765693305211404308) (lf 6376087639) (lf 6376087639)) (lf 3227941)) (node (node (lf 1319071) (lf 7822257235954015617040) (lf 1319071) (lf 1319071)) (node (lf 2105529) (lf 765702099425329185) (lf 2105529) (lf 2105529)) (node (lf 7449960491) (lf 8781415881189735350308) (lf 7449960491) (lf 7449960491)) (lf 3359067)) (node (node (lf 97318390292645) (lf 6862999529118679597084) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972559) (lf 6124958620587021942796) (lf 14966972559) (lf 14966972559)) (node (lf 66528440148023) (lf 8560235099588448108586) (lf 66528440148023) (lf 66528440148023)) (lf 900809545336029200))) (node (node (node (lf 10035389081661512728588) (lf 1144008874291871788) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 135802102669479) (lf 9298239969427482083368) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 9224137726864941989902) (lf 14564368585) (lf 14564368585)) (lf 1056889)) (node (node (lf 120409073901723) (lf 1144030864524427348) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091061) (lf 765700456734605324) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 9224480003735157653524) (lf 14967038111) (lf 14967038111)) (lf 3457327)) (node (node (lf 810740302977712260) (lf 7379400274593406222360) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 116561924366468) (lf 91268122722342) (lf 116561924366468) (lf 116561924366468)) (node (lf 62129856700463) (lf 1071946878650204196) (lf 62129856700463) (lf 62129856700463)) (lf 3342691)) (node (node (lf 61026049810471) (lf 8043708243428550230044) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027448521) (lf 6272640659568023879692) (lf 14027448521) (lf 14027448521)) (node (lf 13872528070710259417176) (lf 137447141326898) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 837759151089598488))))) (node (node (node (node (node (lf 1155205) (lf 963859940656201752) (lf 1155205) (lf 1155205)) (node (lf 97318524510375) (lf 9298140883638609985564) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432081) (lf 8781397853597086302220) (lf 14027432081) (lf 14027432081)) (node (lf 16712130793) (lf 1126030756914511922) (lf 16712130793) (lf 16712130793))) (node (node (lf 11879456911) (lf 918829992434565166) (lf 11879456911) (lf 11879456911)) (node (lf 1107989974287311014) (lf 8043618181331607306286) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711884953) (lf 1107963581577969678) (lf 16711884953) (lf 16711884953)) (lf 2105585)) (node (node (lf 119859250970779) (lf 1144031964036055126) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228341815) (lf 1157552656979132428) (lf 4228341815) (lf 4228341815)) (node (lf 778321) (lf 738675005982015514) (lf 778321) (lf 778321)) (lf 3326259)) (node (node (lf 3691323431) (lf 9150287705672744402968) (lf 3691323431) (lf 3691323431)) (node (lf 1468220762757857351) (lf 1157555957258895398) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 140203907735759) (lf 8781695104366632828964) (lf 140203907735759) (lf 140203907735759)) (lf 3408241))) (node (node (node (lf 11342651525) (lf 963859940924637212) (lf 11342651525) (lf 11342651525)) (node (lf 8781442908838841073806) (lf 6641611579735509680158) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1744981) (lf 5682263785514463297550) (lf 1744981) (lf 1744981)) (node (lf 140204713140443) (lf 9224444021117626990696) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 86321931657349) (lf 1116991674574110772) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711622837) (lf 8043681238323460374586) (lf 16711622837) (lf 16711622837)) (node (lf 16846119123) (lf 9076842997451894620174) (lf 16846119123) (lf 16846119123)) (lf 3457297)) (node (node (lf 121506572181645) (lf 6641512492847125954576) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325175) (lf 738671705165406228) (lf 17114325175) (lf 17114325175)) (node (lf 2105565) (lf 9224137733462011756570) (lf 2105565) (lf 2105565)) (lf 3342661)) (node (node (lf 11879653543) (lf 9371657641756916432920) (lf 11879653543) (lf 11879653543)) (node (lf 1786062) (lf 141302814277682) (lf 1786062) (lf 1786062)) (node (lf 16175194289) (lf 1107976775717503014) (lf 16175194289) (lf 16175194289)) (lf 3187075))) (node (node (node (lf 42334217805837) (lf 981874339568369694) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702697) (lf 9371783745845017919518) (lf 11879702697) (lf 11879702697)) (node (lf 14295802005) (lf 7748326143371455447054) (lf 14295802005) (lf 14295802005)) (lf 16980598973)) (node (node (lf 14362591384) (lf 963872585778118714) (lf 14362591384) (lf 14362591384)) (node (lf 138001394393259) (lf 9298086864632337252424) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853205) (lf 8781388850795878055956) (lf 14832853205) (lf 14832853205)) (lf 3375389)) (node (node (lf 12819095707) (lf 6862900443329807499280) (lf 12819095707) (lf 12819095707)) (node (lf 1564861) (lf 88521021374490) (lf 1564861) (lf 1564861)) (node (lf 1621361844068098120) (lf 7231871364596804927524) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3277139)) (node (node (lf 95669055742114) (lf 8043492070646436053020) (lf 95669055742114) (lf 95669055742114)) (node (lf 13758931085) (lf 1157562557281550418) (lf 13758931085) (lf 13758931085)) (node (lf 16980582581) (lf 1071950177184923690) (lf 16980582581) (lf 16980582581)) (lf 3506559))) (node (node (node (lf 5301854223) (lf 1116985077504344104) (lf 5301854223) (lf 5301854223)) (node (lf 11363464596172608667668) (lf 7600896320263237877800) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5973401625) (lf 8560036925811680657422) (lf 5973401625) (lf 5973401625)) (lf 140204310388959)) (node (node (lf 32437673631771) (lf 963883580894396494) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074909) (lf 9372062999808240975958) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 81368558485524) (lf 8523604055) (lf 8523604055)) (lf 3424553)) (node (node (lf 1368227) (lf 9150485859658302554128) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 90170758578212) (lf 1613893) (lf 1613893)) (node (lf 16980222125) (lf 945846087204618276) (lf 16980222125) (lf 16980222125)) (lf 3408225)) (node (node (lf 11611234445) (lf 7527109337371195686940) (lf 11611234445) (lf 11611234445)) (node (lf 5436465229) (lf 8781289767206029213708) (lf 5436465229) (lf 5436465229)) (node (lf 140204444672215) (lf 9076843012845057409066) (lf 140204444672215) (lf 140204444672215)) (lf 1080953530431176720)))) (node (node (node (node (lf 10000375941) (lf 1134996726496591896) (lf 10000375941) (lf 10000375941)) (node (lf 131403519221903) (lf 6420223629252828135454) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855378520966094717072) (lf 945832893065084940) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16712016089) (lf 9076743947946906239044) (lf 16712016089) (lf 16712016089))) (node (node (lf 14026940557) (lf 981880387217866798) (lf 14026940557) (lf 14026940557)) (node (lf 3825639465) (lf 9150512897748741242926) (lf 3825639465) (lf 3825639465)) (node (lf 67626341195803) (lf 8781532962685419290638) (lf 67626341195803) (lf 67626341195803)) (lf 3416479)) (node (node (lf 51129237069845) (lf 1144034163059310682) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228309039) (lf 738678859104550926) (lf 4228309039) (lf 4228309039)) (node (lf 761889) (lf 6272640667264605274138) (lf 761889) (lf 761889)) (lf 3359035)) (node (node (lf 95668787273890) (lf 6420178589958019465240) (lf 95668787273890) (lf 95668787273890)) (node (lf 12101532535098593321028) (lf 93461844148257) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 139654084813006) (lf 765703199473877030) (lf 139654084813006) (lf 139654084813006)) (lf 3506545))) (node (node (node (lf 13490135185) (lf 1134996726765027356) (lf 13490135185) (lf 13490135185)) (node (lf 1450033) (lf 7600869293167915466782) (lf 1450033) (lf 1450033)) (node (lf 12544200349672429617172) (lf 666610813532012558) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 1144052860663513306)) (node (node (lf 117108525670533) (lf 918834390481076278) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 8043699252721969889338) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 6051225691885624573972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277077)) (node (node (lf 8117414157133615939732) (lf 8043465042451602014224) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516157) (lf 141297176854548) (lf 516157) (lf 516157)) (node (lf 1777825) (lf 8781532969282489057306) (lf 1777825) (lf 1777825)) (lf 3457353)) (node (node (lf 15637749927) (lf 9372062965723380514840) (lf 15637749927) (lf 15637749927)) (node (lf 1495245659191222284) (lf 945863679390810145) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16175145137) (lf 9224254833649393369126) (lf 16175145137) (lf 16175145137)) (lf 3375485))) (node (node (node (lf 112710479126669) (lf 1144003926154002462) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686289) (lf 8043708244528061857822) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003847) (lf 6272631653468280750094) (lf 65426781003847) (lf 65426781003847)) (lf 2089087)) (node (node (lf 1253401) (lf 1135009371618508858) (lf 1253401) (lf 1253401)) (node (lf 138001260044443) (lf 9372026963314640552008) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832804045) (lf 747678905359712276) (lf 14832804045) (lf 14832804045)) (lf 3408159)) (node (node (lf 14966579343) (lf 7895918111459421437968) (lf 14966579343) (lf 14966579343)) (node (lf 2105535) (lf 1157552657918656538) (lf 2105535) (lf 2105535)) (node (lf 136904835670185) (lf 8781397866791225835556) (lf 136904835670185) (lf 136904835670185)) (lf 3424597)) (node (node (lf 26941055131685) (lf 9371657643955939688476) (lf 26941055131685) (lf 26941055131685)) (node (lf 61029271330831) (lf 1157562558757945448) (lf 61029271330831) (lf 61029271330831)) (node (lf 138555110080692) (lf 8781532978078582079530) (lf 138555110080692) (lf 138555110080692)) (lf 734173610343907344))) (node (node (node (lf 113811198713999) (lf 819749701120606252) (lf 113811198713999) (lf 113811198713999)) (node (lf 846777897163456660) (lf 9298059825442386935848) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8120901705) (lf 765690005334343694) (lf 8120901705) (lf 8120901705)) (lf 9445881521099734106302)) (node (node (lf 1270046982769180699) (lf 1135020366734786638) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8389107741) (lf 9372063014101892137072) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 945837291111759892) (lf 8523603999) (lf 8523603999)) (lf 3309867)) (node (node (lf 160531650773029) (lf 9372080975723843518480) (lf 160531650773029) (lf 160531650773029)) (node (lf 178126521466949) (lf 1125990074983677985) (lf 178126521466949) (lf 178126521466949)) (node (lf 138554572898476) (lf 1125990074983792676) (lf 138554572898476) (lf 138554572898476)) (lf 3514795)) (node (node (lf 103915460010125) (lf 8855274910680699322396) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448841) (lf 8781316788803793485836) (lf 5436448841) (lf 5436448841)) (node (lf 140204310192311) (lf 9224480015829785559082) (lf 140204310192311) (lf 140204310192311)) (lf 734172511369134104)))) (node (node (node (node (lf 13221798021) (lf 783715955829489692) (lf 13221798021) (lf 13221798021)) (node (lf 105015105904783) (lf 7895963155152276619294) (lf 105015105904783) (lf 105015105904783)) (node (lf 185823505580115) (lf 9076680866765797359628) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827377979483) (lf 1108000964973576262) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 46731190542357) (lf 1144009973803499566) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639529) (lf 8043618185729653817398) (lf 8120639529) (lf 8120639529)) (node (lf 14832853203) (lf 1044913185855422478) (lf 14832853203) (lf 14832853203)) (lf 3547567)) (node (node (lf 85837127663781805736280084) (lf 1135043456478969976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341871) (lf 88520215904270) (lf 8523341871) (lf 8523341871)) (node (lf 106390194915959185433296928) (lf 8781397861293667696666) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408193)) (node (node (lf 57727112241189) (lf 7526983234382605828120) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012101) (lf 945849385739436065) (lf 15638012101) (lf 15638012101)) (node (lf 139654017433774) (lf 8560054953404329705510) (lf 139654017433774) (lf 139654017433774)) (lf 3277175))) (node (node (node (lf 109961364504708) (lf 783715955963707422) (lf 109961364504708) (lf 109961364504708)) (node (lf 7583703087) (lf 8043600158137004769310) (lf 7583703087) (lf 7583703087)) (node (lf 14295916741) (lf 8559955861018387841038) (lf 14295916741) (lf 14295916741)) (lf 1144052310303523002)) (node (node (lf 954862087519273109) (lf 1080963977066709046) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 34638576050203) (lf 8043735281518988918842) (lf 34638576050203) (lf 34638576050203)) (node (lf 8389369947) (lf 7748326146669990330388) (lf 8389369947) (lf 8389369947)) (lf 3408153)) (node (node (lf 52228882915343) (lf 5829873768000938803216) (lf 52228882915343) (lf 52228882915343)) (node (lf 499769) (lf 1125988427461771284) (lf 499769) (lf 499769)) (node (lf 2900074) (lf 1107970178647900186) (lf 2900074) (lf 2900074)) (lf 3440973)) (node (node (lf 8560118009301034123428) (lf 6420178592157042720796) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027432077) (lf 127550328717345) (lf 14027432077) (lf 14027432077)) (node (lf 1990867) (lf 1125991174495584294) (lf 1990867) (lf 1990867)) (lf 3473789))) (node (node (node (lf 918820095555379332) (lf 837761900606865448) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174686353) (lf 8855419026968287068190) (lf 16174686353) (lf 16174686353)) (node (lf 16577667287) (lf 7748371179367729233934) (lf 16577667287) (lf 16577667287)) (lf 115457138711704186097745982)) (node (node (lf 10330573028833030774804) (lf 981894680869027912) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1126003273486385306) (lf 9372081008709192351820) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16980353181) (lf 8781397857995132813332) (lf 16980353181) (lf 16980353181)) (lf 3522847)) (node (node (lf 270365) (lf 9371720687753653223440) (lf 270365) (lf 270365)) (node (lf 2105533) (lf 1125988427864424474) (lf 2105533) (lf 2105533)) (node (lf 136355079848104) (lf 7231889378995314442276) (lf 136355079848104) (lf 136355079848104)) (lf 3424599)) (node (node (lf 11068316686594672508964) (lf 9297933718055750565916) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14027448463) (lf 1157562559697469558) (lf 14027448463) (lf 14027448463)) (node (lf 2023543) (lf 1071950177185087530) (lf 2023543) (lf 2023543)) (lf 810737552788455440))) (node (node (node (lf 113261375783055) (lf 963864889196724268) (lf 113261375783055) (lf 113261375783055)) (node (lf 65424633258023) (lf 9150512894450206359592) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384969) (lf 8560054940210190172174) (lf 14564384969) (lf 14564384969)) (lf 2105473)) (node (node (lf 102815008792731) (lf 1080980469741125716) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091067) (lf 88521021857818) (lf 16980091067) (lf 16980091067)) (node (lf 14967070879) (lf 9224317874148572020756) (lf 14967070879) (lf 14967070879)) (lf 3457325)) (node (node (lf 99517413499013) (lf 6420169582758764707864) (lf 99517413499013) (lf 99517413499013)) (node (lf 954875284611965060) (lf 91270270042150) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 62129856929839) (lf 9224254832549881741348) (lf 62129856929839) (lf 62129856929839)) (lf 3228003)) (node (node (lf 1433647) (lf 7822338307344378200092) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 6125057699778824273932) (lf 5436416017) (lf 5436416017)) (node (lf 1144050661371592886) (lf 127550328717362) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 783715955561054232)))) (node (node (node (node (lf 144040721170446) (lf 900809546141335580) (lf 144040721170446) (lf 144040721170446)) (node (lf 131403384938639) (lf 7527046288075924013086) (lf 131403384938639) (lf 131403384938639)) (node (lf 119861130461395) (lf 8560235083095773691916) (lf 119861130461395) (lf 119861130461395)) (node (lf 69827243499579) (lf 1126030756914511942) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1243039678521868309) (lf 927840490224205876) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12416639129) (lf 9371900852629469298742) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 8560235084195285319694) (lf 122610245066907) (lf 122610245066907)) (lf 3293453)) (node (node (lf 103914386186389) (lf 5829855753602429288464) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325087) (lf 1157555955648282638) (lf 12819325087) (lf 12819325087)) (node (lf 2105567) (lf 765696603746287642) (lf 2105567) (lf 2105567)) (lf 3522881)) (node (node (lf 10920940896786848227366) (lf 8043492068447412797464) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14698537165) (lf 4698030113) (lf 14698537165) (lf 14698537165)) (node (lf 111225898279995991730552880) (lf 882796790993535014) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3449251))) (node (node (node (lf 1155085) (lf 918823944785068062) (lf 1155085) (lf 1155085)) (node (lf 3288670225) (lf 8043618172535514284062) (lf 3288670225) (lf 3288670225)) (node (lf 14564368533) (lf 6125012664882062114830) (lf 14564368533) (lf 14564368533)) (lf 14020102025499227422780)) (node (node (lf 14429708441) (lf 900822190994817082) (lf 14429708441) (lf 14429708441)) (node (lf 67623924949019) (lf 9371927876426256826426) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241820701) (lf 6272631656766815633428) (lf 6241820701) (lf 6241820701)) (lf 3162395)) (node (node (lf 10551960982613844549658) (lf 6198817656675055681552) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 466977) (lf 1157516374034399258) (lf 466977) (lf 466977)) (node (lf 66528037642313) (lf 9076843004048964386842) (lf 66528037642313) (lf 66528037642313)) (lf 3457359)) (node (node (lf 1342130966160048171) (lf 7379409283991684235292) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1810637) (lf 141304022384710) (lf 1810637) (lf 1810637)) (node (lf 16980582643) (lf 9224443984833743274022) (lf 16980582643) (lf 16980582643)) (lf 3383707))) (node (node (node (lf 2080514063) (lf 954855490918711336) (lf 2080514063) (lf 2080514063)) (node (lf 1482805) (lf 9372026940224896368670) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 747675606824828942) (lf 1777753) (lf 1777753)) (lf 140204578889919)) (node (node (lf 1777817) (lf 1144024267454660680) (lf 1777817) (lf 1777817)) (node (lf 4094124077) (lf 9150666037728258162766) (lf 4094124077) (lf 4094124077)) (node (lf 6376087631) (lf 7748398204264028389396) (lf 6376087631) (lf 6376087631)) (lf 3260709)) (node (node (lf 1319069) (lf 8043618164838932889616) (lf 1319069) (lf 1319069)) (node (lf 1450145) (lf 90163309215777) (lf 1450145) (lf 1450145)) (node (lf 8255266859) (lf 9076563786369625047076) (lf 8255266859) (lf 8255266859)) (lf 3391835)) (node (node (lf 11879686315) (lf 8043591149838238384156) (lf 11879686315) (lf 11879686315)) (node (lf 16040714383) (lf 6272532573176966791180) (lf 16040714383) (lf 16040714383)) (node (lf 69826975031351) (lf 8781596028473365381162) (lf 69826975031351) (lf 69826975031351)) (lf 918823943845543952))) (node (node (node (lf 82209907429036952849072140) (lf 810743601377476654) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16577405111) (lf 9372026945722454507560) (lf 16577405111) (lf 16577405111)) (node (lf 16711885013) (lf 882783596854001678) (lf 16711885013) (lf 16711885013)) (lf 1056881)) (node (node (lf 102265185861787) (lf 981902377450422358) (lf 102265185861787) (lf 102265185861787)) (node (lf 12684992669) (lf 88520081686540) (lf 12684992669) (lf 12684992669)) (node (lf 17114587343) (lf 6125057707475405668378) (lf 17114587343) (lf 17114587343)) (lf 3162419)) (node (node (lf 810742502000967812) (lf 7600761203478323494936) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 47834058006599) (lf 141298384814118) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826438324303) (lf 1107975676206039076) (lf 69826438324303) (lf 69826438324303)) (lf 3211625)) (node (node (lf 61027123585067) (lf 8043735265026314502172) (lf 61027123585067) (lf 61027123585067)) (node (lf 16174948559) (lf 747674507313201164) (lf 16174948559) (lf 16174948559)) (node (lf 13872528070710259417144) (lf 1108000964973576242) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 900809545872900120))))) (node (node (node (node (node (lf 1220741) (lf 981874339165716504) (lf 1220741) (lf 1220741)) (node (lf 97318524510351) (lf 9371927859933582409756) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948553) (lf 765688907164893196) (lf 16174948553) (lf 16174948553)) (node (lf 16712130777) (lf 1071964470836248644) (lf 16712130777) (lf 16712130777))) (node (node (lf 14026940559) (lf 927837191689322542) (lf 14026940559) (lf 14026940559)) (node (lf 3825655849) (lf 7600959373956556062766) (lf 3825655849) (lf 3825655849)) (node (lf 9150562459341049888920) (lf 1125977980355887118) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3187075)) (node (node (lf 1286173) (lf 1080983768276009050) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 1125988426924900364) (lf 4228341807) (lf 4228341807)) (node (lf 778273) (lf 7748371185964799000602) (lf 778273) (lf 778273)) (lf 3391797)) (node (node (lf 3691372583) (lf 9297861658262689251352) (lf 3691372583) (lf 3691372583)) (node (lf 1646665) (lf 1157560355305472038) (lf 1646665) (lf 1646665)) (node (lf 140203907735727) (lf 9076843009546522525732) (lf 140203907735727) (lf 140203907735727)) (lf 3441009))) (node (node (node (lf 13490135173) (lf 981874339434151964) (lf 13490135173) (lf 13490135173)) (node (lf 8781505959783715651726) (lf 8043564129339985739806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51132995625029) (lf 6051198666989325418510) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204713140411) (lf 9224480053213180903534) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 99516339658901) (lf 1144013272338382900) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416524441) (lf 8855337977568157040698) (lf 12416524441) (lf 12416524441)) (node (lf 14698569883) (lf 9076870019049658892302) (lf 14698569883) (lf 14698569883)) (lf 3490065)) (node (node (lf 121508719730837) (lf 6862873421732043227152) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819226783) (lf 765693303332282388) (lf 12819226783) (lf 12819226783)) (node (lf 1810593) (lf 84667093368858) (lf 1810593) (lf 1810593)) (lf 3211591)) (node (node (lf 128104984289447) (lf 9371765728147973521432) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679437) (lf 141303216980018) (lf 1679437) (lf 1679437)) (node (lf 132507192074449) (lf 1125991174495420454) (lf 132507192074449) (lf 132507192074449)) (lf 3219847))) (node (node (node (lf 1206988891270283277) (lf 1080953531370700830) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 11879702673) (lf 8043681222930297585694) (lf 11879702673) (lf 11879702673)) (node (lf 8117540287063797563540) (lf 8781343811501069385742) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16980598973)) (node (node (lf 14362787992) (lf 981886984287633466) (lf 14362787992) (lf 14362787992)) (node (lf 138001394393243) (lf 9371873840927309676616) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853197) (lf 9076536755975767752724) (lf 14832853197) (lf 14832853197)) (lf 3391773)) (node (node (lf 14966579355) (lf 7379409277394614468624) (lf 14966579355) (lf 14966579355)) (node (lf 1564857) (lf 141297579507738) (lf 1564857) (lf 1564857)) (node (lf 136905372803273) (lf 747687702794911780) (lf 136905372803273) (lf 136905372803273)) (lf 3293523)) (node (node (lf 102266125508770) (lf 8855148809891132719132) (lf 102266125508770) (lf 102266125508770)) (node (lf 14832738445) (lf 1157555961688080488) (lf 14832738445) (lf 14832738445)) (node (lf 16711852213) (lf 1125993373518676010) (lf 16711852213) (lf 16711852213)) (lf 3539327))) (node (node (node (lf 43433863667727) (lf 1134999476013858856) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622741) (lf 8855274917277769089064) (lf 12416622741) (lf 12416622741)) (node (lf 5973385289) (lf 8781397854696597929998) (lf 5973385289) (lf 5973385289)) (lf 140204310388927)) (node (node (lf 50029859676187) (lf 981897979403911246) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107765) (lf 9372081014206750490710) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 1107966880112853012) (lf 6376054815) (lf 6376054815)) (lf 3522857)) (node (node (lf 1400995) (lf 9371864802941729341456) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 141298250596388) (lf 46734412161093) (lf 46734412161093)) (node (lf 16913400012) (lf 1044925280483164196) (lf 16913400012) (lf 16913400012)) (lf 3440993)) (node (node (lf 97318390243469) (lf 7600896313666168111132) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465225) (lf 9076437672385918910476) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672183) (lf 9224416965435002257450) (lf 140204444672183) (lf 140204444672183)) (lf 1116982327450206224)))) (node (node (node (node (lf 11074117765) (lf 1144003925751349272) (lf 11074117765) (lf 11074117765)) (node (lf 105015105904807) (lf 6862945487022662680606) (lf 105015105904807) (lf 105015105904807)) (node (lf 1728595) (lf 882782497476739084) (lf 1728595) (lf 1728595)) (node (lf 16711884985) (lf 9224444001326417690692) (lf 16711884985) (lf 16711884985))) (node (node (lf 7674638256168252850316) (lf 1080959579020197934) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639449) (lf 9371873826633658515502) (lf 3825639449) (lf 3825639449)) (node (lf 67626072694811) (lf 9076680867865308987406) (lf 67626072694811) (lf 67626072694811)) (lf 3449251)) (node (node (lf 33537051025421) (lf 1117024659922944112) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228309023) (lf 738668412871671822) (lf 4228309023) (lf 4228309023)) (node (lf 729121) (lf 747682203894595610) (lf 729121) (lf 729121)) (lf 3473723)) (node (node (lf 100066833784994) (lf 6641539518842936737816) (lf 100066833784994) (lf 100066833784994)) (node (lf 128107132035269) (lf 93469293297706) (lf 128107132035269) (lf 128107132035269)) (node (lf 139654084812974) (lf 7231889380094826070054) (lf 139654084812974) (lf 139654084812974)) (lf 3539313))) (node (node (node (lf 13490266257) (lf 1144003926019784732) (lf 13490266257) (lf 13490266257)) (node (lf 3288719405) (lf 7896017198347805163550) (lf 3288719405) (lf 3288719405)) (node (lf 119311307530437) (lf 7231790287708884205582) (lf 119311307530437) (lf 119311307530437)) (lf 1144052860663513274)) (node (node (lf 117110136348821) (lf 927841589735833654) (lf 117110136348821) (lf 117110136348821)) (node (lf 67624059232307) (lf 8043708259921224646714) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810525) (lf 6125012668180596998164) (lf 1810525) (lf 1810525)) (lf 3293461)) (node (node (lf 8117414157133615939724) (lf 8855121781696298680336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516153) (lf 1157540562887917588) (lf 516153) (lf 516153)) (node (lf 2105553) (lf 9076680874462378754074) (lf 2105553) (lf 2105553)) (lf 3490121)) (node (node (lf 15637749925) (lf 9372080980121890029592) (lf 15637749925) (lf 15637749925)) (node (lf 12249052440094493409292) (lf 1107993268392067105) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9445818464106941382832) (lf 945847186716409894) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3391869))) (node (node (node (lf 112711552868493) (lf 774711505823563816) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686381) (lf 9371873817837565493278) (lf 16174686381) (lf 16174686381)) (node (lf 12618104422856315822162) (lf 738668407570071566) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 69827243729007)) (node (node (lf 1261056276323049492) (lf 1144016570873266234) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 855787295844155546) (lf 9372062992111659581512) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16980353237) (lf 7231871355800711905300) (lf 16980353237) (lf 16980353237)) (lf 3440927)) (node (node (lf 8191210140627843104910) (lf 8043492064049366286352) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548473) (lf 1071945232335880218) (lf 1548473) (lf 1548473)) (node (lf 136355549880520) (lf 9076545771971115532324) (lf 136355549880520) (lf 136355549880520)) (lf 3539285)) (node (node (lf 33538124898341) (lf 8043537106642709839900) (lf 33538124898341) (lf 33538124898341)) (node (lf 12322920488879407095822) (lf 1157560360137310318) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 136355683926196) (lf 9076680883258471776298) (lf 136355683926196) (lf 136355683926196)) (lf 756694357259911184))) (node (node (node (lf 113811198828687) (lf 837764099630121004) (lf 113811198828687) (lf 113811198828687)) (node (lf 1499191) (lf 9371846801737359360040) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 7231889366900686536718) (lf 5973286937) (lf 5973286937)) (lf 9445881521099733975230)) (node (node (lf 1270064574955225115) (lf 1144027565989544014) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685107381) (lf 9372081028500401651824) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 1071938082557181972) (lf 14967070935) (lf 14967070935)) (lf 3326251)) (node (node (lf 160532187643941) (lf 5829873772398985314328) (lf 160532187643941) (lf 160532187643941)) (node (lf 117111747322053) (lf 765703198936973345) (lf 117111747322053) (lf 117111747322053)) (node (lf 16913105068) (lf 882795691616272420) (lf 16913105068) (lf 16913105068)) (lf 3539297)) (node (node (lf 12684992677) (lf 9150422815860589019164) (lf 12684992677) (lf 12684992677)) (node (lf 7583965261) (lf 9076464693983683182604) (lf 7583965261) (lf 7583965261)) (node (lf 1144050661371822294) (lf 107756837699634) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 734173610880778264)))) (node (node (node (node (lf 319503) (lf 810737553593761820) (lf 319503) (lf 319503)) (node (lf 131404458746027) (lf 8043537107742221467678) (lf 131404458746027) (lf 131404458746027)) (node (lf 185823505596499) (lf 9224254819355742208012) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827377979451) (lf 1126015363751493702) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 46732801155093) (lf 819754099167117364) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639513) (lf 9371846809433940754486) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 1071934784022298638) (lf 14832853147) (lf 14832853147)) (lf 3358983)) (node (node (lf 85837127663781805736280076) (lf 1144050655733727352) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341855) (lf 141296774201358) (lf 8523341855) (lf 8523341855)) (node (lf 1827037) (lf 9076545766473557393434) (lf 1827037) (lf 1827037)) (lf 3440961)) (node (node (lf 57727649128485) (lf 7600770210677578252312) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638077641) (lf 1044928579017981985) (lf 15638077641) (lf 15638077641)) (node (lf 1974385) (lf 8781415882289246978086) (lf 1974385) (lf 1974385)) (lf 3375481))) (node (node (node (lf 109962438246532) (lf 810737553727979550) (lf 109962438246532) (lf 109962438246532)) (node (lf 3288703017) (lf 7379535385880762466334) (lf 3288703017) (lf 3288703017)) (node (lf 14295916693) (lf 8781316789903305113614) (lf 14295916693) (lf 14295916693)) (lf 2072701)) (node (node (lf 954862087250813060) (lf 1116992774085738550) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 67624193450011) (lf 8855419042361449857082) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241869853) (lf 8781343814799604269076) (lf 6241869853) (lf 6241869853)) (lf 3424537)) (node (node (lf 52231030431771) (lf 6862891436130552741904) (lf 52231030431771) (lf 52231030431771)) (node (lf 499761) (lf 738675003700289562) (lf 499761) (lf 499761)) (node (lf 1990819) (lf 1125984577425817626) (lf 1990819) (lf 1990819)) (lf 3457357)) (node (node (lf 1400875) (lf 6641539521041959993372) (lf 1400875) (lf 1400875)) (node (lf 14832738501) (lf 141302814277702) (lf 14832738501) (lf 14832738501)) (node (lf 16846348531) (lf 8781596026274342125606) (lf 16846348531) (lf 16846348531)) (lf 3506557))) (node (node (node (lf 918828891648401540) (lf 900812295390167080) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 168228903354419) (lf 9150566932148176764958) (lf 168228903354419) (lf 168228903354419)) (node (lf 16577650899) (lf 8781388847497343172622) (lf 16577650899) (lf 16577650899)) (lf 115457138711701987074490430)) (node (node (lf 1253525) (lf 1080973872671359048) (lf 1253525) (lf 1253525)) (node (lf 1126004372998013082) (lf 8855401038958056620110) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9298154428528259072156) (lf 9076545763175022510100) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3178789)) (node (node (lf 270361) (lf 6862999522521609830416) (lf 270361) (lf 270361)) (node (lf 1515697) (lf 747687700647411745) (lf 1515697) (lf 1515697)) (node (lf 1117024664621220008) (lf 765702101304426532) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3473751)) (node (node (lf 11068316686594672508940) (lf 9371720694350722990108) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 131405666967695) (lf 5460875833932270125068) (lf 131405666967695) (lf 131405666967695)) (node (lf 69827109511255) (lf 1107978974740922410) (lf 69827109511255) (lf 69827109511255)) (lf 819744752043212816))) (node (node (node (lf 113261375897743) (lf 1080958479508570156) (lf 113261375897743) (lf 113261375897743)) (node (lf 11437512784544570728486) (lf 9298086847040151207976) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16711885015) (lf 8781415869095107444750) (lf 16711885015) (lf 16711885015)) (lf 1056895)) (node (node (lf 120407194837147) (lf 1117009266760155220) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685058221) (lf 137449759055994) (lf 12685058221) (lf 12685058221)) (node (lf 14967038159) (lf 9224416953340374351892) (lf 14967038159) (lf 14967038159)) (lf 3506477)) (node (node (lf 6641602578041397330052) (lf 6641530511643681980440) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112163609419908) (lf 141298384650278) (lf 112163609419908) (lf 112163609419908)) (node (lf 69826572574799) (lf 945846087204782116) (lf 69826572574799) (lf 69826572574799)) (lf 3260771)) (node (node (lf 61026184060971) (lf 8043699236229295472668) (lf 61026184060971) (lf 61026184060971)) (node (lf 7583965201) (lf 6272631652368769122316) (lf 7583965201) (lf 7583965201)) (node (lf 1144050111280234678) (lf 130849266253874) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 810737553325326360)))) (node (node (node (node (lf 10268844165) (lf 918823944650850332) (lf 10268844165) (lf 10268844165)) (node (lf 131404458745999) (lf 7822194193255813709854) (lf 131404458745999) (lf 131404458745999)) (node (lf 133055269994707) (lf 8781596011980690964492) (lf 133055269994707) (lf 133055269994707)) (node (lf 67627146502203) (lf 1126035154961088582) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 10182981059645553180693) (lf 954862087988478004) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 16711622839) (lf 9372026953419035902006) (lf 16711622839) (lf 16711622839)) (node (lf 16846151899) (lf 8781596013080202592270) (lf 16846151899) (lf 16846151899)) (lf 3375377)) (node (node (lf 103914386186381) (lf 6198790635077291409424) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325179) (lf 1157560353694859278) (lf 17114325179) (lf 17114325179)) (node (lf 1826977) (lf 7748398207562563272730) (lf 1826977) (lf 1826977)) (lf 3547567)) (node (node (lf 10920940896786848227364) (lf 8855148807692109463576) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14631420108) (lf 10805100594) (lf 14631420108) (lf 14631420108)) (node (lf 13577380161131920359472) (lf 91264163135526) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3473785))) (node (node (node (lf 24740957921293) (lf 927831144039825438) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703081) (lf 8855274911780210950174) (lf 7583703081) (lf 7583703081)) (node (lf 14832804037) (lf 6272586617472006963214) (lf 14832804037) (lf 14832804037)) (lf 1711438235534327868)) (node (node (lf 14429905049) (lf 918836589504331834) (lf 14429905049) (lf 14429905049)) (node (lf 67623924883483) (lf 9150666026733141884986) (lf 67623924883483) (lf 67623924883483)) (node (lf 8389369933) (lf 738671706104954900) (lf 8389369933) (lf 8389369933)) (lf 3244315)) (node (node (lf 86441664369572614550798350) (lf 6346391609265000529936) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1056825) (lf 765700457674129434) (lf 1056825) (lf 1056825)) (node (lf 66528037642281) (lf 9224443978236673507354) (lf 66528037642281) (lf 66528037642281)) (lf 3162451)) (node (node (lf 1342130966965354539) (lf 7526983236581629083676) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1679501) (lf 1157552661676752978) (lf 1679501) (lf 1679501)) (node (lf 16980533461) (lf 9224480013630762303526) (lf 16980533461) (lf 16980533461)) (lf 3408255))) (node (node (node (lf 25840603766799) (lf 963862690173468712) (lf 25840603766799) (lf 25840603766799)) (node (lf 33538661834789) (lf 9372080983420424912926) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973401685) (lf 7231871352502177021966) (lf 5973401685) (lf 5973401685)) (lf 140204578824415)) (node (node (lf 14564139161) (lf 1080976071694614604) (lf 14564139161) (lf 14564139161)) (node (lf 4094124061) (lf 9372062995410194464846) (lf 4094124061) (lf 4094124061)) (node (lf 8523604059) (lf 8781415872393642328084) (lf 8523604059) (lf 8523604059)) (lf 3309861)) (node (node (lf 1319065) (lf 8855274904083629555728) (lf 1319065) (lf 1319065)) (node (lf 2105521) (lf 90170758414372) (lf 2105521) (lf 2105521)) (node (lf 16980517069) (lf 9224137738959569895460) (lf 16980517069) (lf 16980517069)) (lf 3440987)) (node (node (lf 95119232770189) (lf 6863008536317934354460) (lf 95119232770189) (lf 95119232770189)) (node (lf 131406606491791) (lf 639588116256112652) (lf 131406606491791) (lf 131406606491791)) (node (lf 1684415537923154006) (lf 9076743933653255077930) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 927831143100301328))) (node (node (node (lf 10035389090458612408334) (lf 819750800632234030) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12819292327) (lf 9372062974519473537064) (lf 12819292327) (lf 12819292327)) (node (lf 14564368537) (lf 78070023602190) (lf 14564368537) (lf 14564368537)) (lf 2105599)) (node (node (lf 119857371906203) (lf 1080981569252753494) (lf 119857371906203) (lf 119857371906203)) (node (lf 16980091053) (lf 882782497342234636) (lf 16980091053) (lf 16980091053)) (node (lf 14966972575) (lf 6272631660065350516762) (lf 14966972575) (lf 14966972575)) (lf 3195187)) (node (node (lf 1368103) (lf 7895909108658213191704) (lf 1368103) (lf 1368103)) (node (lf 5302198343) (lf 945847192018108454) (lf 5302198343) (lf 5302198343)) (node (lf 69826438094895) (lf 1125990074983956516) (lf 69826438094895) (lf 69826438094895)) (lf 3211631)) (node (node (lf 61026049810447) (lf 9298113862040845713436) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027448465) (lf 7231871351402665394188) (lf 14027448465) (lf 14027448465)) (node (lf 13872528070710259286072) (lf 1126015363751493682) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 918823944382414872))))))
set_option maxRecDepth 524288 in
private def p25549 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x116c573472d87e614f4236872c940f1a0433f89191d75275e0aa82ed0d93130c3648ee88db7058c36d49cd82ae0a5c23880d11dea180a4d5c5b10a7105d60ba801515391ebe3d78a0713e603ac4e647af8f5e29140738abc92d71a0433f85b30c5d1b5601180028d2b1a5436a49558a7e0a5449dce850b3d1ebe07480e514b51c5615f81be8d1b1a3449d804512a91a36020804313ad04e61aa8efd0a4a0d8433f86850272282409880071df104e6340867f0d0a2bbc26181390d1a19d43d782ed0c7d04e633f868502aa1a0c57686b5027226ac238829701a504e633f86830d0a2bb409c82950e2a29f209cc67f0d0a04e4571867f0d0a19d43cc868315da118c77d8f090c051c5633f868512263c3a09cc67f0d0a1c543408aef05da05543418aed0cea02f405f8a5d08d20a2c187834301ae19fc34286cd02aa3bf43418aed0a5e0d841af8f0d1e2225ac015808f1e16155c02d8b33160a042409c4f118d0a19fc489823d14fa3c3e01280029e1b1a1433f802d006225ac11e8a7c9e1700ac0168a6e9e13009c0128a6e8d8f055c3634f078d061a0421a85b50b953c161a180d30e2e1ade3ce86b69e071c5c1a14eb19d620d0a780c15701aa020477fc6b70f3a1a8a77ec0051df71a1433f8ef99226000a385c7bd0e153a7674e81169def0a5c2ff80d51deb1e84779c76d0d713bc611a859e9ddf0a0c2f84ee985da0462764c425000e1a0c3408ee8959b1a14340856894df1a1433f8a6f0a7a3b22537c6850cfe29bc5664eed9dd61d8a352c5150d6e1e743b346918d221a92775c7bd0d953ba62e5853700053b9e009837a8d8f035436381188f231e9c3c84ee5857a3942771c1a102f53b862098e619cc2095a76fc16700053b5e06b80c69dab14dc2e6438187020daa764c54314f905ee0b1817a94df14fc5374ec7815e172a761c2830be90e561ca83769d0f0db4550cec902dd2a7e34a86a8953b1a0c340852b0a4a17342e985b5088d09ce1398e86952f09d42344a918e420db2530c7710a691b1e36387b10d69278e3488788934f1a1434185510062153a396c603071a1b9e3cf878b0e591a4e34a86e68d1f0204351868f0d6e034a234c67f0d062a8434286810a5614942b38ec70d2611a42368471153a2a5c4d3836f01ae111a349cec30cfe1a0c5508685153e1a0455186750d2629844f146939daa0244761867f0d062a8433a8ed70c061e643d0868d0d261ebc35c8a91134e3b760ab80d49db709041fb859e95231a0433f8aa30cea02a40538a9d152212ec76cc2e70c7d3b5e14b8291134e029c5484ed58d0a1a042b385690cfe14941b083551daa278c02981309dab3b0c33f868315421a1454f8681154619d4530c4c305da18fc76987af06760a5414b868d14c2269c3c2859f00620fcc54b4ed385da130c301863f1da31e64767c7b10f5d3b363c3868f0dca067a765c6830d0a1542343c5350d0e1dc2764c6df0e471d843914ec78cfe22ec762c5b50a713b0e33f8685153e1a0c550853d152e14fc7618a608d771a5435d4ec3917600a601480029d8301440014ebf86d21c8629a87211d7b1e943b84ebb800e000a75cc0d701851b2636486930f6e18fa75bc355069a39241694eb38b763aca75ac14301fd3ace340867f0c5a12a472449d58cfe13f429942eb85d60b8416e89d485d7274417589f09d633a7c38b4e998a2a3a642164ead8a2a3ab43294eaf8a2a3a2c756ce970ec53aa60ae84cb1d511eee3dd87bd0f593aae0ae82f306320d8a716c357068e38b2754c4f10a653a9e1fd84f11d4e14cc1ce847b06f53a9e26284c706f53a9638a83429d4716dc2f749ad8cee19ec4d64ea18d2a1dba74fc68f0f353a7628a86c70f621d92378c7b10de13a6e0ae84d300a604ba74cc7650e971ec43a5476b8d261dac28a47398eda1ce274bc7bd0f751c1e3d887069d2b03cc3a1c7430d7f1e4c35f417384960bdc0b981f28e131e743844e938b6e14e2748c2f704960d8a747c319059d1bae3c186ea8caf19dc27286568e1b1ef43864e8d8cee13a432b4e8b8cee195a744c7b10d8d3a1e33e859d1d0b0d0c3c4878b0e313a0e3a18e818f261ea23a8c7bd0ea11cee3de873a94d309ac0be47738ee614d2533c52f06c20d7c027808e94c71a143418a6914c614f45334e438b72390a345c68b0ddd1ba600580028db7004400146898dd205b434486da8dc31a2c3704e7f82ce39f62d985389cf70e9c1b64e798d0a1a0473246878d0e1b5c0b84e77882a39d61b68e739c8e1cfa734c6850d0239a2355c7a50d5503c608480f09ce3096473084149cdf1d843a34e6b9cd614d2736c535082a39ae3bb87458f061d12734c1e10ad139262d98e489ccf0ae47284e658772159a724c6810cfe3922731c41704b639863a387610e05397e0ca816e9c9318bc7248e5d82ce14e2728c5351ca2096a58bc01700362c5a72dc7770a6939660b886fd1caf1e9436b4e559ca214d2729c53504b239463bb8e4f8f061c02726ce37037d392e2ed8ade9c930d541a682ce9c8f1e943904e458572096a721c6830cfe390622b85ee809304240244e3f800a000a393c7a70e4d38d629a8e35038138f63c986e89c771a2471cc7750a6938de29a8e358dd238ce3c987749c631a1433f82130b1d38be0fd855b038138b60b28167044138ae1f9823f0a821672714c1890369) (q (ReplayFast.packedGroup 6 0x2ac41f0821115162ba40c6800301820084038496982ce084403a818d0042000a3d5caa9149e059c297851d0f562a645df8969039208441f083a100060dc4561864f089a29bc58c8189079611a24b4caa90f562a645df852b0a3a116c3098a4f02ce14bc1aa834d05a62ba41f08003074a0e84524837101f6032c561867f0c9e11345378b1903120f2c4b48a8c95332aa43d5852b0a3a116c52781670a5e2c440e4821107c22c7c33f852f0a562b6c1e58b1b15322cf673c839a962314ac28e845b0c26293c2978355069a0ab41698ae907c20e942448b11163f193c5614b118ab219fc56d83cb15de2c62574c1670422050c5a380028f5714ac28e845b152e0d7c1ad8b83170e3af432787ab1cd206d2561c019163d2aa6295851d08b6184c54b8a4f02ce2e145e08aa9158607241088add80322c72561ca4f174e059c297851d06aa0d3415682d3158609bc731848900060e941f082111c752b0e527852f0a3a2a2c1f083a501f6032a545c16704220642225c5350ef239443b0844b15152a5e54b8a9b82ce26aa2f5c0c30bd60312365c6810cfe1b2a54bca4f02fe2a6c7598a96953714ac28e845b149e05fc0b3835f06b60d3454d82851586072453c8228958705fc5278e49152d2b060a180fd018a02940014aa586e2000a54dc17f149e3adc1668a9780362a5a53bc019162129ce24482ad1cc514967218b7717022cf45c186830d0214bc29585250a3a0d541a682d3171612b415e848f07462ba455c853d154a0e6c1b785b10b95293e718867f0d0a163c10c8a73002e3a0a4b4ca4f00be25a2536c025018511a6341867f14da392c2344a6d8bae177454d4a4986c214bc1af8005011d259653d8a6f0d061a044b28a770a7e185c53647578e7a1e2c3ab4965949201844b24a6b8d0a29ac56185430a7e2b02561c6850d062b742a08ac29563129c1d24a8f894a18b23cac7830f292a36341867f151e175c5464a6594f629bc2bb8a6494ff29fc56d4aa99cd62f3a1b8c52f0a560dc41cd4a6b8d0a1a0c5354a778d062aa45314a6594f61a0c3408a770c2e299429f8ab0978b2ef45e28bd49d7b3af45c34bbf976e2f2c2268bbe9d7b2df42268b809d0700645be4bc5889a2f12735cbb9089a2f0271dc143168f0314599c01f00e12cbe29a8ebd0dad2ba6342868102722ba430b8ab6958b122420b4a7794ee15045624b178f261e02582c5590c9e2baa578c64f0c412bae3108e3b0f512b961568e5095c73b945a340a5800a0d84292835501492b3e2478aea955314fc5544a97869a0d6c1428bb9177a2eec5be8a9717412b2607d8076957f15e456e4a898d0a19fc5718a88954f07440df4a998d0619fc09c8ae50a7a2b2253fca990bb22b6253dca6f0d0a1a0c53d861714c62afc2a18aa694f71a14341868114f529be341867f027229bc53f8541159d2bbe3108e83082d2a5e3278a9694f3050c06547ab8d0619fc09c8ae50a7e29e2098c1430209029605281308ddf1bbc31087110f552bb62268aeb9cd6105a573c76115171d1c20b4a758aba38d2539cb17162129ae5398a750a7a29aa53fc6830cfe29bc53f45838c9e160a543c6850d062a34545853d150d2b8e56d857915ad2b2e0a180768eff1e9c3bf477b8ef614d253dcaeb14f6150c565444b8c3a186c2254ae1857e393256ac38906d12b460308063144d03560aa80950526035255ec5bf0a7102b605682fd14112a8e33e823f0a82167a54ec52d0a420be40984a81849a023a53ec4f30ce5297e00280070255297620084c70a65167633e859c941710240474a0982ba04c2503c2ed0c790e560058394935f11d427b83fb0a65269e2a38549006d1e6e1b383ed075d1cc628a8eed0281034623280d082330554174803f02311cb633c84bb0c7d1ca62da843708411b2e2db862e8d7308440e446a98d521c7c39846a7812a12f4363468f8f1a19d63b686a68bfb09041fb807c8897112c29d86810cfe1a0c57886850cea17f435c89af052e11c4301879b0f3a1e1c347853b02721a0433f86751db625b235cc9a708951a3e01785508bfb1a0c22586850a9d112e1aa8a070a4a0d8422581310d0219fc48c8e3e8897112c33f86810d062bc409c852f0a5617f429e839b15a117f6340867f0d062bc42fe8471052e297450545fd889614bc295839b0cfe1a043418af1027219d456883f30a7a11b42fe8a81047e0a54301879b0f3a1e1c2cf45fd8cfe1a044d789191e1d112e33f868114160554503868315e204e433a83651e0e17f456883f30a7a11b45998bbf0e5a0e34197833b05160a5414b87290e5e1cac5518a81135e1ef43b6879d00561b2c3d086a312da02fc05d85fb01022b9c52f8109089604f22fec67f0d02282c340867f0d062bc42fe8295052e2a0401889ae8bfb3c1c50386810cfe1a0c57881390cea17f44d7847114fa14fc540802f12da09041fb86b90bfe1a3c56a836f15c202545978a0916591a3e0aa80410d1d1ae609c83f704821a0433f868315e211c40aa879b0f421e743b686a30d72020406a8041012a2b541b78ae094fb1a0433f868315e217f44d7847114bb055433a86030f421db435c80d28bfb3c1c0aa86810cfe1a0c57881390cea00b4018896d150209041fb853f177e2edc5048bcb0bfa16c43cd85cb0f3a0dbc3518ad500820202504c6810cfe14ac28e85d5089a) (ReplayFast.packedGroup 6 0x282e13a852a940f1b4c1a149cd8e7a1c6a4b5c28512d30a74062495581ae00e23dec26f0326063a3d8c15f02b603123bac7750a691ea60d0818e8f4f06840bc42cb858e0b2a3d2c5b30c6a18cc330864506c50b2e16583628f3b121405b46238c4614e23cdc4d5060228223c9c7990f173b3c31e4789834205da3c1c1a1031906f671c8e3d037a07d45308e57031a064c0b646898322063c0fa81930d111e0671e877d84de07040fa81908d131a240de477988521dc23bbc16d037a064c0fa818c8eeb39bc20947719cea104a3b7c1631cf91db62cd89e30e351da611f89548d93055436447678cf23b4a3b2c67b1ded1a9e23586a681ab11ac06a47638cf62732068c15701a11d8625c879a8ebb19e4503475b8cf63b623acc67d1de11c7e1508e908c0719ec30146018cf618022fdc67b0bf5045e0aa8116822b055408a411382aa044a329c6770ca5195633b865480f3056403c407b82b201ea2ffc67b0bfd18ee33c863a81030564040407d82b201f22ccc67d0b31167e33e859e819f055c06740d382ae034a31fc6790c7d18e633c86388c7b19e431e459b8cfa166a37cc71f0df11cbe3b687588e231db439746d38eda1b4a382c7110e091ac638886b08d871d8436146af8ec21aba34ec7610d391cf63c5873c8e6f1e2c39b46fb8f161bea37ac78b0de91d563ce87548e9b1e743a6472b8f3a1caa3a3c7b10eb91cce3d88732803b1ef400e472d8f7a1d6a360c7830d811ab63c186ac8d331e4c34c471d8f4e1df229ac7790a6914563b785148e371da428a47198ece145238bc7650a291c4e3b1851486871c6c1a146978e320d0a00ec697003904ee0a9813a827b054c09e413f82a604fa03fc15900fd05060a981408e030fcc55140ad82ba297a028c051015919fe33f8a7c8dd7058454046e582c2282a00ac01506f10b9e173872c8023004453445fd82b217f236bc67d1db51b2e0048ee2825b0574096408f82c2023a095c15d025504a60ae8128825f057409745af8d0a16ba341c67d1c5506360b2818c831f05940c7419182ca06420c5c165031519ce33f86728c231a0c308417982c605e20bbc16302ed05f60b1817c829f056c0a741c782ce071a0e2c167038919c633f86708cdf19fc337466d8cfe19b2335c67f0cd51ae617e8e9a8c4306741a187170beb1e7437245eb84b614940df458386861454750871c8afb1c4c1a1452f86861c7c38e452b84b60704292c6eb0e0114760a1807286e3020c02b4361837a060c0b6422b8a6a38cc3c04225844a0d24115435b8ab2160a09cc3f70a2a1da43c587891db5029605281670d0a1a0c76580290a9d029609c8eb3149e02945dc8bbd0ab204e4341867f0a5e14741ad83e106c216e45d085f104de2ac45714361814a0d6c28e852f149e0f845dc8bbd0ab22edc0b3852b1776193c7348b6707420e941dc8489073629bc29a81930eea1dc43c987a50f521b5c310816d055a072c0e3435b952e02945be8167042206340c981c50396293c5dc8bbd0ab239a45b3834d965e05b209cca97014a2df4341867f06b604e42db8eee82730d6c05285250a3a14bc52783e117422ee45db8a9716fa0d84295834d1776116c1d283710956053c09c85350eee1e0c380857d055a25aa2bec25b04de032a09cc57d0ae604e21adc0a51766293c5dc8bbd0ab214d43bc87610e8e149428e852f07c20e841d283b909122eac1ad84148a4b2a5c0528b7d02ce08440c68193151609bc5d08469038a0ab40e5825b0e021e0c36e8e6902da2d9a1adc4291d922cb2052c6830cfe0d6c05285b91c8111a60b386b8814b0d6c54b86830d0219fc05285b70d9618b42f885ef055a1224137844905062ddc7318b80814b029429284690892299428e852f149e0f842ac83a5091214d43bc87610e8e006420b8b1888d311a41ad86830cfe3b0a292ca4f014a2b72234c0a5152e29da0e4c167039102961ad84690149112e56483a4814b0d6c54b8a4f02ce2e142928b8b16ee2e042ac8143000617d4224844b0bd6029429a80ff0ef21224573444b8d0619fc2f8826f089517d60b386830cfe17d4560826f15c911a61418a8a86b71a0433f846906b616ec547435b88d20d6c54b816706aa0d345c58a4905a607241088a6488d3293c538896906b629ac73f846886e30e840b38aa506e111a62348bd092d329c44b48a6a94e314ac28e845b149e14bc1f08a6b1cfe059c10881c906aa0d3457482d294d70d6c54b81671cfa2e2a234cb21079611a2533c5bb1cb90dc61b886850d0629ac533818915122a1c2eb8abe94cb006459047ab80160e6a234c52b0a3a116c342868317aa2f345e2837115b22a2456b853f031229c21b8c4690d0619fc53f435b949e059c33f83610a5e14ac28e8355069a184c3d5837106b6292416981c904220f840a783a507420ee41cd85390836032c0c48a65174a2f2c5a68b1b0c9e0af41e58ab294cf1a0c33f813915be14f4563435b952e14bc295835f06b62e0c5c3864f1cd206d459e8a6e94c7059c0f281c686e31eac3098a97149e059c297851d06aa0d345c28a4905a6072410883e1074a0dc44b2c41b0a710dc654b8a4f170a1eac5e381670c260d541a68a4905a6072410881c70a3a14bc1f083a114ce0d840a78b1d174e2d4415e80cb000606241b88a6314f629ac2a089649493293c0b3852f0a3a))) (q (ReplayFast.packedGroup 6 0xa4c11e83431e3219d47af465182b6057407288451ed61ebc0b0894f07ee0b7c296835902a217143088f5514b218c429d8bd30c7a1ed43db89e30ed6194477c4f6b8a3e0d2c2f38f429ed3147c1a58f678ce619c42db86329ecb18f452c4f6387ea3d8676e8f5f8212020278cc23d1e313d762e389fc9eb7151c01d47198e323d663aa844e9eaf05840ad8945048228fa4f7c15b02ba290407389ee93e3056c0ae89f092f3056c0ae815f12f2039c4c84a578bfa042476e4a039406039452b4f5581ca130c52c499d82b605740af899d01ca26027a9c07f0d221a5a7a8c57d0e1609da7a7c2891e9b281c0a04f4b82b6057430e86171409290e0ad815d0c2a27c64f88a42941707ec505416d83a205b2023c15502b2011a7a4c4cf060202a45044f4781ee3d16265812e9e8739f43374a6994d2023a7a0c0531d9110fe21c843f06c53cfe1dc83a29e7b08640e44f3b85ee09b279cc2ff048607ca79bc5b70c693a56787848f1d293cd61d183f907493cce1d98b7c9e6316cc32086329e5f16d45a44f2d8a0219ba724c55b0a692f161308a4f82e209640e582ad038d16ee1fc85bb178a16ec5278e4908413cae21484149e532f54793c4f107453c961568e709e4719642c64f2188920312577c55915dd3c7e0ad815f0506030a78ecf1d17611eae29681610a62057c01987ab00753c762538b449cb3396412c4f1b84c20962362c6050b99045608a813d1dd61b1278ccedd0d6e3c0a78bc3c900e53c5604a809315413c4e13780c29db70ffc76d4f1185420a640c74f0f891e105a786c1431e1704c4784c0fd1e0f132c5044eff806600e420486ea9dfb0a640bd4efb807200cc23a840906c53be612083f70b393bde19385010b0e19ca778c29708e2034c77f807e9ddf017c189814083df0a5c2ff41ed891e10520f4c1ef03d20b5a0f3c1e703da0b5a739c4131ce60daa776cecf0dc53ba675f85af081600da772c3dd07412c6613f81908347068400481a302f61e9c0c78321053202920efc00903be00cc3728b189dc70cac280814e8f531e2414c87a883bf0a740c7400f83be07140e38bcb001d3b6e123806d011d3b66194831f03913b2e190831903913b0e1948ae29d5713bc7554b6789f62b5a007c00f03be2d9c7618ecb02f93b4e5a3863c9d970bbc12282d69d93134c5044ec383be003c5b382a102f93afe20385ae9d7b00240d0817905ee05ea3c4c0090f113ade27e867095c713f45714eb3854e030a753c4f109ee108a234cea708d13ab62528a4e8cff072417881c48bdb17b433f4eab88ea29722f1cadf0bc614e2162c1e3058a071a006c1e514c6016402b82f301f200340964ea983923a9e0c681c506320a6c74d4ea18426072274ec4ff0a02165274dc24b05e20b5a748c16102be00240d080329d0705840ad8e79842201c2735c011088d39a673984149cab0b4407e4e538a5a0584293815f0066002c00384469c970ff42c482490b5d39262398e4389ee0d8a596c55d1659390632c85ee9c7712941d14e3388ee1842378c4570b72107a08bc4c31d9e3a24378863d022e0afc0eb4e31852217fa11dc23b0b3538ae27c83250bda19ba5eac3b907412f4623a8483018d2f3e003800514112f36091800d01612f2e0e2831b038d2f1e2d08590978b131c2668420953316842b540a5814a2a623d2c0a50f490b2e05282ca94bb029452e49af814a26ba5e0c0a51d4d2efe0528ea88e3f029438f4533814a3aaa1b1c0a50a650b5e052836285ab0b541a282d6974f001406e8ba6977b16bc1248bbb83ba0712502ca0514b127c607389f097730aec53a4bb78576394a550caa106d52ece27683171d592eae18b8654955b16dc72e4a1993ee292c0728aac936726cc51180e914312e9e0418034974b0b340e34ba1852e11c43008b8b8b3a2e1e4f1879e83830afc0e04a05957603945024371800a0dc2354c6a907152e1672b816e9707393c12b4aef8c9e2bba5c0c1ff1c692df625383a2948b18545224b77889a1dd25b3c1df001e05e25a8c01306ed2c6600481a100711e9e00487a6959b055417480451d391bbe119813f00fe1a44368468582ca14e2340c1651d7508ae115835a86bf2c642cd43558ab214d20bac6ef03810296342868106be0d545668b510ace14dc1df80a503e61b6c0ba800296a31a043428567077e2b341af8355169239740f94b4d83ca07125a5c8950aee223a5a4c1630a712d1e7678716967b1b5c34785fc965f1c841b54b2d85763942590ce5504ad2c7e16681c8963b1e3477980d29637002c76f41bd83a206f258cc9e30f852c461df83a095d31cf43e1434d83a20d32573c2bb0bd52b961c48ebe95c7162c3394adf853e184256ece3f011d2b6e095812f05f202da56cc4d105e604ba56bc327029d2b261908ac7853a0a12561c14b00ed2b060bc817b039609742924a0b8572282a55fc26f031d2aa600d8df6954b0c7416744a98952293a551c01b1bdd2a6617b824306c52a5e5a58b4906c52a3e2d985c90c652a360d7800902f12a2613a8256950f116c0624a818036384a53fc0c308f2116a53ec0d7016d068e0d1818c94f7164412a807494ef0a140614a718bf2172a537c01918a129ae319862f064a19fa534c005007114960df852504b1299600c8c4a94bf002c1bd4a4f8b76108a0d5c1ab04f2063a524c1ad0319) (q (ReplayFast.packedGroup 6 0x17a44b3865113bd043e0b0815b0202042c072894f02a21dac1fb865313be17544b3410d82c2056c080810b01ca253c16f899d02a21a5c2978ea506861bd439b89e30f723a24779846f021e2f4c08881170b06043476e41178202042c072815b142e291c0b0894f05be14c41ae8503022e166c4ef854b0b5e04644b0863d148a16142c38ad1149904660b0815b0202042c072894f05be26740ae85610abe26cc525803f03b2046478a83ae822f016c0ad81010216039428f85310ae20f341f08a4c8223054408582df1d4a043c29787b90d2e278c348816102b60404072894f0a3e05741a5811100fa140c01f8041136628642b2856312c2277c31e85eb0c2629142b88670821f05840ad8101021603944a782df02ba0fc41fb8a1913be157c2b18961136600fc08b410b82020d640b0815b02a20574298835d0696057c4638a3d13522574085810f05ca257c33d84711e6225643d7831709da04dc55b83350a7616bc2b88767155e392c54289ab0466017c34b8f4f0df61db4101817f05091d9e0a8810102b628f40b0895d02be26a4172895f0cf611c4087810b02ba231c79889590f5e0c5c09b8ab709da0fac030811104722a0c2b0896109861dac3db863e82231a5c2c18691022201f2364c4c30c7d0cd633d87670c062aec3d185610a5e08e454142e582023d8c087810b02c225740af89a902b628f4463815102ba3cc44ac87af0cee0b9455b8241026e14bc284846b0f722ad431f85c315750b96463896c821f042c0b0895d02be26a40ad8a3d118e04040a8815d067e0a2414b828f0eda257c5498f6b0f5e13b42e285c712c22ad4261846b012a18fc36487b7007e01043b58a8314320fdc2b18ab68217040419a833705d2043c172810b05da2a0c5498abb0ac22adc0b0895d07ee057c4d48f0108d611c455a85c712bd280631f83f1168d24ee12083f7127527f60ae8161127227ac08082390482274c2b089de936f12d431c49638abe290a3a7c3f100821c5c39983ac816b056c0ae81011e6226dc04b80e7096e25e40af85c30b8a02d451d8a2908d60254147874e812f04044db89791e62056c0ae815f103625643d789630b86171405a89e913b612c4235828f012e1d3e59a848f08561d3c35d8edc92c7056c0ae89bb062e13840b089370a5a0d640af89f1148612d431c87ad0f6a3a5c4f186530baa184429d86d712c627b24dbcf31020214b41ac816102b605740af80e901d624d440889590f5e187426f830b136e272c170863b0f5a1ed474b89e30ca61754308853b0dae258c4e349b782b6057c0ae896f0b86171405a89c3136e025c59a470782b605740808f31104e25643d789c5061226740a882b11e960af42e185c513fa277414780971d4a1c1c13149df82b6057450080e514a925b64d589678a5a0d64308816102be258e2a48f5a92b3147c1a5895892bf04044af8ab892c304040ad815d1409257e0ad815d14051db6080815b02ba2a5451980e713bd040679881008d0f0744343468d8a5a147c0ad815f150d044e31986310b6e2b8a080c15b02ba0404089876d1675044e0ad815d0202044c59f868d12b707d40e4468d82b605740808113167e3a840ad815d02022d3c4ad815b02ba04043468b5304562d524adc3c907491db60ad815d0202058400b8b0b1e2e056c0ae810102262cfc5aa868d16a63cf45a781c903ea08ae2ac822a8d1b056c0ae810102262a6c59f45b98b72115c211411382b605740808b550eda1a3428f834b022625664d5866e8d1b2564346888092b305840ad8165167601c40fc8b0a92af16842c7495387ba0e923b6c15b02ba04045aa815b02ba04045a082bb03ea29d22f5c2410b35044e0ad815d0202044c5a045e184820fdc3b645bf8c9e1782089c15b02ba04045aa8113057615747264115877e0e8a089c15b02ba04045aa82bb022616fc08a83bf15f104560ae8115007e206c29c45bf839605840ae805915f2010c01f89e4822b056c0ae81010a6e16d45a082bb022a0e8c0e5834b06a60d641ae8a970a5a057429383bf07722be45a181d1007e2ce40088e6b164610a44f44115857615740ad815f1e2617aa089c15b02ba04045aa896702262d040b0815b02ba057c15d8945124e24dc4b1895709c212dc18b809305ca0452089c35302b605740808b5502c2259c4b085bf036e2bd40a8835d02be17245a082bb128a254c493893712b613842b28561096e11ac04a895912be2c8c1f7826b0e2e07cc744803d0225259e0ad815d02022d540b0895d0d1b0aec5a045bf8396056c0ae810102c216fc59c81d112da2be22dfc15b02ba04045aa816103963db457c85bf12b20114346861d126d25664ac861d12cd16fe0ad815d0202058c0088b2302c225841ac835306ba0d2c1dc8b43169216fc2da8b41152e0aec214895a9edb05740b0896d877e01624b0c9610c3618544b1496192c218744b64f61896a186c2494a5b8c0a153a522ca450c36185c52d4a45948a28f254fc6bb153e3d825d5c515153e01fa52bc4ed17551e4e3c98602826f04dc1fb82410b060d0c0868ef31db904de1208137026a0d0c33a8ef314ad3d8e463815b147a057418b830f0f5e3dac54a446f9de619d42378f629ecb056c14785c714613d7e0ad87b90b863d927a1c51f069617947a14f1982b621140ae8305061628d47b587ae97a7) (ReplayFast.packedGroup 6 0x16403080e902b6057c0ae80eb12de0a5c2388161126a19ec0a882e10c7a14bc3db824104721dac4e389b307e2158c4df409780ba040402c806101d2056c0af815d01d625bc14b847102c224d433d81510c3a137c1858097139612d4170863d0f6e1ee43b5852f07e20fdc11c89bf138e158c4d9409780c20c2c02c805d020203a40ad815f02ba03ac4b7829702c224d433d852d02a214c404b84b3096226fc4e1855f0aca271c4d982dd127614ec29e89bd06de0e6a04bc10100b2018407480eb0126137c02e815b02be05744b7829708e219ec0a885150d76056c0af815d01a625ba049c15d02c2056c49a83f107ee26fc2af89c680c301640ad815d02023cc403080e7107225643d784df02c2251425b805d12f211c433d81510e9e0164080806101ce056c0ae8f31107225643d784df02c2251425b805d12f20a5c238867b1472025c2b189b305d200fc363809314521a9c29c85c11475025e0ad8161128a054451f8f57012d01860ad815d02023cc440d89590f5e01644dd84e102c224dc02e8979052e11c433d815100c2043c4f680d5066e08e44e885630ac2279450089f081ab05740a8897902c224dc0ad89bb09c2043c4f6831702160fc406a896313c9043e12083f7021501860ad815d13760404798881b12b21ebc18b805902c224dc4bc805d0cf6054425a84b30962043c4f889e513d227b42b285c9048227444ed82e300c1043e0ae84b5096627c42af89e48217042c5d540d582c2057449b81510a160fc44f285630abe0bac4f8852f0f7218f205ac53f0dad025e1fb8a9f0a29017606a805902020174073815b01d2290441c84b702ba14c41ae8f3112b202d43d789f109be290c176863f0f5a3a5c04b83311eae19542a485710b5d025e02e810100b203a4073815b148202d44f882ed096e18fc3da89e30f5a3a5c0ae8f31107225643d78a4309be03540b089450a5a0d64087832f0ca61754308853b0a92025c2cf8a3e821f0174080805901d2039c0ad8a41016a27c417684b70c7e1ee43db815d1e6220e44ac87af0cee03540a8852f021e0c443b6410f82b6057c4c8883902c22514296846f146e15342f140d580b2040402e80e702b603a4520815f132220e425b815d141e3cc44ac80b50f5e27c452182ed0c7e1ecc35b80d51476171c5148093166a1ca4729409787ee0fd451f8547146d017602c8101012e056c0ae89ef01d6272202cc1010a5a0d640b0815d00b2209c4f5893900ba08f412089cf13be043c4af854913561842087c05900ba057419d815f130211c4069805900ba27f44b0815d02c224e411c89d3020227ac12089df0ac627dc25f83370d6a3b3c087863c821704d435280d280c311c414b8f0480bb05740b080591272056c4e2805d02ba01644f5810102b62714184815f1302209c0a880610c260ac44ac87af0cee13b4383811680c305740b080591272042c03f867502be26040308ef112bd0186030815d00b227ac0ad89c50612054409b81d906860b6c08841d982ba0164413810102b619dc57b86230f5d04de0af815d00b2260414781118b8a2772030c10b02ba01640b0893900c201fc087815d00b227ac4b082e10d420436767863a80c3056c0ae8059138a058449c851f0a62016c03089fb07c201640ae815b138a058449c806113f6017c4ec8101021a1ebc087810b13d615c42c48a5706be277a086c15d02b601644e28161127204444fd810d00be27642c58f68821b01640ae8961021a056c28189eb05c219e44e2830902be260441381511e9e27847b5811792be0a5c7a6411182ba01644b0810d02b6140c4f582e10cf2042c4e2830902be26040b08939104e05440308f4f13c23dac4af82971ea504364b0810d021f184c28f834b02b60574080896100b227ac30b87af0cde209c4d5410d82ba01644f582e10cf2042c0ad89c50612057c4c088270202054431e87b70f7214bc1448297051e27844af89dd1ed61ebc276876b08d63d72085c15d00b227ac0ad89c50612057c4c081611272209c080852d02a2144428583f107ee0fac50c89df13f6158c2af896105d6042c31e87b90a5e0a4c1448297139e27844af85490bc5042e080851f02b605741a586130c2e1ebc2c2867080b304040ad810b133a03940878111021a0cbc15b8f1912be11c402c89611eaa1d743d986b701a50166080810b01ca043c088810d1e32257c0ad815d06161ebc1838a27060a28d415a8161129e0b7c02c89df07ee045c4d985651496010426081370f1a1ce41d6413782c2056c4a783f70a3e0d741a5859f0bd614fc2b88a17023319c43398189155a088a08bc3f7007e075c37b8675010101660ad8161129e147c0ae834b0abe161c2b08a4b00b219c43398041155a2bea088c16102b6040408580e5129e057433e867913be29642af8561149601640208af2821f05840ad8101021603944a7851f02ba0d2c11c8233048226cc51389df0ac2043c2c38f66821f05840ad8101021603944a7824113be057411c89b30ac6292c020856112c218c45228b0714c62e6c15c8ba8821b056c080810b01ca211416f899d02a20574086850908ca11ac2388a5314a2257c7a18f650f5e14bc7af85c31e9504360ad810102160394422899d02ba04341448297051e28d44af8a311ed61ebc2e289611eaa3d2c3ae87b70f5a3a5c08784e514a6)))) (q (q (ReplayFast.packedGroup 6 0x19fc56182d294770f744f54a398aba188a51bc5b10c0a172a1c0ca610eea391c1c04a35946a38742ad8dd8946b15742ac8dd49467006c6784a31889a3c3a513cdb10ab236d250ccda70ab2368a50bc6410acd283e0f182c3038d05d63278174941716842a949d38c82274a502c9791ab1280e14d828494030cac33949d38ba2173426f89d293fb00e401a8251036927ee0f283bf0ad527de2ac8af093e3192c2e949c38ab2270a2c0c5970b011d0e3a180f0937719044dd8f3093d710a41d083a5074e12244f549ef8c8217424f6c55b141527ae73a8f2a93d309844e4c9c90ef527966cd85591b2d26fe2d889be8f030aec71c8781165924ee49d825693c327846f085591bb927862ae855b1c41277e264856693bb11c417249db874e15aa293c75108a10eb61a5852706a60b4c1d649d9877a125c1d149d388fa111a4e8ceb10bfd273e27c8670939710a419a49c98dc21c1452749bf8c0a26fc2e684cf088d160e2c1877c938f123c15f8b04938b037401c495f92be17ba4e1ce5b0f2a16fa353ce910d4d084e10982b093833a2c0a086958d2a1f1a4dfc6050b9d1e0e30285ee8c87173c2e68643088d1a9e75e878303421e9c0c7817b04860c8435349bd857634624ddc62d063e19ca4dcc2a51c6526d600b8c309367005c63f49b18652162c75b41a984f206a2373c08b05ad0f1e30086e707150f0e1e183c68247048c16b49a9895604523dec2610f79267625583a284f7081413d49798ab6188a13dc20f04f525b615c8e2e92cf0c84110433586da0cd420a4963857a37624afc5f3064a3ada3dec77b16421b843de47af8f5e1dea395c29712bd0e361c6872b0e6925861c48429165d026e0aa81570135016602c895f9dea034a3dec7bd0ef9257600c8c5492b7006c6a449598cb218d249dc6ab0df924e6094893785e61ee617e81c68d2700cc372803888973cf410c83dd08951a0e0e88e58833b1a0c0ce86930f1d1ede36187028f5f1b843be47a589560e923d1c01b1a991df6130816e8edb0a6413647698032006c62f45098dc214223b3c07709ea12b2315c3dd1e7a08641d2862b0b291d9600d8d448ebb0af474a46fb8df60e8a234c21108d22a2a3a7c283031d1c1e12382d68df70e9c56a46f988e6111a37bc19315410f1e1e383628d8f035c76b8b670185046e08d80b28d77093c12a80568d6b0e941d084ef098e12b2353cf1105ad1a961d084f109591a5e17b82ef038d19462ad877a8c7f0c6416b45eb863217aa31dc2f30259188e15c86218ef63944345877c8c3b0e9479a8e428bdb09e4759818e8bd70c6c0c8427b84f60b5a2f1c6590c5909ee13d81a98352063a2f0c1ad031d17060af815d016116ee137818a8b3705bc2c1cb830db91536194867083e307c40f582d68a2b1b84382816f03262afc12b4511860a1882284c705178913860fd8c72875f12241d744df898a13341d144b788a6107a237c46f18a512d62528e3b0b760e92237c01b189511ae1c48b2e879b0ab44ad43af9cf60e8a1d6c4ad00850d7e124822086bb0e841d283a7091239da19dce6d066f2a4419ac489074e0e8a09cc67d02710cbe0a98bb2865b130456641758aba05d2175c67b0ed1042e0ac810a83bf06840ef42e980861e92172c1570ec9045e1fc811685c30a6c77e42b787723ca215ac20f03190ac6754819080b311c402c4013802611141bc41ef88e207ba11cc3250bd9080e2db8e4083b3130c3ae405d863e01720ebc2fd1e81068e1958f2c826f3a440d1405189a20142008c163002104d61ff808e823316842a8411787f60dda088c4b90759043e1418190820311b429e860081ab090c11040b5848a0c840c48220812f0d5c1a8826c8127034c13b870b0d6501861fd83a080bb18ac279867080b30a5c30040438a3e056c0ae834b0202016403080e901d6025c3d7805d0086140c28284dd1382024c4e582e10c7a1ed44f18f6702ba05840ad89350ae216142f589c68127056c0ae8101012e1ebc02c806101d603a4408862312b101760ad815d01d203ac408861312b1010e0ad815d0202025c3d7805d00b20184074815f01d625bc2388161126a19ec28f8151069603541968307136a044402189cb0c7a1edc3b583f707d6271c4e08587022619c2021c05d0cf6040402c806101d203ac0ad815f02ba25bc23880d5065a025c3d7830513720c1c4da8111022e1be415a833102c224d428f815106ba0d2c049871b13c6043c4df8043136615844e385e1016a15c408c89b08087010c0eb410f8126056c0ae855f0aca043c4e3411182b6057440884b50962272c55e89c2821f05740b0815b126a0d741a580b50b3626c42b88189038e088a06ac15b02ba040404b87af00ba016403080e902be03ac4b784711022058449a867b0a3e0d2c06a878f022226cc16e8239022e142c25a84b3139626fc2af89c7021e166a08bc7b902b605440ae85150c7a024c4e5411182ba05840ad893502a2044428a83f107ee26fc2b189c68223056c0ae811081ab0174080805900c203a40ad815f02ba03ac4b7829702c224d433d8151021626cc06a8111896a12cc4e58565137d0356080815d02b6016403080eb02a2017433d80e902c224d40af896f052e042c4d980970f5e11c4408851f069603544e58561138e1784087c5710c4619c2085c2dd047214ba06ac05d0202) (q (ReplayFast.packedGroup 6 0x1e7415a84c706c6100c2b442b5800205941bd82b51b1e10a4439479d95ce18521e2c0b90c2a059429b80010ba202dc44f87f70992332c21480951b1e205c1bd8301078a28223bcc5370ef2173c14f80c68ef30a6406346dd8a6e058c36e85cb0ef2173c17d826d05320a8c06381650a6e1b742e7877902c6172c17d826d05420a8c28c852116e2000477d47798a6e12dc28c852101721854244816516e2058c6a080011b261de42248479082e1cfc72b816f03263bea3bcc0010a6e186413386dd0b96146429086150ef217bc31284ad01b202cc07b80c48ef3059406c87788dbb059431bc4770c0e183a30cc79d0b9d02e60b28d8d02c63504000825d04c2332c05c86dd087a1e7205cc8e702ca058c6a08d8d04c2332c12e861516e2000430c8a5d07420fec1b18bbf09be02e230cc1650c2a18645b888e7092e0d8c1d98637074118664738165119a363c30c8d9b02c635046c682611996097430a8b710a6e343416a82bd117a23f42e888c309920d9c1b183b3117d23f626284370959239e0b286191b3618546c684ef09e2239c2508d0d05aa364415e88c5117a0df446048e78c2a05940b18d41119a363c6c68261199612241c388e7084a10dc1b58e691b25239e0b281631a8236341308ccb04ba000453e48cd82ca36340b18d4104c2332c000844507720dea30cc16502c635046c682611996097429b89ef0c2a12240b28b71084a13142228437087a363c6c98e77074e19042b3835d093e186231bcd9107aa2afa30ac6150745187e15a817089af049426b461987fa0d8a30ac61f0c2a0e9c30c86370c1a233231bc3a51e6a187c0b285370846364c30a8d99077a2dc431b836309fe0f6406580c51b22365c14e844d050a241418c864f11cd18661d28f350c3e059429b84231b2618546cc83bd074e2dc430c88cd0c6e0d8c27f83d9019603146c88d9704de0a74226828513860c64473c6351b35233646688d581ba031a466c6dd02ca363429b816304de095c3818723119a172c2e7829905f609b414280d906460312466c165084a10e44aa46198c32183e30784850ef3031c062872586460a1230cc36315be13fc0654615877a059429b861f16e218542f786071e6a0e941b183db158518561de816516e218dc28c861f0a6e181c2f983250c2a190430c86708dbb05946c681631a8214dc12e82610b9e10f4665461982ca1de230ac615077a059429b861f0846364c5b881631206242c20888f90c3223343928d9b0cb61b741b18607087a17342f9876d85de1db236ec90302ca10041fc88db149623b230cc3bd02ca14dc30f8b7102c60ab43198d9b0dba186430386379e6a27541d24615877a187c0b28b711b1a14dc0b186370c2a0ab4578863311fa366c36e82bd0c2e343448681050346140430c860706c610041fc88d511ce292e1be8d908c3317342e585f305f20a64057826c8c2b18dc1de81650a6e187c2118d93074e2dc452588c50c66231c2088d9b091e185430c88c31a1a233c79a83a5020a068c19589d51d6e161421c847b14b6363c6c88ae51b29292e31b81650e4a366c29b862d063e0ef430f8a4b151e0a1414c829f0b992a3e18f853702c6032c0638501151e17342e582ef054602ac1364a8f82ca2dc424282ab06c6184420084030aa63a6c2b44a4b8c6e05943928d9b0a6e18b41de861f074e2dc432d8a4b0be6181c79a8362949705946c681630a6e09bc13e85e704b617342e5870305de09b42128723088a25561b68d8e8e4b187c30982d50e4a03fc179872985a20c6406547258c260b541de81650a6e2dc418e82d105de0bc42e885cd08fa15a4201814706c51b760b28d8d055a0af40818d0c8c3f0ef422483a702ca2dc46c681631a8214dc57987251b26187c12e82611996004c6c78771084a173c23b861c8c3f05946c683a715e61c946c984490002187c6c7801306f2332c21284130e7e1d2435587050146096408382ad0206343415e80e91b362a3c451461f82ca36341d38af30e4a364c22481631a8225543a4877b082e1ca40b786dd1c9e0964156861f1e62366a3bcc3a507ba2b0a394c165074e2bcc3928d9308921de43948cca92ab2bcc0b283a70e4a364c22481631a821de466586e102de1ca60c9800112a91c960b28d8d02c6350429b800108421ca421284351996363c130836d1d0e1c940c986b114960282579c16516e226bc1d24af1855a14dc0b286370c3618cc6cd4aef86f63aac2104ae789ea0312571c29915a30a8c0634acd8b421632561cd91157f006462d4abd9b9a08046c74abb83f207fc6db4ab983f208046e24ab784ba274a09cc15902710cbe33b832e956b15745734aaf82ca26aa0efc35703bd275e33c89d68e2b157438a41c18aba0702556c4a107492a8610482d6953f0bc41674a978c8218b2234ce8308d12a560b28e7c9527001c76f43358e921c9419a4a8b82ca000a362c5b10d892a1e320856e950b16842a74a8387123802343c55b0d0d29d60f2856e94b3006c6c64a578036350a52ac6410ad1274e2d989d294a7006c6a04a518e062f12527c389089a39ca15ac1cb0add076e75e8e9103421e9c0ed82b48e1b1c34160409d82aa0272526c429070102760ab809c9497033401c42b5856a0b5a523c01918b129162268412948700646354a41802e326a51fc44d15dd28f610c8f3d07ba) (ReplayFast.packedGroup 6 0x2c9c00880af0c7d110e04586e704d20b5a057c0d702ae056404187c91d7500460a88b6f02fa2c9c06b815702aa0564008826905ae005c5898085125202bc48d401182a2035c0088b5b16de055c0a980b70162110c21e86d905ae0c043628b97036a065401c803313121024372814d06c51b6606b815702b21b6412887c90e1700a401a46d98066021431f46af85fa0b5c12586d8802307a4008417d8dfe2d6c04e81510d5e1c0c12b825d03d205f237fc261127602722efc09b172a000400585df1722027435883348dcf2f3437346fd81ea1bde1798e8e813f1c0c357809e8dbb11345c946d9849a00ca31fc0171625026e04d8b8d0c7e2c9c1308f2f16b518fe31f800701ae10dc05b409b84de2e3404d8b270c7e055c06b87f71d7518fe5c6826f04ba18fc593809b9276026a31fc15702aa024406b863f015e1fb42ef463f81ae0a64003815702a61bc400181650e4a1fba30fc2f9141110ce21981988c2b055c0aa815902a625bc00f89348bbf3aec5934597853218fa2bac00701ae3bfa2b9c0b1016e134409744c5898a13cc1b14545842e2a820b7c4df02dd12760028a8a8937278c38744158f7203f21e2c4c707410d7616d835c871f102c2d7438589aa04ba1b5c4d3025d0d76146857c85bf029c096427784aa023a0ccc5b50841065e190824905ad05be239861c81730fe41fe856681430ecc1d0406182ca02846c7819900c202e46c8816f07f60fe41fe819711360e246ca854f0b86159a0cbc19902de0ffc1fe83fb00c205946c880a11b1e109405c81631a8200042e3854f1b2a0e2437b803682df05940cc80a11b1e14a428d8061084a02e430a8b7102c6350400083a1074e29742028e87032600da050c1990a52146c030843506ba116c030843503320004222842502ca363405c86150912364c7388ccb082a1d243828257060a058c6a0873f0d56028c16f80a10512395c5b78b730baa09dc385857d02de36541c783770806296a0b7c19702dd0d7605c81651b1a018421a8d93088a332c30a8489084a10543a4870504ae09bc39f86ab01420ad606680c68333018421280b90c2a12240b28b7101b6066427a82b51b1e111421a8ccb1b26105439f86ab0142033406242b583320ad40b28b710c2a018406d819909e236446c6849b093a366c16a8d0d057a23141c188c0856b059430a84f100c210941ae8d928333185403084c5084a02e4244816516de2dcc5b88d8d02c6350421f83631b1e10f42188ccb1b26364420a8e710e7e1d243558e571c8e1c1405080a302e205bc1b5825705120b7c11b83890a21036e262847309de0d8a030c615091205945b886dd056a112427780611b26105c39f8e5701b60d8c264854481b7185424482b5089205940308d93082e1cfc72b80db09de1b7405c81631a8206640b781930aaa181422d41998c2a122415a844902ca01846c984170e7e395c06d80b916e2058c6a084070331018630a82b509de1b740b28b71092a0d8c1c28eab00c10e160b281631a822dc415a80b91b1a18542538d0d096a366c15e82590dfa395c0b781931c9e1b74277849506c6036c2a98e5b0b4e27920ccc17102de072c0c9856b1d56154a06dc1650c2a06646c9849502ca000429b8b71056a06646c982af1b1e365422480db0db21b7c39387231b220e2456a8385074e0f241d040db82ca2dc436e8615056a13bc0cc8d9302c6350405c8537000205bc0c98efb0de2035c06d86110b9e0b762e582fb04d90abe5778378833305940b18d410c2a0ad42778449017212245b885370002105c39f8e570332173c2e584c905f605bc0c98efb0546035c1364199817205946c6861509120ad422484170e921c1412b8259060a1cfc72b81631a82365436e82af0b8a0f1415586110baa05c40b782dd03310abe18282ad02ca058c6a08d95056a1b7405c8d8d0a6e174415286110baa17943178d9b055e05bc0ccc16516de2dcc0b18d41032e06647a84545817218540b281631a82131c30f42b582ca364415a854502ca363429b841f1b261b7405c861509122dc42ba85971b32113420b87410e921e44382825904ae09bc2b980ca8b2f181451b85ef099218941b183d312bd15d615a85450dba18540b28b71000236542cb8a5d07f60dec1cd42b582ca151415a8537083e364c36e861509122dc400085750dfe29741bd85de8dff059429b841f1b2618542448575056a00041bc85df9b1e3cac06b8cca8aeb05946c885451b1a14dc05c80010e821d243c8870504b2095c13780cb0ae617cc3028d950aea165e1bc88731b1e0e24468457582ca1b7430a8b7114ba0e822b9c1650a6e107c6c986151b3211342b9864d0346177c3128a708ae702e445082ad0a6e059448285d912021714481862f0c2e366a2a2c1651b1a14dc20f8d930172185424484f51b2215146cc844d0f3a032a2a2c1650c2a13c427a84f3056a363429b841f1b2602e424485ef0bee17e4302826f1b2a095c37f870316421c74737841510e60e1c2a2802d0b2e01cc2c68d97044a15cc2ba888690e70ad40b28537083e364c00083791b1e035c2148cca856b185457382b48f3b105c1378e60856b185400082b50166132c0b286dd16e20d8c3ce83a114ba205e20280348f3b00041fd877987fe00d215ac1650a6e107c6c983c50ef21b7430a8b7102c6332c1368f3b05f6))) (q (q (ReplayFast.packedGroup 6 0x6644ca459b82a6055c3f78ebb025506660a981570fde06641d384cb073d126e179827886672bfc0e88b6085d3035c09542658f661c2413242638a1e143419e833902b2054c094812f0122029c05484d309aa250c4a5894912a20b9c3d987090e9a0994216816b06ce24f40188946847708ec06b823b05d2007c13180110666022c24d829d0a66054c2cd81b90bbf20e4001459b82a615d6419800289370ba4199823b003e022c24d8557853a05440a982d70642155a24dc23b05d2007c199808b02a60d1424d8557906a000a24dc011036e2a2c1104333825204ac1a88523011d0ba6131823b053a00440db815902a624fc24d8333017e04a4095894d068a0d44179830109a2132c4a289511296026c4a781b90822186c4a08bc305d2089a24dc15902a611163e68e3e8667035c11d4263847600440ac815305fa0ccc3e68ec1036e05640a981291e8a04bc04880a7129e13544a1895104c63a3c4a242638a1a0cf419c85070c3618f43d687b30e5a1c2413182b91ec108ee0ab815902a6247411d833385fa012c1608523025d08ee0ac815302ae247400881b70a260d0419e83330a0e05444c58445132206e44c680b50642091c1138221131215c40bf849b05ae0be44c7816b033617d43c48b370f821e1c15f8655047626942c3899e8937054c0ab898b00220a643d4898f02d62cdc15c8b5c888b00440db86f686d70bcc16742c180961baa13cc2c1025109ae026836a83ab13542b6419f81ee132c0ccc0ad000500460cc826b064600440cf8a630392071c0f1824302a20b5c14d829f03aa09e414c81671d7600cc5048051088713542e9427980d21bac291857514110756121815702aa056448d80690dca07520cfc01104d606640ab815502a205640cf81e303ca07742cb844304f2246a221c0f512720b0656c8007016d09e60aa815704d60c8c008819f03ba05440f182d7053606644b8829f130a165c4bb81e11dbe001c011897b0a8615545b58b3104c22e8a0eac15502ae26144b8897b0a86030413b813512fe155c221897c833f004413583230332059c1a0833d0672055c0aa8151038a0b04222806904f225cc24d8a0f0b2e0b5c4bb829f053626144b8816b03aa1bcc2fa819f0a861b544bd449b8646053c28d8adc84f301a41918278888b06642868341067a0ce40ab815502a2056448d892101ea0bcc2998597053e0a6c4928931123e05ac0ea86f30dea17d43da819f0eb614fc499892f09aa157c5e78057025d0b060b3815702aa05641238207123609e607a814f1d76145c31d426b833200440ab815902a62474135844502ae06640aa815312de0bcc0ac891d0022059c0a885330b2e0a7c14d898f13422624160898b04f2055c0a989a1131e143c286833d0936268c3ad8ed10c05126e0ab81530a26143c1a0833d0ac2166c4cf42c182ae054c0ac891d06820cf419c816b03aa1bcc2fa819f04f3150c36a899284d709e40ac819902a6055c48e8151002205544b78ecb0392091c4c8850f0a1a0cf419c8a63038e09ac14f8299053626844c4849b0c260b044d187930a76150c29f8993133e008c2c38ee88937054c0ab898f1342056448e8edb0a1e143419e849b13461d6c3d98e9f0c0638c429f85d5133e161c336449b8aca0e8213cc1590332054c0ab891d02a200440aa896f1d962644289850f06820cf44d28a63038e09ac0f0829f05320a6c4d0898f1312126c13c8561133e14fc2cdc59f170e180a13cc15302ae0a6c4c4829f1342143c286833d0672268c30b879316da065413c8b888937055c0aa815312de0bf44c8850d06720ccc30982c1134618c43ad8f450f5a038c38642c182ae05540a9896f05fa144c1a08339066613542b0812f133e038c29f859f09360b020ccc199002111161268247038909ae0e481c7048e0bf416b4199817606641358ede84ef102c13b444386fa2ed2135c61509a209aa0ccc0bf02b2054c76f8027003e25344a3815902a6252c30a800b04d6132c0cc825684d724dc5e7425782b2054c26984cb1292253c057c36708222eb204dc0bf0256132c20e401182b2054c04d8b950022109405780d701762c9c2148b9100160de4016817d8f9a000a057c15702a602bc00381e704de02bc0088425000e02dc5c6825d04ae1c0c391826b16b609a414c80b302a20c8c35782d702fa2e442cd8193007200cc1c3825513b60da20bec0070166004c1bd8391072605f2057c09b172a0044212815702aa054459384291722002c1bc837b07220e4c05780c102fa25fc208898109ea29720bec15702a205642698363028e2b6c02681238f921c2c01940af82ae05540ac815312de2474269804d03ae00bc30f8179131626244c7816b16b5027e268812a8023177c545826f01362e540088b8d013e2d6c37f8b270bbe035c0be80b7088a2e440918b6f015e1b642218285069e0a6c2b98039070e1b9473981431e41110e0ab81530646079e3f7800282fb09bc5c6809b172a00445cc825d04ae1c0c73781e6813f055c0aa826f171a05f412e826b04ae027c593417d8d9605f2091c1231719079e36e84128247177c0ab815502a20564137817d04f209fc0f38b5b0dfe2c9c06b84430066246c0d2812283cf06840f3817882fb2dbc00d8b92815f055c0ac8153123a00cc1918a028023177c137828304fa0a045c68b6f02fa) (ReplayFast.packedGroup 6 0x25fc00287ed000500160aa815702b2246c289850f000a0084011827712e225ec4c18541008e25cc08f81d10aa62c0a023c27713061504126813512fa1c041be878d0e220e2a00ec15502ae01443f681591236054c4b78011036e016c041806900d625d44be80c11d76000c4bf80090042008c4b8897b06fa2c045948b6303a225cc023817d0d360bfc17b86ad130e25dc04e8183003a1eb41734051813602141918011036e055c0a8805105320be416b86fd015a093417080850646014417c815105320b5c0568255049a022c0038bcf1d920752056c0ad0136021417c815702b200440db86fd0646054414c82d704f21abc09140ad85f20a64004800704d9014604d80850a1a0d0419e833902ae056402880ad02fe05940bc82f30602079c09489251242249c48f893302d6067c0cd892d0dc6186c3c54129825205e417980850286098a0f3c17905e602b4028809b0022055c0ac818903cd04a60bc830105e60d4402880ad02ca05fc04d8011036e055c0ac8129016a079e091802103cd04a6042809b011614341a0833d0672055c0ac819f047624944908927125a247c499816b0c36095a056c09b011602140f4812903d2026c042815702b20bcc18080c10286098c3e4819f000602b4268841d05d1098e028809b010a00440ab806900d6079c00080ad09a6067c1cf41e980a2026c0458011036e055c0ac817906a20bcc18089670476048a0bcc0850182098c028809b01160c8c008815702a23d1c0f482d705c2001c5e78ec909a2135420e817905d3055c0ac892d124e24ac49489330822186c7988bc285c305dc0cc824704f3091401942638136022c0428357069e0a7c14d81290d262f3c26884428253050c09480070ae507a607a827883cf05dc0ccc1e70005048e49189210372249a028c09b011602141918011036e054417e81230d5e054400881b7010a0c8c045809b05fa048c7a3815702b20b5c126892d0a1a0ce40038051179e04a449484d501c603d449989270c3618f406087ad12561cb40cc412386ae07cc00482e0813702ec042408b810a02ec002815702b2022c04181228117021419181510136012c045804d03d20b5c180856e83d300440db808501361bf4025800502ae05dc0018e2d03cf1fcc0dc87f482ef1fec001409b800a055c0ac8122810b055c04d8153010a00140f34085810a00240bb40858022021404d815302ae06dc13182e9131607a40f342e985fa07ca0f4c15302ae056448e80211312008c4c980070016054419981e905e60be44c88105131e06e40b5898d164a047c76d899f132e102c174899901b6266c1be8b6285d310a42538b6883d3055c0a98159123a008c4c98007179e3b240f4426382b2054c0ab809b123a00441a8824d131605dc005800700462f3c1998ec9132607a6268899506ce26620bbc15302ae079c04dc0d70135049e12581f2823f0d0419e85411d9a1c02057c3210e0d026e04d879b023e00ac00f809b024e05dc0f4817b015d07a60a984d103d108ee0478277080a15b2057c127023e00b400f809b010a00440db837902a602bc0f4ca0905fa15d2057c0bf09a6132c090841d015e05f612681f2815f054c5108a1b143a288c0578a1e82ef047c015801f01360a7404282f90c3e148c0bb826c82f309542b6417782a205e416081e906323c32093c11f0056007c14e81cb024e0be40bc826c824f072c08f802d0056007c04d80bf053a00440a9817704760bcc0938a2b145e28a40dc8a251db605f4516423b823e026c0088a091d9213441ba412782a6049c4258002824f0bcc0a985df05e60d140e581770a1a0d0419e83390372049c31e87b30bea08ec0b58b6d033605fc14285b30b9a179c317423b82a628445068a151db6284c0bec37d160207445b14127839605dc0a982bb16ba05ac4188002823f026c05f829d010a00440ac8153023e25040be812105fa0bcc18082f9127e25144a1823b08fe049c0058009004a111c49e84a902d62db415d8b5c84af066c776863c8477054c0ac87cd0006054c0ac89431296002c0048025066624f40b58b2508522da42da85d083331434283861b082212420bec32102a22824764819705ae1354121856c823f026c05f801102b2054c0be811f128e009c093411f94121344764838706e6047a0bec2fd05e624fc0dc8944823f054c0ac894d14123c1c268894b083a095a04dc00502b2054c0be8085053a026c0cc811f02a2022c29982d70642054c00880051c7e177c0dc88348333054c4198e3e813705640a9804b088902160ac81530476026c0428199000a020c038893f03ea090c17e8556833300440db809b010a06640ac815302520bf449f8833003e000a0ccc153000e029c2ba812705fa0934025802b02f607ca042c09b047600440db815702b2054c48e898b0096021417e81290db607ca04dc23b02ae05640a981cb01360be40cc87ef123a020c75d812883330be405382df0252134c1b8409b8476026c0028083024d026e0cc809b05d1049e0ac815302f9026e0cc801109a2134c04d812706ea098a04dc4d309a20664008815902a602fc04d83750f9a252c4a680030016009c12b894686eb072c0a9801f005600b40bb83750666126c2cd8367107a000a2cdc8410005126e41d8002833300440ab815902a6247424d89910372263476d859b09a6)) (q (ReplayFast.packedGroup 6 0x104426d87188cab0394273832c899b133431fc40103cd0076271801c8c7b0df4228443f87ee10fa31dcc631576364a1bac20103f631ea0a8c15101850b5e5ea8f3f05ae0dd2089c7a5163e12ac16681128c6312041fd81e68c3f221c474857911dd18760008033081200e230dc5a70aa5166e2d385908557050c061429f824a0004154829f0556166c28d834b018d166e155829f018e186c155829f0b35186e155829f08ee031a30bc4f90c591856428816b10d5166e092859b03cd178e40e882506fa20822e0c06d1c5916de063859b89f6030a159c2b309da166a2d8c1651405166e15c82bb0b2f04f434a86528b0719f411f857c8aeb139c27689048ae7058c053826c8adb032c0628319158d155e00d801719310d7e1af858c8a8b14dc2a2453182ce14c4030409b812e05940b181670136088a2a2c47b08ea107a298c01b1bad14b60b280c51592032a28fc4890205144e0b18165024a000401582a701ba06d40f3824b07f2015a287c001076a0e841ff805485bb14dc0b182a305b9039e00088c701ce177a286c86310ca14f442b408b8116053a283c2f505a11376467857f1101135e22b81a2824b137c09244d5857232b2269c01b1ac513462c28eb6824b192409244c582c6059c12584c4899f058c0b384c585e207ca1f2c3e5079d12d60b281670486088a092c1250a6e1742092c3bd0c9204942b744af89a615ba24ec82306ce207a092c64905ee137c29b81630b960a94136812509120ef426b849a885b000401b4125896a049426984c7104d04960b182f70a6e137c2e582a504da024424e84af0002126c09280550166208c40f802d085a207225ac16305ee14dc26f85cb054a09b4048849d095e000408380b3096a242c47c84c711c2126c02a802d11b610b623383670ec210b43a687348937058c0b3849a896b275c24ec2f702c6059c01e81f3049e19241de85668937159c12781f2802313741f28010888b184c168409782c6025a221c2950a7e1802220c29701a510fe120807e8877050c06244158586105220dc0d7018904b626a830102590b062db8958855f11cc22d419989fe01ac0a78ad7068e0d24191831d1dae0ffc04780d7000e024476f841b15163aec36d80db01660b040928bbf069611dc0da82af0a7606640bb87631195066621d819903721d8c43c443b8fea1d8c448441b82de0e8c02680b2855f018400d801718e1010e20f8043055d02be02180ae87a3010c2a241838086060a04ec0430139065e021819682df010c0b743c3808618721d6c0430989036e02180da8717010c2cb4151808605421b8c0430d5d0d8e02183c28427010c109400f8086003a13dc04304f50d6602184b483e3010c0f84353808610fa1a5c0431df50cf60218eaa8667010c74d42b180860ac2052c04301490b2e02182ca85d3010c52e42e1808626ba16bc0431781095e02189d48477010c38f41e780860d8a0d2c04305ad058600c8c4c82bf10a4739415b80123b7a021c15b034a057c5ba8161008639e40f3415f834a08ea0aec4290ee9010e0af804302b605741a9834b01fe0b3a0afc15f094e12ac17041e7962a06940f3420b8c5215ba0afc15f034a2e7c3468f1f00362dd20afc1a5171e082c57e81a504ae2d042528ba9034a0d640ad834b02be030c0628457050a3a445af81d115c1095e2ae84a51751082e1ac815b0696057c06180c508ae127414241a586e2082c0af815b018a0694021841b0d0906960d2820b06a60d2c12b80e305a6129407183d10415095e5a2840f1e3a0e2a0d2c2570a6214b4199833d0349095e19e816102b6057c1b880c305d2095c03842e982b6057c061826f067a1eac004800703260ba219ec3ad04160cf400089650f610cf6105835902c2056c1a5815f018600cc06281ad06790eb6105834b06a6010c1c583ac87a3010c1a9834b075b0b3c53382d285d30064174439f84c2160a174cb09161a0ba42c1438b82b6057407f43338416056c0af833308ae03121bac3b906ed0cce199835902b60d2c0af8a7686e3082c1ac815b0696057c3d880c3067b115c142433382ca1ba2174cb0904c22c3212bc1890f55082e34682571e3e0ba4105815b02be030c062844904de0cf212bc2570d19098e000803484af056c0af80c30506098c2d98e5d02be056c0628449018609bc174835306960b3c021848904ae006c7318b3b05722dc2174c15b02be030c1998b2b17620d640ad835302be09bc34685b1018a11242f4833d04c61dbc1368b6504c20ba421285ce867b056c0ae80fd14e603fa199c15d02be0ccc19cc00701650cce5d88333000e1702199c42504ba0ba60ad815f0186031413784491dc10b86131815b02ba0d4c1a58e5484c7147c1d6425782b6057c061828316fe006c5d8423b80362e7a105c01b16fd07a60008538834b0e6c0d241e780322e7a0eac5b70bc506960b0815f0069067e06c843d0165060e21d844106c505e626a8a0882a304a40c8832705ad032623f80c8826b11f420f4129831e09140c84123834a082c0c6411f88f211fc20f40ad857e0aec680409d88e6133c1b1409b868e0d14136408b8646031a042c5f30cdd01463dd863c808f11b42a186a900fd004625987170e8e124a002c0050176004200ec37d07a10046028861502aa054c4088002800b0044028801d02aa055c0a9896f0182) (ReplayFast.packedGroup 6 0x13640b980a5178e08ec03a873701a223b448887e91172224c03181810af6319a11dc16302ce013c0be41738c6613cc31740d18c2605cc3da89e301a21f7c36b88e881a3184c0b987b513c61ecc35b80d1052608fc11d4293905223fc3f288f502aa0fac22c40d185ee1ae42b982cb045a08ec40488ff0526034211dc3e90b3d05ce4db84bb0d5223cc303882280a7183429d86410ace0bdc15285b3047639fc29c86ef02e6024401e804f06c6014c331862f014a1eac4eb88150f9620843b788288f5723b448887e911261dbe0318b3c8cbf16cc32f476b87f2099412b8734868316cc32085cb093e18341a085390e8719042b381250aa6100419e878903cd0d0624f853b0b661904309853910b6217c433885d10c60fa4271845909760d043da89e30b3d1cde535871786320a12052c31b01491c061498b1d0e01183e195807687db138c76783ec893f16cc32085cb0e9a0a9424f86111372183a303c0f90d71127e32085670b66172c30383b3077a079c24f865b0e69116622f84588c7320bc40a8253104112ee25d863888b319e425d84588d2b093c2d7469389da1a5222cc7171d9e18e21f6c15908c20fb20f4c6930b5d077626384ef03cd069e240839a802b2a1c3208569080616cc2e5874d08b21cd426381dd0c1a151c0f381a709ea13bc06540138026005413641dd950e116439a84c70e9a19042d9862f05de15a420185cb054a07a473f86ef0e6e077222cca870c8215a420185b30b961d3422c84c709e6079c23b86070c1f14e40b2860e88b32a1c320856908060a942d98f3105de0c7c0d285ad0b4a11644dd86070db1116628c84588e6f128c07c81e7090a02ca0eec403059e0e740ee831b0b291cbe24280cb09ea079a37bc5dd0ded1a6e27183e70cf21a6a377c76f04d91b660f3865f824a14e20eec5af06922ef416741a78c8216cc28d81a7094613cc31782e705de3a3c0ee85690b4a16b45de41a7854a146439a8f31064a196c1738adf050a16b40d3855283070ee45ea82b70305195e247874303d9060e7738b5107f6060a0cec5410339062612283210312088a30ac7c10eaa11421d5c4b9075517d62ee865687db0fd438b43ab87da0eaa2dec5bd0bea12ec25e89f88beb16f44fa84c315a516f625c84bf098227fa1d5c367075515f60ac876a88b3196c32f861106ae16ba222c4770c1d00fe2e285bd007e00042e18a7c87e3229c44e883704a621f21a1c61502d620cc43d887104a70c4c36c403f8b7a058c0b2829f00f2000401f8343090a094a1a1c29f024a18440f385e50bce1404065419b8bce031a01fc5bd02c6059414f8079000200fc066819b04a7120401c419b853e170c066816302ca01e400086ee807f16f43d58125033612140f38459007d066e2de87ab033604942db860703cd066e3d585e9007d01e612981b4807f14dc3d585f70baa0a7c09286070b86079c26c82810f720954124803f0faa228444f88a70fee21f422f80bb062a20dc77786d90d9e22743aa84f1089e1044451403f8f7209241298255045a04940f384d90ac2058c01f887b10d222543f5880f05c605ac1468159017601c442683131dde017c7758b0f0af900fe33b87b904a60954116812503ce13642b0803f0c2a21ac445885111121f4c3fa82e308be0a340ac80bb106a0c5c1a18f030e5e17d4228801b033500fe33b87b904aa0d44116812503ce13642b0816302ce0c543d680bb000a01c401f828d00f20fc4171816b0e6e14bc2fa87c703363a2c0fd820118990fc64198eef0fa101e6146867702ce3bac369835d0f8a08dc329844510dd00fe129825506a208b442787b10f9e20c4368805f0d2201fc03c83f1007a00fc42c8ec910251ee632581a48f63095412987cf1dde20c23d6c12503ce00040628e9d0b5e094c377c55f14be1bba3d5c29f02ca38cc30786108f530f9c33b84e90e351a561f684b90d291cde33b83151e051c6e25c84670e361cdc3b046578622195a37bc3111d161bdc22745bd8b7a14e23cec4e50cee0c442ee8baf1d5d1e4e18b86528f170e8424f86308f1313e439a47758806079a3adc3b103cd057e1c4815e8e9b16cc4f7473f89e213d403b47358b662a5a1a9c2b706a60f545ea472d87f61024039472787aa0e8238fceb502620bcc504471d88fe079a0a8c00701ae02dc134826702a11c6679185950492259a388c21b16311c3e2ae8bb6878b13d438684ad00de0f12386c4f515ad0e2e0998449019508de11b82e306850b9e177838a84cb13c41fc81e681330b9c04c8264883b19ac27984f908391c2e1a2835104411c265a689fb1c962c42383c4ff15611bfe08280ff05e63b2237ec2990392071c76580a48def1d543e046f5853e09f42f946f3963209fc19380c28ddf00e401984090735108656d80b282df05bc21046eb88f202ca373c25305360692372cb4903e51b8e32c858e8a17017c18985030a161bba36ececf03b100761f3801c8db313b4033857f13811b5618784eb02810b4e16982d506360712365c3290cdd1b262b38f390ad51b1623a81e68d5f0c6419946a385ea069221fcef90d1e10fa19fc6a30d221adc38d833f01a50aa615481a48d5b16d421b841e8d530bb436443ef8cee15e41f78eae8d3705542618b4703b11a5623383671d31191e1a286470ce11a4e30681e68d1b017c119807e8d0b))))) (q (q (q (ReplayFast.packedGroup 6 0xbd416780af032e038c1a0891307ee1faa05ac5370bee3a8c14f80150642054c02885d502ce184c05a863505ea0b3c0cb80e306822414486891308be12c433e8684816b3a8c00a80c5090a018c092807d89e2079c01fc16502ce0f4c1ea8224802b0144322857500a23a8c14f85370bee17540b38613002a00fc3148319059e069407180ff018a08b41a0890d112a21a418986e704a204f448987eb0d9a1b4402f83f70e8e1a4403e8493007a12c47a488fa807f0054751805100c615d40a985d5024a14dc0b181670c2618d4278863101f2079c13283e307fa0ffc25585c3007e02d429d856b049607cc01e80e50f261efc3e187330d22278c096811111121a343f0412d91be1d6444240e59226237447188fb0cfa1c6a05ac0630a6e18d4278812503ce0ff41f182651d4618c4028829f0bee175430980c5050206941258513070a02d448288cf122621ec47188fb105e117c33e8654816b0d0405a88c301ca208a05ac0b5065e117c16488d2816b12f425c881e807f15d40a9885510d2217c428885710ba218c42c830908c212e41f7401580c63a8c0288099002a01c41ff805b0b8a0a7c29b85f70baa0494309803f016a3cdc27881e701f3121406240b58aea054c0b38319059e0694071824d068204ec4538895122621ec369828d062619f411b403f87fe00fc12a8609034a079c18c84f11e6d026637183fd0b4200fa00acea300a2018c04c8193024a000405a83a3002a1e2c17b40b58aea054c0318ea300a2171429b85f70baa059c309839d0c6a0c6416780e30682229c44a8913051a0c4c33e813d0da608dc2b2887a81330ff42af801480c70e9429b85f7050201443148ea30b8a0a7c29b85f70baa05940b386130132018c0a98575016a03e433b83170f261f1474b86d30282016c38c82250c720fc418081a5045a04b412988c106ba216a096c88106ba214207cc5d502c6059c46788ef114e20bc434830905b60c0414680f90ac2065c43d889500ee0d0c03381b9189903e6477815302ca059c79189130b063bac0a0805b00ce089444a40b580c60144751829f0a6e17dc0b38613016a233c477882f06020694373824b048a3c8c178887b112a01dc033816a816b15d429b85f70baa059c1a083170f26038c3e286d30282016c05a8639083604b2031cea300a2171414f85370bee175400081670c26177c421884d102220fc41b830b09ca0c0432981a51d2e03e441886e7049609141288f23106601dc17888350f9a018c0b5c1b918ed03e61168677061600141ae40998a6e17dc06280510c5217540008613013203e40b584e505960a4c2ea816502ce184c18b879301ca1f1446086d304a60504440805b0e320892165c6130baa05ac2728099018a14dc2fb800106820a4e2ef830b0ca61f0c348883f02ca059c018802d10621f3403983eb047a1c64112807f00c620d207cc0511d46241442688ef01f2117c0d3c5c311f503e631488cf01ca0c2448284e7027a1b3c3aa85d50706114204cc099120a213446788ef11ba139c18480e506fa118409e84510eaa1b3a04cc1a702d6026445e80f9107505ae42188c501f303941a040998002118404c85df107e0c2c1be86150ca5026623083410f2603943e088c10eaa18f2028cea30a6e17dc2ea81250c2618bc3168319018a12141498265013203e40b581a70596014446d8903109623b4230837d0c2a1e4a165c811104a069c2f1881d0f26118430a40f982ce03e41b541a78a06069a028c099024a14dc3168ea30bee18bc18c80c5090a0a4c13285d50c26130c0b58051034f141427284e90596234a028cea30a6e18bc31685f7063203142428293024a09940b584c305da055404c86770baa184c0d380510f25069e421883f071e20ea0b5c53702ce100417484a3059e2a7c177816b034e0dbc2e8416b8a8e15a204cc1250a6e18b475185f70c5e0c640628485052609942ea8167120a213448c88ef09ce054c33c8459059e2a7c16c82ef05e621ec453882f09860e3c46e8401006221a4146816b013223ec1b78783034d0e3e230837d07ce0e3a22cc679024a099447784a301f20ba40f3882f11ba0f8c261846106fa0e3e2938712868315d418b859685ef0ffc01b42f18c3e2d2c2bf857b12250b2e472883f11de118419742939d460a7c29b862f0bee0c64149856e8593119c23088f0854b0f5c0f3429385e207c424d40e9897e130441640e781ce03a4072884480a719f433d890e802b3c9c1f040138b6619043a685cb054a005417b8053049e0694149831f0e6a004c27883fd0a72059409280d18c6e079a009c0530e9a005412785b30c82172c15282f7034a0a4c173831d059603442058013063e1cd4164823b0ac614e437785950dca0494048838f007a012c0f48a370b7a13bc1a0881d10462054410882f1032209424e83e708ce15fc3ce434182aa275c47c88db11da23843d4891885971d3400a82f70b6619042e582a500a6093c0d28293063e08ec2a385951d7d0a4e32085b30c5e05cc32e8661052618342d586d8852716bc294861084770ca418d862e81a316cc32085cb0e9a0a9400a82f700a6158c73e8001093601542b980c280a716cc0298538814b13d418e80fb029d014e32085670b66172c24f860d146e197c3b5874d002a014c1a0853b05ee0a940b287430dde154c048840103ce) (q (ReplayFast.packedGroup 6 0x5409281a70446037c0f340a58022005409280fb0c82004c052847b0a02079a07dc0fb0487000401c423f83b2079a111c53709ea140431a41d988f600e207dc29b018d02961a783470a6e059c317862d01f60b3a008c01103b200541fe840b0b46190429b862f063a14dc0b281670c5e18b407d80a5034e01d41a8822283b300540088a1714aa14dc0b385650c5e18b418e80fb153d069e0b38aa4833b05940b3806f0449042e0b28323158d03a619185b080af05940b383270591004600880570bce042c165801100ae042c00a816502c603a4200827d01761874097c1b5049615aa074c0e900ae005400080bb006903a6085801100ae179c204854f002a02ec30e829b0371015e02b86251e69015e29b80110be60a7c32c8015065603a403c8ee3034e015c20283ff0741015e092800102ca059c0ec8057025e0d44111819c83b304940b2816707f201d41118351076a04ba0d3c01500f23b8c0088659065612d417e81a5049a06761ea807480f314dc07b807881d3042c07481930002159c2008405006d03a608580e90802159a074c0b90022042c2ea819d080a031c015886310be216442d8857102619f427180e902aa0e3a0cec011021614dc2f9829f000205940b18037033a18140da419d800200dc12585688217004400a85370216069c2f9410b8176042a0c0c5370de9042e2058001080e00d2044c16502ce092411140478002011a03cc0f50c65011e15380348023190400840319716180a008c011053e14dc57185cc8023146c00a8a010ae20cac30980110b4e00c40238ee300b60f5c04481a50c8a01e429d83e30802042c35c856882170b6c08587e50f961fa43ef87db0cfa055426181d909c611845a3410b887e20a448888e911ae130c0ec867907d9011e28d80151402004419585a702ca059c02383f9080216442a9824502860882023c51b002a2804008832b0b4e011c08581a50c8a159a085c2430496166c1fd861a80f30e5c20640478a36005450080110b4e15aa018c3ff047e01a42c8401182ca00040b180110816101c03c80368023059400a832b050a011c0638ee30952038c29486110a3628041f181670c26014c018823f021622d448787e50516176c231815903023b0c11080d511d2091443b84e310c6067446b840111be0044196890701ee20a20cec46306fa150c1e341818a52184448781650b22223c1fd88d7033a218c0c085431b7506761fc800107f60ddc294853702ca058c0da80d7012e190a085c23f0a5218440b282850ae2058c08588b70fce0a4c2c8889107f20fec2b588d9033a219412581b4833b09040c0828703390a4e000816502ce088406a82450ad6100401b423f82ca059c1ff82810b21042e294861102ca058c085853f047e14340da824b048a16441fc856a847f05940b383fb0802164406a856a82170594142857107c6058c08587d71df21e1c74f823f05220a5444b8853036a035c04b423f88c6180a085c46302ca059c14585db194a36ec6f2860103f21e7c4f18ef90b3a1f4c11682208063014c063857102ca058c459890111fe0a2c085885f036a092c06b8031005608b41228875012e234c3f1888b114214f40ac8ef9061a0b8c742410b851623fc2b883e30a7e08fc2ce810b0b22222c1fd8181033a234a085c7851d9e1e3c00a8ee3065605940b3822101aa091c43a87e305262314182810a85270054309862701ea240c0ec8824808f14a43088165002a0cac142851b140215c40b1805b07ae02240da81a505b20b7477b8069008e240442f88ff05da1f8a023c293008e243c3f3843f0a822364139c4010741011e1f18273008e0bb44744273852a05943eb87e50bb614fc11f8bc91b7609cc700404787c60e84200804705da235a023c23d06fa011a176c53f087d0a4e02983e30c26214c432885b10c61f3c23185db09c60564176840110b20a4c43382f70c4a218217bc3e509662732176c8570a1a0df470c42dd87ae01d4205859081130f5c106808900e90b6e47f87e312063be441286dd0f090b2e1cb854e859309141114293897e19f4769428d853e05940b1828c834f102c14f800102ca058c0d389a700f10a362a48078834f00042058407006d02ae1be83c6802b069c79a80150196059419280c5053a0a142f381a70c4a3ab405581178a6e172a055c537022e02ac2e641178a5204940008447022e0ec41d04281848e08820d3c1a7019509962e780e181c20b7211bc16502ce088c112824700e506e6000816502c627f20d3c969002a0c940928165050a031432d80b4825b069c0b2812d18b9069e0b281f903fe368a09dc167027601820b5c08700e104ee55c8c6c825b07ec64141118a6e058c17c8ec704d903e646785d71195039600d8da0816b03740f3407d8816163200ac641002a14dc028862e80c7059438b405182ca15b200ac5370002184c2ea85f71d460144031801510862134272867700fa210422f80b50c52177c18586530f8a03e4278812504ca079c41e83e307fe12e42be87cc816b117c42684e50a6e059c3098635108a0bd418c82cf0962104407184911eb21d7a03ec0510b863a8a00ac0631d46049400a80c5090a01f42ea85370bee3a8c14f805100c6005419080c5090a039405a81670c2618d417a82cf01c60d040d340e58642049429b81670c260f8c0f384f10c6a) (ReplayFast.packedGroup 6 0xcfa149c45f0525024e1448092854b10f430c429189ca1bda101c31704050a3e00486a6850311ec26642778a022802127c5b3137508161028bba849b11dc0f34247844a091c5e5822884870c9c19080c282a7054c3f787fd100626b440786930ffd05ce1448297116d034e00d8c7e802b0b240b2816302ce05ca008c011002a13bc3c44015802a034a0a9c15302ae1fba03ec3d700fa055211dc4730dd508e633c867b1229080e276814083e70ffc13141a782ca059c036822482fb05940b382c917b607ec5ee41739ab607e46a6413b81ae282206ac1a7191902360b2816302ce04ec62b407985f20b7a027c4750812079a016c4790185005603c8011024a14dc0b3801501aa012c02784750812079c27784f902e618d407f82ff1d1e00b4061404f80f2013c000803903e605f40dc404f802a0354027808d0022049423c81e709ee0e820f9c01501aa023403c8011024a14dc10185530a9e00ac0d9847703ce13bc27c81f30c69080e2b08011002a0354046812502e6090c0f341f38d5e030a0d3c1fb18dd0356008800101aa11e423a803482fb0a6c061413b989a07ec625412d825a04ea0aac07307be0a9206ac64101a904360b2816718ca328c0fd8c7481ab0054092800102e6079c06a84030d76101c2d185ab021a011c774410d81aa000400a812502e6079c201816502c61aec2d185ab036a3ba206ac173002a0d8c2b3401580f2049429b816502ce04342b1856502e600540be815503ce02e40398591047603520bec155034d05ce008853709de185a00ac155040604342b2817d0002069c01b816702c604342b28563002214dc0b282a7098a092c0b9862f03e606d41a280150a9d069e0868565024a14dc1268405099e069a101c10d0aca05540be81250a6e000401a8039080a13140d3c17303cd05f600881250a6e100419e861703cd05560868563002211dc23c84750a9e00040b18167037200d41a7817c821b01e400881250a6e285c2b0824f0936133c1a281730c6618bc0aa810d081609dc0f3807708f2161411c80c282ab161c25a410d8a6e18bc0b9807900e20e8405c858507c1023e41c87d900be220203cc011024a000427d8079021a055413b808f080a080c0d38566840701e40008125002213ec0868155011e101413b856a82ab01e400884fb024a080c0aa801084a3157c2a7408f83ce11e4047424388e611dc08b422388522dda101c08d03cd023e0478251069507be0b281670501069e0b1816705fe05f20cdc5370b9d066600d8cee821b0044086815588e6004a086c079002213ec092808703cd01e600880bd00f101ee03d8b3d0d42235c47a88df0e661d8206fc7f113ba219203cc07904c5034e00881250c82004c543856908e61dd202cc27500b1029611a82410fa501e600884fb024a11d40f38401080e285a00ac5e50ce500460928165002a004405280df03ce01e42428481018e0c8c057828480f300540528079040603ec008812501be026e46a81e680f3037c008812503ce088c04d8079087a024400a8537014a037c008812503ce069c07a85d508ba172c31282e50157242447b84b11202136c20880d280f3024400a80790a6e029406f8011024a079c0d380f50be602ec2ea845d100a02ac23d88030b96189440384db082212c4069c44f08561d2c3a940ab865602ec405867b100a3b8c09281e708ba00043fe8243006a06e400281b1015606640d282911002191c3fb84e3022220341c784c30fd9026e00a822300f214dc05280df002204940f381a701ea17cc05d8ee30baa117404d80d3100a202c148810d01571ff40008035037201ac29d880107ce02aa086c25d01b314dc23d85ce81a7097400a80790a6e184c05280df002204940f381a701ea173c147832b0a6e04940f381a701ea17cc05d8ee30baa1174000847b048600d45d381b90362034c035812b0a76069477986470f421804163409b802a088c29b80a501be004409281e7034e03d42f980bb0baa11740cd80d908f6026c45287f7052e034c77987a10c0214ec0dc409b8022049406f81e708f6005403c85370c2602940d380f50be602ec77185d508ba058c136876d012e026c16c82f905f604342aa82cb02aa07bc46c88650e02243a0f7c72b03dd055640587f50ffa1fb43f888090ff605541f9830705d50436000816502c606d429d803500d60b1c2fd81d50f32043440642c7920223ac46c882b0d3624520eac72b0bf5036606c889e833700541118537014a037c008812503ce069c07a842501b2173a07ac485033502be30481b8813322bc43f857f117501e6008812501be079c06e807901be00540a180110f4a12ac08182c707c2051409281e7014a00040b280c7050a080c0ea8099090202bc01a40d98a6e058c13686450b9501e6008812501be005403c80f503ce03644d48a088583056416d40f5802a03d407b87a502860b0216dc1570f910b0606f80a5002200541f082c101f6031a03cc30100f10b3e1068a7a8597004409280df03ce16bc04b843d00250b260b3820103fe0182149c4b10d09092604780348447004409280df03ce02941118ea3090a182424081b884470054008812501be079c05281a791aa03ee0b2872481bf005429b816709ea1404111862d063a0bd40a382ce814b03ec0528011002a049406f814703cd03ee052834f0022))) (q (q (ReplayFast.packedGroup 6 0x5940b383f107d9005600a804300ce0494050813502fa0af405a8167002231ec033816509fe0f6411280e5059203ac41a417d80ce0054050813502ce018400882d5024a0594463817d03ce0f641128881032e123c1ba8dea832f05940b383f11bb905f60b3801500220b5423c847f118a230c2088c730032374a09ac4f10521028600881250083146c2568f34802b019c021801102ce0b540928537000205940b1811f012a079c1fe83fb07f20ddc09a8489007e0f4c0cb88c9117a22fc440804101aa0d9c46180a1002a3132050c16704c202840be843719bd05f62ac857915d5010603383d3007e0fe41ff801102ce0b5409287d9117e226444080791036143c020817d1811065e0b38061002210aa09ac067024a14dc08f80951e6a079a050c01102ce10dc67140958a6e3a9a033c09507420e9412180a1074a019c021801102ca059c24c84f309ea13bc477883f11ca0f0406581970b2a221c07283f105921134159813518f502861d283a100ce025400881250a6e00040b380a106260a4428c849909e613d41e080cb032e165407282f104a60a042a3855f05ae106c22385ca8503000416b839a84a7124c2bf845e80cf02541d083a500ce090e1d9829080cf00440b382d5012a23041d083a50486220414088c50002126427984f5119e165426e85df00ce325c64f844d04a50a4600881250a6e12b408f81e6850311e40ee4243874a0e840b3809502ca0894140858d0486100c18942818022049429b84f3095a047c1cb4243874a1c340cb80ca83db05940b3822504860d7a075c16700c20044692837501d62232072c0430022039415c82bb1a7d065e0b28167044a1c2c71681970b19069e14888a8826b0af461f40e5808600440b38d23057a37aa04ac011024a0e9404a84ad0d6a2b9a04ac3a5074204940008499012a079c1748816812b0e9424c840c80cb025440d404380220494072804303ea01940968135074216442ca840309e6079c20684ac826b010c032812d01ca004409284f1073a12b420683ee80cb010c0fa80e50022049429b873f095a04d417b811f00ca03940928011008607d439f84ad026a14dc20f834300020f1c03280c4826b019429b80e5024a004402181f50e7e12b420f83a100ea101421881e680cb010c0fa80e50022049427784ad026a0e74032807508a60c1a032c0e5026a0e740218125002213bc2568065083207d429b812d0b22157c2e5413581ca049400884ef095a010c24883a10e4e0f4c096406589de049423b81e700ca0fbc393812c80cb0494277847703ce07d41ce8309080601d42c8812c8087019402183a103ba03940328125002213bc22984ac808700440b382d508660394032812509de12b420c88c30a6e00040218165073a0b8445f88bd06ce2a8c6ce40658022059c16a8433110203940928537034e0194278803f095a04d40f340658022059c16a8433118a23041c18065070e0e841d3840b02ce349c6e081c10dda1c8c1b483b91bdd0196219801102ce0b5446083a1118a0a0446784e50cee03940d38881081614dc00088bd08c20df41f38b9d1a4e37040e086ed0e4639bc0f68379083e230c6f783c51be6109c2ef831700ca1cc20f6c3a7084a11f40f6836d1be637bc1d882e2850303940d3801102ce0b542198881024a14dc27989b1095a0e8420f847d072d069e008816705aa10cc462888101ca049429b88cb034e13cc4d8854d0b0e12b41d088c11192107c14088bd0a9e0df429e8df4834f00440b382d50866231444080e5024a14dc2f780f9093a13c401f84ad03ce107c1ef8545023e37c445e81a7150637e224ec8c511820e0c6fc449b8bde14b2249c90506fa23720d3c0010a9e16240d380348923114c0f3446d910a22241b3888288670044205816502ce0f0423682bf08650d0e1fd834288db059c00883c102ca296222fc88711160df44414459890a030a072c459087a102c008816705aa0594219816502ce039446382bf14b103960b2848f01c9116621e840b0022059c16a8d27078237cc24788c6887b14dc0b7c16f084510ce00d8d0e885f0494000837906f611d431f442b80360f02206c537023e114c045c08b0189102e00881651b4e101e00d8dfa88030594762438586020e12114c35104510fce15e825885ef0f5417b43f18ae218ec10084e087df0e841d183d305c50fb655d8c9e87cb01a456b43df885e0b8a1ebccf319660af467243c1878237044b18d1c87830f5c1e082bf1bf50f5e69382bb1a6d0f1e035803487830af415c8dd8876f1a7402443b5802239f21d6c3b70eb507fe0ca81fe83bb0ef41d981dd07850e461e0839100160dda1cfc00b00850b8e24c82e2872f0ef41d981e686df182c0d9811886d70744370868b0eed00c629e846d0061032623980c886c7091471442a9804a031a125c24b05510d76772895307ba131c56587668687137c23d81e6868313dc039433981ae0ce219fcbbb03490cf62268ace865f0044749432d82663ae2193c12b099610ca189c47903b90c2e18d86a2861311dc183c40503b904fe275813e80bb164402e4305877e3b9217ccf3507460ef40f342f787b6079a176c01b1a9d07fe13a839e81ab07fc06a8c5e83ff2af40fc81ff1b550bae16981c685c712540f342df884a004a16dc4ff01150b2e2d48550858f11ec1d6415782ae) (ReplayFast.packedGroup 6 0x107c23e82f707420b8c201858c80b300540198011024a12b44a940578c9a00cc00a81f500b100fe0198015002200fc0d1805700b30f742ca40578022059c16a803f002a01bc46080690fb20fac02d800100ae042c07d80e902ee0a7c42a88cb047a3bc202bc01102ce0b5401f801500de23040d188cf006615c402d81251152015c03281e717a222f402c88c50bea2ba400e40598022059c16a803f0346233c1888001017a01640bb4065802200fc0d1801500de00cc2c684030741015e01f814d002900fe008816705aa00fc46780570d9613e429640578066015c00a403f8066005401f805787ba01da01fc01102ce0b5400085df002a016c0b2803f00ae22a410186cf0d6e0c842968285017e0a7c0bb88cb08e2110202bc01102ce0b543268033002a04942ee85d9118a232c23b809302aa01f403681e709de0e9201fc01102ce0b5400085df062e13b40198571002a016c4e04033802a00fc032803300ae032a019c01102ce0b54019806b0cd6233c01f88c500f203e42ee829f01f622a203cc033002201ac335803f00ca059c16a88c1118a00540a580790706386a03cc8cf09ba15dc04488c880d700540a6803f00ca01ac065403380ca00fc00a8537006601ac2fb85010cd208dc03b406b802a053402b40338baa059c032803f002a14dc000806b0bee17bc02b80bb00f20f940c4803280f300440b382d5002a019403588cf007e231446084e300b60494440807509ba0c5474587c30e7a007445e84090902079a035c0110ce215343074065807e005400881250a6e0194035895f0bee26c427e8eb7065605ac22c81e680d700440b382d500ca22a403c806b002a049417b803f090a031a03fc4fd0cd501e6008830306223adc467406b8022059c16a8065119601e43fd803f118a22a42ed828b08c600540218125019601bc03588810fb20564043823300fe0bdc44c847f01c1021e0b2816302ce353c6c481fb1ab901fe33d825f13a101e601f82b480cb0054000806500d60c8c05d80790b6200ca03cc01102ce0b5401f88c50002019405d817708ca0054037888106463adc467831509ca01ac3ec823309fe016c09285370baa257c31888bd07ea01fc34f81571d2e1d44329844f081e122c25688c680e305944b54065807e031406e8015024a0bda02bc077064208da01fc03f09de146409283c2807f0054092806503ce021c008816705aa01c401f8881002a0494000807300ae02f41a54071824a01940f3801102ce0b5401f88810a9a233c00a805b00020ffc1fe83f9033a1f6446485df00e217f434f8eeb040501c60b1816700f10196008816705aa00fc440854d119e000423c817700ca22a4188805880cb00440b382d5007e220419080c1012a08da01fc01500b600440b382d5024a00040fa803f1c560304467807700e2177c04984f708ba11e4239847702ee230c4658297012a0d142298203095a1b3c1d186b704d6019476e409588f213dc092800108aa16c41a5403f83ea0054008816705aa00fc3fd8479017a024e092807702d613dc0f3403f8022059c16a88a9061a07d400a8125019a030c2db814b139e233c02c803f03cd0166021801102ce0b54092845d08aa114c239847708ea12b421788cb117a231c2ec809300ce01646978e11091e3832033cd351c3e123c70a405985120e2402c403f8e4e0f542028074802b0054033803f002a019c27b8001024a0d2c03384f7002a0254061814f06920d1c09282e1000205940b181b5006a0ffc0f3847701432a141f0409580ce0494170801500021de403384f7024a0b8400a800103ce103422a809506ae0a6c5348032812b019c27b8125002212b41d181e708ee11cc17080010a6e05940b18285068a0254135823b04da173a04ac01504c5023e22a8284807f0b6c0624015807e3b8c29b806709fe02f405d85f715ae0054092808f014202d400881651e6a0f4c24480171a2a34640468d17059205d2047c015012900fe00a803f011e02560b380610036347201fc0670022049429b816502ce08944d8803f07b2079c23c84850935023e00a80670142023c00b808c811f00440b382d5024a0594440808f03f20b241ff8d15026a0f6421e88c703ce344c23c847f0129028600a8067008600440b382d5024a05946248c3d057622040fd8c4707b20f4c09a81e7087a231c23c847f188a0256462841111850236021801102ca059c4de806080f300f43644015812a010c00a82b900ce00440b382d5024a14dc000816500f2103c08f843d03ce0e741fe83fb007e0f4c1bb88bf119222f444080d506ce230c20c88c508c2023477180a90af2233a046c043002a0ae4008816705aa019c09280950a6e01e408f81e707f622f421e839d117e05941e9800106ee00fc44080d506ce230c20c88c508c20ff446483ff0fb2177c04784e70142023429d8b3d075204e2046c08d008600440b382d50b8e043435688990712098461840a1917a2324465854f0a7a043203cc0950086005415c80670022059c16a81250a6e12b405088c703ce117423c847f090a2314461841107c215c405480e7103601e42e740a98086005415c801102ce0b5477180bb034e233a04ac043002a0ae4033801102ce0b5409281650a3213dc27884ff012a231446380e710360f641d182251102039420888c30152111c1dd812a81cb)) (q (ReplayFast.packedGroup 6 0xfe01e8037003a0a7c00a8125018a031c0a380f701f63cd405781e6807b007409282e1007e18c201bc01d090a005400881250002059c02184f7017a079c1fe83f907fe00dc02a80fd017215ac17a8050806f049400e8485008613dc0f383f907fa00dc17e856a806f049409d8125003a121402184f703ce0ff41fc856b008e02f41ff83e300020a7c0b28163007a07ac01b81b50a76017c3ed87e10fba119c027405f8022056402f89b100ca09042cf868f0101019647a891311ae211c46f867709da1c6a02fc07b00d2211c02f888e80870074242812500ca079c01fc043007e0bcc031406580ca00041ff803707f20ddc1fe851b07c6035c00e8485002a038c29b80b90ad6011c180879b0b8a107c125803d0a2626fc18181450a7614b40658325000a01a447f891311ae211c44787e508c219dc272805f0a161cc2034c0a50b3e1e3433a873901021f6c3f087610fb9019600083ff006e0fe41fe816302ce015405c856b05fe049a031c015028e13c407f4047803a170c05c403f802a00440b381470e52010a017c31905a10076023802f003a14dc0008039007e0a6c15080c708e6173a01fc02f0002007401c803f00ca095428c8529002a05940b181b500c6050c050406382ca00fc03282550002007401c8163036a14ec017845d002a004429b80c5018611cc22a8e2b0b62018c1818345020a0e742e7801501c6058c136809102a6033c3b186b3122e212477584ed0279019600e8001006a011e06e802e807f007401f802f0002271201fc01d0a9e00bc28c8529002a004400080dd006a06e42e0829b0186031c0a1845507c2068c2c7402f803a0054092802f028e079c1ff8263085a0a9c00e8125002a00bc0a381e707fa153c1ff83f9085a05940b1812e805f0074092802f007e010c0f383ff008e10b2017c01d002a0494000802f008603f40f383fd07fe153c01b801d024a05940b181b503720d44289813a805f0074008812502ca058c0b3802f09ee079c1fe83ff0a9e10b40da805986920d441684051899e0d24168402f8022049429b816701960c6403182d10bde0bd405c8256803b0054092853705c20fec00e825703ce17bc0a380510085007600a812505c2120c00e845d08f603145e8829b005e05142d885d5002214dc2f784d100a605940b18399036a025c2e7405380a60b0400a8001012202cc07b806505ca20144048807100601643e4406580a6240447b890f12121f9c02cc3f70525007600a812505c2120c062814517a211ec22e80110a6e00040b2816301b20a6414285d50bde257c2688571003a0694136822d012202cc07b80df01560a542ff82e50f3e20244f1853f0b31015e17782d0809f0eac1b3838c808f0ffc0234043802a13c427f8104807f00440b38347069e0b42019c0110b1a153c304866e805703a401580c6803b0bec08b4015803a005400881670855007600a804302ce018415c808c802b005400881250a6e00cc01f805900ae1994333801d05ba079c22a80f50109007601f803300ae199c332801102ce0b5402c8571002a016c09285370b16161c10688c9009e021414f801d01ea01a40f387d900ca2154035854104e622f2035c16700220b54019801500ae161c464801d00d21f6402d8571087d01960b28163036a14ec21f401d8022059c16a803300ae162c460804f118a138c01f86650a6e01643338085115215c400a805b024a00042ef830f02821b4439e801d117a120439681e6809f00440b382d50066015c2c588c10b0e23241f4803f0cca016445485d50ae2005402d812500021794465828b00ca177c03984eb009e22f408087970e760f3a032c01100ae00cc2c584d70d69015e008816705aa0164454803f0baa00cc2b880150a6e000446785f70be219dc02b8311053e2204106821f034a0b640328069017a01bc3ec817711821634746828d10aa0b0414487c7047a14ba032c01102ce0b5446780571102016429b803f0be217dc23b88a9062217540198571002a016c09280010bbe0554276806d1d1623043e286d30da9016601f85d5006615c400a805b0022059c16a800100ca0cc402c88cb00d638ac06088cf0bbe13b44e04059807e00440b382d50bce0164467406b80ca00fc019801102ce0b5429b85f90bde01ac4d88585110208d4464406b8022059c16a88c1007e00cc29b85f90bde1994462846300ca17542b8801500b6049413e807d117a01e403580c50e5a120c0f34079845a05940b188810b2208c442a854b036901ae01980150022059c16a858700d2232412087d880cb00fc2ea80330ae200440b382d50002058c03288cf1c56179c46288cb00d602ec0bb827d00f2162c2c388c111920fa45d0853b0a7e0d8c42a407988c600fc01986650baa15c400a805b0022059c16a812505ba079c03c88c100fa22f42a2835c80fb138c1be801d0eae114203cc03307ba0052035c01102ce0b5401f8065119e179c4658e2b118a118c00a80330cca0494062806b05ba02d2035c03f0baa00cc2b880150022059c16a858b0b0e230403988c900560fa442a84430a7e2e2a032c03f0baa00cc2b8801500b600440b382d50a6e000432680590bde03042ef84ed00c9016601980150022059c16a803f0baa15c402d80010bd223142728059029a177c032c317138101663268033002a049429b80590846) (ReplayFast.packedGroup 6 0x3d61e8833e81d70efc53a40e9872e0fba073c3b91e7e0adc25684df14bd03960728d8b0ab6357a072c55d0ab2356a071ce5b0e8a10a419b8f2a81c31224078801117f1037e0168cc681b70bdc1cb83a081b3004c67b40d583a21492069c2c3141203fa05fca0f035202fa068c261151102c608e82690161033e507827b056103360d4800701ae0ce4379842106e20e1425740c1857a195a05fc1a5041e2c6205ecbb9030e2cb205dc43b14f20a747658284817336b42ac8daa816f2f1c3658acc816b07140e3831b04520b4a059c009000502a62ac80a8815f0f2411540ab84c20fca054c2bb1701029e2ae81bc814b15743c040a18aba0744344826f156902762ac87bc813715643c04099877215ba04bc2990e6d00c6018872e812b06541a64093941e3c32047c01b1b910236370868b06c1022e00d8dc08113006c66d408784c21ebc0c28b20810b3c240824081802e006c64a407d802e034a03dc26f071501e60168c3080e3006c6e9406d86d20db41c38425090d01ae255899d059a2e940828565028a044a034c109156e028a032c5ab07c1018e21485090669018606e808a80bf04541df8a6303ca082a02ec6df14a10166370833480ab01742c94053802e324a028c017192d013e10c81c4809b07d42dd404b84020d6a023c56505d5010e18585a10ad100fe14186c6800300043744029800200a2001c001000500f600d8cb2807316d472e4035806a004a01bc42502a100d62128b76805b000475d402b8b6a10d41cf401d8b6a000429c401585061782008c0011c7d00164d5800180020ecc00e83a08003000409280dd00790006002829f0056004400a8125000211dc01881e709f603fc29985b680030004015831d018900060158005053e0004146802d066615a2008c01102ce0162000c0010072010c002402b802a00dc0828005053e0494000814703ce120423b8035037200e4304802a806f001414f8125006200dc27a81e70902011a01bc125000a0314018c4ef04990016002802d022d00160188037002a051c060803f04fa175409281e708ba0074016823908f6012c0888005037214ec02781d5100a20043fe880d009a1fb2027c239003a23ac415890111b22454026c4e309860e3a025c02d1da900fe09280150062051c0f38037000203a407d829903b2066a01bc031005a00540928537028e031c0f384730b9500c600a801102ce00dc07f810505e600c201bc02d0a6e031406d85ca806713bc362403185a20c64061402d802200b401f80310cde175409281e708ba19c40268037003a00540b1804b009e040c18080330b9201442b9826d034a0b3c2d2859108aa07bc02940518022049429b800105420a8c14c834b010900ce0928011007e013400a804f02060c0401b802d0062079c3378671009614dc2e7847b003a14dc22a85f3030202ec0d285a5006606e2027c011007e00b40188671003a0e8400a8037024a079c337804b01ee14dc000816502ce157c2c8804f044238b422a819f012e091416585f30b9e02ec16381b8809f004401f802d006219c409281e70096050c00a404b809a007400a8537000203f41808b11009605e416782a504ce0692025c301003a14dc000816502ce0e84588855f02f21644152822103de029c13c40318a0213cc025402d807e013401b801d002a049429b802d009e17c402a806309f610bc0f3847508f2050c0f6803100a2323c00c8e0880a314dc01b804f0be200740318125005a13ec0f38479002a00fc02a8475028607b42ca842f009a00c4028805f002e329a02fc537006e013c2f88063005a13ec02a842f003a04940f38475002a00fc23c814303da0134018805105e2157c23681fb0a6101460b28db3003231a2018c01d0b2a00440b2816700a204b406a803100be09d403082bb1b7a0b246354031803a22bc3fc88b7116222ac04c83e702e60d9c45685650abe21b445a822f0061018e027802d002a04940a3809a80ab013c0168015024a018c0a3871d018d013e016803f006e0054092800100aa0a6c14e804f028e08fa031c4fb0139015629b8165050a03042f7404f8a6e0a642e7402d807e00dc092853702ca01540f3804f013a173c0168299011d00b6016804e80bf232c2ec88ce809f14dc0274055807e012c01b853709de013e2f780710195013600881670a0d012e00a801102ce03fc082830105a100fe00a81250096013402781e70b6e0c6401f810480a3225444885d910fd013e026804b009e11cc062404f88ba0134025834506920d1c01b80150a6e00040b185cf04da046c0278249009600541a2834702c600dc29b85cf04da02440268303003a038c02d807706420ca40dc853b04a2054c0b98edd0d663bcc77587a10c0623ac09f8848809f11d4062404d828a0052025c125006e00f429b847f04c9010e0928042806f049401b8043890200f201bc125006e121401ec1e7003a2ab400a4037806e170c2e28001016e00f40bc826300860a3401c4043809a012c2b5403d853e00f430281b8807b00040928037053e005401e81e70c2200e40d881a5029203fc01fc4ef018900f60b28444806f0054092816506020bd407e810309ea034200ec043007e018c01e8037003a0a7c09281e708ee0314023c0c7015e03ea021c03d006e07ca01fc03d006e00740928001007e13dc23b877903cd)))) (q (q (ReplayFast.packedGroup 6 0x33ac60b81d1009100864e1826f031e064401081f5015e01ca02bc36b17e500ee01d8b770852383c19e8d2c807733e419e8cb6804f33846f289611b9d007e0088a8b00ea000400f8a490bc209bc0d680e3146a00ec24480fe803f008c000871103562a2c03a8029003e2a2c03a89e1004e38e471e877b01f229243de81f5196a33d40e08cdc803f1c440d58a8b00ea00a400f80fd004e015c086ce050aba371207eca8b00ea00a407e801100ad03f67028e03067a34a200fca8b00ea00a400f85590ab6371c67181051ba1007e008801e804f0efc07e401f8ee6396c3bf8745149207d40d68a8b007612241e284170892031400f802700e6154c1e4858080770e8c1d283bd0075038e0718d7a8197337c2ae8cf88153378c2ae8e24814315642ad802599c6379c0af8dd080472a2c03a8a8b004a008a02dce0f0aba373202bc057020a043202bcc131c1e02846e640238022050c2f680231516016c06584a1092e09fc06d80570151043666f8cf901422fb2082c2610852145419a4023802a008a03ac3dd043a01d2011c02316220efc1ed81ab022609fc07e40ff81fe37cc3de8cec81ff396c3a2810501fe3392082c7bd1ca233cc15d8cda81ff3cac6f740fd83e215bc2b585ad0f71008e54581430046016a07ccc0d06d6370a07bc3a50942036a079c43906e5015e06e805708760abc71989f08047125c52481ad007614741d08023003e10ec184855480770bdc76d8399007501ce03980e1878a0e9203ac0750042063202dc10500b603fa054c2d11e15015e54e805701f9026e2b880a906b2026a054c09b005200046608d771ade10a40088bf90152355c0358d0501630cd435880688153156c66084291c9239b439183ae813700a40718d631afe026c68280b1057a33044bc8d4713da25b46be86ed0b721b0c070409b8052038c04d807f015103b600b8d468137038c0148d7f1ac6026c058c0391aad026e2ac82bb0136351c0fd852b04de09d453c84571af901fe058807e81c700a46bf80291aee33040008d6f01bf156407140d381a60412054cd631afe355c0548c528163129c08a407f941e2ac42538b7d1e663b2407f870707c100ee06e803a805300a401c807e813f129c2dc407f80fe00a400d8d4d08d203da03fc09f12ba0ed404f807f021902b608a81e5077e2d34123800c80ff01fc0568559148d02b600c8a4d0d02309a04fc09f005211a44ad409f80fe027c1da801b1aa200b42ac8110813f11a4014407f800229bc000802908d21d9203bc0dd08aa10ea017c48f057a28fa014c02906b200ba014c0291ab6362c6b480e500361e046a64029805e0d6401481610052294c01780030052357c6a980b119fe0b5415e80ad1aba193c008802d17ee32f40848077013e01fc06f409f9566279c04f841c80ef00a467f8bf7005e00b465e81091abe357432783c906fe01dc10d866d01bf0c9c4f9407780ee01d413b80231555035e2da80c3886212da058c4a702623ad402dc2f30bd60b42014c029005e0d64523810d0ab600643c08c4e805302c4008802f005a035c1ac805b05aa00a452b80c30de216e424a84990862036a061c0f905da0aec2ad801b17720d545968651160a2d5c5ac80c319fa32ec0fe81f70d8609c4345848d021203b40df814103a6281a014c003005202b622b828305521d3a014c02d0022035c1ac855b01be35b46b5864f06b235b4008802d01ae02b471a81f51492063458c8d67005219b41c48aaa81bf156c3c089791a15035e25381430dfe2df2058c0010eca00bc1ac80011ac2026c6ba402f805e1e8c0178d811ad200046b88d5b0162039416f80d7000a362206bc44d149e104c3b88d850e920e9c2f08705133a09bc7228d08816300bc6b48d5b01621e041978d8a816300bc6c08d691ab600440008d711b12006462b8003023602c40a180cb198a045c13784291b16293c15d80de818700445fa402f805e3594061895b140a341a061c02f1aca256c01780031ab200944ae80110006001c0a180c3022e09bc5968d8280f701ec07940b1800e035c0d481230de602c40d240cb8286030a017c02f0002355406583b501c9032e0168a4d197900be017855b0002032c08e802d149a32fa08ec0010196156c00d811d023e00b4088411f8ab6043c0fa802d1c6a293426a411d8002032c00d855b005a044408dc02d149a32b46638e6704de17846618a4f067a0b7c66440df84b614ac38181f51cde29245228d868197358468189790ec9030e06180cb01ba007c1a0845a805f00bc00d855b0006001c06f8cbf1a8610a40128b771ad5037e00180070036156c06f80250223293465d40258506043c3a7811b02520094379811c81bf000c00380110036006406f810d1a9e04440a18741022e1e446a88101057609bc51f81130912145c38f40df8ab6047c52680de823f000c003855b089a047c0ae8c26823f000c00380110286045c08f8cc9057628fc24481310e3e3ad428b82f3022609fc168411f8ab6293208ec143044d00be00080110006001c00c801b18a235140a18117005e046e1418a6d0e9d045e4ce84ab0dfd00be6b98d611aea0aec51f848902621c7c75a8517024200bc089c14314fe29e2088ccbb1a9e10a4522410d80362992085c2bd091e03c2080c44d0b7d03ee00c8c4e81f3006c6a8404b8796012a07bc01918ad) (q (ReplayFast.packedGroup 6 0x36e2057c00102d20134016840f015e0b142d980130c82274c21284df088e09741368519068e093c33984891e4a18ba057c0b900c633542ac8cd8811b006c05780d90ef6074404640d98166134a067c0db092a0be2021c209008500de24c8036819b006c4da40bf8036290205bc01b19e502a600d8cec814f0dec1bc83930759028605083a4814b0f7405b40a1894202da029c01b00a502765e384fd12ad01d600d8a34805300a403a401588d20052033c1df0029016600f8d48809b019c00a404982d2005200fc01f00290086010801508dd00ee01d803f87b2168408c8a0b090218c41cb89df05f100ee1d280b709e62b3201bc3d9074900965e3895707b23b643374021802a00640764015804a005407d8025002a00a406c8213189a0ed40528c58802b100406c8025019a005464083b5190e00841098c6d0aba00440504021990615643408a4d1859005606680d9002a084c1da802119420294639402184261a040828011007d005601080cd01b2009401b8681002a027464f40158d02004400a80e70ef600ec01fcc3b185602fc5eb403b8852016200ac68100c630ec61b85591cb61e5401d8c350bc200541378101187100ee340806315ca0e9c06783a318721224576403780421e944ce84ab1e6a0f8427f868100221bfa010c0d9004a00846408c41006e0ed46438213002231b45ef855d03a20cf40544037988232046418a95190e156419e80051909008606c8025006e0ed40108ca1014a084c6394021842600440108c3f17b2029c6244021802200ec3de8623004200fc615403b8022001401082b90aba32ac5f481d1009a39647378261148a012461d402198f62f7463c848f057a00842268e6318561d74137832c806f033406c8025152a00ec64f8c4519420af42ac8e5b1ca2393c13780ab0bc230cc64e803708d500ee00880e301ce03c43bd868b01be30fc5ec803b1891037e3bd868b155e03e415c8aa701be2fa207ccc7b005e31e2078cc77195202fc5f240e781ce31dc2ae8ca881cf156c2ac8c7a81c71a040318c37187630942ac80cb1cb5033606c800118fa03341098c6f076a029464840cd804a000406c8c7d01c6000406c8c8d18fa1a04617826101ce32442ac80cd176e31ba066c00101b231f43408c2f01ce033464840e784c201ac63789a90d0e2f82071cc8b18860ed464880e3191a039c1098c6e81cf28e462140e3805e0014647409d986602746504027804e043206ac55d01a901962b58a9900c900ee2ae803a81bf2f8c0178be681b30064012c025076a03646b18d7f1aae157415d86211aad03660128213152601d2012c4010d020ed40128ce501b237ec6e0855d1be637040008def08520044605836b066903660128ce5076a37cc6fd82131bee000406f8dee81971b0472780ca8043123c15e802081ab0aec06a40a38b6a05ba02cc2610d621c140518f1b020e0ab428f8e6c804b00441da8025014a016205fc55d1c6e00ea02cc0590802385a02ccc1b03a20004705868100b233ca012c0bf004a10046e940cd84c2033205fc0bf004a084c06c80390d0233b206cc261019a00e470940cd8ab2272205fc025076a3764022c0391c2d00961da80cd0002011401282131b921a040828cda808b301c60780630d022faa012c025146a372453086ab0d02336c13080590852028c0228a90804b03642ac8a611c72396c72386bf1c9e1d14340820500f602fc01240d99c0e018c3408cee819b37640008e0b00c61a0467940cb8e8a01ee15e848f1e1e01ec12d40af8022302a054c68905063212050c1bd17bd016e1c8864100b501360e886df0dda1c0c0b681bb04b6064c026403f807e043a04cc0291af501d604d8d7a80e737b42ac8de880cf007400f405b81321a54732405984c210a402c8170803f0ed400f40578136362a024c425019900ee15d8aa6803f00b400f40278ab2156c6e3401f88d2007a011c3d71609008605587b701e1007e0028023151601d400f8a3501c6008470b8dd31a623854709864f057e1944575868b09121c540e88115183100865458075146a008470e8cef1a66123c0738e6d0852381a010ca8b00ea28d40108dd91a3a375c327848f07822baa010ca8b00ea28d4010806719e2039c73684291c1100865458075146a039c5308e5b1c8e1d1401089c7004b32cc4e58d2a804333cc4e58e0a803f008c5458075005200844f0801f1a7237747108e391c7a1c540e88011183d007e5458075004227840148023003e34ec6ef8e231c7238f438a81d10022308200fca8b00ea00844f0801f004600040128d1f1bb6372c6f08ae5074e0e8c2448b05057a370a012c001151601d400f802113c200a40118025002229847238e391c7a009c15f8715160a07442448c1d0df63042013c1bd17e1009667a8011184637fc130868680432a2c03a8029003e008c0008021004e37a4713855d0049009e226803b00b602a40af80ca8043000454580750052007c0118021004a15642ad8dec804b009c01280111c7238f402b838108522fbc0248cfa80af3054708804983a21c52012cd3d1a5e258465c4021889a028422680230042012419e8024809311346908cb102be346a010c44d1cb61d140108ac5022900860118a8b00ea00a42268e5b0e8a38e434c877b0042015c20b8b77091210941d183a7009210a457280d88093) (ReplayFast.packedGroup 6 0x2c1424486ff074500f601e80148047008c0548014806b00541da80b6804700541da801b19e633bc05180050912129c0118cf08057006c00a402583ae040a00ac035002a00940ad8059012600aa012c0250146126401585b5018603a2012c15b002a008402d804f07ba009479e4035806a103c0ad801e807f00b4657403582b601d401a840f0056020c01f403582b6103c03a802b0106009c00c802d006901d620780210106016a02acdb5000236b402a83a707420e8c0168cd9000a36fc03a8db9092a16d400c802701860bda02ac05506da0d940168cd9003a021a048c7a50141023e02680ba811b08ac1e68b0481172e14022406f80de0382044c0210052020c6ab40879b7210a46d6406b85ce1bf2009c013084a01aa040c2610d05011e325804680fb33441308d9e80ef367c007c00f011900d6007803480eb003c1114073801e3932038c00f012901b60078a4c80d7003c1c04067801e2b92032c00f1641018e0078e5a80bb003c71c4057801e27a202ac00f0e41014e007877a80a30aec679403b801e2b02013c03b004d01160078a608087003c29a403b98c2003c00e8c63149a025a01cc00f067500de0078086804f000462f402583860e841d2856300a9005600a81e10f4d003e0138025006e003c00a4037804a009c007800d00ae0192012c03700720094013803b02b6015c057403b807600dc012802702b6015c001800700d630a201dc02702b6015c0108025012200dc58d803b003201b43b4403b804e009401b8b1b1b52029c6cf40378072009c00f81a103b600240bd8067053208440c54025804a02cc02b807c804b009c58d80b300ae0084012801b002e014c644806300f10096059804500ae00dc0748025013e0142012c0b3004a015c2ab80b3004207fc01680cc804b009c1da80b3008a009402b8080804b00941b78043039219fc02e4025804a010c0d9803a8087085c07a81e30086071a032c70916220efc0f283d900c9018634b826c80a3114c030404580ae01c4022801b00a101c60138057002a0ed4039855900e231aa039c027002a015c6338071876a0064513405d92ae0c7c07a81b30232182c04e4057804e0ed402b844b1479015e02b80398072009a02bc045013201140448027002a01d40cc8027002a011402b808900ea2a04031850900ba1d24038808b00e6276438f84890942105c06d844900ee02ea045c6c3076a009c58d80a50216304a044ca93004d01d60158d4c80af01140138015076a2aa450c40458ab2009c00a83b5008a00ac6a840458ab201141da8406808b0ed4013855900ae006c58d8e0b005a33cc031804480af00b402b4073804e2c6c6964071801a009a036cc2900c63172035c01919a1016e6a6802d013500fe0358d9e804f0ed400e806d00b601c403a806d0166009c0728021147600b465e402780ea01b402d808908520cd4382802708520cd438286e113d6001404582610efa397c5448193007e3792013c00500e603440134089805a022203ac06d00b60004047406d80b601d402d806d0aba02fc77289530766035c171406d80b61574036801b000202b2052c0011c1d01b62ae801b146a006c05f8e17147602aa02dc05b00d30a3c026405b80da029402d80690aba02d41da802d19b102d62ae80b5076a36d205aca3b0aba0ed452140a580d215741da80011b5901b6034801d0aba0ed46dc406980b6364455f80011b1e0f740348d9312a6129c686830517f600b466581090932033c25284891dca0e9c6c8845301ba031409980ef0d7a391c56a806d1b2a1824052406993d600b4665405b80b6365c0348d9080b7156c2ae8dbd016a36dc02d8dab05be00440018c05005a00246a681d1066a1b8455b817080b7156c2ae8dbd07720e5402d40b58ab615741ac8dbc80d3006c2ac855b1b360d6400d855b005a332c2ac8d9b1b2602d40008d8f05be1dc419a8011074e1ac45fd899d00d2343205ac55b0036364c2ac8d9b089a0cbc6cc40b1803e350204ec09d0cde255a049c0931b5d02be63180191b5d02b61da8e0a8157006c1da802d19e5029e21483350a12056c6a34097805a30a2049c0d901070864315835c80ff02f42ae808c80bf1a941d1402b800a00aa017c0011b5100ae0178169009a017c6d2807f1b3e00ac6d0844d16ee109429a8e6f0032105c62e84890016029c1ed83a480ff05a4026802f1b3e00bc0b4804d1b3a00b46668da500be088c01c8da080d7006462e402f80be05a4026806b030600bc4e482610072334a035c169009a00b4017805f0ef61b843828083017201ac6688daf1b6a01fc0558d1080d7036403f80b5039605c4130806a810700b402f877b0e0a05a4026800d005e020c1ac8096810700e46dc8cd301563c6c68982ad012500be016805f02d20134017803513d201ae00c8c28805f00b402f8169009a00ba01ac9e919a100be035802f13d2335c01a8cd080d727a466a402f801a27a466c8cd719a200bc5768caf091227640a180d280bf05a402680af1432017c1ac8da080bf017c5fe806b1a1e00b40008ccd081e367421480b0801b03ac1df81150992003404180ac815f02bc1ac802d015e000404bc169009a16cc009864113a6137c37c844708fe025c06340b981720d6406cc01918c502e61ac8dae815f05a402680af0172156401c8db6817305a402680af0072))) (q (q (ReplayFast.packedGroup 5 0x4402a8b2d177209bc0fa802300f600fa011c2ab02862cca008c0070002003c00b8013001b003415d802d0022333c0408bfe802f000401a800f0072013a007c01d1b4200740088c03005a334c024800d876a0152003c01d001a008c012800f1ba600040018dc9000e0132007c3b50166003c0148d790022000c003801680530ed403f80b302fe35fc0388046804b01a4017801d009636ba011c023001a00f4018803d001a364429d80291a8e002454681af00760ab415d82b900aa344436d84ab004a2672014cb7b16f200346c88041005a01f2011c023005202cc010803700e900a64d98023807a008c00680308047007401e8001004636bc0258da88047003405980231aae000c00380448047007405980110002000c1da8007002e35dc6b7802919822fe46bf83dd0852030468280050121005e00b8c1b17d60984387401783a201cc01b8050801b000402f8017001a010c3918e6f1396008a00bc01d1be6003600e80b3036e00340168088801b015c00b800d00f1017e0168def002a02cc6b7803719d1013e0168ccc80970074001802d0012007c025400d805a0032026c03919b5012e01c8cd0801b0074041800c8093098406a40278092009a023c011180201fc60d4045806e336a020c0530e0a1b840b8808b00ca09640e781cd050e144201ec137009900d60078d9c8067003c6a1403180ee3702011c02d19c900360598029008a0034018852913b22a6c05980231e7e0ee40798033011d008e0118035003a012a018c9d905ee03da006c0150046011401a801d001a00f40188e650ace0ef417b801b1bde27ac6f9403d876a1924023805e80630ed400e8041177a16b40068045153602cc01882b707720d4c22d83730a8e174c030806b15a100c600e8015004600d454d803d0062158c1d083a30792122400d83b51bf602346fb4031802a0ed400e8041001a05fc0228a9b038a15bc1758215077a07741a7869705ee111c14283a513e200c4063400d802a0ed400e80410046011401a8a9b02fe0034290851900be011c02781c505d615a4103821500de0d3c34b81e9050a03242e9404f876a148402f83a7039600ac0218c0b076e349a025c02b1bde00e46f94045802a008c0158057136501062918040807310a401c4017802e005201ec0571bfa018c3a280451c8e272c02b8df0806b015c011c005004600540cc83b500ba018c35f8e4f0e8a012c01a803d197201ec673403d8096018c3a2805d1d0200f42478a3107ae27da025c01500c61e5402e8b17009e012c05b404f94660052025c015009e021413a8c2d00963392042c10100eb005c03c404f8022050c20a8085055a) (ReplayFast.packedGroup 2 0x1a002c01d0042007c002805b07ba0242001c0030056001a001c003000e0074004800b003602c2005c007003a05a400f801b0015003600d80068017005400680110006002c016800f1995004600e8015001a364a007c0391b1d0036003800f002e000400680431cde014c382805d0d7e0064013806d0006)) (q (ReplayFast.packedGroup 1 0x7c019801d003e00346a28005003a007c02c8cfd00c6032c003801300a9001600e801f001a35140108005074e3b9402d4005803a007c0028d4b00ce) (ReplayFast.packedGroup 0 0x160004059801d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25549 : (runProg 6 (evenMask 217) (s25549,get4 s25549 0) p25549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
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
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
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
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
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
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h68 h69 h73 h75 h89 h99 h101 h115 h117 h118 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s25549 := ⟨⟨⟨⟨⟨⟨(R u65 Z22 65),Z4090,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1167,Z5183,Z1167,Z1167⟩,⟨(R u112 Z2067 112),(R Z6962 u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3077,(R Z7721 u89 89),Z3077,Z3077⟩⟩,⟨⟨(R Z379 u4 4),Z4378,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u75 Z1405 75),Z5417,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 Z2285 112),(R Z7121 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z667 u73 73),Z4682,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1561 96),(R Z6065 u99 99),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2437 112),(R Z7400 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3559⟩,⟨⟨Z941,Z4916,Z941,Z941⟩,⟨(R u3 Z1774 3),Z6424,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R Z2810 u51 51),Z7548,(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3821⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4158,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1195,Z5216,Z1195,Z1195⟩,⟨(R (R Z2134 u73 73) u97 97),Z7020,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z3131 u57 57),Z7829,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4446,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5706,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u101 Z2336 101),Z7157,(R u101 Z2336 101),(R u101 Z2336 101)⟩,Z3393⟩,⟨⟨Z707,Z4736,Z707,Z707⟩,⟨(R u96 Z1603 96),Z6168,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2477 112),Z7428,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3632⟩,⟨⟨(R u68 Z1018 68),Z4934,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R Z6500 u89 89) u99 99),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 Z2867 118),(R Z7581 u89 89),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3863⟩⟩,⟨⟨⟨Z262,Z4226,Z262,Z262⟩,⟨(R u32 Z1221 32),Z5265,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2180,(R Z7071 u89 89),Z2180,Z2180⟩,(R u122 (R u118 Z3189 118) 122)⟩,⟨⟨(R u75 Z557 75),Z4522,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1490,Z5764,Z1490,Z1490⟩,⟨(R u48 Z2363 48),(R Z7206 u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3446⟩,⟨⟨(R Z749 u11 11),Z4770,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1639 32),(R Z6306 u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2647,Z7489,Z2647,Z2647⟩,Z3699⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5065,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u118 Z1962 118),Z6640,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u122 Z2982 122),(R (R Z7634 u89 89) u99 99),(R u122 Z2982 122),(R u122 Z2982 122)⟩,Z3883⟩⟩,⟨⟨⟨Z309,Z4294,Z309,Z309⟩,⟨Z1315,Z5362,Z1315,Z1315⟩,⟨(R u48 Z2247 48),(R Z7098 u99 99),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3252⟩,⟨⟨(R u68 Z606 68),Z4614,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u32 Z1523 32),Z5852,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2405 48),Z7236,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3496⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4857,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1657 96),Z6361,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u118 Z2775 118),(R Z7512 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3756⟩,⟨⟨(R u118 Z1128 118),Z5133,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z2028 u99 99),Z6891,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7672,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4106,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1178,Z5189,Z1178,Z1178⟩,⟨(R u112 Z2074 112),Z6978,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3086,(R Z7739 u99 99),Z3086,Z3086⟩⟩,⟨⟨Z389,Z4394,Z389,Z389⟩,⟨(R u32 Z1419 32),Z5560,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2295,(R Z7128 u99 99),Z2295,Z2295⟩,Z3322⟩,⟨⟨Z676,Z4698,Z676,Z676⟩,⟨(R u32 Z1575 32),Z6102,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2461 48),Z7407,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3566⟩,⟨⟨Z967,Z4921,Z967,Z967⟩,⟨Z1821,Z6445,Z1821,Z1821⟩,⟨Z2823,Z7562,Z2823,Z2823⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z183 68),Z4174,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1199,Z5236,Z1199,Z1199⟩,⟨Z2145,Z7040,Z2145,Z2145⟩,Z3141⟩,⟨⟨Z498,Z4470,Z498,Z498⟩,⟨(R u96 Z1457 96),Z5714,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2340,Z7169,Z2340,Z2340⟩,Z3399⟩,⟨⟨Z718,Z4744,Z718,Z718⟩,⟨(R u96 Z1607 96),(R Z6197 u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2481 112),(R Z7440 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3652⟩,⟨⟨(R u68 Z1023 68),Z5007,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1942,(R Z6530 u89 89),Z1942,Z1942⟩,⟨Z2873,(R Z7588 u99 99),Z2873,Z2873⟩,Z3869⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4242,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1236 96),Z5274,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2189,Z7081,Z2189,Z2189⟩,(R u122 (R u118 Z3201 118) 122)⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4538,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1507,Z5778,Z1507,Z1507⟩,⟨(R u112 Z2377 112),Z7214,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3456⟩,⟨⟨Z766,Z4775,Z766,Z766⟩,⟨(R u96 Z1645 96),Z6322,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2672,Z7494,Z2672,Z2672⟩,Z3706⟩,⟨⟨(R (R Z1094 u69 69) u117 117),Z5070,(R (R Z1094 u69 69) u117 117),(R (R Z1094 u69 69) u117 117)⟩,⟨Z1977,Z6665,Z1977,Z1977⟩,⟨(R u122 Z2991 122),(R Z7643 u99 99),(R u122 Z2991 122),(R u122 Z2991 122)⟩,Z3974⟩⟩,⟨⟨⟨Z334,Z4310,Z334,Z334⟩,⟨(R u122 Z1352 122),Z5370,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u48 Z2254 48),Z7105,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3256⟩,⟨⟨Z628,Z4634,Z628,Z628⟩,⟨(R u32 Z1533 32),Z5864,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2409 48),(R Z7248 u99 99),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3521⟩,⟨⟨Z883,Z4882,Z883,Z883⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6373,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z7518 u89 89),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3761⟩,⟨⟨(R u118 Z1134 118),Z5141,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u48 Z2038 48),Z6900,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3035,Z7683,Z3035,Z3035⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4122,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1186,Z5198,Z1186,Z1186⟩,⟨Z2084,Z6994,Z2084,Z2084⟩,⟨Z3103,Z7768,Z3103,Z3103⟩⟩,⟨⟨Z459,Z4410,Z459,Z459⟩,⟨(R u32 Z1426 32),Z5597,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2318,Z7136,Z2318,Z2318⟩,Z3335⟩,⟨⟨Z680,Z4714,Z680,Z680⟩,⟨(R u32 Z1579 32),Z6120,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2468 48),(R Z7414 u99 99),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3613⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4926,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u68 Z1857 68),Z6453,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7569 u99 99),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3852⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4190,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1206 32),Z5242,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u122 Z2165 122),(R Z7044 u99 99),(R u122 Z2165 122),(R u122 Z2165 122)⟩,(R Z3155 u117 117)⟩,⟨⟨(R Z506 u73 73),Z4486,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1476,Z5729,Z1476,Z1476⟩,⟨(R u48 Z2349 48),Z7190,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3420⟩,⟨⟨Z723,Z4748,Z723,Z723⟩,⟨(R u32 Z1629 32),Z6209,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2485 112),(R Z7454 u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3660⟩,⟨⟨(R u68 Z1034 68),Z5057,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 Z1951 101),(R Z6574 u99 99),(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R u122 (R u113 Z2921 113) 122),(R Z7601 u99 99),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩,Z3875⟩⟩,⟨⟨⟨Z290,Z4258,Z290,Z290⟩,⟨(R u96 Z1244 96),Z5293,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2214 u11 11),Z7085,(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3228⟩,⟨⟨(R Z588 u11 11),Z4562,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R Z1514 u89 89),Z5788,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2387 112),(R Z7218 u99 99),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3464⟩,⟨⟨Z777,Z4782,Z777,Z777⟩,⟨(R u96 Z1649 96),Z6336,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7500,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3716⟩,⟨⟨Z1101,Z5091,Z1101,Z1101⟩,⟨Z2002,Z6700,Z2002,Z2002⟩,⟨(R u122 (R Z2997 u114 114) 122),Z7651,(R u122 (R Z2997 u114 114) 122),(R u122 (R Z2997 u114 114) 122)⟩,Z3990⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4338,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1364,Z5391,Z1364,Z1364⟩,⟨(R u48 Z2261 48),(R Z7109 u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3261⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4650,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z5872,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2429 112),(R Z7263 u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3528⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4905,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1751,Z6402,Z1751,Z1751⟩,⟨Z2787,Z7527,Z2787,Z2787⟩,Z3765⟩,⟨⟨(R u118 Z1141 118),Z5146,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2045 48),Z6939,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3047 u115 115),(R Z7695 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4142,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1190,Z5211,Z1190,Z1190⟩,⟨Z2110,(R Z7002 u99 99),Z2110,Z2110⟩,⟨Z3113,(R Z7785 u99 99),Z3113,Z3113⟩⟩,⟨⟨Z478,Z4426,Z478,Z478⟩,⟨(R u96 Z1440 96),Z5681,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u101 Z2332 101),(R Z7143 u99 99),(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3375⟩,⟨⟨Z697,Z4730,Z697,Z697⟩,⟨(R u96 Z1599 96),Z6144,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2473 112),Z7422,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3617⟩,⟨⟨Z1004,Z4930,Z1004,Z1004⟩,⟨(R u68 Z1864 68),Z6485,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2862 u54 54),Z7576,(R Z2862 u54 54),(R Z2862 u54 54)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z4210,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨(R u32 Z1215 32),Z5259,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u122 Z2176 122),Z7051,(R u122 Z2176 122),(R u122 Z2176 122)⟩,(R (R Z3179 u54 54) u58 58)⟩,⟨⟨(R Z510 u73 73),Z4506,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1483,Z5744,Z1483,Z1483⟩,⟨(R u48 Z2359 48),Z7200,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3437⟩,⟨⟨(R Z745 u11 11),Z4763,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u32 Z1634 32),Z6294,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),Z7470,(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,Z3677⟩,⟨⟨Z1044,Z5061,Z1044,Z1044⟩,⟨(R u118 (R u101 Z1956 101) 118),(R Z6588 u99 99),(R u118 (R u101 Z1956 101) 118),(R u118 (R u101 Z1956 101) 118)⟩,⟨(R u113 Z2933 113),Z7617,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3879⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4278,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5305,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u75 Z2234 75),Z7094,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3248⟩,⟨⟨(R u75 Z595 75),Z4578,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨Z1519,Z5825,Z1519,Z1519⟩,⟨Z2401,Z7226,Z2401,Z2401⟩,Z3489⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4850,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1653 96),Z6351,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2692 49),Z7505,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3722⟩,⟨⟨(R Z1121 u54 54),Z5110,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u101 Z2017 101),Z6886,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨Z3006,(R Z7659 u99 99),Z3006,Z3006⟩,Z4006⟩⟩,⟨⟨⟨(R Z374 u4 4),Z4358,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u75 Z1394 75),Z5407,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2275 112),Z7116,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z654,Z4666,Z654,Z654⟩,⟨(R u96 Z1557 96),Z6042,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2433 112),Z7289,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3534⟩,⟨⟨(R Z932 u114 114),Z4910,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6413 u99 99),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2796,(R Z7533 u99 99),Z2796,Z2796⟩,Z3773⟩,⟨⟨Z1160,Z5163,Z1160,Z1160⟩,⟨(R u112 Z2058 112),(R Z6950 u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3052,(R (R Z7703 u89 89) u99 99),Z3052,Z3052⟩,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z4094,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,⟨Z1173,Z5184,Z1173,Z1173⟩,⟨(R u112 Z2070 112),Z6964,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3078 u58 58),(R Z7728 u89 89),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R u68 Z380 68),Z4382,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u75 Z1406 75),Z5459,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2286 112),(R Z7124 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4686,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1572,Z6077,Z1572,Z1572⟩,⟨(R u48 Z2456 48),Z7401,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3560⟩,⟨⟨(R u3 Z942 3),Z4917,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u3 Z1783 3),Z6428,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R Z2813 u51 51),Z7551,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4162,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1196,Z5217,Z1196,Z1196⟩,⟨(R (R Z2135 u73 73) u97 97),Z7021,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3132,Z7832,Z3132,Z3132⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4450,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z5707,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2337,Z7159,Z2337,Z2337⟩,Z3394⟩,⟨⟨Z714,Z4737,Z714,Z714⟩,⟨(R u96 Z1604 96),Z6174,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2478 112),Z7430,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3639⟩,⟨⟨Z1019,Z4935,Z1019,Z1019⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R Z6509 u89 89),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 Z2869 118),(R Z7584 u89 89),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z3864⟩⟩,⟨⟨⟨Z263,Z4230,Z263,Z263⟩,⟨(R u96 Z1229 96),Z5266,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u122 Z2181 122),Z7072,(R u122 Z2181 122),(R u122 Z2181 122)⟩,(R u122 Z3190 122)⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4526,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1500,Z5765,Z1500,Z1500⟩,⟨(R u48 Z2364 48),Z7209,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3447⟩,⟨⟨(R u75 Z761 75),Z4771,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1642 32),Z6310,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2648,(R Z7490 u89 89),Z2648,Z2648⟩,Z3701⟩,⟨⟨Z1070,Z5066,Z1070,Z1070⟩,⟨(R u118 Z1966 118),Z6649,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u122 Z2984 122),(R Z7636 u89 89),(R u122 Z2984 122),(R u122 Z2984 122)⟩,Z3884⟩⟩,⟨⟨⟨Z310,Z4298,Z310,Z310⟩,⟨(R Z1330 u58 58),Z5363,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u48 Z2248 48),Z7100,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3253⟩,⟨⟨Z618,Z4618,Z618,Z618⟩,⟨(R u32 Z1530 32),Z5859,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2406 48),Z7237,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3509⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4858,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1658 96),(R Z6365 u99 99),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 Z2776 118),(R (R Z7513 u89 89) u99 99),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3758⟩,⟨⟨(R u118 Z1130 118),Z5137,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2030,Z6894,Z2030,Z2030⟩,⟨Z3029,Z7674,Z3029,Z3029⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4110,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1180,Z5192,Z1180,Z1180⟩,⟨(R u112 Z2076 112),(R (R Z6983 u89 89) u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3087,(R Z7740 u99 99),Z3087,Z3087⟩⟩,⟨⟨(R u68 Z391 68),Z4398,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u32 Z1420 32),Z5562,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2301,Z7130,Z2301,Z2301⟩,Z3328⟩,⟨⟨Z677,Z4702,Z677,Z677⟩,⟨(R u32 Z1576 32),Z6110,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2462 48),Z7410,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3572⟩,⟨⟨(R Z984 u115 115),Z4922,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R Z1843 u4 4),Z6448,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2833,Z7563,Z2833,Z2833⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z184 68),Z4178,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1200,Z5237,Z1200,Z1200⟩,⟨(R Z2159 u58 58),Z7041,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3147⟩,⟨⟨Z501,Z4474,Z501,Z501⟩,⟨(R u96 Z1458 96),Z5716,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u101 Z2341 101),Z7172,(R u101 Z2341 101),(R u101 Z2341 101)⟩,Z3412⟩,⟨⟨Z719,Z4745,Z719,Z719⟩,⟨(R u96 Z1608 96),(R Z6198 u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2482 112),(R Z7444 u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3654⟩,⟨⟨Z1024,Z5053,Z1024,Z1024⟩,⟨(R (R Z1945 u37 37) u54 54),(R Z6536 u99 99),(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R u118 Z2878 118),Z7593,(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3872⟩⟩,⟨⟨⟨Z287,Z4246,Z287,Z287⟩,⟨(R u96 Z1238 96),Z5280,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2201,Z7082,Z2201,Z2201⟩,(R u122 (R u118 Z3202 118) 122)⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4542,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1508,Z5784,Z1508,Z1508⟩,⟨(R u112 Z2378 112),Z7215,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3460⟩,⟨⟨(R u75 Z767 75),Z4777,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1646 96),Z6324,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2673,Z7495,Z2673,Z2673⟩,Z3708⟩,⟨⟨Z1095,Z5071,Z1095,Z1095⟩,⟨Z1996,Z6668,Z1996,Z1996⟩,⟨(R u122 (R Z2993 u114 114) 122),Z7645,(R u122 (R Z2993 u114 114) 122),(R u122 (R Z2993 u114 114) 122)⟩,Z3978⟩⟩,⟨⟨⟨Z335,Z4314,Z335,Z335⟩,⟨(R u122 Z1353 122),Z5374,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2255 48),Z7106,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3258⟩,⟨⟨Z634,Z4638,Z634,Z634⟩,⟨(R u32 Z1534 32),Z5869,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2410 48),Z7256,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3522⟩,⟨⟨Z894,Z4900,Z894,Z894⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6377,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7520 u89 89),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3762⟩,⟨⟨(R u118 Z1137 118),Z5143,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u48 Z2039 48),(R Z6908 u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3041,Z7684,Z3041,Z3041⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4126,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1187,Z5200,Z1187,Z1187⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6997,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3105,(R Z7778 u99 99),Z3105,Z3105⟩⟩,⟨⟨Z471,Z4414,Z471,Z471⟩,⟨(R u32 Z1430 32),Z5603,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2319 u37 37),(R Z7138 u99 99),(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3337⟩,⟨⟨Z693,Z4718,Z693,Z693⟩,⟨(R u32 Z1580 32),Z6121,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2469 48),Z7416,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3614⟩,⟨⟨Z989,Z4927,Z989,Z989⟩,⟨(R u68 Z1859 68),(R Z6457 u99 99),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2838 u115 115),Z7571,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z4194,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨(R u32 Z1209 32),Z5247,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u122 Z2168 122),Z7046,(R u122 Z2168 122),(R u122 Z2168 122)⟩,(R Z3156 u117 117)⟩,⟨⟨(R Z507 u73 73),Z4490,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1477,Z5731,Z1477,Z1477⟩,⟨(R u48 Z2350 48),(R Z7193 u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3432⟩,⟨⟨Z724,Z4749,Z724,Z724⟩,⟨(R u32 Z1630 32),Z6212,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2487 112),(R Z7457 u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3672⟩,⟨⟨(R u68 Z1035 68),Z5058,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u118 (R u101 Z1953 101) 118),(R Z6576 u99 99),(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨(R u122 (R u113 Z2924 113) 122),(R Z7603 u99 99),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩,Z3876⟩⟩,⟨⟨⟨Z293,Z4266,Z293,Z293⟩,⟨(R u96 Z1245 96),Z5298,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u75 Z2219 75),(R Z7086 u99 99),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3234⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4566,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R Z1515 u89 89),Z5800,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2389 112),Z7220,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3465⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4802,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1650 96),Z6342,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7501 u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3718⟩,⟨⟨Z1103,Z5097,Z1103,Z1103⟩,⟨(R u101 Z2006 101),Z6710,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨(R u122 (R Z2998 u114 114) 122),(R Z7653 u99 99),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩,Z3994⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4342,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1371,Z5393,Z1371,Z1371⟩,⟨(R u112 Z2269 112),Z7111,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3262⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4654,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1548 96),Z5879,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2430 112),(R Z7264 u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3530⟩,⟨⟨Z920,Z4906,Z920,Z920⟩,⟨(R (R Z1759 u97 97) u114 114),Z6403,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2790,Z7529,Z2790,Z2790⟩,Z3767⟩,⟨⟨Z1142,Z5147,Z1142,Z1142⟩,⟨(R u48 Z2047 48),Z6945,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3049 u115 115),(R (R Z7698 u89 89) u99 99),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4146,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1191,Z5212,Z1191,Z1191⟩,⟨Z2121,(R Z7008 u99 99),Z2121,Z2121⟩,⟨Z3115,(R Z7792 u99 99),Z3115,Z3115⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4430,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1444 96),Z5684,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2333,(R Z7144 u99 99),Z2333,Z2333⟩,Z3376⟩,⟨⟨Z702,Z4733,Z702,Z702⟩,⟨(R u96 Z1600 96),Z6148,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2474 112),Z7424,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3618⟩,⟨⟨(R Z1010 u4 4),Z4931,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R Z1865 u99 99),Z6490,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R Z2864 u54 54),Z7577,(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4214,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u32 Z1216 32),Z5261,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2177,Z7052,Z2177,Z2177⟩,(R (R Z3180 u54 54) u58 58)⟩,⟨⟨(R u75 Z544 75),Z4510,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1484,Z5745,Z1484,Z1484⟩,⟨(R u48 Z2360 48),Z7202,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3439⟩,⟨⟨(R Z746 u11 11),Z4767,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1636 32),Z6298,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2628,Z7472,Z2628,Z2628⟩,Z3680⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5062,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u101 Z1957 101),(R Z6596 u99 99),(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R u113 Z2936 113),Z7621,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3880⟩⟩,⟨⟨⟨Z300,Z4282,Z300,Z300⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5306,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2236 u99 99),Z7095,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3249⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4582,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u32 Z1520 32),Z5827,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2402 48),(R Z7229 u99 99),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3491⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4852,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1654 96),Z6353,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2694 49),Z7508,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3733⟩,⟨⟨Z1122,Z5116,Z1122,Z1122⟩,⟨(R u101 Z2018 101),Z6888,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z3009,Z7667,Z3009,Z3009⟩,Z4010⟩⟩,⟨⟨⟨(R Z375 u4 4),Z4366,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1395,Z5413,Z1395,Z1395⟩,⟨(R u112 Z2279 112),Z7117,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z660,Z4670,Z660,Z660⟩,⟨(R u96 Z1558 96),Z6054,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2434 112),Z7292,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3540⟩,⟨⟨(R Z933 u114 114),Z4911,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6415 u99 99),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2797,(R Z7535 u99 99),Z2797,Z2797⟩,Z3774⟩,⟨⟨Z1161,Z5167,Z1161,Z1161⟩,⟨(R u112 Z2061 112),Z6959,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3073 u58 58),(R (R Z7704 u89 89) u99 99),(R Z3073 u58 58),(R Z3073 u58 58)⟩,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4098,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1175,Z5185,Z1175,Z1175⟩,⟨(R u112 Z2071 112),Z6967,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 Z3080 122),(R Z7729 u89 89),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨(R u68 Z385 68),Z4386,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R Z1408 u89 89),Z5537,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2287 112),(R Z7126 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4690,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1573 32),Z6080,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2458 48),(R Z7402 u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3561⟩,⟨⟨(R u3 Z944 3),Z4918,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6436,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2821,Z7553,Z2821,Z2821⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z181 68),Z4166,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1197,Z5222,Z1197,Z1197⟩,⟨Z2136,Z7038,Z2136,Z2136⟩,⟨Z3134,Z7839,Z3134,Z3134⟩⟩,⟨⟨Z496,Z4458,Z496,Z496⟩,⟨(R u96 Z1452 96),Z5712,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u101 Z2338 101),Z7161,(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3395⟩,⟨⟨Z715,Z4738,Z715,Z715⟩,⟨(R u96 Z1605 96),Z6177,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2479 112),Z7433,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3641⟩,⟨⟨(R u68 Z1021 68),Z4936,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R Z6512 u89 89),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 Z2870 118),(R Z7586 u89 89),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3866⟩⟩,⟨⟨⟨Z267,Z4234,Z267,Z267⟩,⟨(R u96 Z1232 96),Z5267,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u122 Z2182 122),Z7075,(R u122 Z2182 122),(R u122 Z2182 122)⟩,(R u122 Z3191 122)⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4530,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1501,Z5766,Z1501,Z1501⟩,⟨(R u112 Z2375 112),Z7211,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3451⟩,⟨⟨(R u75 Z762 75),Z4773,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1643 96),(R Z6314 u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7491,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3703⟩,⟨⟨(R (R Z1091 u69 69) u117 117),Z5068,(R (R Z1091 u69 69) u117 117),(R (R Z1091 u69 69) u117 117)⟩,⟨(R u118 Z1969 118),Z6652,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u122 Z2985 122),(R Z7639 u89 89),(R u122 Z2985 122),(R u122 Z2985 122)⟩,Z3885⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4302,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R Z1333 u58 58),Z5365,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2249 48),Z7101,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3254⟩,⟨⟨Z621,Z4626,Z621,Z621⟩,⟨(R u32 Z1531 32),Z5861,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2407 48),(R (R Z7239 u89 89) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3510⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4865,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,(R Z6366 u99 99),Z1712,Z1712⟩,⟨(R u118 Z2780 118),(R Z7515 u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3759⟩,⟨⟨(R u118 Z1131 118),Z5139,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u48 Z2032 48),Z6897,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3031,Z7676,Z3031,Z3031⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4114,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1184,Z5194,Z1184,Z1184⟩,⟨Z2079,(R Z6985 u89 89),Z2079,Z2079⟩,⟨(R u122 Z3092 122),Z7752,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R u68 Z392 68),Z4402,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u32 Z1424 32),Z5563,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2311,Z7133,Z2311,Z2311⟩,Z3331⟩,⟨⟨Z678,Z4706,Z678,Z678⟩,⟨(R u32 Z1577 32),Z6114,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2464 48),Z7411,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3589⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4923,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1844 u4 4),(R Z6449 u89 89),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7567 u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4182,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1201,Z5239,Z1201,Z1201⟩,⟨(R Z2162 u58 58),(R Z7042 u89 89),(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R Z3152 u117 117)⟩,⟨⟨Z503,Z4478,Z503,Z503⟩,⟨Z1466,Z5720,Z1466,Z1466⟩,⟨Z2344,Z7188,Z2344,Z2344⟩,Z3417⟩,⟨⟨Z720,Z4746,Z720,Z720⟩,⟨(R u32 Z1627 32),(R Z6200 u99 99),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2483 112),Z7449,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3656⟩,⟨⟨(R u68 Z1025 68),Z5055,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R Z1948 u37 37) u54 54),Z6541,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u118 Z2879 118),Z7596,(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3873⟩⟩,⟨⟨⟨Z288,Z4250,Z288,Z288⟩,⟨(R u96 Z1241 96),Z5287,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2203,Z7083,Z2203,Z2203⟩,Z3211⟩,⟨⟨Z565,Z4546,Z565,Z565⟩,⟨Z1512,Z5785,Z1512,Z1512⟩,⟨(R u112 Z2385 112),(R Z7216 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3462⟩,⟨⟨(R u75 Z768 75),Z4778,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1647 96),Z6328,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2674,Z7497,Z2674,Z2674⟩,Z3710⟩,⟨⟨Z1096,Z5072,Z1096,Z1096⟩,⟨Z1997,Z6672,Z1997,Z1997⟩,⟨(R u122 (R Z2994 u114 114) 122),Z7648,(R u122 (R Z2994 u114 114) 122),(R u122 (R Z2994 u114 114) 122)⟩,Z3982⟩⟩,⟨⟨⟨Z336,Z4322,Z336,Z336⟩,⟨(R Z1354 u89 89),Z5380,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2259 48),(R Z7107 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3259⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4642,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z5870,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2411 48),(R Z7258 u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3524⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4903,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6397,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7521 u89 89),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3763⟩,⟨⟨Z1138,Z5144,Z1138,Z1138⟩,⟨(R u48 Z2041 48),Z6913,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3044,Z7687,Z3044,Z3044⟩,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4134,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1188,Z5202,Z1188,Z1188⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6999,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3108,(R Z7780 u99 99),Z3108,Z3108⟩⟩,⟨⟨Z472,Z4418,Z472,Z472⟩,⟨(R u32 Z1431 32),Z5658,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u101 Z2326 101),(R Z7139 u99 99),(R u101 Z2326 101),(R u101 Z2326 101)⟩,Z3339⟩,⟨⟨Z694,Z4722,Z694,Z694⟩,⟨(R u32 Z1581 32),(R Z6126 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2471 48),Z7419,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3615⟩,⟨⟨Z993,Z4928,Z993,Z993⟩,⟨(R u68 Z1860 68),Z6465,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2839 u115 115) u117 117),Z7572,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3855⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z4198,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R u32 Z1210 32),Z5253,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u122 Z2170 122),Z7047,(R u122 Z2170 122),(R u122 Z2170 122)⟩,(R Z3157 u117 117)⟩,⟨⟨(R Z508 u73 73),Z4498,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1480,Z5733,Z1480,Z1480⟩,⟨(R u48 Z2351 48),Z7195,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3433⟩,⟨⟨Z739,Z4751,Z739,Z739⟩,⟨(R u32 Z1632 32),Z6230,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7459 u99 99),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3674⟩,⟨⟨Z1037,Z5059,Z1037,Z1037⟩,⟨(R u101 Z1954 101),(R Z6577 u99 99),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u122 (R u113 Z2927 113) 122),(R Z7604 u99 99),(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩,Z3877⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4270,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1247 96),Z5303,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u75 Z2225 75),Z7088,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3235⟩,⟨⟨(R Z591 u4 4),Z4570,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R Z1517 u89 89),Z5816,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2390 112),Z7223,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3467⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4812,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1651 96),Z6346,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7502,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3719⟩,⟨⟨(R Z1117 u54 54),Z5100,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R u101 Z2007 101),Z6712,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2999,(R Z7656 u99 99),Z2999,Z2999⟩,Z3998⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4346,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1375,Z5394,Z1375,Z1375⟩,⟨(R u112 Z2273 112),Z7112,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3264⟩,⟨⟨Z647,Z4658,Z647,Z647⟩,⟨(R u96 Z1549 96),Z5895,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2431 112),Z7277,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3531⟩,⟨⟨Z926,Z4907,Z926,Z926⟩,⟨(R Z1760 u97 97),(R Z6406 u89 89),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2791,Z7530,Z2791,Z2791⟩,Z3769⟩,⟨⟨Z1148,Z5158,Z1148,Z1148⟩,⟨(R u48 Z2048 48),Z6946,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3050 u115 115),(R (R Z7699 u89 89) u99 99),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R (R u3 Z113 3) u4 4) u11 11),Z4150,(R (R (R u3 Z113 3) u4 4) u11 11),(R (R (R u3 Z113 3) u4 4) u11 11)⟩,⟨Z1193,Z5213,Z1193,Z1193⟩,⟨(R (R Z2131 u73 73) u97 97),Z7016,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3121,(R Z7793 u99 99),Z3121,Z3121⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4438,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1445 96),Z5692,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2334,Z7152,Z2334,Z2334⟩,Z3378⟩,⟨⟨Z703,Z4734,Z703,Z703⟩,⟨(R u96 Z1601 96),Z6156,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2475 112),(R Z7425 u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3619⟩,⟨⟨(R Z1014 u4 4),Z4932,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1899 101),(R (R Z6497 u89 89) u99 99),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2865,(R Z7578 u89 89),Z2865,Z2865⟩,Z3861⟩⟩,⟨⟨⟨Z247,Z4218,Z247,Z247⟩,⟨(R u32 Z1218 32),Z5263,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u122 Z2178 122),Z7069,(R u122 Z2178 122),(R u122 Z2178 122)⟩,(R Z3182 u54 54)⟩,⟨⟨(R u75 Z545 75),Z4514,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1485,Z5746,Z1485,Z1485⟩,⟨(R u48 Z2361 48),Z7203,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3441⟩,⟨⟨(R Z747 u11 11),Z4768,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1637 32),Z6300,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2645,Z7477,Z2645,Z2645⟩,Z3684⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5063,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u118 (R u101 Z1958 101) 118),(R Z6600 u99 99),(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨(R u122 Z2973 122),Z7629,(R u122 Z2973 122),(R u122 Z2973 122)⟩,Z3881⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4286,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1307,Z5309,Z1307,Z1307⟩,⟨Z2242,(R Z7096 u89 89),Z2242,Z2242⟩,Z3250⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4586,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u32 Z1521 32),Z5832,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2403 48),Z7231,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3493⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4854,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1655 96),(R Z6357 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u49 Z2699 49),Z7510,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3735⟩,⟨⟨(R u118 Z1125 118),Z5122,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u101 Z2019 101),Z6889,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z3018,Z7669,Z3018,Z3018⟩,Z4014⟩⟩,⟨⟨⟨Z377,Z4370,Z377,Z377⟩,⟨(R u75 Z1396 75),Z5414,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2280 112),(R Z7118 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4674,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1559 96),(R Z6058 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2435 112),Z7398,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3553⟩,⟨⟨(R Z934 u114 114),Z4913,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1770,(R Z6416 u99 99),Z1770,Z1770⟩,⟨Z2801,(R Z7537 u99 99),Z2801,Z2801⟩,Z3794⟩,⟨⟨Z1163,Z5173,Z1163,Z1163⟩,⟨(R u112 Z2064 112),(R Z6960 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3074 u58 58),(R Z7716 u89 89),(R Z3074 u58 58),(R Z3074 u58 58)⟩,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4102,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1177,Z5186,Z1177,Z1177⟩,⟨(R u112 Z2073 112),(R Z6973 u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 Z3081 122),(R Z7737 u99 99),(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨(R u68 Z386 68),Z4390,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u32 Z1418 32),Z5543,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2292,(R Z7127 u89 89),Z2292,Z2292⟩,Z3318⟩,⟨⟨Z671,Z4694,Z671,Z671⟩,⟨(R u32 Z1574 32),Z6098,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2460 48),Z7404,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3564⟩,⟨⟨(R u3 Z953 3),Z4919,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1818,Z6444,Z1818,Z1818⟩,⟨Z2822,Z7555,Z2822,Z2822⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4170,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1198,Z5230,Z1198,Z1198⟩,⟨Z2141,Z7039,Z2141,Z2141⟩,⟨Z3135,Z7851,Z3135,Z3135⟩⟩,⟨⟨Z497,Z4466,Z497,Z497⟩,⟨(R u96 Z1456 96),Z5713,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u101 Z2339 101),Z7168,(R u101 Z2339 101),(R u101 Z2339 101)⟩,Z3397⟩,⟨⟨Z716,Z4740,Z716,Z716⟩,⟨(R u96 Z1606 96),Z6185,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2480 112),(R (R Z7435 u89 89) u99 99),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3644⟩,⟨⟨Z1022,Z5001,Z1022,Z1022⟩,⟨Z1924,(R Z6520 u89 89),Z1924,Z1924⟩,⟨Z2872,(R Z7587 u89 89),Z2872,Z2872⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4238,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1235 96),Z5272,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2184,Z7078,Z2184,Z2184⟩,(R u118 Z3193 118)⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4534,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1502,Z5767,Z1502,Z1502⟩,⟨(R u112 Z2376 112),Z7213,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3452⟩,⟨⟨(R u75 Z763 75),Z4774,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1644 96),(R Z6316 u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2671,(R Z7492 u99 99),Z2671,Z2671⟩,Z3704⟩,⟨⟨(R (R Z1093 u69 69) u117 117),Z5069,(R (R Z1093 u69 69) u117 117),(R (R Z1093 u69 69) u117 117)⟩,⟨(R u118 Z1970 118),Z6660,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u122 Z2988 122),(R Z7642 u89 89),(R u122 Z2988 122),(R u122 Z2988 122)⟩,Z3886⟩⟩,⟨⟨⟨Z320,Z4306,Z320,Z320⟩,⟨(R u122 Z1349 122),Z5369,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u48 Z2253 48),Z7103,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3255⟩,⟨⟨Z622,Z4630,Z622,Z622⟩,⟨(R u32 Z1532 32),Z5862,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2408 48),(R Z7246 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3515⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4875,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,(R Z6368 u99 99),Z1723,Z1723⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z7516 u89 89),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3760⟩,⟨⟨Z1133,Z5140,Z1133,Z1133⟩,⟨(R u48 Z2035 48),Z6899,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3032,Z7677,Z3032,Z3032⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4118,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1185,Z5197,Z1185,Z1185⟩,⟨Z2083,(R Z6992 u99 99),Z2083,Z2083⟩,⟨(R u122 Z3094 122),Z7765,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z403,Z4406,Z403,Z403⟩,⟨(R u32 Z1425 32),Z5565,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2314,Z7135,Z2314,Z2314⟩,Z3333⟩,⟨⟨Z679,Z4710,Z679,Z679⟩,⟨(R u32 Z1578 32),Z6115,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2467 48),(R Z7412 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3594⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4924,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1856,(R Z6450 u89 89),Z1856,Z1856⟩,⟨(R (R Z2835 u115 115) u117 117),Z7568,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z186 68),Z4186,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1203 32),Z5241,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2164,Z7043,Z2164,Z2164⟩,(R Z3153 u117 117)⟩,⟨⟨Z504,Z4482,Z504,Z504⟩,⟨Z1473,Z5727,Z1473,Z1473⟩,⟨Z2348,Z7189,Z2348,Z2348⟩,Z3418⟩,⟨⟨Z721,Z4747,Z721,Z721⟩,⟨(R u32 Z1628 32),Z6208,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2484 112),Z7451,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3658⟩,⟨⟨(R u68 Z1031 68),Z5056,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R Z1950 u54 54),Z6561,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2891,(R Z7598 u99 99),Z2891,Z2891⟩,Z3874⟩⟩,⟨⟨⟨Z289,Z4254,Z289,Z289⟩,⟨(R u96 Z1242 96),Z5291,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2212 u11 11),(R Z7084 u89 89),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3222⟩,⟨⟨(R (R Z587 u4 4) u11 11),Z4550,(R (R Z587 u4 4) u11 11),(R (R Z587 u4 4) u11 11)⟩,⟨(R Z1513 u89 89),Z5787,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2386 112),Z7217,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3463⟩,⟨⟨Z774,Z4779,Z774,Z774⟩,⟨(R u96 Z1648 96),Z6334,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2675 u114 114) u115 115),Z7499,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3715⟩,⟨⟨Z1100,Z5083,Z1100,Z1100⟩,⟨(R Z2001 u37 37),Z6696,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R u122 (R Z2996 u114 114) 122),Z7650,(R u122 (R Z2996 u114 114) 122),(R u122 (R Z2996 u114 114) 122)⟩,Z3986⟩⟩,⟨⟨⟨Z346,Z4326,Z346,Z346⟩,⟨Z1360,Z5381,Z1360,Z1360⟩,⟨(R u48 Z2260 48),Z7108,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3260⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4646,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z5871,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2428 112),(R Z7261 u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3525⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4904,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1749,Z6401,Z1749,Z1749⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z7522 u99 99),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3764⟩,⟨⟨(R u118 Z1139 118),Z5145,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u48 Z2044 48),Z6915,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3046 u115 115),(R (R Z7688 u89 89) u99 99),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4138,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1189,Z5203,Z1189,Z1189⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7000,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3109,(R Z7781 u99 99),Z3109,Z3109⟩⟩,⟨⟨Z475,Z4422,Z475,Z475⟩,⟨(R u32 Z1432 32),Z5671,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u101 Z2330 101),(R Z7141 u99 99),(R u101 Z2330 101),(R u101 Z2330 101)⟩,Z3340⟩,⟨⟨Z695,Z4726,Z695,Z695⟩,⟨(R u32 Z1582 32),(R Z6136 u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2472 112),Z7421,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3616⟩,⟨⟨Z1002,Z4929,Z1002,Z1002⟩,⟨(R u68 Z1863 68),Z6469,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2840,Z7574,Z2840,Z2840⟩,Z3858⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z4202,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨(R u32 Z1212 32),Z5258,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u122 Z2172 122),Z7049,(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3158⟩,⟨⟨(R Z509 u73 73),Z4502,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1482,Z5743,Z1482,Z1482⟩,⟨(R u48 Z2352 48),Z7198,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3434⟩,⟨⟨Z740,Z4757,Z740,Z740⟩,⟨(R u32 Z1633 32),Z6293,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2519 113),(R Z7460 u99 99),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3675⟩,⟨⟨Z1042,Z5060,Z1042,Z1042⟩,⟨(R u101 Z1955 101),(R Z6580 u99 99),(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R u113 Z2930 113),Z7614,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3878⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4274,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5304,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u75 Z2231 75),Z7091,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3236⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4574,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R Z1518 u89 89),Z5824,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2399,Z7225,Z2399,Z2399⟩,Z3488⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4827,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1652 96),Z6349,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2679 u115 115),(R Z7503 u99 99),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3721⟩,⟨⟨(R Z1119 u54 54),Z5101,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2013,Z6884,Z2013,Z2013⟩,⟨Z3005,(R Z7658 u99 99),Z3005,Z3005⟩,Z4002⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4354,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1385 u11 11),Z5395,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2274 112),Z7114,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z648,Z4662,Z648,Z648⟩,⟨(R u96 Z1556 96),Z5951,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2432 112),Z7282,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3533⟩,⟨⟨Z930,Z4908,Z930,Z930⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6408 u89 89),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2795,(R Z7532 u99 99),Z2795,Z2795⟩,Z3771⟩,⟨⟨Z1152,Z5160,Z1152,Z1152⟩,⟨(R u48 Z2050 48),Z6947,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3051 u115 115),(R (R Z7701 u89 89) u99 99),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u68 Z178 68),Z4154,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1194,Z5215,Z1194,Z1194⟩,⟨(R (R Z2133 u73 73) u97 97),Z7018,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3125,(R Z7796 u99 99),Z3125,Z3125⟩⟩,⟨⟨(R Z482 u9 9),Z4442,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u96 Z1446 96),Z5704,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u101 Z2335 101),Z7154,(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3392⟩,⟨⟨Z705,Z4735,Z705,Z705⟩,⟨(R u96 Z1602 96),Z6164,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2476 112),Z7427,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3620⟩,⟨⟨(R Z1015 u4 4),Z4933,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R (R Z6498 u89 89) u99 99),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R Z2866 u54 54),(R (R Z7579 u89 89) u99 99),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3862⟩⟩,⟨⟨⟨Z261,Z4222,Z261,Z261⟩,⟨(R u32 Z1219 32),Z5264,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u122 Z2179 122),Z7070,(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R (R Z3184 u54 54) u58 58)⟩,⟨⟨(R u75 Z548 75),Z4518,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1486,Z5747,Z1486,Z1486⟩,⟨(R u48 Z2362 48),(R Z7204 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3445⟩,⟨⟨Z748,Z4769,Z748,Z748⟩,⟨(R u32 Z1638 32),Z6302,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2646,Z7485,Z2646,Z2646⟩,Z3697⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5064,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u118 (R u101 Z1960 101) 118),Z6632,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨(R u122 Z2978 122),Z7632,(R u122 Z2978 122),(R u122 Z2978 122)⟩,Z3882⟩⟩,⟨⟨⟨Z308,Z4290,Z308,Z308⟩,⟨Z1312,Z5312,Z1312,Z1312⟩,⟨(R u48 Z2243 48),Z7097,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3251⟩,⟨⟨(R u75 Z601 75),Z4606,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1522 32),Z5836,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2404 48),Z7234,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3495⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4855,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1656 96),(R Z6358 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u118 Z2774 118),Z7511,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3737⟩,⟨⟨Z1127,Z5127,Z1127,Z1127⟩,⟨Z2023,(R Z6890 u89 89),Z2023,Z2023⟩,⟨(R (R Z3020 u51 51) u57 57),Z7671,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4018⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4374,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u75 Z1403 75),Z5416,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2281 112),(R (R Z7119 u89 89) u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4678,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1560 96),Z6061,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2436 112),Z7399,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3555⟩,⟨⟨Z936,Z4915,Z936,Z936⟩,⟨(R u3 Z1772 3),Z6422,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2807,(R Z7538 u99 99),Z2807,Z2807⟩,Z3820⟩,⟨⟨Z1164,Z5176,Z1164,Z1164⟩,⟨(R u112 Z2065 112),Z6961,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3075 u58 58),(R Z7717 u89 89),(R Z3075 u58 58),(R Z3075 u58 58)⟩,Z4086⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25549 ok25549)
