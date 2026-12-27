import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s41794 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3473695) (lf 1044912086343630860) (lf 2113540)) (node (lf 1044936280432255142) (lf 7527046284777389129752) (lf 909834881834975282) (lf 1044936280432255142)) (node (lf 128107132035269) (lf 7896044225443127574568) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 1157515274120101908) (lf 1908841) (lf 1908841))) (node (node (lf 927837191354318991) (lf 3375437) (lf 7453367389375915655182) (lf 927837191354318991)) (node (lf 16174686377) (lf 6641539521041959993372) (lf 1126030756914511954) (lf 16174686377)) (node (lf 100949364644900102929432590) (lf 7600896323561772761134) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192058063) (lf 1157554857613033508) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 101715094462613) (lf 3473789) (lf 693636809342795798) (lf 101715094462613)) (node (lf 67624193450035) (lf 7896134290838605381660) (lf 67624193450035) (lf 67624193450035)) (node (lf 1777753) (lf 8043735281518988918842) (lf 1777753) (lf 1777753)) (node (lf 136354878636214) (lf 1126027460996972648) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 122606218076311) (lf 9371765723749927010320) (lf 747687701452734500) (lf 122606218076311)) (node (lf 466993) (lf 9297996769550045495326) (lf 466993) (lf 466993)) (node (lf 16980353237) (lf 141303216979976) (lf 16980353237) (lf 16980353237)) (node (lf 1056881) (lf 909834881834975240) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1630375) (lf 3162411) (lf 1062926485121810444) (lf 1630375)) (node (lf 97318390243469) (lf 6715425574329711493144) (lf 1126010965704917042) (lf 97318390243469)) (node (lf 129207314800843) (lf 7896161319033439420456) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465768) (lf 1157554856539291668) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 936836693155233932) (lf 3391835) (lf 675621311321653268) (lf 936836693155233932)) (node (lf 101716973625493) (lf 6862945485923151052828) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 9298086850338686091310) (lf 5436448841) (lf 5436448841)) (node (lf 9372026984762097385646) (lf 108862456250418) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1270064576834289691) (lf 7822104113566684741648) (lf 1071939182068645910) (lf 1270064576834289691)) (node (lf 4094124085) (lf 6346436652957855711262) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 9372062994310682837068) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979451) (lf 78068681129992) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319057) (lf 9372026932528314974224) (lf 882795692421578788) (lf 1319057)) (node (lf 1450145) (lf 8855364983772758523934) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 88520081686540) (lf 14967070935) (lf 14967070935)) (node (lf 3350935) (lf 1071984262045827080) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42333143965709) (lf 3391797) (lf 7453160223793056235534) (lf 42333143965709)) (node (lf 7449468967) (lf 7896044216647034552344) (lf 8560199085085080240196) (lf 7449468967)) (node (lf 114912724082829) (lf 7600869300864496861228) (lf 114912724082829) (lf 114912724082829)) (node (lf 1639378441600868428) (lf 1157555956185153558) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 117110136348821) (lf 3178861) (lf 7231871355800711905300) (lf 117110136348821)) (node (lf 11437260579666835849238) (lf 6862972507520915324956) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 50033618231379) (lf 7822320306140008218676) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445818464107210014928) (lf 107762944720964) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 51129237020685) (lf 6346391609265000529936) (lf 9224443976037650251798) (lf 51129237020685)) (node (lf 16980091061) (lf 7600833264370896437278) (lf 16980091061) (lf 16980091061)) (node (lf 67626072629275) (lf 9372081028500401651824) (lf 67626072629275) (lf 67626072629275)) (node (lf 1144052309766652090) (lf 82468875190280) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1324087980348211239) (lf 6420178589958019465240) (lf 1071946878650302500) (lf 1324087980348211239)) (node (lf 14228750533) (lf 9372026940224896368670) (lf 14228750533) (lf 14228750533)) (node (lf 1056861) (lf 1071945231396356108) (lf 1056861) (lf 1056861)) (node (lf 3293455) (lf 7231790286609372577804) (lf 3293455) (lf 3293455)))) (node (node (node (lf 25840603766799) (lf 3195205) (lf 8707601871202370748430) (lf 25840603766799)) (node (lf 3288719401) (lf 8043708241229526974488) (lf 1062958370959016006) (lf 3288719401)) (node (lf 8707854109071898132620) (lf 7600977387255553949740) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080994218401956012) (lf 1044923634571608090) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 118208171548823) (lf 3539313) (lf 882786896328556564) (lf 118208171548823)) (node (lf 8120639513) (lf 7379535384781250838556) (lf 8120639513) (lf 8120639513)) (node (lf 121510330671253) (lf 9371873831031705026614) (lf 121510330671253) (lf 121510330671253)) (node (lf 16644735156) (lf 111061479604298) (lf 16644735156) (lf 16644735156))) (node (node (lf 8117414157133615890572) (lf 7379472327789397770256) (lf 1071941381091901466) (lf 8117414157133615890572)) (node (lf 12819325103) (lf 8043591150937750011934) (lf 12819325103) (lf 12819325103)) (node (lf 1810525) (lf 90170758299656) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 1071946878649925640) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241189) (lf 6641584554839210524696) (lf 8560172046994641551398) (lf 57727112241189)) (node (lf 48933166964805) (lf 7822230227550390878248) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777825) (lf 1157536164438687758) (lf 1777825) (lf 1777825)) (node (lf 3473689) (lf 8559982881516640485388) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 4630585349) (lf 3195173) (lf 882782498282045452) (lf 4630585349)) (node (lf 163831125229612) (lf 6715398552731947221016) (lf 1071964470836232242) (lf 163831125229612)) (node (lf 1044949476249747652) (lf 7822320299542938452008) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500509225) (lf 88520618557460) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44531361898509) (lf 3359055) (lf 8781532962685419290638) (lf 44531361898509)) (node (lf 3691421747) (lf 7526983236581629083676) (lf 3691421747) (lf 3691421747)) (node (lf 122609439694991) (lf 9371783754641110941742) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507191861423) (lf 891803996489564198) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 972865490711134356) (lf 3383707) (lf 7453223278585886048278) (lf 972865490711134356)) (node (lf 8254873651) (lf 8043735265026314502172) (lf 8254873651) (lf 8254873651)) (node (lf 5973401625) (lf 9298140900131284402234) (lf 5973401625) (lf 5973401625)) (node (lf 1693423836756508760) (lf 1126030759531855982) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 8191075032088930599054) (lf 7600959357463881646096) (lf 8781397866791225835556) (lf 8191075032088930599054)) (node (lf 1564861) (lf 7822320294045380313118) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 725160913262510092) (lf 16980353181) (lf 16980353181)) (node (lf 2105585) (lf 1126007667169984520) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40133315338245) (lf 3309867) (lf 8781695091172493295628) (lf 40133315338245)) (node (lf 130304812884133) (lf 6863008534118911098904) (lf 137447141425202) (lf 130304812884133)) (node (lf 128657491853515) (lf 9298122875837170237480) (lf 128657491853515) (lf 128657491853515)) (node (lf 16040960235) (lf 1157516373765963798) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 3375457) (lf 7231817312605183361044) (lf 1220629)) (node (lf 12685058213) (lf 8043537106642709839900) (lf 12685058213) (lf 12685058213)) (node (lf 5436416017) (lf 9371900848231422787630) (lf 5436416017) (lf 5436416017)) (node (lf 62129856946257) (lf 141300800766002) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 120409073901723) (lf 6420169578360718196752) (lf 8781532967083465801750) (lf 120409073901723)) (node (lf 4094074925) (lf 7379454321087469649950) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 9371909873022863589454) (lf 16711884953) (lf 16711884953)) (node (lf 69827243499579) (lf 1044913185854963720) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 29140078338053) (lf 6346382606463792283672) (lf 9224254832549881741348) (lf 29140078338053)) (node (lf 1613893) (lf 8043735266125826129950) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 882782501436162060) (lf 14967038159) (lf 14967038159)) (node (lf 3514795) (lf 639588116256112652) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9887797121270329483268) (lf 3522871) (lf 9224047654872394416142) (lf 9887797121270329483268)) (node (lf 91277957943850287122137102) (lf 7822320290746845429784) (lf 1044942872669470788) (lf 91277957943850287122137102)) (node (lf 130306960629963) (lf 8855247897879028072492) (lf 130306960629963) (lf 130306960629963)) (node (lf 1639378441399271468) (lf 747686059164614682) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 116560313417877) (lf 3162479) (lf 8781397857995132813332) (lf 116560313417877)) (node (lf 12282290327) (lf 7895990175650529263644) (lf 12282290327) (lf 12282290327)) (node (lf 1522266157846528083) (lf 9372026952319524274228) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9445818463007429755056) (lf 1126007669787672644) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 85837127663781805736280076) (lf 7526983229984559317008) (lf 738675006787321882) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 6641611579735509680158) (lf 1564735) (lf 1564735)) (node (lf 138003542139083) (lf 88520619204628) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227553884) (lf 84665750994952) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 100617059377319) (lf 7379409281792660979736) (lf 9224434976534976888868) (lf 100617059377319)) (node (lf 179225630408775) (lf 7600833269868454576168) (lf 179225630408775) (lf 179225630408775)) (node (lf 106390194915959185433296928) (lf 1157506477624295438) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457297) (lf 9224038646573628030988) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1216014783430656015) (lf 3162439) (lf 7453232281387094294542) (lf 1216014783430656015)) (node (lf 7583703085) (lf 9371873814539030609944) (lf 8781713137456840015942) (lf 7583703085)) (node (lf 44535523139599) (lf 8043708252224643252268) (lf 44535523139599) (lf 44535523139599)) (node (lf 69826572574799) (lf 1157562553523453978) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118209782210711) (lf 3408249) (lf 891794095583313940) (lf 118209782210711)) (node (lf 12416622761) (lf 7896044218846057807900) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 9371909859828724056118) (lf 1761367) (lf 1761367)) (node (lf 17114800343) (lf 1157555959674814538) (lf 17114800343) (lf 17114800343))) (node (node (lf 52228882915351) (lf 7895981161854204739600) (lf 8707745992987516633114) (lf 52228882915351)) (node (lf 12819292319) (lf 7822239229252087496734) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 141300398063624) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711704186097745982) (lf 891803990382395400) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 89464347826477860678565896) (lf 7527028270378879615000) (lf 7453376409769309945894) (lf 89464347826477860678565896)) (node (lf 48933166964745) (lf 9371756729744811786280) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925351) (lf 1044923633766301710) (lf 1925351) (lf 1925351)) (node (lf 3244315) (lf 7305649320498383061004) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 2483200005) (lf 3326245) (lf 7453376395475658784780) (lf 2483200005)) (node (lf 1417261) (lf 7600842268271616311320) (lf 1044943972181000242) (lf 1417261)) (node (lf 1663051) (lf 9150485872852442087464) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 1157532866306408468) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44531361882121) (lf 3342675) (lf 8560199055398266290190) (lf 44531361882121)) (node (lf 1482805) (lf 8043492070646436053020) (lf 1482805) (lf 1482805)) (node (lf 8191291231262545068174) (lf 7896107279136445759534) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452495) (lf 1044926383820439590) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269787) (lf 3506559) (lf 747680004871340054) (lf 1269787)) (node (lf 138001394393243) (lf 9298122869240100470812) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901705) (lf 9150539933640156676168) (lf 8120901705) (lf 8120901705)) (node (lf 2040041) (lf 747674506507681800) (lf 2040041) (lf 2040041))) (node (node (lf 1318945) (lf 9371846788543219826704) (lf 909817289648783396) (lf 1318945)) (node (lf 2105535) (lf 9298059819944828796958) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 1157507577001721868) (lf 8523604059) (lf 8523604059)) (node (lf 3219847) (lf 1071965570347876360) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926082057) (lf 3440941) (lf 666610815679496206) (lf 40134926082057)) (node (lf 1062946280693858444) (lf 7822239225953552613400) (lf 1071986461069115442) (lf 1062946280693858444)) (node (lf 42336231399437) (lf 9372080988917983051816) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 82468875280406) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801187861) (lf 3490145) (lf 7231862348601457147924) (lf 46732801187861)) (node (lf 31339772796967) (lf 6641602571436743295004) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948559) (lf 9150666020136072118318) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279994892218925104) (lf 129753177489458) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 119859250954395) (lf 7822122127965194256400) (lf 8781559988681230073878) (lf 119859250954395)) (node (lf 8389107757) (lf 8043537107742221467678) (lf 8389107757) (lf 8389107757)) (node (lf 51133398212635) (lf 9298122900026426048596) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067163867) (lf 747678904554258440) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1315079681447600132) (lf 7379400274593406222360) (lf 8781541981979301953572) (lf 1315079681447600132)) (node (lf 1459208065542299652) (lf 8855401012569777553438) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14966972575) (lf 909815644810723340) (lf 14966972575) (lf 14966972575)) (node (lf 3211529) (lf 639588118403596300) (lf 3211529) (lf 3211529)))) (node (node (node (lf 112711552868493) (lf 3375425) (lf 7453178238191565750286) (lf 112711552868493)) (node (lf 131404458745999) (lf 9150485864056349065240) (lf 8781695121958818873412) (lf 131404458745999)) (node (lf 114912724033677) (lf 7379535393577343860780) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 882794047985975322) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830836387863) (lf 3309935) (lf 909808493555761172) (lf 47830836387863)) (node (lf 3825655849) (lf 6862999529118679597084) (lf 3825655849) (lf 3825655849)) (node (lf 102762089264516544363790356) (lf 7896107283534492270646) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 203417839091762) (lf 108857154650145) (lf 203417839091762) (lf 203417839091762))) (node (node (lf 121506572230805) (lf 8043492064049366286352) (lf 8560036932408750424090) (lf 121506572230805)) (node (lf 8523341883) (lf 7822203200455068467230) (lf 8523341883) (lf 8523341883)) (node (lf 122610245001371) (lf 88520081375240) (lf 122610245001371) (lf 122610245001371)) (node (lf 14020102025498287898684) (lf 1071941381091704840) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 127005875314855) (lf 7895918115857467949080) (lf 91264968441894) (lf 127005875314855)) (node (lf 127007486189767) (lf 7379481348182792060968) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105567) (lf 738678859104550926) (lf 2105567) (lf 2105567)) (node (lf 3277077) (lf 8781325796003048243212) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13892722831) (lf 3342663) (lf 891790796242960398) (lf 13892722831)) (node (lf 11879702701) (lf 9150548914451132366872) (lf 1126010965704982602) (lf 11879702701)) (node (lf 43435743043599) (lf 9372026947921477763116) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740367253582) (lf 1157532867380150308) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 13745439023113) (lf 3506553) (lf 8781559987581718446100) (lf 13745439023113)) (node (lf 16711622825) (lf 9297996768450533867548) (lf 16711622825) (lf 16711622825)) (node (lf 47834326425623) (lf 9372080996614564446262) (lf 47834326425623) (lf 47834326425623)) (node (lf 16711868599) (lf 129753177489490) (lf 16711868599) (lf 16711868599))) (node (node (lf 34636696838159) (lf 9297933711458680799248) (lf 909811792627712026) (lf 34636696838159)) (node (lf 17114325151) (lf 7379535385880762466334) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 5503197192) (lf 8389369933) (lf 8389369933)) (node (lf 17114816703) (lf 108856349179912) (lf 17114816703) (lf 17114816703))) (node (node (lf 128104984289447) (lf 8043537104443686584344) (lf 8781559997477323096102) (lf 128104984289447)) (node (lf 48933166948361) (lf 7896026211044618059816) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 1071945231530573838) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 8781388846397831544844) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1368207) (lf 3260711) (lf 8781541968785162420236) (lf 1368207)) (node (lf 7315234853) (lf 8855220865286147522584) (lf 111056177938482) (lf 7315234853)) (node (lf 181425459019851) (lf 7822347321140702724136) (lf 181425459019851) (lf 181425459019851)) (node (lf 136905372803241) (lf 88520618819604) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 82209907429036952849072136) (lf 3359063) (lf 1071934784022396942) (lf 82209907429036952849072136)) (node (lf 11363464596172608782372) (lf 9371657643955939688476) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5436465229) (lf 9371846805035894243374) (lf 5436465229) (lf 5436465229)) (node (lf 9372026984762366017742) (lf 1157555957258895398) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 50031738740763) (lf 6346364587667236257808) (lf 909809593067388950) (lf 50031738740763)) (node (lf 1126004373065261210) (lf 9298140883638609985564) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384969) (lf 9372062992111659581512) (lf 14564384969) (lf 14564384969)) (node (lf 16712016089) (lf 1044912086343319560) (lf 16712016089) (lf 16712016089))) (node (node (lf 270353) (lf 7822347307946563190800) (lf 1071946878650040356) (lf 270353)) (node (lf 2105533) (lf 9371864810638310735902) (lf 2105533) (lf 2105533)) (node (lf 6376054815) (lf 738678858970333196) (lf 6376054815) (lf 6376054815)) (node (lf 3285391) (lf 127550328815624) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155085) (lf 3506479) (lf 6051207674188580175886) (lf 1155085)) (node (lf 1433647) (lf 9371765728147973521432) (lf 891820483862380612) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 6715425585324827770924) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 1157552657650221078) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10182981059645553156100) (lf 3211625) (lf 8560027921910960783380) (lf 10182981059645553156100)) (node (lf 34638307680279) (lf 7600833263271384809500) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027432081) (lf 9372080992216517935150) (lf 14027432081) (lf 14027432081)) (node (lf 132507191877809) (lf 141304022384690) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 33537051025429) (lf 9150287701274697891856) (lf 1071939182068908054) (lf 33537051025429)) (node (lf 12685107357) (lf 6641602572536254922782) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195803) (lf 9372081014206750490710) (lf 67626341195803) (lf 67626341195803)) (node (lf 1144052860663447770) (lf 81369363546120) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 12080971941) (lf 8043483061248158040088) (lf 8707773020082839044132) (lf 12080971941)) (node (lf 116561924391109) (lf 9150566932148176764958) (lf 116561924391109) (lf 116561924391109)) (node (lf 778321) (lf 141296640081932) (lf 778321) (lf 778321)) (node (lf 3293453) (lf 5682263784414951669772) (lf 3293453) (lf 3293453)))) (node (node (node (lf 112161729937549) (lf 3506497) (lf 738668407570071566) (lf 112161729937549)) (node (lf 1071961176731410574) (lf 7896125281440327368728) (lf 8560199086184591867974) (lf 1071961176731410574)) (node (lf 130305886822541) (lf 7896107278036934131756) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 909811795781828634) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1252047977422454807) (lf 3441009) (lf 1071938082557018132) (lf 1252047977422454807)) (node (lf 3825639449) (lf 7896026204447548293148) (lf 3825639449) (lf 3825639449)) (node (lf 14564368581) (lf 9371846809433940754486) (lf 14564368581) (lf 14564368581)) (node (lf 16980287669) (lf 1157552660871446598) (lf 16980287669) (lf 16980287669))) (node (node (lf 121506572181645) (lf 6420223621556246741008) (lf 909811792090644506) (lf 121506572181645)) (node (lf 4228243487) (lf 9297942726354516951070) (lf 4228243487) (lf 4228243487)) (node (lf 999920078253801626) (lf 88520618311688) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 139105067180221) (lf 891802890870751240) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1384489) (lf 9297870665461944008728) (lf 1125991174495420454) (lf 1384489)) (node (lf 14430101703) (lf 9297942731852075089960) (lf 14430101703) (lf 14430101703)) (node (lf 2105565) (lf 141296774037518) (lf 2105565) (lf 2105565)) (node (lf 3277079) (lf 7231817308207136849932) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11745353871) (lf 3244363) (lf 1062927584633176078) (lf 11745353871)) (node (lf 11879686313) (lf 9372080980121890029592) (lf 1071984262045827154) (lf 11879686313)) (node (lf 61028197523471) (lf 7600878309163263246382) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740299874350) (lf 90170758676516) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 84628054144109948558278664) (lf 3375485) (lf 1071938082557280276) (lf 84628054144109948558278664)) (node (lf 33539064487963) (lf 9371846795140289593372) (lf 33539064487963) (lf 33539064487963)) (node (lf 14967038151) (lf 9150485882748046737466) (lf 14967038151) (lf 14967038151)) (node (lf 15503909047) (lf 137449758998610) (lf 15503909047) (lf 15503909047))) (node (node (lf 86441664369572614550798350) (lf 7600842263873569800208) (lf 1125984577425915930) (lf 86441664369572614550798350)) (node (lf 516145) (lf 7896044219945569435678) (lf 516145) (lf 516145)) (node (lf 14832853197) (lf 127554154201096) (lf 14832853197) (lf 14832853197)) (node (lf 2105473) (lf 129749620244488) (lf 2105473) (lf 2105473))) (node (node (lf 828759099802173604) (lf 9371702677753190219800) (lf 1071947978161930278) (lf 828759099802173604)) (node (lf 114912455614661) (lf 9371765736944066543656) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 725164212334313492) (lf 16040911015) (lf 16040911015)) (node (lf 3522845) (lf 882782497342373900) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 872488965) (lf 3490079) (lf 1062926485121548300) (lf 872488965)) (node (lf 1044936280432255140) (lf 7600833261072361553944) (lf 107757643006002) (lf 1044936280432255140)) (node (lf 128107668906181) (lf 8043618178033072422952) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 747686058761961492) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187857) (lf 3391821) (lf 882783597793673230) (lf 1187857)) (node (lf 16174686353) (lf 6715326497336932417564) (lf 16174686353) (lf 16174686353)) (node (lf 114912858300559) (lf 8043618181331607306286) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192058031) (lf 1071946882073083940) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 119307280507029) (lf 3506557) (lf 738672805616582678) (lf 119307280507029)) (node (lf 4228341787) (lf 8043708243428550230044) (lf 4228341787) (lf 4228341787)) (node (lf 5973401685) (lf 8043744288718243676218) (lf 5973401685) (lf 5973401685)) (node (lf 1144050660230742198) (lf 1157562558757945448) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 105014032031887) (lf 8043618164838932889616) (lf 7231871364596804927524) (lf 105014032031887)) (node (lf 1056825) (lf 9371783745845017919518) (lf 1056825) (lf 1056825)) (node (lf 14832803997) (lf 137449758998536) (lf 14832803997) (lf 14832803997)) (node (lf 2105599) (lf 107757643005960) (lf 2105599) (lf 2105599)))) (node (node (node (lf 108862792450190) (lf 3195179) (lf 1071933684510769164) (lf 108862792450190)) (node (lf 130304007577765) (lf 7379508360984463310872) (lf 127550328815666) (lf 130304007577765)) (node (lf 1053962173398221003) (lf 9371900844932887904296) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1080992019110232232) (lf 1125988427461771284) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7674638256168252850316) (lf 3490139) (lf 8559964871516177481748) (lf 7674638256168252850316)) (node (lf 12416622757) (lf 7379454319987958022172) (lf 12416622757) (lf 12416622757)) (node (lf 7583965261) (lf 9371873826633658515502) (lf 7583965261) (lf 7583965261)) (node (lf 9372022478413690945710) (lf 111055640870945) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 102815008792731) (lf 7895891089861657165840) (lf 1125982378402398230) (lf 102815008792731)) (node (lf 4094124077) (lf 6641584558137745408030) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 9372081008709192351820) (lf 14564368537) (lf 14564368537)) (node (lf 68727731871803) (lf 882783596853706760) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1351717) (lf 9372080975723843518480) (lf 8560172045895129923620) (lf 1351717)) (node (lf 2105521) (lf 9298086841542593069086) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 76974471397388) (lf 14967070927) (lf 14967070927)) (node (lf 3416479) (lf 1071986461069115400) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42334217707533) (lf 3424565) (lf 675618014934253582) (lf 42334217707533)) (node (lf 4228243471) (lf 8043618169236979400728) (lf 8707773037675025088580) (lf 4228243471)) (node (lf 121509793849541) (lf 7822230229749414133804) (lf 121509793849541) (lf 121509793849541)) (node (lf 1639378441600868396) (lf 1125988427595989014) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 98966516727957) (lf 3244397) (lf 7453232284685629177876) (lf 98966516727957)) (node (lf 12416639143) (lf 7527055294175667142684) (lf 12416639143) (lf 12416639143)) (node (lf 5839167571) (lf 7896107282434980642868) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107210014896) (lf 1157552660737228868) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 85835946946058649289785356) (lf 6420178585559972954128) (lf 738675004639838234) (lf 85835946946058649289785356)) (node (lf 12684992669) (lf 8043555122140730982430) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961290) (lf 9372081032898448162936) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 1044917583901540360) (lf 2072701) (lf 2072701))) (node (node (lf 161631296618535) (lf 6641539518842936737816) (lf 1125990074984054820) (lf 161631296618535)) (node (lf 1630279) (lf 9372080983420424912926) (lf 1630279) (lf 1630279)) (node (lf 1056857) (lf 1125988426924900364) (lf 1056857) (lf 1056857)) (node (lf 3375377) (lf 7305577262904345001996) (lf 3375377) (lf 3375377)))) (node (node (node (lf 43432789811215) (lf 3227973) (lf 747675606824828942) (lf 43432789811215)) (node (lf 3288719377) (lf 8855364980474223640600) (lf 1071965570347974726) (lf 3288719377)) (node (lf 8707854109071898083468) (lf 8043699245025388494892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930401964) (lf 1062938033081122842) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12282175639) (lf 3359091) (lf 8781532965983954173972) (lf 12282175639)) (node (lf 12416639157) (lf 7527109337371195686940) (lf 12416639157) (lf 12416639157)) (node (lf 14832803989) (lf 7896161326730020814902) (lf 14832803989) (lf 14832803989)) (node (lf 16913170612) (lf 1044946175029739594) (lf 16913170612) (lf 16913170612))) (node (node (lf 1302559) (lf 7527046280379342618640) (lf 1125984577425653786) (lf 1302559)) (node (lf 12819325087) (lf 6863008537417445982238) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 91270269943816) (lf 6241869909) (lf 6241869909)) (node (lf 14093889002893577404510) (lf 1125990074983677960) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 31338833174537) (lf 6715371531134182948888) (lf 8707745999584586399782) (lf 31338833174537)) (node (lf 57729259987013) (lf 7896017203845363302440) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105553) (lf 78070828769294) (lf 2105553) (lf 2105553)) (node (lf 3490073) (lf 8707556834106585333772) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1409392645) (lf 3227941) (lf 8707745985290935238668) (lf 1409392645)) (node (lf 19998818348) (lf 6862972505321892069400) (lf 1126007667169984562) (lf 19998818348)) (node (lf 1044953874296258756) (lf 7896107275837910876200) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1621357445551554600) (lf 81372517908500) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 26939175854089) (lf 3457359) (lf 891790797048430606) (lf 26939175854089)) (node (lf 3959857203) (lf 7600770212876601507868) (lf 3959857203) (lf 3959857203)) (node (lf 131405532717199) (lf 7527172397661583638574) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485263) (lf 909818394999078950) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7969822190145161576596) (lf 3408255) (lf 738672807764066326) (lf 7969822190145161576596)) (node (lf 67623924949019) (lf 9371900838335818137628) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385289) (lf 9371927876426256826426) (lf 5973385289) (lf 5973385289)) (node (lf 1693423836756377656) (lf 1157562559160598638) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 8191210140627843104918) (lf 7896107262643771342864) (lf 9224119724561060380708) (lf 8191210140627843104918)) (node (lf 1564857) (lf 7896107270340352737310) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 666609719321985036) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 909835981346619400) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541666230281) (lf 3326251) (lf 8781713105571002810380) (lf 22541666230281)) (node (lf 130303739076749) (lf 7379517368183718068248) (lf 1062977062656868402) (lf 130303739076749)) (node (lf 128657491869899) (lf 9371909852132142661672) (lf 128657491869899) (lf 128657491869899)) (node (lf 16846266603) (lf 88520752775190) (lf 16846266603) (lf 16846266603))) (node (node (lf 29139004497941) (lf 3408225) (lf 693635711978651668) (lf 29139004497941)) (node (lf 12148056213) (lf 9150341751067296202780) (lf 12148056213) (lf 12148056213)) (node (lf 7583965201) (lf 9298122879135705120814) (lf 7583965201) (lf 7583965201)) (node (lf 62129856946225) (lf 10805198898) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 102265185861787) (lf 6715317483540607893520) (lf 9224254824853300346902) (lf 102265185861787)) (node (lf 4094074909) (lf 7527028273677414498334) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 9372026966613175435342) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 1062927584632881160) (lf 8255135803) (lf 8255135803))) (node (node (lf 10773132750418941878276) (lf 6420169582758764707864) (lf 891802891676336164) (lf 10773132750418941878276)) (node (lf 46734412161093) (lf 8855392005370522796062) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587351) (lf 1157532865769537548) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 7231763265011608305676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9887797121271134789636) (lf 3359035) (lf 693632411296284686) (lf 9887797121271134789636)) (node (lf 131403519221903) (lf 7896107267041817853976) (lf 1062957271447388228) (lf 131403519221903)) (node (lf 121509793849485) (lf 9150395803058917769260) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057873101) (lf 84665751052314) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954862087519273109) (lf 3211631) (lf 9224119715764967358484) (lf 954862087519273109)) (node (lf 855785096552431766) (lf 8043564128240474112028) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1744981) (lf 7379535399074901999670) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 1126007667640188996) (lf 1007699) (lf 1007699))) (node (node (lf 85837127663781805736230924) (lf 7600770206279531741200) (lf 8707601877799440515098) (lf 85837127663781805736230924)) (node (lf 4228341815) (lf 6715398556030482104350) (lf 4228341815) (lf 4228341815)) (node (lf 121510733373595) (lf 88521021857818) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227553852) (lf 891797393312530440) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 11745435815) (lf 7526983234382605828120) (lf 882796790993535014) (lf 11745435815)) (node (lf 179226167279687) (lf 6641611585233067819048) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827037) (lf 725162012908371982) (lf 1827037) (lf 1827037)) (node (lf 3490065) (lf 6051207673089068548108) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1216014783430770703) (lf 3211591) (lf 747675608972312590) (lf 1216014783430770703)) (node (lf 3288670225) (lf 7896161310237346398232) (lf 1044946171204354122) (lf 3288670225)) (node (lf 61028331806791) (lf 8855392013067104190508) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826572574767) (lf 747687708901818404) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429905047) (lf 3424633) (lf 8707754996888236507156) (lf 14429905047)) (node (lf 12416622745) (lf 8043618171436002656284) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587159) (lf 9298239977124063477814) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114800311) (lf 1157562556744679498) (lf 17114800311) (lf 17114800311))) (node (node (lf 34636696870927) (lf 8043555114444149587984) (lf 8781532969282489057306) (lf 34636696870927)) (node (lf 17114325175) (lf 8043600158137004769310) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 108862456250376) (lf 6241820749) (lf 6241820749)) (node (lf 14093889002892771967038) (lf 91264968343560) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 97318121824421) (lf 7600815246673852039192) (lf 891803991187963942) (lf 97318121824421)) (node (lf 57729259986953) (lf 7379517376979811090472) (lf 57729259986953) (lf 57729259986953)) (node (lf 1917158) (lf 1157552657113350158) (lf 1917158) (lf 1917158)) (node (lf 3277083) (lf 7453223273088327909388) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 4630683653) (lf 3162407) (lf 891789697536802828) (lf 4630683653)) (node (lf 3288703013) (lf 7822203197156533583896) (lf 1062958370958917682) (lf 3288703013)) (node (lf 50033081294923) (lf 9298059825442386935848) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789404841) (lf 909815645347594260) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 44533509398537) (lf 3391829) (lf 8707773007988211138574) (lf 44533509398537)) (node (lf 33538661834789) (lf 8855148809891132719132) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092566125297806) (lf 8043681231726390607918) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452463) (lf 1157552658723962918) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 32437673631771) (lf 3539327) (lf 747680007018823702) (lf 32437673631771)) (node (lf 138001528610971) (lf 9371909845535072895004) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973286937) (lf 9150548940839411433544) (lf 5973286937) (lf 5973286937)) (node (lf 2040025) (lf 76969169485832) (lf 2040025) (lf 2040025))) (node (node (lf 270367) (lf 7600977371862391160848) (lf 90165456814116) (lf 270367)) (node (lf 1548473) (lf 7600977379558972555294) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 725164211797442572) (lf 6376087583) (lf 6376087583)) (node (lf 3227907) (lf 111056177938440) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205143287027277828) (lf 3457325) (lf 8559955861018387841038) (lf 9740205143287027277828)) (node (lf 1062952877965025420) (lf 7896026202248525037592) (lf 1126029657402867762) (lf 1062952877965025420)) (node (lf 59928551710733) (lf 6641611587432091074604) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250187) (lf 88520753037334) (lf 16846250187) (lf 16846250187))) (node (node (lf 10182836931263069331460) (lf 3514795) (lf 7305649324896429572116) (lf 10182836931263069331460)) (node (lf 31339772796951) (lf 6862963500321660567580) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027448465) (lf 9298239972726016966702) (lf 14027448465) (lf 14027448465)) (node (lf 132507192107241) (lf 141303082745906) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119859250970779) (lf 7895909104260166680592) (lf 9224281846451064619030) (lf 119859250970779)) (node (lf 8389107741) (lf 9150341752166807830558) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978075) (lf 9372026969911710318676) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067032763) (lf 81367216062472) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 99517413531813) (lf 7526974227183351070744) (lf 9224263839749136498724) (lf 99517413531813)) (node (lf 1459212463588810756) (lf 9298122870339612098590) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 17114587295) (lf 76971317141516) (lf 17114587295) (lf 17114587295)) (node (lf 3326217) (lf 8707502790911056789516) (lf 3326217) (lf 3326217)))) (node (node (node (lf 112711552966797) (lf 3408193) (lf 693632413443768334) (lf 112711552966797)) (node (lf 855780697969049742) (lf 9298059816646293913624) (lf 9224416979728653418564) (lf 855780697969049742)) (node (lf 130306155323533) (lf 7527109346167288709164) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 891801247240732698) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832447000599) (lf 3342703) (lf 81369363791892) (lf 47832447000599)) (node (lf 3825655833) (lf 8043591149838238384156) (lf 3825655833) (lf 3825655833)) (node (lf 12544200349672429731860) (lf 8043681236124437119030) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16980582613) (lf 108862456348742) (lf 16980582613) (lf 16980582613))) (node (node (lf 103914386186381) (lf 8855148803294062952464) (lf 8781397861293667696666) (lf 103914386186381)) (node (lf 4228309039) (lf 8043564129339985739806) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356763) (lf 141296639508488) (lf 138003676356763) (lf 138003676356763)) (node (lf 16980599021) (lf 747687700647411720) (lf 16980599021) (lf 16980599021))) (node (node (lf 15503532199) (lf 8043492068447412797464) (lf 1044926379994791974) (lf 15503532199)) (node (lf 13893181639) (lf 7822203205952626606120) (lf 13893181639) (lf 13893181639)) (node (lf 1826977) (lf 747686058359308302) (lf 1826977) (lf 1826977)) (node (lf 3326229) (lf 9224047653772882788364) (lf 3326229) (lf 3326229)))) (node (node (node (lf 96217938927759) (lf 3457353) (lf 909805195020877838) (lf 96217938927759)) (node (lf 11879702697) (lf 9371909843336049639448) (lf 8781695125257353756746) (lf 11879702697)) (node (lf 61028197556239) (lf 9372080991117006307372) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648386740367253550) (lf 891802896977936420) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 31337759301653) (lf 3539321) (lf 9224281845351552991252) (lf 31337759301653)) (node (lf 16711622809) (lf 9371783744745506291740) (lf 16711622809) (lf 16711622809)) (node (lf 12617996333166656897046) (lf 7822320309438543102010) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 17114652887) (lf 129751030005842) (lf 17114652887) (lf 17114652887))) (node (node (lf 52228882882575) (lf 9371720687753653223440) (lf 1044919782925287450) (lf 52228882882575)) (node (lf 9371806279240076607646) (lf 7527109338470707314718) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241755165) (lf 10805198856) (lf 6241755165) (lf 6241755165)) (node (lf 140204578824383) (lf 111055640870920) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 128105521160359) (lf 8855193843688383250456) (lf 9224281855247157641254) (lf 128105521160359)) (node (lf 57729259970569) (lf 8043600163634562908200) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 1157555955648282638) (lf 15638257831) (lf 15638257831)) (node (lf 3440925) (lf 747674507313201164) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1630351) (lf 3309863) (lf 909804096046317580) (lf 1630351)) (node (lf 7315234829) (lf 9150368770466037219352) (lf 1044946171204288562) (lf 7315234829)) (node (lf 120410416455883) (lf 9150512894450206359592) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789159081) (lf 81372518170644) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82209907429036952849055752) (lf 3424599) (lf 1125977980356149262) (lf 82209907429036952849055752)) (node (lf 11363464596172608782356) (lf 6346436651858344083484) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5436465225) (lf 9371864819434403758126) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762366017710) (lf 1125991177113255974) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1270046982769180699) (lf 6420151563962208682000) (lf 82468875419670) (lf 1270046982769180699)) (node (lf 1126004373065261210) (lf 9371927859933582409756) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885015) (lf 9372081006510169096264) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 1125976880843948040) (lf 2056315) (lf 2056315))) (node (node (lf 1319071) (lf 9371900831738748370960) (lf 1125990074983792676) (lf 1319071)) (node (lf 1515697) (lf 7822347315643144585246) (lf 1515697) (lf 1515697)) (node (lf 8523604047) (lf 738667313360044044) (lf 8523604047) (lf 8523604047)) (node (lf 3293443) (lf 129749620506632) (lf 3293443) (lf 3293443)))) (node (node (node (lf 15944059559941) (lf 3195187) (lf 6124994650483552600078) (lf 15944059559941)) (node (lf 3288719399) (lf 7379535382582227583000) (lf 8707755023276515573828) (lf 3288719399)) (node (lf 100344827939109294114897932) (lf 6862999537914772619308) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 1062938032812687382) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339658901) (lf 3228009) (lf 8707601874500905631764) (lf 99516339658901)) (node (lf 30239992635415) (lf 8043555121041219354652) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948553) (lf 7379517383576880857140) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856721) (lf 1157533969039278148) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 51129237069845) (lf 9297861653864642740240) (lf 1125982378402660374) (lf 51129237069845)) (node (lf 16980091067) (lf 6862963501421172195358) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694859) (lf 9372026973210245202010) (lf 67626072694859) (lf 67626072694859)) (node (lf 1144052860663447738) (lf 1044916484389896200) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 12081004709) (lf 9371648634557661675544) (lf 8781559996377811468324) (lf 12081004709)) (node (lf 116561924391109) (lf 9298140884738121613342) (lf 116561924391109) (lf 116561924391109)) (node (lf 1056863) (lf 1044923633632083980) (lf 1056863) (lf 1056863)) (node (lf 3326221) (lf 6051198665889813790732) (lf 3326221) (lf 3326221)))) (node (node (node (lf 112161730035853) (lf 3522881) (lf 7231862345302922264590) (lf 112161730035853)) (node (lf 8781505959783715618958) (lf 9371864807339775852568) (lf 8707773038774536716358) (lf 8781505959783715618958)) (node (lf 130306960629901) (lf 8043681230626878980140) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127393965) (lf 1157536165243994138) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1252047979033067543) (lf 3457393) (lf 1125981278890770452) (lf 1252047979033067543)) (node (lf 8120639541) (lf 8043600157037493141532) (lf 8120639541) (lf 8120639541)) (node (lf 119311307415701) (lf 9371864823832450269238) (lf 119311307415701) (lf 119311307415701)) (node (lf 16913465556) (lf 1071965573770756166) (lf 16913465556) (lf 16913465556))) (node (node (lf 8117288054694580748428) (lf 6420241635954756255760) (lf 84667898675226) (lf 8117288054694580748428)) (node (lf 8523341871) (lf 9371729702649489375262) (lf 8523341871) (lf 8523341871)) (node (lf 1126021967399051418) (lf 81372517662728) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 16980484285) (lf 909817289648668680) (lf 16980484285) (lf 16980484285))) (node (node (lf 26940786663461) (lf 9371657641756916432920) (lf 7305793449980110340134) (lf 26940786663461)) (node (lf 1035945575865450695) (lf 6715425583125804515368) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1810593) (lf 891801246435426318) (lf 1810593) (lf 1810593)) (node (lf 3375385) (lf 7305604284502109274124) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13892837519) (lf 3260747) (lf 1071934784022134798) (lf 13892837519)) (node (lf 11879686289) (lf 6198817663272125448220) (lf 1126027458379579474) (lf 11879686289)) (node (lf 61029271330831) (lf 7822239238048180518958) (lf 61029271330831) (lf 61029271330831)) (node (lf 140203907735787) (lf 90168611192868) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84628054252200188107210772) (lf 3391869) (lf 1125981278891032596) (lf 84628054252200188107210772)) (node (lf 4094124059) (lf 7600977378459460927516) (lf 4094124059) (lf 4094124059)) (node (lf 14967038103) (lf 8043699252721969889338) (lf 14967038103) (lf 14967038103)) (node (lf 139654621610198) (lf 137447611514962) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 86441664369572614550765582) (lf 7822203192758487072784) (lf 8707908122574102265882) (lf 86441664369572614550765582)) (node (lf 499769) (lf 8043618172535514284062) (lf 499769) (lf 499769)) (node (lf 16980353243) (lf 141302814277640) (lf 16980353243) (lf 16980353243)) (node (lf 1056895) (lf 130849266089992) (lf 1056895) (lf 1056895))) (node (node (lf 8560118009301034123428) (lf 6420241640352802766872) (lf 1125991174495682598) (lf 8560118009301034123428)) (node (lf 119310502125765) (lf 7379535391378320605224) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892551) (lf 693635715132768276) (lf 1892551) (lf 1892551)) (node (lf 3359007) (lf 891789696731332620) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 1409359877) (lf 3522847) (lf 1071933684510507020) (lf 1409359877)) (node (lf 3959808045) (lf 7822194189957278826520) (lf 1044942872669356082) (lf 3959808045)) (node (lf 8560262142083443769540) (lf 7527172394363048755240) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 1157516373631746068) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9346855575561) (lf 3457357) (lf 8560172033800502018062) (lf 9346855575561)) (node (lf 8855234388183685070992) (lf 6862900449926877265948) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609439695047) (lf 8855274920576303972398) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735759) (lf 91270270042150) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 119309428007061) (lf 3539325) (lf 7231862349700968775702) (lf 119309428007061)) (node (lf 67624193450011) (lf 9298086840443081441308) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401673) (lf 8855419042361449857082) (lf 5973401673) (lf 5973401673)) (node (lf 139653413519542) (lf 1126029660020228204) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 122606218076303) (lf 9297996761853464100880) (lf 7305658340891777351716) (lf 122606218076303)) (node (lf 1056817) (lf 7527172388865490616350) (lf 1056817) (lf 1056817)) (node (lf 16980353229) (lf 725157614727577612) (lf 16980353229) (lf 16980353229)) (node (lf 2105597) (lf 1044942872669356040) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13745036271621) (lf 3244331) (lf 1125976880844521484) (lf 13745036271621)) (node (lf 130304007577741) (lf 7600869289869380583448) (lf 129749620506674) (lf 130304007577741)) (node (lf 119860593524939) (lf 8043744278822639026216) (lf 119860593524939) (lf 119860593524939)) (node (lf 1117020816129196200) (lf 725164212468531222) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 936845490254913678) (lf 3539291) (lf 6051225691885624573972) (lf 936845490254913678)) (node (lf 12416622741) (lf 7600815248872875294748) (lf 12416622741) (lf 12416622741)) (node (lf 5436448785) (lf 7896161322331974303790) (lf 5436448785) (lf 5436448785)) (node (lf 1974385) (lf 111061479538738) (lf 1974385) (lf 1974385))) (node (node (lf 120407194837147) (lf 5829873768000938803216) (lf 7453367393773962166294) (lf 120407194837147)) (node (lf 4094124061) (lf 6715371534432717832222) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 7896161339924160348238) (lf 16711885001) (lf 16711885001)) (node (lf 8523833435) (lf 909805195020582920) (lf 8523833435) (lf 8523833435))) (node (node (lf 29140078370853) (lf 5829873772398985314328) (lf 8707745998485074772004) (lf 29140078370853)) (node (lf 2105505) (lf 9371873817837565493278) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 141296639819788) (lf 17114587355) (lf 17114587355)) (node (lf 3449251) (lf 5682236762817187397644) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42333143932933) (lf 3359031) (lf 8559964868217642598414) (lf 42333143932933)) (node (lf 7449468943) (lf 7527172385566955733016) (lf 8781560013969997512772) (lf 7449468943)) (node (lf 130305886871749) (lf 7896017206044386557996) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639371844329504812) (lf 1157562553255018518) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 116558702772373) (lf 3309933) (lf 747678907507195924) (lf 116558702772373)) (node (lf 12819292327) (lf 7600842270470639566876) (lf 12819292327) (lf 12819292327)) (node (lf 6107603027) (lf 8043681235024925491252) (lf 6107603027) (lf 6107603027)) (node (lf 9445818464107209818288) (lf 1157554859760517188) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 85837127537679366701088780) (lf 6862900443329807499280) (lf 7231862351899992031258) (lf 85837127537679366701088780)) (node (lf 16980091053) (lf 9297933719155262193694) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357961242) (lf 88520082333708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019261) (lf 1071939182068416520) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 161631833489447) (lf 6715326495137909162008) (lf 8781695104366632828964) (lf 161631833489447)) (node (lf 47834058006599) (lf 6641602578033813061672) (lf 47834058006599) (lf 47834058006599)) (node (lf 729121) (lf 1157562552583929868) (lf 729121) (lf 729121)) (node (lf 3408145) (lf 666609716167868428) (lf 3408145) (lf 3408145)))) (node (node (node (lf 43433863553039) (lf 3293509) (lf 7231871352502177021966) (lf 43433863553039)) (node (lf 7583703087) (lf 9150512885654113337368) (lf 1126008766681727046) (lf 7583703087)) (node (lf 1695823) (lf 9298077842039919706156) (lf 1695823) (lf 1695823)) (node (lf 1135039063399170220) (lf 1071945232335880218) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 14429659287) (lf 3252619) (lf 9224254823753788719124) (lf 14429659287)) (node (lf 12416639145) (lf 7600896313666168111132) (lf 12416639145) (lf 12416639145)) (node (lf 14295802005) (lf 9298113876334496874550) (lf 14295802005) (lf 14295802005)) (node (lf 138555109834932) (lf 1062960573539254346) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 17044242358287) (lf 7600833256674315042832) (lf 882790194863439898) (lf 17044242358287)) (node (lf 17114325179) (lf 7379517371482252951582) (lf 17114325179) (lf 17114325179)) (node (lf 6241869901) (lf 10804936712) (lf 6241869901) (lf 6241869901)) (node (lf 14093889002893577404478) (lf 91262820859912) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 57727112241161) (lf 6862945483724127797272) (lf 8781532975879558823974) (lf 57727112241161)) (node (lf 40136939708425) (lf 8043591156435308150824) (lf 40136939708425) (lf 40136939708425)) (node (lf 1712289) (lf 88520216166414) (lf 1712289) (lf 1712289)) (node (lf 3522841) (lf 738667308058443788) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 2483134469) (lf 3260709) (lf 8781532961585907662860) (lf 2483134469)) (node (lf 19998916652) (lf 7379481339386699038744) (lf 909835981346619442) (lf 19998916652)) (node (lf 1044953874766045382) (lf 8043681228427855724584) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1621361843598065704) (lf 141297176690708) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 44531361898505) (lf 3539279) (lf 8560181040999756775438) (lf 44531361898505)) (node (lf 3959873587) (lf 7822131141761518780444) (lf 3959873587) (lf 3959873587)) (node (lf 131405532684431) (lf 7600959373956556062766) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485231) (lf 1157536166049300518) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 972878685320454294) (lf 3441023) (lf 8707601875600417259542) (lf 972878685320454294)) (node (lf 8254873627) (lf 8043744272225569259548) (lf 8254873627) (lf 8254873627)) (node (lf 8120901717) (lf 9372026955618059157562) (lf 8120901717) (lf 8120901717)) (node (lf 13872528070709319761976) (lf 666609712007053320) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 8191210140627843104910) (lf 8855337954478412857360) (lf 882795691481907236) (lf 8191210140627843104910)) (node (lf 1564849) (lf 8043681222930297585694) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 1157506477490077708) (lf 6376087639) (lf 6376087639)) (node (lf 3187075) (lf 108857154650120) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852274697) (lf 3375405) (lf 666610813532012558) (lf 40133852274697)) (node (lf 846773498580074636) (lf 7527091320773662916632) (lf 1071984262045827122) (lf 846773498580074636)) (node (lf 1679437) (lf 9372026945722454507560) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 909815645481811990) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190542357) (lf 3440993) (lf 6125057704176870785044) (lf 46731190542357)) (node (lf 846777897163456660) (lf 9371702679952213475356) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14027448525) (lf 9371909855430677545006) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279995991998988336) (lf 127554154201138) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 119857371906203) (lf 6862891436130552741904) (lf 891795195094941718) (lf 119857371906203)) (node (lf 8389107765) (lf 7822176178857304195102) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278219) (lf 9372081009808703979598) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204713140459) (lf 675621309442588680) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1315075283132653572) (lf 6715317487938654404632) (lf 8560181053094384680996) (lf 1315075283132653572)) (node (lf 1459212463857270853) (lf 9298113863140357341214) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 891801246301208588) (lf 14967038111) (lf 14967038111)) (node (lf 3383707) (lf 7305550241306580729868) (lf 3383707) (lf 3383707)))) (node (node (node (lf 95118293082253) (lf 3391803) (lf 7231817309306648477710) (lf 95118293082253)) (node (lf 131404458746023) (lf 8043681219631762702360) (lf 1071964470836346948) (lf 131404458746023)) (node (lf 130305886871693) (lf 9371756731943835041836) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 88521021210650) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1237015) (lf 3244399) (lf 882786895388885012) (lf 1237015)) (node (lf 1515577) (lf 9297942725255005323292) (lf 1515577) (lf 1515577)) (node (lf 46734814781461) (lf 8043618185729653817398) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007667) (lf 1157562556342026308) (lf 1007667) (lf 1007667))) (node (node (lf 86322065875085) (lf 7822131135164449013776) (lf 747682203894595610) (lf 86322065875085)) (node (lf 4228341807) (lf 6862972508620426952734) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139035) (lf 141303082745889) (lf 138003542139035) (lf 138003542139035)) (node (lf 14020102025499227422780) (lf 84667898478600) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 127005338443943) (lf 7600770210677578252312) (lf 891803990382493734) (lf 127005338443943)) (node (lf 179226167328839) (lf 6715398561528040243240) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827033) (lf 1157507577135939598) (lf 1827033) (lf 1827033)) (node (lf 3522833) (lf 675616913275142156) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10671497359) (lf 3227975) (lf 8781397854696597929998) (lf 10671497359)) (node (lf 7583703081) (lf 9371900836136794882072) (lf 1062960569982271562) (lf 7583703081)) (node (lf 44535523106831) (lf 8855419034664868462636) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856700463) (lf 90170758414372) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 963870386419859607) (lf 3449251) (lf 909808494092828692) (lf 963870386419859607)) (node (lf 16711622837) (lf 8855274910680699322396) (lf 16711622837) (lf 16711622837)) (node (lf 48934106488855) (lf 9372026953419035902006) (lf 48934106488855) (lf 48934106488855)) (node (lf 16711999703) (lf 127554154201170) (lf 16711999703) (lf 16711999703))) (node (node (lf 52228882915343) (lf 8855211853688846254096) (lf 891797394118197274) (lf 52228882915343)) (node (lf 12819226783) (lf 9297978755151535980574) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 141300532297736) (lf 8389369941) (lf 8389369941)) (node (lf 17114816751) (lf 1044926379994693640) (lf 17114816751) (lf 17114816751))) (node (node (lf 101716168335525) (lf 7822176175558769311768) (lf 8781541983078813581350) (lf 101716168335525)) (node (lf 44535120437257) (lf 7600878305864728363048) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 1062938032275816462) (lf 16040927463) (lf 16040927463)) (node (lf 3293467) (lf 738667310205927436) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 4630814725) (lf 3211559) (lf 8560181039900245147660) (lf 4630814725)) (node (lf 4094009381) (lf 7895990173451506008088) (lf 1071965570347876402) (lf 4094009381)) (node (lf 181424653697099) (lf 9371846801737359360040) (lf 181424653697099) (lf 181424653697099)) (node (lf 128108608430249) (lf 909808497246945300) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 82208726765350394861289480) (lf 3424597) (lf 1044913185855520782) (lf 82208726765350394861289480)) (node (lf 29140480991253) (lf 9150296715071022415900) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125265038) (lf 8855337970971087274030) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131407143362735) (lf 1157554857747251238) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 50029859676187) (lf 5756068777307456864272) (lf 882787994900512790) (lf 50029859676187)) (node (lf 104466222637210) (lf 8855419025868775440412) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901657) (lf 9298122893429356281928) (lf 8120901657) (lf 8120901657)) (node (lf 2039993) (lf 882782497342062600) (lf 2039993) (lf 2039993))) (node (node (lf 270365) (lf 7896125277042280857616) (lf 1044925280483164196) (lf 270365)) (node (lf 1548465) (lf 7896125284738862252062) (lf 1548465) (lf 1548465)) (node (lf 6376054863) (lf 693631317086257164) (lf 6376054863) (lf 6376054863)) (node (lf 3252619) (lf 1044946171204288520) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205152083120300036) (lf 3506477) (lf 8781316789903305113614) (lf 9740205152083120300036)) (node (lf 1062952877763625100) (lf 8043600154838469885976) (lf 1126030756914511922) (lf 1062952877763625100)) (node (lf 51132458639373) (lf 7527055302971760164908) (lf 51132458639373) (lf 51132458639373)) (node (lf 1126030764565946570) (lf 82472029798422) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 10182981046451145187332) (lf 3539297) (lf 7453223277486374420500) (lf 10182981046451145187332)) (node (lf 31339772698647) (lf 7379472334386467536924) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432137) (lf 9372026949020989390894) (lf 14027432137) (lf 14027432137)) (node (lf 132507192107185) (lf 130852689133618) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1286173) (lf 8043483056850111528976) (lf 1044917583902031894) (lf 1286173)) (node (lf 12685107381) (lf 9297915704756752678942) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905947) (lf 9372081013107238862932) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578660539) (lf 882786895388639240) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 98967590600869) (lf 7600761203478323494936) (lf 909817290185850916) (lf 98967590600869)) (node (lf 1459212463857246212) (lf 9371909846634584522782) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 778333) (lf 88520081948684) (lf 778333) (lf 778333)) (node (lf 3178765) (lf 8781289767206029213708) (lf 3178765) (lf 3178765)))) (node (node (node (lf 94568470151309) (lf 3440961) (lf 8559982882616152113166) (lf 94568470151309)) (node (lf 1071961176731410598) (lf 9371846792941266337816) (lf 9224434994127162933316) (lf 1071961176731410598)) (node (lf 130306960629957) (lf 8043618180232095678508) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 891797397272313882) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447049751) (lf 3375473) (lf 1044916484390141972) (lf 47832447049751)) (node (lf 8120639543) (lf 6863008536317934354460) (lf 8120639543) (lf 8120639543)) (node (lf 12544200348022960848916) (lf 9150485880549023481910) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980582581) (lf 108860308865094) (lf 16980582581) (lf 16980582581))) (node (node (lf 121506572230797) (lf 9297870661063897497616) (lf 882790193923768346) (lf 121506572230797)) (node (lf 4228309023) (lf 8855220868584682405918) (lf 4228309023) (lf 4228309023)) (node (lf 138003407790235) (lf 88520215609352) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599005) (lf 90163309215752) (lf 16980599005) (lf 16980599005))) (node (node (lf 12282355879) (lf 8855148807692109463576) (lf 1062940778772709414) (lf 12282355879)) (node (lf 14430052551) (lf 8855220874082240544808) (lf 14430052551) (lf 14430052551)) (node (lf 1810649) (lf 1157516373229092878) (lf 1810649) (lf 1810649)) (node (lf 3211543) (lf 6051225687487578062860) (lf 3211543) (lf 3211543)))) (node (node (node (lf 113810124972175) (lf 3162443) (lf 78070828908558) (lf 113810124972175)) (node (lf 11879702673) (lf 9372026936926361485336) (lf 8781713139655863271498) (lf 11879702673)) (node (lf 61029271330887) (lf 7379508373079091216430) (lf 61029271330887) (lf 61029271330887)) (node (lf 1648379043718479918) (lf 909817295487451172) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 48929945346057) (lf 3187075) (lf 1044916484390404116) (lf 48929945346057)) (node (lf 1531963) (lf 7896107269240841109532) (lf 1531963) (lf 1531963)) (node (lf 12617996333166656798742) (lf 7896107285733515526202) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 17114652855) (lf 130852689133650) (lf 17114652855) (lf 17114652855))) (node (node (lf 86441664234464075638292494) (lf 6715398548333900709904) (lf 1062934181703204890) (lf 86441664234464075638292494)) (node (lf 516157) (lf 7600896314765679738910) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 8657715208) (lf 8389369885) (lf 8389369885)) (node (lf 17114718399) (lf 5503336456) (lf 17114718399) (lf 17114718399))) (node (node (lf 128104984289445) (lf 9150341748868272947224) (lf 1044926379995054118) (lf 128104984289445)) (node (lf 99135754527527676485877768) (lf 9150404808059149271080) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1958119) (lf 1125988427059118094) (lf 1958119) (lf 1958119)) (node (lf 3473693) (lf 7231871351402665394188) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1368215) (lf 3326247) (lf 8781559983183671934988) (lf 1368215)) (node (lf 59926403915789) (lf 9297942723055982067736) (lf 1062960569982206002) (lf 59926403915789)) (node (lf 129206509478091) (lf 9298086847040151207976) (lf 129206509478091) (lf 129206509478091)) (node (lf 136904835670185) (lf 1044923634168954900) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97316511015053) (lf 3539287) (lf 8781695092272004923406) (lf 97316511015053)) (node (lf 11363464594523139899412) (lf 6420223628153316507676) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 7583965263) (lf 7822347324439237607470) (lf 7583965263) (lf 7583965263)) (node (lf 8855513644349823500462) (lf 1157562554328760358) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1270064574955225115) (lf 7526956208386795044880) (lf 1044917583901769750) (lf 1270064574955225115)) (node (lf 137451571470490) (lf 9372026939125384740892) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564384921) (lf 9371927886321861476428) (lf 14564384921) (lf 14564384921)) (node (lf 8523849851) (lf 675618010907656200) (lf 8523849851) (lf 8523849851))) (node (node (lf 1319069) (lf 8855419019271705673744) (lf 7305793448880598712356) (lf 1319069)) (node (lf 1515681) (lf 7896134291938117009438) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 1157515273583230988) (lf 6375989279) (lf 6375989279)) (node (lf 3318163) (lf 130849266352136) (lf 3318163) (lf 3318163)))) (node (node (node (lf 24740152582149) (lf 3277107) (lf 675618012786769934) (lf 24740152582149)) (node (lf 4228243495) (lf 7527109335172172431384) (lf 8781541999571487998020) (lf 4228243495)) (node (lf 114912724082885) (lf 7379508371979579588652) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 1157554856673509398) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525703317) (lf 3309929) (lf 9224110708565712601108) (lf 117108525703317)) (node (lf 34638307581975) (lf 9297933718055750565916) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027399313) (lf 9371765743541136310324) (lf 14027399313) (lf 14027399313)) (node (lf 132507057856689) (lf 909834887673495620) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 33537051025421) (lf 9371648630159615164432) (lf 8781695096670051434518) (lf 33537051025421)) (node (lf 12685058221) (lf 7379472335485979164702) (lf 12685058221) (lf 12685058221)) (node (lf 50033349713947) (lf 9372081016405773746266) (lf 50033349713947) (lf 50033349713947)) (node (lf 1144052860663316666) (lf 82466727706632) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1368103) (lf 6198817661073102192664) (lf 1044925280483426340) (lf 1368103)) (node (lf 13691846853) (lf 9371927861033094037534) (lf 13691846853) (lf 13691846853)) (node (lf 761945) (lf 1062938032141598732) (lf 761945) (lf 761945)) (node (lf 3211535) (lf 6124985642184786214924) (lf 3211535) (lf 3211535)))) (node (node (node (lf 918828892453732493) (lf 3547567) (lf 7453223274187839537166) (lf 918828892453732493)) (node (lf 1071961176664227982) (lf 7822347312344609701912) (lf 8781560015069509140550) (lf 1071961176664227982)) (node (lf 8707854109071898132676) (lf 8855337969871575646252) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135039063399416012) (lf 88521021472794) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10671562903) (lf 3482023) (lf 7305793440084505690132) (lf 10671562903)) (node (lf 3825541145) (lf 9297978754052024352796) (lf 3825541145) (lf 3825541145)) (node (lf 14564368533) (lf 7822347328837284118582) (lf 14564368533) (lf 14564368533)) (node (lf 16913465524) (lf 1126008769299300422) (lf 16913465524) (lf 16913465524))) (node (node (lf 8117414157133615939732) (lf 6641602564839673528336) (lf 1044919782925025306) (lf 8117414157133615939732)) (node (lf 8523341855) (lf 6862999530218191224862) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029609626) (lf 141297176444936) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980353213) (lf 90165456699400) (lf 16980353213) (lf 16980353213))) (node (node (lf 31338833174565) (lf 6346436649659320827928) (lf 7453367402570055188518) (lf 31338833174565)) (node (lf 1646665) (lf 7379508369780556333096) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 1157533965415399438) (lf 1777873) (lf 1777873)) (node (lf 3408153) (lf 7453178237092054122508) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13892968591) (lf 3293515) (lf 1125977980355887118) (lf 13892968591)) (node (lf 16174686381) (lf 6346391615862070296604) (lf 1071986461069115474) (lf 16174686381)) (node (lf 100949364644900102929465414) (lf 8855256906177794457646) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192090799) (lf 1044925284308811812) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84628054252200188107210760) (lf 3416479) (lf 9224416953340374351892) (lf 84628054252200188107210760)) (node (lf 67624059232283) (lf 8043699236229295472668) (lf 67624059232283) (lf 67624059232283)) (node (lf 14430036119) (lf 9371864826031473524794) (lf 14430036119) (lf 14430036119)) (node (lf 139654621610166) (lf 1157554862176436328) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 87421577519247) (lf 7822239221555506102288) (lf 8781695098869074690074) (lf 87421577519247)) (node (lf 499761) (lf 8855274911780210950174) (lf 499761) (lf 499761)) (node (lf 14832853149) (lf 141303082745864) (lf 14832853149) (lf 14832853149)) (node (lf 1056893) (lf 137447141163016) (lf 1056893) (lf 1056893))) (node (node (lf 1044931881915957412) (lf 6641602569237720039448) (lf 8781695105466144456742) (lf 1044931881915957412)) (node (lf 128106595147973) (lf 7600896320263237877800) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892519) (lf 1157509776561881108) (lf 1892519) (lf 1892519)) (node (lf 3408159) (lf 909804095509250060) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 2483101701) (lf 3178789) (lf 1125976880844259340) (lf 2483101701)) (node (lf 163831125229612) (lf 6641611576436974796824) (lf 1062957271447273522) (lf 163831125229612)) (node (lf 972891882211819716) (lf 7600959370658021179432) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129453998121) (lf 81367216168980) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 26939175854093) (lf 3490125) (lf 8707745986390446866446) (lf 26939175854093)) (node (lf 32439284441139) (lf 7379409283991684235292) (lf 32439284441139) (lf 32439284441139)) (node (lf 113813078204559) (lf 9150422825756193669166) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735727) (lf 882796797234806822) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 828750302635278484) (lf 3359103) (lf 7305649325995941199894) (lf 828750302635278484)) (node (lf 3959840795) (lf 7896161312436369653788) (lf 3959840795) (lf 3959840795)) (node (lf 8120901719) (lf 9150566947541339553850) (lf 8120901719) (lf 8120901719)) (node (lf 2039929) (lf 1157562559026380908) (lf 2039929) (lf 2039929))) (node (node (lf 7010483411371519295630) (lf 9371783738148436525072) (lf 747687703600218148) (lf 7010483411371519295630)) (node (lf 96718788214909369626001440) (lf 7600959365160463040542) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 1157503178955145228) (lf 14832738461) (lf 14832738461)) (node (lf 2105593) (lf 1071964470836232200) (lf 2105593) (lf 2105593)))) (node (node (node (lf 22541129293829) (lf 3260715) (lf 8707908114877520871436) (lf 22541129293829)) (node (lf 103915460010125) (lf 7896017195049270280216) (lf 130849266352178) (lf 103915460010125)) (node (lf 128656686547147) (lf 9150548923247225389096) (lf 128656686547147) (lf 128656686547147)) (node (lf 1117024664621220008) (lf 1157509776696098838) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 936845490254913676) (lf 3318163) (lf 693635709831168020) (lf 936845490254913676)) (node (lf 103915996881045) (lf 7895963154052764991516) (lf 103915996881045) (lf 103915996881045)) (node (lf 7583965257) (lf 9298113871936450363438) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 111059332055090) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 120409073885339) (lf 6346382602065745772560) (lf 882787995840184342) (lf 120409073885339)) (node (lf 8389107771) (lf 6862945487022662680606) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 9298122896727891165262) (lf 14564270233) (lf 14564270233)) (node (lf 8523833403) (lf 78070828613640) (lf 8523833403) (lf 8523833403))) (node (node (lf 24741763391493) (lf 6198808653873847435288) (lf 8781532974780047196196) (lf 24741763391493)) (node (lf 9445588753034933305504) (lf 7896161313535881281566) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 882794047046451212) (lf 14967070879) (lf 14967070879)) (node (lf 3482023) (lf 6051171644292049518604) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42334217805837) (lf 3424567) (lf 8781325797102559870990) (lf 42334217805837)) (node (lf 61026049777679) (lf 7600959361861928157208) (lf 9224281871739832057924) (lf 61026049777679)) (node (lf 112713566560397) (lf 8043591158634331406380) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788193594314162220) (lf 738678859909857306) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 116560313385109) (lf 3342701) (lf 8560036929110215540756) (lf 116560313385109)) (node (lf 12819292311) (lf 7822203199355556839452) (lf 12819292311) (lf 12819292311)) (node (lf 6107619411) (lf 9371864822732938641460) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464106941382832) (lf 1126007667169984545) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 85837127663781805736280084) (lf 7379409277394614468624) (lf 7305649328194964455450) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 9371720695450234617886) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357895706) (lf 88520216551438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727731888189) (lf 1125982378402168840) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 161631833538599) (lf 6862900447727854010392) (lf 8781713118765142343716) (lf 161631833538599)) (node (lf 1468220762757857351) (lf 7379472340983537303592) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056849) (lf 725160913396727822) (lf 1056849) (lf 1056849)) (node (lf 3440913) (lf 8707529812508821061644) (lf 3440913) (lf 3440913)))) (node (node (node (lf 43433863667727) (lf 3342661) (lf 7305658328797149446158) (lf 43433863667727)) (node (lf 3288702993) (lf 9298086838244058185752) (lf 8781695123058330501190) (lf 3288702993)) (node (lf 44535523139655) (lf 9371864818334892130348) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 1125988427864424474) (lf 1957999) (lf 1957999))) (node (node (lf 118209782161559) (lf 3375481) (lf 7453376399873705295892) (lf 118209782161559)) (node (lf 12416639129) (lf 7822257242551085383708) (lf 12416639129) (lf 12416639129)) (node (lf 990910679573102740) (lf 9371900852629469298742) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 17114800359) (lf 1071967772794011722) (lf 17114800359) (lf 17114800359))) (node (node (lf 34636696870935) (lf 7822194185559232315408) (lf 8560172040397571784730) (lf 34636696870935)) (node (lf 12819292335) (lf 7600878300367170224158) (lf 12819292335) (lf 12819292335)) (node (lf 8389369947) (lf 107762944606216) (lf 8389369947) (lf 8389369947)) (node (lf 14093889002893577273406) (lf 882796790993436680) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 57727112224777) (lf 7379454317788934766616) (lf 9224254833649393369126) (lf 57727112224777)) (node (lf 44535120453641) (lf 9150395800859894513704) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445732885817342951584) (lf 78073983287310) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195163) (lf 7231862344203410636812) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 4630618117) (lf 3309861) (lf 9224254819355742208012) (lf 4630618117)) (node (lf 19998916654) (lf 7527055291976643887128) (lf 108857154650162) (lf 19998916654)) (node (lf 1044953874766045380) (lf 8855337967672552390696) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 136905372803303) (lf 882794047583322132) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 26939175837705) (lf 3277139) (lf 909805195557945358) (lf 26939175837705)) (node (lf 1378133375436881971) (lf 7895918118056491204636) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8781650092566125297862) (lf 7822320302841473335342) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407411798191) (lf 91270270304294) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 972878685320454292) (lf 3473791) (lf 8781388851895389683734) (lf 972878685320454292)) (node (lf 94905178124558541550665754) (lf 8855401011470265925660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385241) (lf 9371864833728054919240) (lf 5973385241) (lf 5973385241)) (node (lf 13872528070709319761976) (lf 675616911396012040) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 8191210140627843072142) (lf 9298059812248247402512) (lf 891802890870865956) (lf 8191210140627843072142)) (node (lf 1564833) (lf 9150485867354883948574) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 725162012774154252) (lf 6376087631) (lf 6376087631)) (node (lf 3195139) (lf 1044943972181000200) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926016521) (lf 3391789) (lf 7453151216593801478158) (lf 40134926016521)) (node (lf 1062952877965025444) (lf 7600878297068635340824) (lf 1126027458379579442) (lf 1062952877965025444)) (node (lf 59928551710789) (lf 9372062974519473537064) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846282987) (lf 1157536164975558678) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801155093) (lf 3473761) (lf 738671706104954900) (lf 46732801155093)) (node (lf 1499191) (lf 6420241642551826022428) (lf 1499191) (lf 1499191)) (node (lf 14027448521) (lf 9298140893534214635566) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991730552880) (lf 141302814277682) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 981886983952629915) (lf 7600761199080276983824) (lf 909809593604456470) (lf 981886983952629915)) (node (lf 4094009373) (lf 7895963155152276619294) (lf 4094009373) (lf 4094009373)) (node (lf 51133398278171) (lf 8855401042256591503444) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204713140443) (lf 738671705165299720) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1315079681179164676) (lf 6862891440528599253016) (lf 8707755005684329529380) (lf 1315079681179164676)) (node (lf 11953868503918762827780) (lf 8043744273325080887326) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 17114587343) (lf 891789700690919436) (lf 17114587343) (lf 17114587343)) (node (lf 3178761) (lf 7453124193896525578252) (lf 3178761) (lf 3178761)))) (node (node (node (lf 112710479126669) (lf 3350935) (lf 7305604285601620901902) (lf 112710479126669)) (node (lf 131403384938639) (lf 8855337958876459368472) (lf 1126007667170099268) (lf 131403384938639)) (node (lf 130306155323589) (lf 9371765739143089799212) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 84671052791834) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 30238650343447) (lf 3285391) (lf 891794094777843732) (lf 30238650343447)) (node (lf 3825655861) (lf 9371729701549977747484) (lf 3825655861) (lf 3825655861)) (node (lf 48933972254741) (lf 7822320307239519846454) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 909835987185123398) (lf 679987) (lf 679987))) (node (node (lf 103914386186389) (lf 7895918111459421437968) (lf 747682206042079258) (lf 103914386186389)) (node (lf 4228341791) (lf 7379481342685233922078) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356811) (lf 137449759055994) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792889672121417788) (lf 1044919782924828680) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282306727) (lf 7822131139562495524888) (lf 909818389160411174) (lf 12282306727)) (node (lf 118211393167559) (lf 6862972514117985091624) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827025) (lf 725164211931660302) (lf 1827025) (lf 1827025)) (node (lf 3178773) (lf 675616915422625804) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11745239183) (lf 3293511) (lf 882783596854001678) (lf 11745239183)) (node (lf 7583703057) (lf 8043744270026546003992) (lf 1071967769371230282) (lf 7583703057)) (node (lf 61028197556295) (lf 9150666019036560490540) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 882795697723179044) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1253401) (lf 3473785) (lf 8707773011286746021908) (lf 1253401)) (node (lf 12416524441) (lf 9150422815860589019164) (lf 12416524441) (lf 12416524441)) (node (lf 52232641470487) (lf 9372062982216054931510) (lf 52232641470487) (lf 52232641470487)) (node (lf 16711999671) (lf 141302814277714) (lf 16711999671) (lf 16711999671))) (node (node (lf 52231030431771) (lf 9150359758868735950864) (lf 8560181047596826542106) (lf 52231030431771)) (node (lf 17114325167) (lf 9371765731446508404766) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 111061479538696) (lf 6241820701) (lf 6241820701)) (node (lf 17114816735) (lf 107756703334408) (lf 17114816735) (lf 17114816735))) (node (node (lf 128104447402149) (lf 7895963151853741735960) (lf 909818389697478694) (lf 128104447402149)) (node (lf 57730333745221) (lf 7822239234749645635624) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908967) (lf 1157554856136638478) (lf 1908967) (lf 1908967)) (node (lf 3375389) (lf 8707601870102859120652) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1237135) (lf 3227943) (lf 8707754992490189996044) (lf 1237135)) (node (lf 3020201997) (lf 8043564126041450856472) (lf 1126008766681628722) (lf 3020201997)) (node (lf 181425459003467) (lf 9371864816135868874792) (lf 181425459003467) (lf 181425459003467)) (node (lf 136905372803273) (lf 81369363652628) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82209907429036952849072140) (lf 3539285) (lf 1062927584633438222) (lf 82209907429036952849072140)) (node (lf 93089501971846011145191444) (lf 9297870667660967264284) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 9150485876150976970798) (lf 1712209) (lf 1712209)) (node (lf 140203773255855) (lf 1071947981584711718) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 50031738724379) (lf 5829855753602429288464) (lf 891795194289471510) (lf 50031738724379)) (node (lf 137451705696443) (lf 9150566931048665137180) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384981) (lf 9372026963314640552008) (lf 14564384981) (lf 14564384981)) (node (lf 16712016089) (lf 76971316969480) (lf 16712016089) (lf 16712016089))) (node (node (lf 270361) (lf 9371864802941729341456) (lf 1062939679261081636) (lf 270361)) (node (lf 1548449) (lf 8043699237328807100446) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 1157509776025010188) (lf 8523604055) (lf 8523604055)) (node (lf 3260675) (lf 1062960569982205960) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205152083657170948) (lf 3359023) (lf 5682272792713718054926) (lf 9740205152083657170948)) (node (lf 8707709976289488437388) (lf 9150404799263056248856) (lf 7453376426261984362564) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 7600842279266732589100) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 1044923634303172630) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645284720644) (lf 3178857) (lf 738671708252438548) (lf 10182981059645284720644)) (node (lf 34638307680295) (lf 7527046286976412385308) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948557) (lf 9372062977818008420398) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074417) (lf 141303216980018) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15944730714125) (lf 8855139796094808195088) (lf 1062931982679949334) (lf 15944730714125)) (node (lf 12685107373) (lf 6420241643651337650206) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 9372026971011221946454) (lf 52232909840411) (lf 52232909840411)) (node (lf 138004481663163) (lf 891794094777597960) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 11544101029) (lf 7895909108658213191704) (lf 8560199067492894195748) (lf 11544101029)) (node (lf 117111747322053) (lf 8855419026968287068190) (lf 117111747322053) (lf 117111747322053)) (node (lf 778329) (lf 76974471659532) (lf 778329) (lf 778329)) (node (lf 3244301) (lf 5534689831825006821388) (lf 3244301) (lf 3244301)))) (node (node (node (lf 112160656195725) (lf 3473729) (lf 8781343811501069385742) (lf 112160656195725)) (node (lf 1071953480082833550) (lf 7600977376260437671960) (lf 909835981883523142) (lf 1071953480082833550)) (node (lf 121509793800333) (lf 8855274919476792344620) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091565) (lf 909815645750247450) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1252030385236410391) (lf 3408241) (lf 1062930883168059412) (lf 1252030385236410391)) (node (lf 3825639465) (lf 7822239228152575868956) (lf 3825639465) (lf 3825639465)) (node (lf 12544200349672429617172) (lf 9298059833138968330294) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16711852213) (lf 1044943976006484038) (lf 16711852213) (lf 16711852213))) (node (node (lf 103914386137229) (lf 9371657637358869921808) (lf 891797393312727066) (lf 103914386137229)) (node (lf 8523341879) (lf 9150368773764572102686) (lf 8523341879) (lf 8523341879)) (node (lf 1126021967399051466) (lf 141296773742600) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 16980598973) (lf 882795691481792520) (lf 16980598973) (lf 16980598973))) (node (node (lf 1035927981531660455) (lf 9150296712871999160344) (lf 1071947978161668134) (lf 1035927981531660455)) (node (lf 15503794375) (lf 9150368779262130241576) (lf 15503794375) (lf 15503794375)) (node (lf 1810641) (lf 88520215904270) (lf 1810641) (lf 1810641)) (node (lf 3227927) (lf 693631311784656908) (lf 3227927) (lf 3227927)))) (node (node (node (lf 113811198713999) (lf 3195211) (lf 1044913185855258638) (lf 113811198713999)) (node (lf 16174686383) (lf 9372062965723380514840) (lf 1062977062656868434) (lf 16174686383)) (node (lf 52232104501263) (lf 6863008546213539004462) (lf 52232104501263) (lf 52232104501263)) (node (lf 13503584177088541343790) (lf 90165456699425) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 48929945329673) (lf 3219847) (lf 1062930883168321556) (lf 48929945329673)) (node (lf 4094124083) (lf 8043681221830785957916) (lf 4094124083) (lf 4094124083)) (node (lf 14564384967) (lf 8043681238323460374586) (lf 14564384967) (lf 14564384967)) (node (lf 17114521783) (lf 137447141425185) (lf 17114521783) (lf 17114521783))) (node (node (lf 86441664369572614550798358) (lf 7527055287578597376016) (lf 1071941381092163610) (lf 86441664369572614550798358)) (node (lf 516153) (lf 7822257243650597011486) (lf 516153) (lf 516153)) (node (lf 14832853205) (lf 17247649800) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099197104318) (lf 127550328553480) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 128105521160357) (lf 9297915701458217795608) (lf 1062940778772971558) (lf 128105521160357)) (node (lf 99135754527527676485861384) (lf 9297978760649094119464) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 1157562552718147598) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 747674509460684812) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1630359) (lf 3457321) (lf 1044912086343893004) (lf 1630359)) (node (lf 90673421238059478307602444) (lf 9371729699350954491928) (lf 1071967769371164722) (lf 90673421238059478307602444)) (node (lf 129207314784459) (lf 9371873823335123632168) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621465800) (lf 1157552657516003348) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 114908697059469) (lf 3359067) (lf 8781713106670514438158) (lf 114908697059469)) (node (lf 11363464596172608667668) (lf 6641584557038233780252) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5436465169) (lf 8855364992568851546158) (lf 5436465169) (lf 5436465169)) (node (lf 9372026984762365821102) (lf 107762944606258) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1270064576834273307) (lf 7600743184681767469072) (lf 1062931982679687190) (lf 1270064576834273307)) (node (lf 1548349) (lf 9372080982320913285148) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 9372026965513663807564) (lf 14564368585) (lf 14564368585)) (node (lf 69827377979483) (lf 738668406630367240) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319065) (lf 9371927853336512643088) (lf 7453367401470543560740) (lf 1319065)) (node (lf 2105529) (lf 8043708244528061857822) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 747686058225090572) (lf 8523603999) (lf 8523603999)) (node (lf 3326211) (lf 137447141425160) (lf 3326211) (lf 3326211)))) (node (node (node (lf 24740957921293) (lf 3309875) (lf 7305586271203111387150) (lf 24740957921293)) (node (lf 3154436111) (lf 7600896311467144855576) (lf 909834882371895364) (lf 3154436111)) (node (lf 130306155323595) (lf 7527082324569524437036) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 1071945232067444758) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136316053) (lf 3342697) (lf 747678905359712276) (lf 117110136316053)) (node (lf 11437260579666835947542) (lf 9371720694350722990108) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 16174948497) (lf 8043618184630142189620) (lf 16174948497) (lf 16174948497)) (node (lf 132507057660081) (lf 909834885526011972) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 51129237069837) (lf 6198817656675055681552) (lf 9224434968838395494422) (lf 51129237069837)) (node (lf 12685058205) (lf 7527046288075924013086) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694811) (lf 9372063014101892137072) (lf 67626072694811) (lf 67626072694811)) (node (lf 1135045110511911098) (lf 909809593067159560) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 30239724216359) (lf 6346391613663047041048) (lf 1062939679261343780) (lf 30239724216359)) (node (lf 14228717765) (lf 9298239963929923944478) (lf 14228717765) (lf 14228717765)) (node (lf 761937) (lf 1157554856002420748) (lf 761937) (lf 761937)) (node (lf 3244303) (lf 666609714020384780) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1171471) (lf 3178821) (lf 738668409717555214) (lf 1171471)) (node (lf 1450033) (lf 7896134288639582126104) (lf 1044943972181098566) (lf 1450033)) (node (lf 8117504253868195217548) (lf 9150485875051465343020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135039063399415980) (lf 141297579606042) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 100615985504407) (lf 3506545) (lf 7453367392674450538516) (lf 100615985504407)) (node (lf 8120639529) (lf 9371765730346996776988) (lf 8120639529) (lf 8120639529)) (node (lf 14832804037) (lf 9298086854736732602422) (lf 14832804037) (lf 14832804037)) (node (lf 138555109834932) (lf 1157562556476244038) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 8117414157133615939724) (lf 6862963493724590800912) (lf 1062934181702942746) (lf 8117414157133615939724)) (node (lf 12819325111) (lf 7379508364282998194206) (lf 12819325111) (lf 12819325111)) (node (lf 1126020867820175514) (lf 88521021014024) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445872513899808129212) (lf 1044925280483049480) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 22542605918217) (lf 6420223625954293252120) (lf 882796791933206566) (lf 22542605918217)) (node (lf 44535120453701) (lf 7600869298665473605672) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105561) (lf 909815644944941070) (lf 2105561) (lf 2105561)) (node (lf 3424537) (lf 693631313932140556) (lf 3424537) (lf 3424537)))) (node (node (node (lf 113811198828687) (lf 3342667) (lf 7305793436785970806798) (lf 113811198828687)) (node (lf 11879653521) (lf 6420178592157042720796) (lf 1126029657402867794) (lf 11879653521)) (node (lf 100948774286038799349235726) (lf 9297978763947629002798) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735783) (lf 1157552658589745188) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84628054252200188107194376) (lf 3441021) (lf 6125012669280108625942) (lf 84628054252200188107194376)) (node (lf 4228341811) (lf 9371864809538799108124) (lf 4228341811) (lf 4228341811)) (node (lf 999917878962077846) (lf 8043708259921224646714) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 139654621479094) (lf 1157555961688080488) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 105014032031895) (lf 9297978747454954586128) (lf 9224434971037418749978) (lf 105014032031895)) (node (lf 1056829) (lf 9150422816960100646942) (lf 1056829) (lf 1056829)) (node (lf 14832804045) (lf 130852689133576) (lf 14832804045) (lf 14832804045)) (node (lf 1056889) (lf 891820483057057800) (lf 1056889) (lf 1056889))) (node (node (lf 1044936279962468516) (lf 7379472332187444281368) (lf 891820483057057842) (lf 1044936279962468516)) (node (lf 128107668906183) (lf 7822257249148155150376) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 738678859507204116) (lf 15503777959) (lf 15503777959)) (node (lf 3440927) (lf 76971317280780) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p41794 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9c4de85df268d1ef60cd819f137913b6108813502ca020c002800909da1ef44608057088e209c86648c1a1a2209e1838121104e08323dec05f004e009401480cd0222059409a82271d7e088446087bd21864d4c8ee81b306d23852460c083026a015c02f8027004a00a4066811102ca089c75f847d0012111c460936b1b47033409a936091830c1c8e547bd80be009c0128029019a04440b28135044e3afc23e90f326d6017c0138025005203340888165026a089c75f808300ae08849a981b323ba0d2423e90f3085a0084192821102ca001c1838da3241a1ef411c824503ae17e490f47bd80520094013808b011a066400280090006082c41088230f1a1e4445b88c10f7a1f54324806b01ae4c9423c82d50c1a4c6a8eec3071d523a941d350f3860e473a75fcebf26da0e2c1ce82a1030e030c1778b269d7f0c549a1838b26a606cc70acb29269226f2276c569022e089c23e8135022203340148025004e020c02b84ed1d7e38549b690c385420b9c0614e1586be0c52276c52b04220594002800921e613b4223863321824d2c122934d21c513b6004800504220094046819921be430c70a9355041a208c010879121ce1ef43ea806b01b2163c2764ebf810604d402b8117044e11f40b28111019a00a4012802700be002475f831d23ce4db40f6838b073a061c5934ebf810604d402b81170a56089c08880cd005200940138ebf08961104319842b26ca4db43a0839d073e0a842d780c909ba179a75fc083026a015c2b48117042211f40b28029004a009c046819900124d7c75f91dd041a208c3c887d501b216342768021246d4d7e113821102ca0444066845108ae4d949b6936b26be4d9a9b6d353036627949a48bfaa6d70a849b4c1ed03714d9e066805f00463a2c746820710461e443de87d500d6036423284e9267e1c0438283db0a4a1dbc2f35365862a4d8e1c5936185564d4e061935301914d7e02f8023048a47c49aec62f26714d6e5a79349138143ce872844721e54d661779352904f1fac4678826a6af10b420b5355888e430c8798245269e43c29a9c523268d4b062168414a3e71054960820ca3cf47cc22391e6a6a317e40eb534f8c5e4d362fc85eaa697001400490df21ca081c319882308561e4423287bd00d54d260cf852702194d1e0cf810ca68b11c491c534383360d8c0c353418f7a23dc43b533f8bfa17ec011533d8c5e4cd299dd28710ed4ce62fb85eaa66f0ccc99253358bea17aa277c8e50f7d13ae27784eb0b914cce1e4886b0f2221dc20a53318eda17d4382532f9212212a996c62f0bd54cae3178698a6531dec2cd876aa64f1dec3b553258efa15d41c3814b10a64c8e47e87f0a6431e04357931f870e236c46e8856a6374c6c98ec77d0f02190a43dc1210fd61e6443d8418a6374c6c2ba814b0fe21fd43d187a711ae221435784390c894c6e32486430ae610e435788830a8723f446b44ed89e213b42a193198b92227c48488a8a62f0ff41ed48999212226298ac8d511132424444531390424c4647a88c0a61b4b0420b4da3a43a08ac8c8447d88fa009c471c23f102b4b24411820a8fb3082c410878d1182192223ec027004a059411f930d057a0ad415d81350116066404180050006001c108832f08fa052c3f887f50f461e9c4298833070e087c3be87811b460174216864111821e3440981c28da30aac0dd447d82ca0094013823f261a0abc15d82b5057a1f6406c832f000e000c0cc808b0422023404185b50b8215a41c3885110a61eb43d188e3120e20bc10f81c3102a205c3c887950fce21dc3df88cd024201ac186876708fa13c4368488d8bea1c0223ec56909d204d4001847d0ce61a9c02a90011ff61c442fd87008fb308fc01387d90f3220640e1447d8b6a17042b98387082e216c23e87ab11194c3e42088430f461e9442987f3070e17040a5530d8382035c40c930b919e1f62984d2ed079121be453886ea60f4b3420c5305a5f6083a3c9c79300014c0e11f820ea603070c0d792ffa5a6204a3f4c00b25c2000496587e88f431e8441552fd8f42219a97dc82925f300043cdc79d0f354bde20c92c1041d4bd63d0881ca5e720741e692f18f4221c2977c8f70f794bb643788a7103521e64728878a5d700540d84825904a06b43ca880aa5d31e844085295a52a1e143c1839907220c5439d52e7888e0f02403c78d100e06c2972c1b125c74b4c41052a380024a8c0d847cf91ea1f3a970c137023d4b7e467888ea5bb090410552db848e071a96cc3e307914b5e09b800b017120ee15d883aa5ab1e243c385e30bbe17c4203862690770a3c41d8791102a0712969c8f5100d1ed647a87b4a5a3233c41e52cf882e4b360008879259723943c952c9a50e070a963c01503594b1695f8418a5874acc1d852c190524afe453887ca57b10bc20b52958f0a1e0c319929525521cf295dc46f2573106495bc3cd252621da95ac417076a4ace43a92b191ea217a957c01307694ab6108820aa5570edc22e52a98bb217442ac52a7835e4a9600092a3900e23d43c552a180220874219929f826e012a94ec42f07694a6e0e39289041d4a663c387850db94a5e414820ea52b0e641c88314a52723dc435529191ca2092947c1c70f2a205a946c24125064a2e0e3928990464a1e47b8814a50b11bc1e64e4184823902941c241041d) (ReplayFast.packedGroup 6 0x4440668025004e022c0cc805f000a000c00384ed0e360c74166838b07263afc23e89bd05d20b944e189c526360c643ce447d87260e2c177934b06322c9a18ec4ed0e3611f40b28111019a00a40128027011a066402f80050012000c00390bd104e26f42af8d8b1f760c7485d90c10375362e4e480050012000c0038d8b071a36946cd8fe704061394300861d139e42d44eb4da5826a031428f84e51fea07bc010840a9b17000c0038d8b1b4a0cd415389c706163f922afc025019a42f40b28029000600240028199011a009c27688270abe00941c4871b02220c76186831d138d42d6286856f09ae224c44a87a30f4a23a43f9870f06f6052a6c5c1350185157e01290bd0052272401389bd026a020c00480071b1642d42af90c1866a43022afc71b026a157c13c80548abf044473890cb25ce0f0422b855e9ce339c473783a6a19704d41db80568abf0c6c2af89c7022e274a85ac9bd026a42ce0d980549b17009401489c9004e26f438d8083000a002400390cb018642c46c5839504060ff485990bb00ba111c85a854108e20c3443d50bb866e43026c5cdff1c020e9c13c828100ba26fc4ea845708b242ec3af8d8aa1971c6c08881bb044e0c6c860c30d138d209e09a80cd033e041c9a385010a46149c29490cb01922ca45c48b8f071a15bc3bf82ab0406180426b88930f4623a438444ed88fa059408880cd00520094013805f000a0024001800709da209c1c58ebf026a43044de82e901863eec0f68fbca1830e741cd8393026a033417582ef1652149c08480c91f8e06d49be4fc7837208b26c5c63b13b1209e0038003001200140cc808d004e0094014847d09da033485e8827026a05949b289bd13924de44df936f065e4e047e48fbb1b163f1c4e7856f23b93f1e4df90c10db2272c4ec863f1f8e4e0e3158662a70304d49b780c526ff0aac9bec4e51fcd4de601280cd217a05940138007000600240028199011a00a4276847d104e4d944de813526f206cc7dd8fe726f713940625379804a033485e8165000e000c004800503320234013802909da11f44139365026a030c7e48fbd071a0e2411993778c564dd62fe85eaa6cb0e3c09a80cd020e4d1c28085230a4e14a428e80c916522e2c5c48b8f0ade1dfc9ba8b3d065e4d929bac1b326e70efc7f3482782ca017c09a80cd219626f4413936f26e636347dd8fbf1b123ef40f583a7066a0c1c4e353739b4a0cd41539377138d3696088887d1b4a4dcc9ba83a703d64dde1838fe4a6eb0c1c6d05373860e3fca6d2c3071b494dc63158660a6df030c0dd8fbaa6db09e419e81b31b3b36746cc83a6904f04449b380c31f7e0c1c413536784f20cf40d9822ca19704d406693472196140429185270a52147459e8b8b17122e3c197856f0efe4d960a587f10fe61e8c3d288ab112a13ac268531b86564c6a864c22f08b242c2860c4b50a3e0edc86490c0a6bf067c9a385df074d4d560a5829f0fe648de4768842a197067c91b8106a17b044402f819b030e04446098117219513b609a81650222033401280270116066402f80050006001c27690bd07160e4c75f83150f3a4d2c4de82e905ca030c4e189c5050e42ba9a5c325059a0bac17782e716462c9498dc28706964c3c14b50bd89da11f409a8165022203340148025004e020c0028007263642bc85e90ad21e60c1c02a805f104e0e241c68c13045e26f4315934aa69b17cc2f5531b89da11f409a8165019a00a4012802701060024003931b00a94d0e2ff85eaa637044402f931b07120e341c7822f26860314272918d2352460c183862b182626f49a5c5eb0be6080a9a1d3470b9a148c293852903122ca410181f90be61b6c32885eaa6373afc91b80c5018626f419e8279040607e411785f309ca17ac31591a8a46f067c9a385df0a46149c0648b2923cf0cf413c83a6904f3afc43e8337104d13b62768135010601528eec14b0fe61fdc3d287a9112a240c26b874d0a1a276436a89d6a1e7067c08350cb871e017c0c4836d0b9a169c2d89347142e019453050c983de103a75fc19b030d381628f84b5076e103a701c62b0bd5304e1c7805f03120d8c1b685cd0b624d1c51eca3f00ca282a43ec3151c06061c413c9c726922dc2276c47d02ca04440668029004a009c02f8005044e304c276838b073a0c540c3879d1c0a07b44de8b290a4e04223cecb2705de271a276cc130442089c0b28111019a0094013805f09da06cc3de8827020e26f40c483630b4e279408b89f089db06e400284ed182611f409a8165019a00a40418a3d022e381402b8211085a105c010887d0f3a20a443b879110d60c1c10590cf00ca0f22702c307217d28f61138111004a022c0cc805f000a000c7028349071e041c75f8a3d138e272c4e1835f06ca15cc19589c513b6052c167877b21871fdc1c387a910b128f61c7818906c6169c2d88a3d1486104c51f4ebf80be009408882271c0a0e3c083822104220014004842d1d7e07bc86190e523e6119423990e30c5e17e412687730d45430e21681110052009402f84510042072c86189c100ca47ca861c38f03120d8c2e6840d14753afe02f8005219608048f984730046432470ac5f12659381618a8e03030e041c4e34e038336067c4e34da39c0638141d34c13826a368c15080c305de06e2460c9f72692304a413c7bd030e)) (q (ReplayFast.packedGroup 6 0x1c00480050332023404580270052044418e8b85030e26944de815707120e340ac887d137e03044e789c9019a017c47f938d139a0f4c9c081d303964d6c1028389134a04440ce858702be001400489c702360d943f389db0f221dec3ea80d90b2e4e1425a8491092a111c20e84090c361a6a9c6c38d069227240cc806526b60d9c1b781cb138a276c10086010c3618744ea89d70cd20b5499048ff800e00240028199011a022c0138025005204440b2831d170a061c4d2815902ae0e240ce8587137a0e3443e89bf0182273c1c889c9019a017c1bf8323138e046c1af836506c21f9c4ed935b0f2201943ea89cd01b24e04274859703a623fc9c2c5a313a6158c26848ff896a179c292870290fb03040b289c90222033402f81b303f2080c30a836b078200840e5935b00ca273425784070b9a124424a84d58c6217aa1b5c19d0b0e014c0af415982ae0e240b28025000e000c00480050332023404580270052044418e8b85030e26940ce89c302b205742b0857d0b06161c2c489d306d6273a0acc007000600240028199011a022c0138025005204440b2831d170a061c4e480cd02ae270c9c9935b00ca27341c8838d071226940ce89bd02b226fc19484d513aa4e349c2815f0b06161c4e7887ba71e272a26ac61b0376080a0acc157071205940128007000600240028199011a022c013802902220c745c28187134a067443e89cf02b2057c2b0857d0b0e16244e9836b9396276443d877d272a1c8c3a688ff12021e943d38895110a135429e843882b305940128187000e00240028199011a022c013802902220c745c2887d139e2724066815727264d6c03289cd095e0e444d2819d02b2014c4e5856b10f64e5417a836b13b60dcc3bd82af01ae1f543c887e7023a164426889d10a3216a42f344d18a0613042e484d1273322ac9cbc8fd11250dae257839106920dac2d789c50bce157c292877f13ad4e561a489c702360d7c1b287e7138a276c3c882cf0ef61f541c380d910b2140c2cb88b18f5222c42e4539386c24e4c4e3487b8ad6055c1a48187000e000c0048005033202340458027004a00a40888165063a2e14066837f0642271c08d836506c21f9c4ed935b0f2201943ea80d90a06165c2e488a911561eb43d1890711061d9c21c854110f521f60ab839102ca00940038009000a066404580270052044418e8b85030e26940ce89c9137a033402f85830a3e21f417a939326b601944e684af2702179c0e785af06e54e4e1a4836706de27144ed91dd8ef6157a43ec007001200140cc808b004e0094014811102ca0c745c281871392147c0ab89bd019a017c4e3811b06be0d941b087e726b61e4403287d5139a036425783d3270213a420681d323b9055e0b28025000e000c00480050332023404580270052044418e8b85030e26940ce89bd02ae0cfc43e815d0b06161c2c4936d139627644df8331110d21f60b28025000e000c00480050332023404580270052044418e8b85030e26940ab833f033a27244de80cd00be03044e7936d137e20c41d3828104e627549ad8065139a21f49c789cb0b0e07c40af538f8ad618f441a41f1895e0f4c9c081f10812103422385cd09214e061e9802290fb009401480cd004e26f44d2833f000e000c00480c126da26fc088832310f920c63c287870f1227644eb89d50ada0cc4286863b09ae087c44a88ed10614db619f827926da06cc02983c11ce1055e0038003001200140cc808d0116009c01280290222059418e8b85030e27244de89a513864e040ab938f063e0e541a18347137e276444389cb27264e461db81bb21614e3e0ce815d074e161c2c48279139627644df832d110d055e0b28025000e000c00480050332023404580270052044418e8b85030e27244de89a5271e0c7c1ca8343068e055c4df89d9110e272c9c883b7272706ec101861d0dc94e460dd8fe6910f15c431f8835843e10ec41a88b3110d4e3e0cc808b004a059418e8007000600240028027005204445c2818713864e044d2819d139226f406683a704f20a0413989bf13aa4d6c194878100ca27349c6938502be15842c385891396276431f821f0ea220cc46e8900a70b06740ac9384a71b1e04194858b0b5e276c1ad866b271a035c3ea87910fce081408d538d859e4e2e1c39327271321449c3c909120d4e1625785e70a3e031a9c0c005000e1de43c187850f0e276c4ec89d7065a0b6c14f88410f46214c1c3835106ae046c06b87e726f323dc3ea534b8ef21e0c3c2878713b627644eb835b18270cb416d8d8a830f001c00480050332022c0138025005204440b2831d170a033402f819b030e06241b4836d06e2304c1a483890b9616b42d88d9b02ba4304865877b0abe36949b2934b13be01944f55365941a0194523534b871a0aac101861523bb1874381455f86420b3c14383870abe0a5a865ca1f00ca29a2860ca0900ca28ba85ed0b521770804010840ca16b07bc1fe80229b4b281c0328a249b3726ac03289b4970b033402f819f020e4d1c28085cd0baa177c29185270a5206245948b89171e2a1c3bf80bb16be0b6c12184ed0ad615b45c28b91068e0e9c0af834900a62cf41948d8b853e209e1c3855f908223f442944ed8efe135c449847d8f4623a4385424384f209cc59e935b06520a7c42087a310a6090c1c3431d82ca) (q (ReplayFast.packedGroup 6 0x42f468885b114060622688c37106da0da41b1838d0692344285ec9b114aa28ec515877b064a050c3f787f10f5a1e8c4258853070e0b541598a51061e1c8436a8a529407280c679c51919e5280e25780cd010600140048003000e179c50181310aee0312688c199010643049b290cb147a366c3bd832502862ffc3f887a310a60e1c16a8b2b0c3a080c0d9805505563efa595ca6500ca286a3b5c15306e20db41b4836307220e340c380cd00520094045819900be001400180070ed62aac2d88b2b0a3233e61e784fe95572aac52a4b2b819a066c0c48b2b19e7149437f4cd387f61242667c41b00ae0f047e04b2b895e033404180050012000c0038b2b0bcd33162488495198318c434d4b2b895e030c501c1310af2015c501476b8332430451e8d9b1b4a0b3c98d4153830e066c0668029004a009c045808d0332020c02f80050012000c0038ebf031e172c2e685cf0ba2169c2d685b10b661dac0918153067e0e9c59589e713f227c44f789eb13ca1dec394870300ca27b44ef80c104e209dc0b089f300b219a41db90e3080e43942fb932a96570cfc1d380cd00be09cc9b28b2b17cb4cfc37d4bcd97d21bfa0a9c19902a627844fc89eb13ca1dec03281f313be278c0ea82ca82a72f340cc815326ca2a7c3f341538332017c595815304e6369451e81f317c9054e1d38153029e280e7e090bd1f751dae066805f0336063c2d985ad0b4e162c0c38157004a009c0468199000a0024001876b1406269c4fc89f113de1dec2b48703028a27b43f887a31156172428386d713e9280e066805f0336063c2d985ad0b9e17340c38029004a280c5e6c77b17ce2cac52a4a03800600140458025005203340ab81870ed6280c02f8ebf03362f340c74c0185523eea5ffc1992196366c860814306ae0acc8614be98c3a10345f1c5fb0e09280e02f819b031e16cc2d885ad0ba2173c2e6858b03320cd41d3827904e64d948658d9b1656280c19781430fde1fc43d687a3120e214c5f18be597ca43025f1c357264e0e1c12282d51435280e4fd806514052cae30e840d0bf61c1401082ca8ed7033402f819b031e16cc2d685a70b16061c0ab8025004e02340cc80050012000c0038b2b17ce1dac4f089a713ea27c44f7832b17c52f9e3bd877f14ed2f9616585fd0df52f8e2b4814317c3141c2af4bdb8f5622d23b5c00700060014041818700be033475f819b031e17443b58bcd8b4e04c2595c0cd00be066c0c785b30b5a169c2c58199165627844d389f913e227bc19581430ef615a43f787f10e061eb43d189ed113e22ac275854517971c7c36989f69657017c0cd818f0b4e174475f80830ed604c2555c77b0fcd2a7e0e482ca8fcf28ac51181f314751dae0cd841d04f20cdc1d3441d80aa4dba0c3c19b02ae03340148027011602340cc805f000a00240018007030e0b341c5839b05d60bbc17382f31d7e063c2c585cd0b9e169c2d685b10b6604243b5841d024602f43f38a9f03e62fcc5f8870317dd2a7e6008c030e062ffa3f3cbe517c21c0c5f1441d804e1dac0ab8029011606640028003083a2f74551832b0fce050a3b5c77b0efe30ba20ec157004e022c046819900be00140018007083a1dac3f38143154e2a7c5558a9d8a0e05623f3c005000e1fc43f987a30f4a214c4218387053e2fa41ab8bda8ed70dd43f38aad154e2aac283825304b20084333840d0ed6180448688ff8e1a21f63d288ea8fcf0cac5f28be717c615a428387d5828a157e2e487f111fa22aa20ec199083a157c19581430fe21fcc3d187a510a6210c1c3829705722fe41ad8bcc8abf2a940328a9c883b2f2c0328bde830f066c0668107268e173429185270a5214740c4818f06920d8c1b48371083a049405d87d50fce061c3bd877f1a31061e43e8563030e330c2af8cd090fb33142af8cd28fcf34446608ccf0efe157a3eaccf90efe33cc67a8cf70e07158c0c3441d869210745fd8c1117d62a8c192877f05aa13468618142883b03241c682ab03f2080c2f98702863b15842be858313a6273c0c3c58d09a1055e0cc808b004e00940148165063a055c02f80cd02220e2c75f841d137a0bc44eb8007000a0ba44e182e5138a1dfc0f9811b0fce1e443ea80d90a0e0b340c38158906b0edc02c41f38696157a0c3c027004a00a40b2831d02ae017c066811107163afc20e89bd05e2275c17489c3139226941c982cd000a00241948321137e046c1b587e713961e443ea80d90a0e07cc0c389ce83e70e6c1c5805f0a3e16244e08065139a12bc1e9938103e610322c4c1cb04a510761ce8393059a044406680050012001c17582ef05e629ec5948b231666149c08480bd165a14340ac832916420dac59581878ad613b20acc77f053e11f44204157863a05940888029004a009c045808d033200140048003000e2e140c389a5137a27240ce815707120e341c88159083a05742c185870b12273c4e589d910fa06cc4df8331106921f61e090b0883b05640ab8391071a0e240b28025000e000c00480050332023404580270052044418e8b85030e26940ce89c9137a03044e7887d137e10744e58835066223fc4ec858902bd20d62b5938f13aa12ec30d86c90c6e20d247fc083083a001c0048025005200140cc808b004e04440b2831d170a061c4d289bd02ae0e241c6815910fa016220ec165004a) (ReplayFast.packedGroup 6 0x1840b8817300c6277c4f58a4d13ca2e1c6c68fc11f7636240dc81b703120cf4138812f1b2b0d841d34b87800e000c0048005019a4d244de89a713d627942578057170e0e3c1c8836106ce04bc4f185a30af203542f3851913dd2e1e02a827104b21a5434749e59bf242946fe90a91bf606e40db818904e20cf44f24a4d819a4d244d38a4d1b2a2e1a6cbc27104653656062851f137a03341e9812d270207542d189e301aa13fc4f74b879b26365c7ea8fd91b2a06e40db8189054e09c44f2c9f1074e15a41b78361028a27e44f287ef0e521eb44838766949b03349a480c50a3e12bc1e98057053b0edc203415382a200a4012805f02a6293414e89c900c22834139812b10770d842c4429d853a2e1c041883b1b4e00140018fbf0d9e3f126d3c38900aa33ce0d982ac9803168c2f34b8782a629340a8883b004a00a406680c500be04ac096836119e6107241dc29d02a605440668029004a020c0028003000e2e1c41d8c8d00aa36346c4841d180209cc1d34c01853a001c5c38003000a020c64680551801107620e8bcc991b09e4646483b970e0a741488a4d02a2009c041805f000a002400180071b4e0e841d1827900aa3f047dd81eb03123ef409782f510763efa6d3cc8d00aa36347e08d89074e0cd40978189895e168c66981890bce106c28f83c0991b06cc19e8c8c970f0a740a980090006001c5c34da58b42179a347c68f0bd51b263c484bb0d912e1e04180c5170e4dfa6cdcda71b560e9a688c3b70afe117a679c5a3095e147c1e98491081a1084667c6150bd52e1e02a805704f206cc19e83b71ce10ffe2d184af07220e3c2bc841b0bce124c24883ff049a080251ec7890d911076032806326b50a760a98a4d02a2055c012808b000a0024001829d083a0d84095441d87220e3c061808300be04b40958365083a12bc1e985a30922152c667851f0bcd107651e877b21950a760a98a4d02a2055c06680250116020c02f80050012000c003829d04e6030c095841d066e32345c38e111c1e0e9a669c5770af20f0214ec0c3010604b4095841d066e09e4646829d1b1a36241d34c8d9c0237fc1d3429d80be09e4041805717fe0cdc115829c97ff12d41e985a30836124214ec579096a03340cc805f1b36369419581430fe61e94421829d062e155439a845d219642d43bd8201039e2ffa555c36f06c20d9c5554bcd939a01845084bcb90a60e1a5a7c6cf1fad29360ab8083000a000c0038a4d169e42948598fb8969f054c52681570012001c5a74b87a16a072c1004b4f818a1394155914496571a9c33a482b90564bc41e44a4d800a054c0ab80c3214e00140ab86cf2155291606a8a2e947b0e341a481991b36369419581430fe21e8c4298387059e0b6c8608b2b0c3a0b141004a09844e06ea159c23f038506262578cd30bcd061e4e280611411054e0a88157019a00240018007033e041c9a385230a4e14a428e82b30312054c095835f0dfd054e0c380cd0106054a501c3670dfd062606693470a4e148c2ef819f020e05440ab80270106002400181890192479c02a8a0302560bd40048003000e4dcc1488009000607ac1df8ff910763fd2501c19f020e4d1c29180c914064d7a0c4d3470a4e148c2ef819f020e020c0c442b3819a020c159836502564d1c2938523030e4d1c2938523033e041c0a9d3532166054a159c2b3033e041c9a38523019204b4095873514770cd418b4a03866a04aa440c88100ca018c5a74881970e018464642b3a68e149c29185df033e041c0c4c0c923ce01540a94187877e45120a9c3bf1fb105460ab80cd004a009c045808d0332017c00280090006001c0cd818702a20b341c58ebf031e162c2d385ad0b6216cc0a98123031227e44f889e50ef60d4439482b305c62784190876b8ece13ae9c48386856727e43bd89e303e6278417686fe83130e6c1c5805f05d20b941788be70b1206646d290c103e628f20a9c0cd00be066c1c5818f0b6616b42d3858b0332054c4d389f913e227bc3bd85690e0605144f687ef0fe21eb43d1889f1156172427585070a8a2f2c4fa4153819a017c0cd838b031e16cc2d682e505e21bfa0a8c187019a00a4012802700be054c1b4836d02a2279c4ef806513d616c425783d3092a4d4401141518566054c1b8836d06d20d8c1c8838d0692061c0cd80cd00520094045808d0332017c00280090006001c3b585b1031204945018a55147628345158aab149a1dec394859102a222042f38501148a294416a8767120e1eb4473870a948b148428d8a490e06292a440c5910ef612c42568a4f148a19ac2b28769120e1eb444088d508761abc31e860113fe0eee0d9820282a3160c2c3815502a20eec7e04a03895e0f4c24884950c6210a49c081d30d36186c364844508111dae0a9837106da0da40c38029004a4d943b585cd0b9e16b45e6476b804a061c0a9836d06d20dc40149365071a0334679805f0ed6212e99f86fc8ed7187410085fd0e0a0f5427f42b382a60dc41b6836906c60e441a481870336055c0148025004e022c0cc800500061dac4f389a713f227944f189df0ef60c94032814313d61fbc3f885b1095e1eb43d1884b10a60e1c16a82b313ea0c3c29287290e42179c4f8857b13ed1dae0a9837106d20d8c1c8838d0692061c0cd8157019a00a4012808b0332017c00280030ed6)))) (q (q (ReplayFast.packedGroup 6 0x166c5108a2713ae283c4e7850d139628a44e9857d1b4928a63bd85630e5221ee2e4887b0ecd289e3bd86d70daa273c4ec884b864e1c842b6884a94430cfc0ce8273074e0dbc50588310dfd272e2cd877b096a12ec4e589d50ad6287e33489fb8b924c9c43dd387115120c6139861d0402073438241f18332020c02f841d106217342ea85df0a32149428f89d113ae273c3bf870313a607c40e789fb0dfd07c64e7833f033a0e9c8f38281137e27540f88127138e2ffc191887a83e306740af81f100b127ee25783d30eea1252418c4af0fae27444fd89d70efe283c4e7870313a61e541c8883126da26fa507c33f033a160c0608a0f02c1073e1e981cf0045283e15684e7036620d24fdc4af0f0e1b5c3ca86d5139e274c4ec877d0e051e560ce8a2687ff12bc0ce87870c3a2fa436b840f0b5e0f042c385e6863b001c0018009000a02340458027004a00a40a88153048603340cc805f063a05c40b980630f2a27ec28085df0a32149428f8a0f140e2204139819d07fe28cc53882cf0efe07cc0ac8a41063e36521ffc273033a035451b8a310efe0b6c5108703074e13b451a856b07fe28b2503ca5f141629124fdc273019a281c50f84af13f62a745058a28953b16a467c4a29833a28a45198a710efe07cc520833906c229341d34a2981aa28dc5108a29149b1e0c37f4a29833a0e9c1b78361147228a454e8a35144f15f46004a2185b61dfc18f8d8a943f09cc0ce8a0b145e0b3c5108a4d14ca1dfc0f98a3f06720e9c3c28a1f14cd28861b7836114d2477451f4a07944a281c507ca2701aa2884505c3671711281e25785a9079e103424a85ef0d1d27ee25782730f0e187452689b1081a0dbc1b38be28f2b0184066819900be107450387950a021464292851f142a286c509877f05b61c0c2768a170ad62ffc5074795895e01840b981710332017c3ca8a1b0efe0b6c3eb8a1501aa061c50589fb0f0a287450fc32d1b1527ee0ce89fb0bcd282e2be8583142e1c0c50949fb8a0e0b6c3bf85a30b5e285c50f8a9d14162a7c13c828113f62864194838710a2214c42a87ad0f461e94483882f11d64c9c10f8aa38d4e1c3254ec2db0efe2a8a3ebc4af0b520f3c4d8840d092212542f787830f1233023cac4af00c205cc0b8819d0332017c3c3861d1362103c50a80d50312061c50b86eb143e1dec3818a130da62e1450e431d800e0024002808d0116009c012802902a2054c121819900be270c18e823904e64e4c5c489c50f2a29344eb479582a606740a880250116066400280070efe0b6c0f98b87138e01ac19c87bf074e1e543c287d713b203641968a9c971309cc0e48252970f0b6c3bf819d03e6271c19c83a70f061e143c489db13b227541ab832d0cd213ac9944a4d833a1e1c30e83a704060d0c0dd431d938603340cc805f083a4d6c18e85010a32149428f89d113ae273c3bf82db0e0613b44e9856b17fe272a18ec9c3269612bc0ce89b113a20c745c389d70efe29325c3c4af0c3a103c375818913b6274c3bd859106b61c0c4e786d313b22e1619685670e3e212e3b3874d120e242447c431d936227445c289d70efe0c74257819d10952e16257861d07a610325afc36b13952936526831d0bcd293616d877f0b16168c2d789d313b60d6c5268a9f138e2a8e19087290ed52a7e0ce833906be0e9a526c35b05b61dfc13c8281137e2754194866b271526c6257819d0b520f3c2f384070b06269e2c383c09097179c1a9c5af0dfd0a5e27280c6848706740668199020e4d1c9a480bb017a14042e685d50bba14a428e824300c205c41a98273134e22044258297059e0b6c66a488186ce2a7a14bc84b11020a5c3bf8d1301aa33524d3c33906c24d7a440cccb01aa33d2425ccbb01aa330a1a9c1991102323c6488c75192e0b6c3bf84ed0e0615ac6498c8b083615640a683bf08bd090e06693470a3a14a40ce8107017a02ec9a4813517162e245c28b5f171e053c16d877f04861c0c9af8b8d0692049c5b882978642362a0a9c15102ae00a4012802701160664002800302a60b3414b835313ce2ca455182eb05e605c45ee8a4d18210d4e16682e905de0bc451189c913622e1c528429782a60e6c1c582cd02a2055c0668025004e022c0cc805f000a0024001800706a60a5c4de89a700c205c403189df13d62a94268832b13c20b8c17682590d2e212a552c4af073e0e6c3bd877f0f0227e44fa89f30d2e0ae630b86c6852f0e7c1ce82cd0332020c02f852705d60b9c179829702e2018c15c84af154a0f4c0968189080d2a9655281b91fa92a961cf839d00ae2a940dc9144954b12bc22b85e70b5e16a437f47d587260e2c18a42b997be306c5268aa4852f29ec5918b33164a0cac3bf81430fe21fcc3d187a510a6210c1c382b9052d0d4e0a9839b07160b340a88157004a022c02f80050012000c00382e905ca0bbc17887d506a6369c7dd81ed04a5369e041805f00aa015c1cd83930716094c0f690c886a706640c38da700c20d4c4d289c3149a275a6d3c9c11356281c50d8b8782e22936195877f09a12796032806313811f560a982ef05d2030a0a9c15102ae03340148025004e02340cc80050006054c4f289e716522a8c9a381730a02148c2948c09182215bc3bf87d493cb054c0a88157019a009401381990106017c00280090006001c9a489bd134e) (q (ReplayFast.packedGroup 6 0x20ee02880a69063005441883b4906b0a4436e483190ce4ba40d847e7a5fe07120d5ce7f1d86387c00887e7035520764078811914e21923f3c81125fa0ed23eac79d0f061e1c677878919da1e142f185df0c0218143018bf919b2197c32e86db0faa0edc20247e58cce09623ebc7ab0fc91f563c3878507460e7c2f586dd0bfe1ebe0d981fa8f3b1e1c2f487830df91e5675783091e051c0e3c387850d430aac36e469f89ca1b6a347c575029513b66df82171d01107635085e90d3d0ffe2ef83a5073e043a1a9c001111e233c3cb43398bea1a6218ec0f1059b000401b82430f150ae601a829d9026090e47a87ae83e7207497883ca83e30e8c1c8801d002e094a0e7c6cd1d6d06d63c185af0bcd061e2b4858d029d056613c81b303f1055e0ab832706462af20abcab306622bc20a9c3870e1a21f442a4151896a0a720a7c55f029504262e887831989041e1c885d10319009e0148025004e022c046819900be0014004800702a2054c08382cd073e04240a789bd13ce018403189df13d62a940ab89ed03e2140428c852513de27d438189f109da15ac5ff89e882af12bc1cf819d019a160c28f85e70b520ae20a7c109019a066402f82e5029e055c031815914560ce45234159819a05640da82f105ca0e6c1c5818704b106d628c8a9c830f1a5c37f415985e20b94174839b144a28bc532877f03e620ec51f415780be0bc417282e9073606644e189c513ae1dfc0f9883b0f39053e172810900be27940c38bcd029e018406a8a0d142a14643eb414f821227945e682e5030e0bc4174839f07260b340cc89c91386275c3bf81f30f3a053c4e7850d02b20ca44df81570a32274438184ed13a615ac0938b5e82af12bc4d8879513a21c0c4e9414f93ca2f3425782e505e20e7c0ce85830a3e179c4d8835282130e6c1c982cd033a03340cc82eb05de0b9c179815702e6018c0da8bdd17d6304406a877f181607cc28e8bfb021202f4604850d02b20ca40a78bc6836b0bcc17382ef05d60e7c166819d019a149c08480bd036a12bc3ca81cf153a309c6108c250efe14342b189ca839f03545f98bef17ea158c28684ec836b0e6c1c982cd18362f7c5f68c190efe14340f9815917fa0ca40a78bc882af0bcc17382ef05d60e6c1c982cd033a03345948b23164a2ccc293877f021207cc05e879d165a14340ac83291642053e3ea814d1f8d041e0a9815102ae03340148025004e022c04681990106017c00280090006001c0e78107137a279c030817102e6018c4ef89eb029e06d43bc87850f0e23044fa8243120e27b2121c78913e603046c68e011c220edc0db89e9045618e471041b5819a06d412181f10a320ae64f780d513c607549c04243867e12bc0ce85830a3e03042f381610b5227bc06a89e306ce0e9c1388059076e06dc858414f819a27840a787790f0a1e1c4608c1313e9053e4f089e7095e06d40a789ed03e214042e685190a4a27bc4fa870305b627c4276856b13d2106c248849307a21a3a0f8c9ed095e1e540f889f10e0627ba0a7c9e70a3e053a0dac77f036a27d20f8c4af033a16a41e785e7134e101a0dac4af0ef61e044fc89f30d2e09dc15c414f93ce12bc0ce80cd0b06179c2d489ef01aa278c1b3814f074e09c40da8583033a07c4121939100b20582121c14d26f907c685284e52289053e4f3831f06860d1c0da89dd1182221c4f483b72722053c8a24107833a03340cc805f020e4d1c9a480bb017a14042e685dd0a5214745948bdd18123044605806100c61dfc16d870317a2301c2768c0d0ad6301420d84930d2e2f920e7c153033a05440668029004a009c045808d0332020c02f80050012000c0038243039e2724030817102e6018c5068a4704e607c419f831d074e0d9c515833981aa292c1ec81cb00450c763bc87850f0e294c528831d0182241c524431d8f12293c3c28a53072236347088c8d13fe016431d84591c4107c6139819d14462aac0f883a70ef21e143c38a53182629420f8c339068e294c3be88810fcd073e003800300120014046808b004e0094014815102a6090c0ce80cd063a0cfc0f883ff0bbe146429281cf04e60e9c1b78a02839f0184066805f083a285406a81cf030d0ffe031817302e203340cc808300be0ffc41887790f0a1e1c41a884b153a29945338a5d120f14344ed484b94161e1c5264835872203046c68e11191a20d2418c273067e067406683a706de0d841b3883117ce212c54e8a69147e28bc53282d5141e29742868a2914c215f42d085e7096a12ec52b8a630ad6172445488ab115a1eb43d187a5120e220c4759327154610ea425c33f033a09cc1d3836f019a0d841b3883117ce281c2578795141e212c5388a73148229ac537850d1451212e06a8a310e0628d2418c6d710621b5454e8a6714d228fc52e877d10950ffe0b98061019a0664041805f083a1f5c50a8a0f1426140c1ff87790f0a28744edc56d139717249cc84d687ff12bc3ca8a170e061df43bf8a1d0daa286a0f8c33f033a0664041805f03e209cc50583ff0bbe146429289da87ff282c4e589cd153a0ffc5268273067e06744edc3a706de1bfa4e5ca0b138a09cc4e587790f061e143c3878913b627644eb89d50b360d5c16a8669264e241c3d6885111aa0e1c35783310c020eec4df49cb84e60cfc0ce83a706920dbc1b089db138e) (ReplayFast.packedGroup 6 0x1a3e2f786208a871e1c3c18d210f12347c0f88c170c0a223a0f8c9c50072068c3c187871a421e1469187891a3e1de40f88d0f094e180c2a18c6703664a622a1c2690c760cc410f86b10a8620ba14cc017014907c64e2803903461e1c3c18d210f0a348c2ef83a5073e07c44cb829915fe016c2ba83330366331c16d868f015202ac4c0468f832a4d5214cc5e307460e94052805f138a00e40d187950f061e1469187891a3e1de42ef85d9073e0e640268c6704d218ec1988d4d1afa087c416883303761eb43d382ab0ff624040878e2102ba1d4452d80f1022216d471e817502fa2e620f8c9c5010607c40d9805883e31e0c0cc89c50072068c3c38d210f0a348c2ef83a5073e331c19682db03e2296c08780a9053e210c3d287f305321a3c57f42998f0e1e1405e86de83e31e1c3c18d2105b61e14691832d0f12347c137819903461de42ec83a5073214544ed80a901562bfc0ae89dd0f46210447d829903e20c061c388550f4a23ac38541f18f061e14691877903e22e64091812519fa347418085670e9907c63c1839f07220d641aa8c9b0356072c0f882ca93bb1e1c3c18d2105b61de4474870f0c02272a4edc7870f06348428a82db0f0a348c19687891a3e12ac1378199138a00e40d187790ba20e941c8829f10821e8c3e287dd10a6025c07d838700be03340b8818f173127163ca83a3073208cc4e249cb8bc6177c1d1839f217527163c187891a3e236c4cb87950f0a348c2ec83a50732319c31d8dbf007e2bfc36881609303043c52d48db8bc60e941d180a6911f3abc3678eee8f2b1e1c3c18d210f12347c3c283990722199444792990cba17a431593670c42305c18b86050f2a33f246bc3b1103a06b2447d29900721e143c48665045618dc3c18787073e0e6432e862b0c5a1b6c4478aff01820ab2460c7f111fa1f72447c7830f0a348c3bc85d90ba20e641c881950aea0ccc3a889030f521fdc0a481110636157467e81171a3921ce3d388da90970064052483b85c222023eac51511011e761d18399045d1e466b68d6907c635ea1fbc70f07ee23bc372c8dd10e5128e1d1839f040106ae4e487830f1233b43c38cef094633643018511094e1e1467887790bbe0e941cf86dd0356313c134863b06621ac446b88d90f461e9447d88eb0ea21c3c2ba82e115be28e4060810e835706ac3c387850f12128c30f86dd0be6189c1cf81588357272426587830f1233b43c38cef0946336430185110f3a1e1467885e30bb23bf431d8639189e336c372846300720144029898115be230416f82e105b62fe451c8cbd036602fc0d546e58f061e24676878519e21e743c38cef094633643018efd0c72336c31d8c4f139214441cf839909ca1b9401c805100a6260456f88c10dba0b7c6798bf88dcb1e0c3c48ced0f0e33bc2518cd90c061e14678879d1dfa18ec62783a3073208ca251c5e30bbe1e4420686010faa0ea43c1878919da1b9466d84a30f0a33c431c85710ef220ec01c843b110622143d187a711ae2404358837d0ea120ee3c186e519b6178c1d283a3014e223c4c047d58bbe178c20387918f061e24676878519e21b9466d86390f3a17441d283a3073e0e641c8801b003e0f540c7935f1c7a33a45b780d114711b963c487870bc6177c37289c9076e1e36425840e8dcb27243ce86e503b210b43ea83dd0bbe132c1db81511d8a00241d7885f10c21e343c888130f621f541ee879d0f06006c01083d3006a37bc74a8ce100ca0702372c79d0f061e24676878519e2178c2ef85d90c76272c627883b13021b94231840f080e00e4029860115be23043c1878719de141c1ea8ce891831e143c18cf1066615d43c48ced095609bc0cc878719de1de41d2870f11d223ac3d187a50fe21f1c4568149012e1724088816d00be041c5b746e58f061e24676878519e218ec62789cb0f0e33bc3bc85df0bb20e941cf839907520edc673850d0ada1b94300870f11d21e8c44984d70152043c51c80ad11811b963c2878319e20edc3c3878919da18ec62783a3073e1b94101488f8f061e24676878519e218e43ce83a3073236fc0218233189d1b960d986e48fab1e743c1878919da1e1467885e30bbe17644e2863b0c72313c66d89c9111e118c01c805100a6260456f819904de15d419987d50f8a1e8c3f889d7829602a427349cb8f061e24676878519e218ec627878719de177c1cf82df05c20b6c5fc8a39197a056400e934693931e1c3c286da8fab00e4028898103321f524e2c79d1af9270e1e589bf8766241e9588868911f1e743c1878919da1e1467883b719b618e46be47d58956026a3cec79d0f061e1c67787890f0a177c2ec865d0faa1434288851519ce336451c83b709ce02fc36e47d5911e02a43ea86370f061e1c677878919da1e1467887790bc60e941d1890715be06542ba833311021d441c088fb12061e8c3d488d70fee1ac40a584ab0072029c4c04907911e1e243c2879d0cba197c3ea86370f061e1c6778ced0ef2241c38788eb0f4a236441d8981136309bc25586b0934f0cb43a8490785c20b6c51c80bb1979223e3c487850f3a197432f87830bb20e941cc888f11832b7c0298160911f1f5431b87830f0e33bc3c28cf10ef2177c1d2839f11020b840878a3891030ccc2ba870f0ea223a4432c8fd11f520ee2f183a5074620ea425d2d50c41))) (q (ReplayFast.packedGroup 6 0x1032091c7890f0617441d2839107a6006c6958d57031e018c5e040c18bda1882027c7830f12268402780c1094a127c25481f11a56345c1e987850f0e177c0a886da809f01343c1878901c629d41338c71009e3572083c6010e1903063c18789134201343c38d3f01c629d417085150072282c016802b1a2e30b44e58601009e31c402a83990bb20e940ae87850f061e246a083310f0e34fc0718a7505c214540cb80390ef21c3c47581071c1a1e945e0885502460e1c17f8d0c809f0e7c1d187830f1200ac61680c103f2068c0168d17139618043c38d3f05c214543bc804f02b23324347829e81831e243c185d1074a0e4400c801d039637240c78cb500c22f02027c7850f061e246a085d9074a0e7c1cc8333065a0c9c58e8cc91a1a05740ac81230032072c5e08dc900c232d2026c7830f0e1e2469f80e314ea0b8428a80390f0a35041cf83990152013c1be8333065a0cc458e8cc918e20534060836b009a07c44d084a5141600b40158d17185a272c0ac81b3078200843ca404f8f061e243c28d41009e15d43ce8b1c9417065c07f809b02e31f7c47687c6820f065c47588f10f4a1ea43e388550fc6025c1c3817101f5013e3c187870f1234fc0718a7505c214543bc8107009e006c00c83d90c021c3c05487830f0e1e2469f80e314ea0b8428a819700721e146a085d1074a0e7c1c888e911e21e8c3d487f10fc61f5407d8b1d029a062c5e089c5819e0b2c0d543d98bc6177c1d1839f04021034420404f820e1e0c3c480e314ea177c2e883a50722063c5e0804f138a03441ec8d36938b02a43c187870f1234fc0718a7505c214540cb80390f0a35043bc85d90ba238bc07d87dd0f461fc447d87d50e9a2c7438d814d0aba389c34ac5411a75013e3c187890ba2041c1c883a5031e2f0405487871a7e038c53a82e10a2a065c3c28d410ef2150c22386951a6e03446e680fb0fba1f7c3d187a5138a215458e814d00a6013c7138c71134205ac13383868d2b1e0c3c485d107220e940c78bc101c629d42ef83d989fe0f563c487830bc60e941d183d907aa34ac0528d17134200b40318d56820f02a43c187870f1234fc0718a7505c214540cb80390f0a35043bc85e30bbe17441d283a3019a005c00f80fb014a1f743ef89a10f461e943f8888310aa22b43ea8b1d029a041c5e080e50b92164c2ce85991a7634ac69b8491092a106c075841103e206ac21c835507520e1c20382631a2e32d43c886950c3d03963c187890bc60e8c1d280a51342177c2e8849f095212946958d1703e21244223840681c71e0c3c389ff01c6039437f48498f562122503c2451d31280e18d8d0c908b242442249ff87460e7c1cc839126bd27d62ad871b0e9927ce31b87508abf157c0a449c58ef2178c2ec87f111f61f543a880390c6e118a4cbc4f11a6d2646478898191661f8a480c60712011f56199814a817b1e1c3c2869f0f0e1e0c2f185df080e1a843c880bd1a311e463ea87911d760fac76140bd8d420e8c1cf89970bbe178c20386a1111e1e243c180bd0c06271205ec7890f0602f468b48358bbe178c203878313020eec4208835132220b460a43bb87460e7c1dd482d8c0a20b24f8c9db115127b62e489eb8fbe23b445649e98f4e1f224f0c5df073e27224efc7ab114927763fd817893b724243fd49c981ba4d1a417c0ff1182052a3eac79107e61f52350c5df0bc6101c3c487870f0a189c35087948c7f1e243c287830c7e20bc6a049c58c1230b24cbc703040502f63028c1481771e1c3c280bd01761b7a4c0c5e30bbe103c3c487870f0629d453b883514a924060178d7a90971e143c187871a861e246a085e30bbe103c68d8603005a35ea421c4ff0df5150e3ce854290771724387887d115920be31e8c728f1b32e43368d2c8a871e342a187870f0a1a840f8882f00ae20ec421482f8f0a1e0c3c38d430f1235042f185df074a0e8c41780a51862006c03780710c0a101c65c841d1a5a189c3368efe90871e143c187891a82178c1d283a30732029c11b89a318e6010c31e8dbe8f1b1e344e4483b8f121e141d18399045a19923c6c78d253118fe3c487830c7d1e362a181f10f0e1e0c2ef85d1055602fc3c68021003a006427f8be4906b180c3c88ec30fab0f9476c478d8f121e1c2f185df07460e7c0fc878d073e0e8c0fc87890f0e1e0c31388410c721f5468c8a77185e181c41a47d5873e0e8c0fc88410f121e1c31387830ef220ec60a8af914aa0b7c30287d490770e7c1d181f90f061de428886031cfe3a4c6bd81df155a20ec4fc48418f121e1c31387831a7e29d46168d170c1220d60188d7a8c7f18e431f8c708f3b1e1c3c289c901821b723cac7890f0e178c2ef83a3073e07e420385f30c3d150e27289c883e307c43ca87830f12347c3c28d230a8618ec3ce8c66905f178c1d283a3073e212c0fc468f8e1e210447e88e88a8720bc0ec85430f121e1c347482f93921e540f88e810f0e1e1426588431d8a005441a882e90871e5475981f11d021e0c4218cc7052a13947104843873e0e6427282ac905f0ed440ec81d035d13b60f887950f061e1469187891a3e0e8c1cc823718ce18ec27647cd8f561f32416c02b1af5150e0f885430f2a1e722a1c1f10f2a1e0c3c38d210f0a348c3c48d1f07460e7c633863b1dfa18141018c1683e307c43c387890a86) (q (ReplayFast.packedGroup 6 0x1e1c3c185df0036210a0d5c39f072217f4165408d811203343c487850f0617441d2839103162f040468d3b022a06ac73486330e7106ae3c287830f1235041cc83910e361c8c501408d811203343c287830f1235041998575032a177c1d2839f03560f6453a810b0152051c3fb87a9120602320d5c7830f120e442e88089019a0e940c58bc10226343416d81aa87b31e0c3c485d10f0a35043c38d3f0ef2176428a82e10ab61c6c1ddc3330aea1d3418dc47d11f50b6e1cc83910c660c6a0d5c7830f120e442e88089019a0e940c58bc1011203342ef839f03564d1c3c487830112178c1d183a5009a028c4d081651b0e00ec00087970f3220f409b8dc9022604d453a80c3019e0a441478dd8835703341d1839f07320e4400d801926be0f64083c5ef0bd5023619985750ef217642e889f481131e143c187891a820ccc2ba877901121e8c47d89f3011a01343c4878307460e7c1cc8391046e31c408381ab043236720d5c1070f061e2402683990746023411b821b18e1041e3c1878901121e8c47d87851a820ccc2ba87790ea102363c4878301121e8c0738d330bc60e8c1d2804d014e268447d87f10f0a350419985750ef2177c1cf87510c6e06ac054810f14ea02ac6648107011a103c1db81f1008218fc6a981b3005630b2083c7830f120e941cf85df0152043c53a80ab1992178c1d1804d014e268468b8841020e06cc01f8c7083571e0c3c485e307460e9402680a713421e146a08575032a17643ea804109da118c1db8d1709ca1e0c3c485e307460e9402680a71342177c1cf810f1aba00b453a40e78f061e242f183a3074a013405389a111f6224c3f887851a820ccc2ba81950f0e34fc3bc85d90a1a1d4431b80e70faa135c02083a908c613b2073c7890f06177c1d2839f015202b407341078f061e242f183a3074a013405389a10f0a35041998575032a177c1cf814b1aa602a401680e7821e29d2046c7830f12178c1d183a5009a029c4d080890f46220c3f887851a820ccc2ba81950bb2174404683a9076e07c402084a5029210e40889295082237142ae8694811b1e0c3c485e307460e9402680a7134202243d188fb0fe21e146a083330aea1e1c3bc85df0bb2101c2f88621011a00fc0208c7109da06cc2318cc90c6e269a046c1950bbe17644eb40898f0a1e0c3c48d410666065402687871a7e1de42f185df074a0e8c3ee88e905b633240448a750a2a0b8407e80fb015a029c69989a1005600b46168d17011a068c0d98c71007e039c083840e81cf099c1d483b703e21294443408d8ef20e8c1cf8107040502263c1878905b633243c387850bbe0e941cf8089021602fc36d4089809a1e0c3c485e3074a0e8c04480a7134102263c187870f1234fc0738d370a0e22ac3fe87851a8215d40ca804d0ef20eec1bb82d50356037c5e085990b9205ec04680891aa50eee3c1878901ce34dc47487830f0e1e2469f85070f29039e3c1878905b6332447488530f0a35041998195009a1e1c69f87790bc60e941d180e101ce2f040d582d506aa0e1c1ff80bf014e34cc4d0850d04d6099c3878c2d18e218041dd42db90a61ff43ee87850f061e246a08333032a01343c38d3f0ef2178c1d283a305b6162453a879d0b6e141c69b89ff01c2039c5e081ab06aa0e1c0bd805f014626843d387890f06177c1cf8379010e05ec5e080e1268d1e9e3c187890f0e34fc3ce85071a6e16dc3ee858914ea0b6c42987fd0f0a35041998195009a1de46c880e101ce2f040d58355070e05ec0458d528f3b1e0c3c487871a7e0b6c47487958ef21c2a2c4c2db032a145405580fa8663237440f4109832e20ba072c8ed0fbd038e42a8386812b17c431040798be217aa026c7830f1201340278017003201bc0388cb5083a01e47208e2880f31e0c3c4804d01c629d4027806d1782006400b839f07222712027c5e3074a0e8c052404d86621e0c3c489a101c629d42f183a3073e0f540268d17005a12a40278079012a08043c881cb03a604243ca40958f121e1c2f6861e80f3355c6b687890f06178c2e884951b0211e4695404f8f121e1c00c84a30bde187a026c331009e1e0c3c489a1009a1e1c69f80e314ea0b8428a81970ef217641d2839f0732272c30080e500be006404a8d2b093e1e7465a8079178216742c4837904ce31c40ac8cc901561c3c58e88e702ba1eb408889dc8b131e0c3c480e314ea065c01c85888f3b1e0c3c480e314ea065c01c82630b13162404b409581ca017c19889cb0c021e0c3c480e314ea268402787871a7e0b8428a819700721de403d807d178232d41ac82630b12025c04a85b901e205ec3fd87ad11ce1c3a2c4c7830f0e1e2469f82e10a2a1de447f87c681cb1e0c3c480e314ea268419883d50bbe178c20389cb0c2a0e8c1c880e50f2a1624084479586621e0c3c489a10f0e34fc0718a750a2a065c01c87851a821de4695868f196a107403282631be6377404b847508de1f246f087a7088e22bc0f885710b911a3e1d183910b110f563c487830f0e17441d283a3073e0e4400f801b0042063c1008bc10be20f5430f8d3707a6034469580631b990cc63c187891342038c53a8197007230b4015826b10820cc43d287c70136025424f805f1a560f4c072433180561e0c3c387891a7e0b8428a81970ef2178c2ef87df11d603f40668123020e) (ReplayFast.packedGroup 6 0x1f246f085fd0bea3ba41d1839104aa3a3412080171c5e3bac1cc8391062e3aa40d58309057631da3e4c5f50bc617442f785fd0bf6123c3e485d10bf6005c3c387830bbe05123e5cf0b04823a723e4c3a3072209543c487850f0637dc6f98deb1baa3774120846f1946328464f87210f531a9c3d48dee8f8b23dc46547bf88ca10623d6d2f3038d1eae27483cc8f5317a43c487850cba197c216821123e5013e3948723009d1c7638e8d08839f073c78547a78866086c3d147a587c60ec23d1d30d04191e764bb899300ce25223ccc5fd04b51e56031806516a51e46035878d80024b2c3df4779832a02b416e80fe8e1f09ec05147038cea1054357d2bf11a1102e25f82830149102620485dd08151a8625a85790bcd1a7e3c086ae8d2b067c070818e8d1f09943564161833a058231fc3330e9d176628c85a9095e179a2c4c6290d45150e2e489f102f513b60ca8325022e051a23ec1770a8a277c40244398a12034407d43ff833201042b9814a87ef0654197803f02950f661708515074b17244f580fa8533147408541f383e607120f4c2df03d105062238056812b237c037c8b30f95013e3c287830f0e350c0268779012a0a6430083ff14f2065c17085150e1e23ac47687c711b2050401c806f009e268c13784ab0d5e026c333802d0056346c61883a51a5a1a3c1ec43a58bc617441e9849480df050401c87850f061e1c6a1809507fe29e417082990c021de428a870f11d623b446c87c7032e013402f8173134601bc0388cb91a5a099424e866d0d5d05ce13784ab012d05063c287830f0e350c04a83ff14f20b8414c86010ef2145438788eb11da1f1c0cb804d074a177c2ec839f0732058458f88db134609bc255814100be006c00c8097013200fc020802d005631cc6918d1b186205640a886de828301343c1878511b6268c13787790f0e350c04a83ff14f20b8414c86010a2a1c3c47588ed11b212ac35786670bc617441d18391028205cc00f801d092a096c3c643d98cda32e20b9c173010a37240788dcc82e736340788d9082831e0c3c288db134601342558399012a17641d28161163e1e1c6a183ff14f20b8414c86010ef2145438788f111661f8c47588ed115a065c2e883911aae354c6ae80fd028203342e4818f02e62f0a14cc7830f0a02541ff8a790f0e350c02683a50bc6177c1d182991a36272c2068c31003620b405289a285331e0c3c2809507fe29e41fb83a90f0e350c170804d0ef20e942f183a30c060f6470f802d01e2268c14c8e3887ef1e143c183a50bc6177c1d1840f1096346c4d18791003602921ecc4a70c0614441fb410d89ca0efa04ac10d0f0a1e0c1d285e307460e7c36883d90042006c0fc80a51346025421c43d987b21e0c3c385df0ba213fc37f81ab0df50f6608687850f061b443c383a50bc60e8c00b801f014a268c23e869f0d4104363c387850db604342a187850f061e1c6a183a50bc617641d184e508c6194c36e85eb017e17ec1ec801701461a8441a43d98f0e1e0c2ef85d1028b13fc0d586fe821b150c1d18399021a1134381822e821b01343c187850a8601444d184ab04de014c58f803901521e1c6a18779074a17441c88589028a04442768601021a1a54696863f178627840c78a79019a0f6234ac7890f0e178c2e88493092217b41e9861e821b0e942ef839f0036005c086937b0d4118fe0cc80630b3a025c3e187c9121223743fd87f502f20dd40a14145828a13b22c4c7870f0a178c2ec822b0556117427286de828b1e143c192a91a7a02a41d285d1072218040a28bc3031a005c0c54145809a12ac13781990f0a1e0c3bc85e30ba215a408a81451cb61fdc3f888b311fa237c3e286af012e199c239805f092634b2276c43908fb01343c287830bc6177c1d1839f0406103461889011a3510e63c287830f0e350c02683a50bbe0e8c1cf8021003e07ec0868c31105a29e218dc5750faa0c6c3a843d9832e0b8428a80fb13221c3a1eac57506661d440a3831b92060b6e45987f6812b1e243c38094817702ec58d8af302322a6205dc0bb1706045468541f1876e118a091c7ab100902f698f86b08177045c0898bbc811b0c341064089811224f40238972811301040218abe809b01343c1878901122c741cc85d9074a058405d80bd0f061e2453a85e307460e9402680a713420f5400f8c2d108200ac0914089809a1e0c3c485e3074a0e8c1cf83990722022406680a726be268453a808d03e201046a980f10a863632046c5e3009a02342ec84610c6e1e0c3c387891a7e0e8c1c88399073e0224066935f14ea0b8428a87851a820ccc2ba877906361d42073c19501fe23040a3408d8f121e0c046811101ce0b6c69940e78f061e1c3c48d3f07460e441cc839f011203349af8a7505c214542f183a5009a029c4d087851a820ccc2ba81950ef2177c05680e7028e1e8c3f987dd11d21e9407f870f112a00b430084d71a2e0ea420742db8f061e241d1839107320e7c04480cd26be29d42f183a5009a029c4d085df0ba20f6421c802b185a272c1ea861509fe0b6c69b80d1178110e63c187890bc60e8c1d2804d014e268404480cd0bbe354c091804102a213b21ecc7830f120e8c1c88399073e03349af8a750bc60e9402680a71342177c2e88d17108200b41ea8d7709fe265c6b642db8ba203341c883a5031e))))) (q (q (q (ReplayFast.packedGroup 6 0x2aae24093150d3d29ae535820a954b1b6439f4aa3a5f6082a364c6c905020ef454fc4b714792a7600092b1253929de13e86c494e341bc1f28f2094df4c642a24a6b842206da532c3e51e9d13ae275876894c30fcc4754a5d90f2105a52dc2e904011b26364828104fa06da52bc01313be233a52ac1f714a70a8c0dc470f89721c3a024c21b0091283e507887e94a3105431e8674949f00247a94a4d8f42234a524c021003641aa523c0090f25290611c820e947f4a940d64a3987ca23aa451c47111460f2251bc52b26ad28d623488349467164c23e4a31899628b64ef83b494570ff41de4a29a5a6232a513c09d00a922be0a6889b025a031406483110626066c4574a2593be0ec2511c0050f2d2886353860a943b04b40ce81550bcd286e1d18828942f0ec402487bb10cd283e3d0820a941b0b8440f4a078e861d8439e48cb83be232a501c245041527fe00392f893eb200c1c349f3847e071a4f8d28b041527ae1df83bd0a2e15fc2f349e5a56610524f0c015000e3d9a4efd2b10001277600592f893af08640d849cb847e082a4e2c3eb079526c617a882c934308444d089a783b206da4d0c42d0c7a0ef41ee860a932f0fcc7a5499188e24adc20a4977800a1e7a47fc31111fd25ce31787410e7e1dcc3ab83a692130a8c9b449018972029247fc313074d23f629480c691f70a9c0dd48f785ea083247ac8650e9923b622b83c091d710bc00483b091cb021402448dd8432233246dc3e50795233e21784cd255d23360f388cb800e06b2461c291101606c2460c26501c522e63dc8828916f08e410548b584721a9434e48b3810a000c3c987b7009122be17583a6915b0cdc11948ab91622442454c7430d4a1902453c21b08661922451c41511430f7421683bc913f1e3c94983ca913705340984895886610523dfc6a30a561efa449c4710799223e356888b90e620f2443c4e5078111f60c9847c829f06540a744d1832a13420c3c195030d22161a88a2887771df41dd43d9832e0f6218dc195063522063be888091070654987486b832a4c921eac19507a9217e4f28bcc90bb065499b47798a1e1de2347c7810d1d10e60cb84388c7f1df431f470d8efe1c32384c77f0e1105260ca8148828f06540a34143832a050a0a5c19502951d9e3bd87668ed31dec3b447638ef61d8a3b2c77b0ec91c2e3bf870a8e971df43a5409b8332026a04bc199012d1ac63c086b081ff065c07f40f9832e03e207dc19701f503f60cb80fc8e9b1df43a647518efa1d423a4c77d0e911d3e3be874e8d5b1e0435647f990ba1fe2427c8b31145200e45988028f3f213c3cf47d3909e1f4a3ddc84f0f751ece42787b28fdb229c3f647b9914e1ee242dc8dd1115216646e888490672374419485791da226a42ac8ed1129211e476884690a723f4450484d91fa2132428c909113d1fae46787ea8fa3233c3e8484b91ca230a3dbc8e50f6d210e47b88b88f6323dc3d8484191ea22da2e4c8b50b9120f645785c8906f22b42e4483591561722417c8a90b910e1e42c83868f17215c1c340018f1600023cfc79f00011e3e3c7800082eb064c0ba4177832605da0bcc19302f102660cc809882f7064c0bd46958b5a1a52387c1a10e1d0a660cf829882e706640b944ed8ad213b23c4c7811361054628f815082b30ba40ac4785896a3442053c1a1014d02860d080a0814b0684052415d833a0572051c1a10145056e0ce815a82bf06740af418f8336063a0c5c19b03151b1e3c486c68d8b1e2436246c38f121b0a360c7890d81043e0cf810e8217067c085418d833606323bbc7830eed1d7e3c2875e88170684205436b86860daa416c7430e7d207e1c385c917b6216a402c387061e4cbc42847fb90a20e1a12ec38710ba216a12bc257071a09723fbc909106d1f0694988088f2f1e5c00045e3937e0f22251c01507650e8e45387c0835707940e2404f802a0ed2026c5fb0bfa01342fa87f700be0e441d1825b0bde06ac251888f0f0e013a0d5c5e30bbe1032027c04f03562f5c3018bd08fef08fc50347f18f9221b23e5d309038d1f2647288cc8f534a1c430479b8a821062027c7890f0e013a304c1c7073300043cd881a828b00340d6404d87460e442fe85f504aa17ec2f787830bd21e14026873b05ea1ce43c385df0ba20e6418a85550c12005c0a246098bc6174424787891baa37ac6f98ddd1bc2090423787a9193d073e27887de835718143038c96809f32c45ea8609192901362fd85fd07320e4418b85f50f921e243c185e30ba20e8c12a81cf0f9601340d580171baa12546ec8241061232246428669190101363e485f507320e4418b83a304aa073c3e585ef111e1e243c387f7009a321c642860509462f3a026c5e90f121e140278309009a1c846598caf0cd21a9c6508eb308361972026c5e90f121e1c3c287830bc6177c0268cb70d4e180c3f88eb28fef1e0c3c386ff0bea073c2ef85d10482375400b84fe8f97073c6fb8e9d0f963b7c75c85ef0ff61fdc2f78f030f121e1c3c186ff09d2201463e82bb002e3912402c5e90f121e1433486a7079a3c1c434865d088a113447a842d1d9a371442f83e3001e0ec23fdcf030bd21e243c387850f06178c2ef804d196e1a9c3018f070fe31fc464c47f7802e06aa3f8c65d088a10123f1d28f11991f7e1e687d5800221ac47b878e8f93) (q (ReplayFast.packedGroup 6 0x42ee0cd819d0e521c8466250b58336067438f8cc399862e02859ce571b2610cc7314deb888e304c2148deb03120ef2858c87107911e661b786930f3115f62be8342a153085c0d650a58b4213fa05fc2eb017e148c08750a3848a19d27fac00d002a10ea7e3c5050b2a17227ddc27b014d3ee626c84df0bcd3d4e22284289e974bbc0344d2b88e6091c6954f43a5ca0832785c62b0ea61cfa783c6950a3a03841c5810a9e070fcc0f388cd0c163bfe42188089dfb1a0425886c69aa700246a94eef88e64c1a775c4cb01913ba622384249a6f0d7c0dd8d3703713b7e318842a901b085c96b81b10fa2203276ccd0b0b4610a2766c5f107fa188a762c1ef0c453b0e3678ea49d7f17942ed845d1d75051610e81449d7706840ce80569d731b3c75043398eda0ce275bc6cb1b853ace0d0819b07420e3c040801904a93abe0cd819f139a034c5ce4ea987ba07643124e9d90de0f2274ccd7307d63bb274ad2ff03593a4e1f28e8d83be235a740ce5307ca357a73fc7110db939c615d8e889cd306840cd819d0102106c02b4e5f828e05dc4ed87ee9cbb03940714e5b86661d323e3c70d10fa1f1a722c34d070d390695892d3076602bc0d74e3d8056354240ec0ad0156207271cc4cb0522032a717c5ef1c531c443124e278f621e3a710c22b037508d6095857d02c108c611883950469387e23887de942f10c450b4e1188f24b62707c26f09561a7a706c6db0dc20d0417483a682e30b8428a80fd02e20262700c06106b205ea139c2e504e607241004dff85c21c2a6fec5b3031d37ee22383bc9bef08a411183a69be7088411383a69bdf18b42f54deb890e109a6f0c7530e7537762f986229bb310cc20b4dd58c62122c2134dcd899603126e4c4b30b4612526e2c44d045601626dfc86d079136e62c2875e9b5736ac6dc847308f248326dcd21f08e248526d5d07b20e211bc8394da7947a1a6a6d2c5250a420efa34cc6990d4609dc51e4d9d8bb216a41df85170bcd36561e08429077a147c2d18577095e179a6c8c6a70c8936362fb869c9b17161c0b04d878b0605826c0c1bb05d206da6bec3f3076135ee25d86c69a370d0468d4d77a4220f949024d6d836e0cf40dc4d6983de06da6aec5af0eed355e3d988669aa70f941d84d4d81e200da6a1cd1d0c1934fe30e82029a7b0f8c1d94d3b88e610621fdc44307f6179a69bc2e51a4503a61b480e90b5a063a695c419268201aa691c279066e0e9a690c1371ab1347e26683b49453077c0e18a291025347643788bc9a3717a4331865f096e1b1a68cc5f50eda1bea68bc42f0829344e15d8bf886870d0c0ae4d118c6610a25c3c62f164517162de85c30b8a1c841a88b86859f0d2c1678bca9a1f15d443293230e9e0c340a44d0d81be042a685c44517b533f61a2865b0ebd33ee29482f3021d33e60f2860d180a071267ac529021519f6326867d0d89184651e86c50ebe184499648b98436012445c820a99e70d04677c5eb0c5e1d7a674c4590779336e35985ed19b20dbc34c4cd98bda1acc34e4cd580b6015c13d80a49997032406282eb268d2bfe3598660809b013457f48af809a22ba4b9c04d12e527ae02689ea943b013450e48ff809a23fa350c04d0d41176602685d8831301340c445e7809a179a1d3c04d074d332639c873b0aaa0c52663c42d08ca109a662cc8b1775330e08a8af099834b4c0d6481d903a0eca65ec59f06ba21ea65dc6690cd6283a06bd30b01ad32de39b812a99672a3c06789b6935b2a0c06889ac99632bf45cb811319f532266448ab6967729f45a1811716752afe0318061141d24f655f8051127932be0a48c9f82e627a43fa4c9b85c21454386869f10e623ba64cc30d041d325e2379332992b08640d64c9389d20abc0f94c91964a2fc406889e2991f07640e14c8d9196001c9524c8b9a12044c58c4c89822a2cfa643d31110e9321610c842f11ad320695f880e98fb00541d84c7790fa20da63ac8b111e21c2a639c14d00b531c61488c67829a0322627c84b0c8930be1d1880e984f0594612c20f143601aa60dcb7916c6034c4e34c178e3e2e0a609c447084d1e1e23893328f07004c2efc9df0765174600d8492873f0d743b3439191ea20d2075d3870ecd013602687830f0e1bec37e83910bbe174407584fe872301343c187870df613f437e8021073e0e44165455f832a0cbc023855e982305dc09185c8981b06cc1174c0b83c2070a604c2f525ed301e1d892b11041235e00a88d6980b4bd445f4c018c5217aa507ca0f08292ffe0f081c497fb091c0e14bfb90ca20d246ad2c510511d1e9c393268d1f099434788d511be23849c3825d11621d1c3b44bf9873207125fac87117e7000c3cf4bed8f6621c25f5c873121d2fa611586d097cf00541f188d697cb18b4226842697c70f8c1d88bdf920e0f225eec6290d312f6e316842697af240c3a84bd5833220f441b89e901ca02641c080fe82b7056c0af833f018d2f3e1a18232979b1f541e44bc987ba188a5e3c46f08292e6623787de971f16bc2474b899c7238dc1d347bb8f7621fa5c3c74d170b21945e54b5fa14600147a14a518f9221e49488473048a29441054b33826a04c2594d2fb04192c8e2f685ea9643180c1d649a78422269a58ec27904652c6e3cb87eb02392bfe19e8271074d2be66dc8db5074d2bce72f8e5d074d) (ReplayFast.packedGroup 6 0x144c58c429f8da6322c2ba874c846f06844c1826b04de300c8648d0483d3024c0d0819b0322477414f8113064a25440f485c30b7a143c289851517522e345dc823705f20cc412e826b04de2cc460d8bb68663066c16c86d716c10be60cd89050da6340a11bc19b033a0d2c1a88b6b0dd602ea0f4c19b053e044c0d08951064a47740498191033a0be4598802b04d60b741dd80bb0c2a2edc3c084ab0eca0d2c5b586eb177218140f487c7013507a616e826b0056066c0ce8397074200e401f8137167603fc11b87e103460cc40f4476585ba09ac01583870eca01bc57246158342066c4a881910bca0e8436286850cfa2e7c0408b53093e1e541a68d4721810eee8ee82dd0342066c089895104d600ac19281910bca0e843bd83510eca09741c38137122601bc04d85b909561da45db86670d890be60cd829f022606844a891dd012606440ce861505f20ddc16982e105b22dac5dc8b6121922edc25586eb01761bc45d785970ece244445886d523cd0be614f81130336024c0ce82f906960d445b580bb11562eec0cd86eb07762ee269fc3a1071e0952455c3970bb61d7c39686f50bd519f62f283a10d0e1b1217cc29f022618540d0819b12a2024c0c8819d072e17942ed83a105f2099c131826f16762d4c5db867d0d8a306c33386890d0e2e345cf80bb0e8212a42cd875f0ed2479c45542f9853e044c0cd82f916c247740d089510322185419280e301ca0e1c0378b1905b6097444b89051a7e1b645d4856f1a910be60c8829f0226185419280e301ca477405582f901fd352605680ff07fe135c0128a249a7f0a7c19281130126066c8f38d038e9a2eea60dc5e50742186c51e4b19805a12a458bc0ff15cb04dc04d461583361e043bf8bb721922ee217cc19b053e044c0d0895123ba0e5c2f285db074200b45c682f90f021df45db861117750be614f819b022647740d08951004a1e7c433802d171a02ac19280930bc206440ce85e50bb609741c3889705b60ffc65882f917520ebc1db8ec9081e117430a82fd8c6617aa17cc5e50bb615bc0a5803908c60ea426b429fa3ba0e740d0819b032206741d0819f152224d41a782fd16320be436a86d315a6032c584832105b202bc2878d490eca2aa48648b1504de038c072923701fe0a7c01681a31a7e2bda3b2c02b04d6397407f42f9833a0bf458c819b15220d3c8ee85e507422c5c17085150eca28f458a8ae506460c8417c8abb15a6306c55486051d59306e1cb83a118192b960ce81a1126a09bc28a82e10efe064412e88f31bfd1d960ce8b170efe176c1cb875f03362a441a781a1126a06442f283a10c022e1c38686c511e62c54137825d06460c8455d8ad306021d042f48c0d0c410c06396810685fb066c0ce8a91069e477419382fd162e0b8428a83008e8b14546ff43018efa06740d089350126066c0c885e50602180438688e711e64e1c12e826704c609bc55d8acb162a29dc34386670eca02ea180c77d033a068449a81910bca0e8451e830116290bf6193877d0e86066c0ce8a91069e068449a91dd012606442f283a105fa1cf405d8f050e8a28f47808b150d4e09bc3b2890b1226219412e874d05b215b4569889d8dae2c223a2c093033a068449a8d83005a00ac57b861d15511c760158d828a7318bc39f42fd864e1df40cd819d15220d3c0d0893523ba024c0c885e50742067c37586e915b603b406782d31c861db43628b1504de0c1c3fd82bf908a0afa049c19b033a067c38e82fd0dd61ba407680930a720c2c8ee874502262c3456d80d51c551d160cd819f01da2dac5d780d31c5514e60cd819f0bb60e5c38d875f034206440ce85e507422dec4c18d0915d6290c6818ccd0efa15d419985090b320b4c1aa8711147a341413784ab103d024e38d85d3071e1ddc2ed83970ebe066c0c8819f0a6614fc29c8ae511de330c3be8093022a4a3c60d8b790a1213ce41b885709e5024e3be819b033e03b40d08191033a2a144968ad515d2033c16983550a1213cc71d889d11321d143eb87fb105e024c07e4ae58336067495442fd8e3a176c1cb871b0ebe066c0ce82fd15ca4aa608c81170e462a5a572c71b0ba60e3c3bb81a1033a2bbc954928f022a24b4255849f15da1a1457252a991de145417085db072e1c6c3af8cc30efa14e42999299832231d294ac1a1033625141378b7c95df066c0ce8b7f022a2bba661c19b033a330a947c1a103362514255849f16fa1a145ba48ef833606740cf89af022a271a17ec71b0bb60e5c3af81a1033606442f283a1033e23bc51e929505fa2dec4c18d091486341c682877d0e170ccc170851504de1c2c3e687d704ba05ac0b3830582e604dc07d42fd8342066c0c882fd060a47740898bb9177625449478bb6a52b06840c8819d033e2bac58c8b17126a26e458a82fd060a4a3e3be82e10a2a0c0613783008e1723cc38548ef8e36174c1c7871d0eee176c1cb875f0c020c34477528b962e044c5dc51e7822615d45dd51dd833606740cf89d3022626e2865c77f10770b8428a883a91df199c0d0819b032206740cf8b7b130634245758a431a0e1df42ba82e10a2a1c3447788f110e6383c682868519fe167424f88b0a19317941d090c38c3228f238ec19b033a1c7405d50c1813242f64f4878a8e3b176c1cb871b0ebe42ec85a871c93eb033c16989f502f5))) (q (ReplayFast.packedGroup 6 0x66c0b48119022e06742f283a10d8a28f40b78a97064e1df433381a1124a067c4d28093032216e424f84a915162a1c11b8689060a02ec53f8a9506a2098c17084ea82cf05a404981a1033606440ce83970bca176c1d088ef02ce2a144a2832d03e22bbc170870b0b7212ac24f84a916fa2dd45b886c5046e1a24308866701762d34661835b04c60ccc275470b8336059c0b488ef033a2a140f88aef0a2a0cb42b481910e1602ec2c8883b916223c46ff470b82d223bc0f88aef0a2a0b84196819b033a059c542856903221c2c63a48398fae1f3458b470b82d2066c0b3858d0a6e14d42c78b7916ea1c2c3ccc68b0e3b1a442f5470b8ba60e3c2e1c7770de60bf477042378bca0e8434286c483e30cb40cd816702d2067438581f1046e16342c88b790dd202ea196c19b02ce024c0ce85e507421e043bd877d1a9e2df405d85c3170107c60cd8167033a2a140b488ef0a1e14242898b7716f22dc437480bb060a4a540f886d70de21b4c5ae8b6319860cb405582d906ae21aa0f8c19b034225140ce8a850bca176c01c804103e22dca182c5e507420c12385c19b034225142f283a1095612a45be8b71060b185c51e423782d2066c0ce8167150a15a40d0894511de06442f283a1116220d42e4890326464e5c3e687d7046e2df451e90c90c2e2c9c5b8826b05ba2c6211bc169033606740b38a850ad206844a288ef012609bc0cd81a1128a06745428e5b17021b4c36a8b7716ba0b641958b191a91059e0b488ef0342066c0c8819d072e176c0cf81150b2624b411b80bb0ef61c2c57684ab02ce1d7c3a08633060a2bbc36986d515ce2b4406585630a1e02bc41a8e13272e14f426943058bb60e5c0b3875f046e1d0431985e9034206740b48115125a1c2c57684ab033602ec3bd859311de179417085150f3220e43018ae10e3a06740b481150e160c14576483983223b8c386853118ed1e6638381a1033a24b457684ab032217942ed86010c3e1c3447888b10e3b15942b18ae325562b9a0b3c167034206740b48115125a1c2c57684ab033608dc05d877b0b2623bc049819119861cf42b38f051e121a9c780871d10762bba38ec1a1033a24b46c1802d00562b8430e8aa082cf06840ce8169022a24b43858aed0956066c11b80bb0ef6059c2c988ef012606441cb85db0cce1da448887790ebe330c2b388b10a2a1c7457747798c5e1d0238ec90b10ca24440c8819d0ace1d34458832d0a1e2b4436b8ae68e17066c0ce82370176059c0d08169022a24b42c988ef012617941d086c5147a199c300816f0ed21cf4486887d0c2a2bbc864871d1541185617085150e1908de0d0819d02d204544968093033617941d0823715da1b1451e867d0d0a2b040408061170e37d211bc167033a05a408a88ef0126066c0cf8615046e1c2c57786eb0dd22b5407680cf0eda390a385c6670342067408a892d15820184255826f0f02164c47781910a2a1c2c458882f0b9220e446f89db0f9a092434f8e010132181406781c5004a0e62385c19d0342066c1cb85db0ace14bc578875f0e5a17ac34880811bc908de0b48115033a185456081a1125a164c47785d3071e1ddc11b8aef0a2a0c142b38af10e5a17ac6ff86f30dea239c5748ad513b60354700461582ce05a42c9811511de174c0ce83a1071e07a43bb823715de1454182856715e21cb42f58dff0de61e6437a88e715d2017c56a89db01aa05ea182c16911de145417081a1033a045449684ab0f02164c94c4237871e067408a88ef073a066c1cb83a1033e1bac3748ad501da033c71d8e3f0d4e1c445c441e98d1a05c634985ea82cf06840ce8169022a24b4477809303360de41ae816b02ce0d641aa80bb15822b5433e86eb15da2bbc25581710056009497c8aa1103607240e08d3f0eda3a6a0b4c19b033a07a45bd81691a0a08dc1ae8359017619f46414237833a07a4575819b16f617941d081691a0a1b1451e816f19160ccc2ba8667033e290c11b8d070a2a0b843bc81a11306024c0c883050176167c3b48911122622c412e849f04c633fc3448c82860b17941d086c50342260c0cd8b7b032219f43428c8319fe098c2ce849f103d05be1cb85db170e1d7a0b4c19f03d2290c11b8d070a2a0b843bc819d15d606844c1819b16f606441cb85db074209bc255870b19161d7c0b4813b06560cbc09c813d197e3154505802b181a300a0b4c19f148606844c1819b16f606741ae816b02ce0d641aa80bb02e2320c6668301005609cc601413b82d212ac137881f070e04ec09f806f130205cc0b280fa82d309bc0b7816d02d20e1c0378981060908de3bc81e9033e290c0ce81a11306066c5bd80930c2a08dc16e82d305b2300c6668cbf21921bac68280bb0956167c0cf8a43033a2bac0cd8b7b03221b5c36a8d01191615bc28783908ef307a40cd8b7b012606742f283a10f021dec3be8d4f1a0a02ec64585c38e5a1b1414fc67f0bd508de0f487c70c2a08dc0cf8a43033a2bac0d0898303362dec0498191070e2f2c4c088650b86300c0158779053e34022e1c1e90f8e185411b81a11306024c86485c3095634123e3c19b16f606741ae835501761bac6664615833a07a4575819b16f60cac1998cbf0daa322a2e1c19f14860674575819b16f606441c38bcb1302219414f8d010ade143c056881f02d203ea1ddc98100de) (q (ReplayFast.packedGroup 6 0xb8428a81528a7314e40b8430582e2059c3b6809303362dec2b481a1128a059c0b8816f033a04bc0378e630bca176c73286a71cc2041c319872d1cae2e0419986390c762dcc8f9846108e600e4657416782e205bc049806f0336067409787790e821cf4732863302ce2e0c33585c51699059e0cd819d025e01bc0b781710ef239941cb87410c6617a439e871b012606841d0838f064a0c142b4816712ae184412c805f195e00e401f8233168d18460cd8b5b048a17461208dcf003239220b3c5691cc6399435386ab0d52352c0cd8191033e0d442c8866b0b8a27040b38b490daa432c5ab45c587420e3c12c8eb307420e3c12a8e631cca1a9c73083970bd21a942e9819b0bca123c2e283fd1d9a187c08681ef0daa37e4723822f1c9a0a5410c8b388b8b395c73181a1033617942ed8e5108ba3afc21789491b2600fc65d43059cc639943538e611cae1aac3a186a51a96174c0cd81910bca067c4e98bbd06a219a45cf841902ce123c43a8b6126221b54453861f1b260ff475f417180de066c0ce812f0ba60e3c7338171060a1ddc2e1c5c30e461c845de45c3982e2dea182c19b033a04bc0378e6702e20c142e18b7b169a1c7c0f48b828b87066c391872116a607a45de45b98d1a17aa182c19b033a04bc0378e6702e2068418287230e4225445de81690f322e7a182c19b033a04bc0378e6702e206845bd89450e3e05a45c1879916e905c60cd819d025e01bc73385db072e1d7c5dd872b170105a611c81a1033611940b4416f80de066c0ce812f03420e5c2f285db074205c43af8e67060a1b142dc8bbb170225543948bc30cfa1a140b7816916b116e61d085e50336176c1cb81710ebe01bc0ce812f1cce0c1451e86c50b722dec38f8535170516e60cd87230e422ef429ac67b020d0c165be8bb70e462efa0b8c5b902e2066c29a862f060a05bc38e8ba082df066c2f283a1147a1a140b78ba28a6b16e40b8809300de066c0ce812f0ba617941d086c51742170c3a1873f0c6614d22e1ce631cca066c0d085e507421b144a98761033a19c446493110c82190c2168041042201746c945b982e2066c2e985e507421de43a086c50c662e842e8848e82e3024c037819b033a04bc2f283a1071e11942dc81710ef21b147328bc10cde2d54759825882e317941d081710d8a2e1c51e417188ca06840cd8953177e1cb40b88b5502d302040b44171833606844a98bb70ec2398c11c85c302e239922e1c4650342067433988c926221904321842d0082104c108842300ba3f722dcc46500de066c0ce812f0e860c14732873f0c66170c72b43058e8614e20f8c0a9028d024e037819b033a04bc0d085e507422a14548892501262a4c3628a3d02de2a5c3918e670e7a19f434281f08127066c0ce8a91150a04bc03780931cca0c1454b87231cce1cf439f86331cae16e423285c388e63acc6e745b98ba6066c0ce85e5151614d62e88b8e860b066c0ce812f00de398c0498e650d4e39840d08925095609bc0cf89a515222a146a58191072e176c3af83010e362a641a8859102ce2a0436a86d9152a2a3428a888482cf0c8416c828b1009024e0ce81a103362494037812f072e176c0498a970ebe1de40b386930d2207c653f8081151605a60328dce82cf176c1cb8cee8127066c0ce8a91150a04bc03787430e4614e4733406f833606741cb85db012605a40b38119022e0c14037866703e202ec3bc83510ebe1da454b890b0ace0c9c47a41f182d2059c08c81170a6a01bc182819d0342066c49281f1152612ac3c0809303220e5c2ed876d0ebe2a5c2b38327072101be0cd819d02d2059c08c811703e22a4c0cf89a500de17a42dc86f3020e1bd40768a8f1506034c71f8e3b0d4e38da2dcc06f0bd20c140ce816902ce04640d0819b022e24940f88a93095609bc3c0819f134a024c0c883970bb602ec3a083510ebe3c147848a970d4e159c193874d1e02240c48285f30be222c412e8e9b1dba142428982dd05a607ca29ac19d0336067c4d285090a2a2a3c3748a9480df0c140ce816902ce04640d0819b022e24940f88a93095609bc3c0819f134a024c0c8806f152e159c193874d120622c428785090a2a2a345478a950dae1ba454080bb05b21712037c305033a05a40b381190342066c08b892503e22a4c255826f0f02067c4d28191072e176c3af806f0daa1b6454a8a8d0bd60b8428a85630e5a22c405d835105f60e1a037c5db072e1d7c182819d02d2059c08c81a10336045c49281f1152609bc3c0819f134a024c0c885e507420e3c540832105b214d405d874106a218cc1c3825d00de244c3b4866b14fe096402f8173007211841198a8900862cea29ac5db072e1d7c196c72d0bd50c160b48167023206740cd81170ba60e3c2c685910a6e14d454780bb0b8606740b48167022e04640cd858f1516164405d85db0d220c141938321152e33cc540430582ce05a408c8117033606742c880bb0b1e2a2c34b8a7f069a199c0cf89a50b1a2a3c3748a9505c2068449281f1152612ac13785e10322179499086010c062a1c1e7840c83e305a40b381170232066c0ce85e507421b140f885910b1e02ec3428a8a83e305a40b38119022e0c140f8819b033a17941d086c5147a05bc54b83270ace1df4049819107210c160cd819f033a26942898515150e0c1454a41f182ce) (ReplayFast.packedGroup 6 0x6840cd8191033a067c4968a850d12164c05d877b01d61b4c36a80cb15ce2b442b1850f05b202bc3a0ce230a8214fc70984d30c5a024c44b93971b121f5c41a809101fd03ae0cd819d150a0d742c98cc3216a159c07587488e3b01bc78580890c6e066c0ce811702321a2405d87290b220d4438e8a97064e1c7e3a580eb81d623e238ec19b033e06744d286d30daa032c5468a810e1702bc71146f58336067458a8113176d1aa62f283a10e22082436346898ba60e3c3bb86e7180119c604486711a0d19f6044819b033a3312338c19b033a4a2a321c089033606746668b63022a2b5231dd37700dd17463158b22811301bc78580888b8b18a435985ed0d3511f63148b2286eb122c76f430587420e3c12985f904b10c062f283a1071e1a0c36385f304a908de13786ac841318a499a416f84de12ac44741698a2a283207ac62d01271134214408983360674097816f1ccd01be0ce80f5034201bc108805480df03d4037842d1d7501be07a8ebb072e0224037819b033a04bc0d085db01261d7c7338169041208dc391871f130d08de4c28729134508260b4806f033606740978e670ba60e3c3bb85f500de066c0ce812f073a0e5c1d0838f0bd618c42e28e5682d301bc0cd819d025e399c04481a113060c247264093812605a410480890342066c0ce812f00de398c319842b046e267418286330e390826049816903360674097806f1cae105c43f87a1041608243b68e64841318442e84169811201bc0cd819d025e06842f283a10ef21d044cf86c51cca18cc180899c812703d401c808903360674097806f012605a410443019976395a104c1a1033a24b438d8e63041a2084988820906661922104c1a1033a24b42b4859302921fbc42885450d9e39320bac0cf1cbd05a604985930e3603d401c808900de066c0ce812f0342067c1a78169122a15a41928175029105a604985930e3603d401c808900de066c0ce812f034205a472b863302821d042158e51046e08242b483250292151c42887ee84130d3c2c9871b0342067449b82090a8e2294091817701a2033c49986f71255082673181a1033a159c2b1893b0c9224c446286d30602204449c8b211cc105a61cb83a100de066c0ce812f073a0e3c10481690a5a2bca104c2f71c9905a61048093069e164c38d80f5011201bc0ce81a102d211f42a280d1019e229442789331256048c48881790dee18443b1893c82d3024c1a7871b00de05a43fe884d0d9e0c3a0b4c06f03360674097816901250826049834f0b2603d401c806f033606740978569064a05243f789db02d305a40bc41758fde276c42881790a8e05a63088e6501ef1db43bc40f5811201bc0cd819d025e398c0d083970bca176c1d08d930466086c07a84612166258a07ac19b033a04bc037808907420e5c1198e631b26086c0d0895f12d603d438d8927064a15a40498593033e246420886330a8e22943fc8147015602b44ae8aa512cd03d60d083970bb61d7c733872312e10226037819b033a04bc07a80f71cae10b41cb85db071e10a421286330c621d7c7338d5d1d76398c0d0819d072e0e846c982330082086c0448abb0e3e2af207bc42d034206742088057216503d60cd819d025e01bc73181a101ea084410d80551b2503d6037819b033a04bc0498e630bca176c07b82091cae118401c8d5f157e373c07a841710ee21fc94992870f42082c0b48017003600647128e531c920f241e6802f01aa071207ac175157e352c2c986490c8a159c07a4175918a231c95f87a1082a05a410540f5832206740cf84ab02e61f0c4f489db107a05d40bc80f506ea0d3c65789ae8413066c0ce812f00de398c04981a1072e0e8431d8233007205047288d5f001219f42c986890822017c338801b1ca6354c43192911096082432486450c8605cc3e688a48cfb01bc0cd819d025e357c73181a107420e5c31d82330282394401c80930bc2179433e8dcf0036394c74084071aa62bdc431884b0c9219142ba8caf064a33da33ec0090cf918ee0cd819d025e01bc04986931b261aa431d820d156620a401d92f88d5700b462846a98d26364c0ce8abb00761aa43388aa28d53067455d803b0d111a4e0d0819d00a91a266e7867d80c22a8a31dc0930b260d3c208819b033a04bc0378e630c76373c0bc87fd10a6190c3ec86718342066c11c80810916006473282411c91190e2b387230a8d18ee037819b033a04bc0498e6300c2082c41093110c921c8c31d86331ccd18ee0cd819d025e20b473340f780de066c0ce812f0126398c1cb83a1033e3aec6c98233156e28046318c53007615a42c9834f064a03dc72b8d11072e176c3af8e670e46319207bcd4b03222afc0bc87fd1002276c99189e9028e18e424f8169105e082c07b882101324c4413786448c734b3420a45c58a762bca249c7110c3d05c6388862082df1b34726416783c22f9a049c09302ce05c40b7819b033a04bc037876d092514e611f8a0e89271cb473183059cca1a9c0838e608127024c182832502ce05c40b7819b033a04bc0378e630bca14e4732873f0c66395c2e284930c7218446e78eb300362e3a308c473048a283a249c5d30342066c1cb85e507422eec4aa8b450ad208cc01c8caf00be11cc2498ba28b8b0c940d0819b07420e3c31d820504362eec4aa8b590ad232bc02f825882a7)))) (q (q (ReplayFast.packedGroup 6 0x190a101c77b033606441d0838f04ba0d6c5a681c904120952071c08b011202bc08a819b022e2dfc0cf89c703422514037819d164e00ac785874b01d602ec85a8d82815f022c04480af01c504e60078a2c81c7066c0ce8aef02322a52045c08900de06840ce813915d624d4071826f0dea022c3548670811701bc09c80e30112067457581a1126a09bc37a808b04ce2aec326838103362a440cf89b90a2a080c07e80cf01a22b6c58686f90bd5080e09c80e30ec619f40ce81a1126a099c55d806f01122bac13786f50cb22bf42b884a506fa0e140cd8a910c6e06443ee80e510ca20dc3a7859d05f22c0a09dc16502da27b407e408b833a068449a826b1552098c56582671576067c4dc839d0bca0e84016808f01162bdc30d820304021b1c115824f1b09038e0ce813915d602240cd806f01c61c6c3a587270175038e0ce813915d6022417d819f033a04e44dc813b065619c4170877f15d6066c548834f0322038c43e819f033a04e44dc832b0e8a19c2195c19f033a04e44dc806f1e161b543698ad31612032c38543258c560c0637385ea843f0edc764413b833a04e40cd8a91011204ec05d821f060216d4575867d064e0d3c03786370e3d04ee0ce819b02722a440d089350ba60e3c1928b030276018456586971a7e18ec3bb413b827206741928b030cfa087c2b68b09033602242b88cb10b6a2bac193877d02762a441a7819f1372068449a819113ea2b6c375867105c21e2c1c389e9100602640bd802d01a22bdc58683cf02a10c960ce81390cfa087c2b68b09033602242b88cb10b6a2bac193877d02762a441a7819f1372068449a819100c627d456d86eb0ce20b843c589e910b6026404b802d00722bdc3c2815108220f0c23f43018cfa066c0ce813915d6022403785d3071e1c6c39087410175087e0ce813915d619f4193877d0276066c548834f033e26e40d089350112064410f872101760be458180630b3a27d40b48adb0dd619c217cc71b0ba60e3c0cd819d011219f409c8aeb0e4202ec3cc8776843f067409c8aeb064e1df409d819b15220d3c0cf89b9011201bc31b81910e9e240c482825d05a60b8416c8adb0ce22b4c37580bb0b3e22c4287889c8277067409c8aeb03362a441a7819f1372068449a808900de18dc0c883a10b8e16fc25284ab093e32c437a8b030cb2192c32a867d02ae04ec3a7890504ba0b741708aa90ce21864416413b8112174c0cd819d071e1c6c39080bb0d0a1dda09cc0890272087c17c830302750be60d0819b011204e4089895100de06743c0877d0dea2eec32a8657172e01740208d44843f06840cd80890272044c4a8826f0dea01bc0ce8267167619341318b53060217aa09dc19b011204e4089832523ba06440ce813b0b7a14242878515175e2ea433886e9066202ec12e82f90da642ea09dc19b011204e408991dd00de18dc0ce813b05a60b8416c8b6b0ce22d8437580bb0daa19f48f390bb0c7e23e49c387670b2e1bc45d7413b8342066c04481390226254419291dd00de18dc2f08191033a17943c5825d17960e1c419885910e6241499183bb171a04ec3b2832b043e207c8f385730ade32c45d48655076e1bd420786010179087e04481390226066c5988b8d03422544192806f0c6e17941d085b5065e1ab437a861b0d8e087c33e874f0b861a143438795173d087e0d0819b011204e40898951064a47740378637033a195c32a8b3b172e00fc10f83f708763fd440e432f80be066c0448139022601bc2e9819d0bca0e3c333847b173e12541e783d1175e165c05d8e030eed0cae0c88139064a2f2c09d825d120a1e2c43989e90342066c044811312a201bc31b85d3033a0e3c3ec80970b6a00fc0208b3b1962196c32c867d0dea1d3c11b871b0b86199c3bb413b8342066c044813902262544192806f0c6e067425284ab19621bd432a86590cfa2cec01f8d0e8273022403781a1033606440ce85e50742067c5bd8a43130604e4195832f0ce21dfc28a8f0b0e9602ec1ae813b1a0a0dec30086c70c52201467f882d9dfa17aa402c1910112066c5bd81a11306067c521832f0ce21dfc28a832b027206740378f0b0e9602ec1ae813b1a0a167c31b849f00c61f641338c550cae19f42ba88b117ad1f663c5881f13d204fc04b47c78aea1d421bdc77f0c6e22043868d0911e6195c12e826718a90cbe04487c7065604e40d08983033e290c0cd8b7b00de18dc0c8819d1e161d2c05d877b065e3414137813b04ba16f428789051a021d443698d08865f1aa4037432b827206844c1819f1486066c5bd808900de18dc0c8819d07060b4c17082d90c8619c465f86eb0176167c36a86d70cfa34042ba850f015a1d4418d8903007e01044588c55196212ac32c8d0482730224037837b06fa0cbc09e832b02720ccc62a8cbf1a12195c68287d90342260c255819f1486282c28785151a021b5c33847d998aa01bc3288cbf0342260c0cf8a43073a0e84015802d180633dc0d98ccf04051de63a884a517f502f613784ab01791d8e0ce81a1126a2bac044806f04ce09bc55d86570de91d2e2e9838f0e8308243bb471d8caa42d2344c4ab11161e22075c19b033a02240378f0b0e3a02bc08a8689017616443bd81a1128a15a44778191033e1b4c36a80cb16ee2d7428780ad05b21d02057c0890e3a23bc0378f0b0c6e) (q (ReplayFast.packedGroup 6 0x1c861f18bcc8e3f0f94512471d885e1812385c36f0df91bd602d84b900a91bc61af83a688971104225434386860162356c76d0e711aa643383b28d13414482b846f209d1a1681e8307206d042e173810a8cfb067c0ce80c284eb09d405246718472075a328c3e51e51193629e84168c9709046054643861a4a0a31fc5770afe10a231dc3e3079518863d988be8c271c1c68c46058a7a4b3a2e3d073085e41e22e1c42d009d15c611c86a28897112c2f345678ab601ba0ccc46517c905a60cb8168817b066405e416f833205ba0a9c19702a5157e005880c8a67064c65e452f8ae6157a252c1972195124e24d8fc688f7005472042cf86420b3a1fdc3f907f510ee6ca842687ef01bc4b943d98efe0f6218dc333063508de2f68236840712b4101409584de0252057c265015d0f5619b808887a3003485443bb888a3b621bec00311c90dee3be83d486f317bc24941718bde05c21bbc5751cb507fe3168f5283fb07fc1cd81fc867318bc19c435d8c523362198c2e71a190cbe3148cda8657086c10543238aea18fa181c3711bf90bee1798cf485f3161467e425d80120fcc1d9424f868a16043af42378d66188210fc3e318f9080e25783bc812f11e412387ac812b12ac04b8095046d07363e48816832314440abc6030e1904ee138825281d70a043098efc81c708ac0db40bb84ca1a7a057c66d0d3d024e0df80fd058221143ed408b8bd210f41de84af084d022639b831680df066c0ce808901d602ec04580930232045c03780e3015e163454786f31c061d2a071c71b0e9502be04480930606066c0ce808901d602ec057808b0126045c0cf8119134a0b8428a81a1124a1dfc03786370bc2174c0c885e5071e04ec470815716760c8c13380e30b7e159c2b28563152e2a245468655152602f435686010c06199c5438777076e380c2fd840481c7241431b819b032206742e4874f01c62a5a0abc19d0342066c492819102ae172425284ab151219645494157833606740e6413b815e02240458093022e066c0cf819d0232269417081a1124a1dfc037819102ae2cec09d81cd8ace159454b865b151104ee044819d0336022c0498119032202bc3bf8117034224940cf89a505c2055c59d851500de18dc1ce83a102762a5c071883d10e6194432b8a9304de1a24127881f0c0229ec1908a81036617ac2fe81fa82af0c8c133825c827702bc044808b0126045c0cd819f033a04644d282e10a2a0684492877f00de18dc0c883270e9e0974481826f04ce22c45498b3b094a196454440eb815e02240458093022e066c0cf819d023226941708515034224943bf806f0c6e0644394859106a203ac54b8567064e1d3c48189051162097425284ab04ce2a245498659167503ae04983510116164439480af0112045c0cd819f033a04644d282e1034224943bf806f032203ac2b28a890caa196c5498b3b04de0c8c3b540eb80de02240458093022e046407183510b221ca4057819b033e06744d285150efe064443d40e3833a06840cd8925094a12ac54486551525024e057877f0116022403786370342066c0c8819d11de14541708f0b027604542b489450e9602ec2c88093005a12a410180eb11620df413389030ea22cec32b8cc28127022c0cd819d011201bc785813b022a1d2c05d8591034225142b480af11de14543bf81910126129441d40938116022409d811503362dc40ce806f1e161d2c05d85910ad202bc47782e10a2a1dfc31b85e10bca0e845b980e301260ea4075864b0caa330c4408601080a4ce436340eb833606844a2819116fa4a5425580ea8127066c0ce808900de3c2c045813b022a1d2c05d81a1128a15a405788ef05c214541ce839707420e3c0ab8b77076e3b242a090b51d7a193c32d8093167600fc6cd4157815a03fc26b93970fb9038e0cd8b7316e206844a285150efe17842f2802b004a2c9c51280e30e8a103c47483b7272e2ddc05684d6827701bc7858089011623bc0d0819d125a04ec016802515c2055c2b285630a662b8c512821f15cd055e04580890336067454281a1125a23bc0378f0b0e9602ec1ae8593015e0b8428a877f032207343a288f111e622c412e84a509562b8c57686590caa055a0e6c19d034224b4044808b11de04ec0168ae100562a84037826f04ce098c5768ab31582186c32681cc8277066c0ce808900de3c2c3a580bb01162a142c981a1125a02bc47782e10a2a1dfc31b819105f60cac576813b06fa099c55986590cae2b8c3bc8cc2827706740c888ef034224b40cd8a850b260cac576835d0276129417c871d15c50cae13784ab02750bee044806f1e16022c299852f1df107361ce83a1040207342f5413b827617243e6809885f306840ce892d0c6e06442df84a515c6196432a815719860974482874e849f18143c440e3833606844a281910c02186c0714203805a12a4075c8390b91038e3448b7c815f038c0458089015e04540cd811716fe15a40378637033a17941d08f0b0e9603ac05d8cc30b2242d4199875111f24e1c1018379252a1da430c86670d8d080e05780890116045c08a819b16fe03ac66183330ad201bc31b875111f24e1c0ce8f0b0e9602ec85a859104060ddc3b34203815e02240458117022a066c5bf80eb19860ccc2b4806f0c6e1d44482819d1e161d2c05d877b01c6064412e820306ae) (ReplayFast.packedGroup 6 0x2f250bc00f142d14ce3bd85329a9b00146a6431b8efa0c6a057c49d015d0eee31683ba8d1f1df43474ec9829a04aa756c06b0a563a6e17a816302653a5613c834504653a0619b83149ccf1d4c39c4833899a20ca53bc4bb14ed39762f982fc9cb74a944654e51a68e17540af4e4788de0f2269fcd3f1791390e3a993829c831acc30f47f196561fc41e44cf7852218cc67b4e3f8ea6197a5e4d293250e0f245e481c296af18cc5ab4a0d8c6628325aac16516a938ee631921e937f0f8c4df8ae49c6f1dc439d4e298ea6198a712c1b9037607b46f94e2386f2380631282810d8937fe007879e9bfb1c4436d4df98c5a18c43624df58c624cd2452c46f1149366e3a9865c9b2b11cc4524d83a5921e3a6aec42d0cc5355e0ec8e289a9f353c315862d2441353e91986332439352e29e84189a9312cc6a3c27f014933de3a98cf6979307645e44b7380262dca6a2c23f213133de37186dd0c7e33da5efc4cb17bd34fe35286749a3b08443304d0f87324b6a686c39913e534263a986e281b703c406d4d078ab201ba682c6cd24e1340e3668ef89a032eec7ce4cff8d9a3e7a67ec42900de11242f34b89913213d22b3c30917110c661c785db072e0c642b34cf78a42139a3f3c7e703591d063a081ac99eb09045bc4b3182ca2cc43cb4cf38bd21c4437d872d0db91d16148874499df003c97c4cdb8afe160c66a4cd98c6610aa666c7110df9331636591d89987175c2e784b50ab6109265fc6cb244132f636791ce9067004c4194cbb8d9e32c6365919a99331b3c647c6cb2469322e993817b1907048c4894c778e221b8240ac2ab102a1b420aac15519a931d63cf88be98cb004c1f981e504ba355c6a64a91801e2a42631c2ab0da2090440ac1b90422076440a4c538482082c4d381c2989f1b3c8cc4c278d9e464260dc24125f6326260bc71103763036370824f849e1b723aac6e10dba1d542734c038d9a43f25f3c7110df52f7e14886e297af27d49134bcba522291a5dec2110da12eee18382bb25192ee61088b28976f090440e878f04224a1c64781b68fc7090415d87e30ce92ebe1208609857618225d4c6cf219d2e863679156973f1b3c88b4b978d9e495a5c7c4cd04ba25dc4334b8d83c22792505d2a514152e2697d93029707091c0354afd9642091c57e8816970300241f98a2496ff4be4122929696fb4c4c3224b7b82ca0c1c612476b88a61daa5bcc21904152dde9128b758432232a5b9c3f31a992dc677f8a2096d7079c50548978ff2225a5b1c47324c527961cc8bfc899f279463e43ef87de133c1d94b618aaa03d25aec23f181522de10888b696af155421446778ec219da5aac0ef01b12d4e367920c969b1b3c9094b498732302a5a3c6cb242d2d161228aa2954307841208aa096631fac0904b27860e4a0a591c245041d2c8615d92da963308744594b1787d603c40f28036962b07940e14b0d8a7a4af2584c4330c092c0e238930695fb1f245954af788e2229251fc1e1147d2bc623892b8839b1a9c0e64aef8b9a063a576c6cf247d2bae352833895d306540cb80b295cf08645944ac184322b02572c3e30f292b8e43f8bc68f731ee44074ae18d9e49aa4efc00f13bd2b6e36791b495ab218c948832a95a7086c1064ad1801a085c9514acb801a085c560d2f9157f4a8c55ec8290516083255dc6cd22751eae23287aa956710dc10e804a955307841e84aa583c22a8674a8c0a952b08e41954a93885a28b2548c43714592a1e2668782950b443c2459038950310dc5124a7b84fa28f252ed13d09164112521c479048a309a506c5550855282e0088295035d27d6366928093db0c1c594493b87ca24ea3a2c7430e89277e1f18a24909f001c4274905885a24124ebc295060e08647a149d3852a4a8a4e3d19313831b348e149b9a4061b3492749afa4461b3493d49a3802a1eca4cfc3e310e2219c1e48cc7043d267610c8987a5f220a44e549858432272a4c1c4790fbd25ce383860c92e3004414a89d692cf0aec5ff49638d9e45724abc21912a70c1c10649518026133451649458f3e1f7c43384c3076924f61f186cf1eed24ee5ef8d5292730f8c7af4937a32a07948c0493587ca00245e6493187923474510492d8d9e41c2495c3f303ce235a483c3dd03b2235a3a0c7410c8924162328884920741d4480c6cd213523d636586cf20f923ce367905891df1b3c8c748e5899a177a470c3e50fb120164028a608f9b0f9426687cc91930f941e448ab87d62f32452c53d260d22761f5889e911f1e7c1f290b09117313c431488587c62f7c10f488187ca3e62435c3e50bc5073633a81cd181521660788032909f4a9446e483b8d4e08647814839899a00540f3883381e20fcc12e8d57006d20b63cf83eb10e21e5240fc4f107991f5638a86fc878f1f541e3481d84822a8a406c9df04b9201621787dd94ba218a1a9c53d06a613223ecc7d50f291f361d989070f291f061f192d325622104963821f0c7a182a3d9c3e313be087c3ccc42d084e11945e6479589e20f2a3c5c4cd09e20f8c00989c28f13145c27347858b96175427f477980aa01642c3815c8ed7116c2f34765829a03123b1c5d70afe33523a8c0551202016a3a7c33d045d1d2e1f1889e8ca30f8c32846f5867e0cf437a8395067e0cf405280548e8b06c432487419096202a39bc7c10791))) (q (ReplayFast.packedGroup 6 0xe5c1c78733062d123e012933d1acd04560cd819d072e0e3c664806e808b00ec7578bdf0342066c7678017008a08e404084651ade38b408a867d1c2504564bb8871103e3b82022c03b1d16005c71692ad10464a1c0e382bb1d4900ee01d8ddf1d1608fc108820b0076377c745823f1d5e3b3c1c7813b0342066c0cf882325264a1c4f981c3055e35bc01180ed09d20f2c018802f123500ee757838f0276174c2f284911d8608440d0819b033a123c2388e89139608fc41492bf0076250c4948045082e14ac08a812d1ca50116108842d1d7636b402289868077272c41492bf047e11c40cd819d00c629fc01d8417085a010475d8dac807714ac4c3803b143a36b2247c211091e31e45078415047e21dc74492930336067c42f83c9005a358a63cc94b033e066c42f8211085a3aec0208d9f139608fc41192871c79252e0cd819d158a0184545448f842206840cd819d12f2252c497823f1d1231e42168ebb1b3e10c4022848f1d0d31e60cd819d23e60bd4089812b1c91123e1de83dd179900965ef8c790456174c2f28eaf091e3acc1d0838f04aa08440d0819d004a37746e98edb1d2e37c46e08471047e3b9a6e9cddd07420e3c12a81a1033a39ac7718dd31b0a0904773cac5008225e2771c3a1071e09540d0819d033e09141058ac5142225e44118041250e367c71ece3d038500962e985e5091e00947734c798ba61794757848f1d660e841c78255042206840ce83970466015c2168c789bbb3b8c6ed86111db531e663c8edb1dce37746f84c798ba6179424780250c223b8c6ed40258342067c7678e8b1bbe11e41238987142225e40128d6e969717dc600497598f225d40318b4a9d8737943678dd6996f32dc75fc5d30bb6155c6e34d07871e174c1cb85db1a0d372e6e98dd71b9e2eec6e54ebd8c563b72757c5d3072e176c1c78eaf062e155c0374eaf8bf632da741cec31dc132de2f585d3033606741cb85db074218ac1198a1d196e1562737c16503363abc5b34e6b88de11cc6ed48d591aa082a552c23f15492f7e5ef83a1072e3aec1164e6985ea2ca26b3c5d30bb615746e34bdf8ca60e841cb822f045a11646b3865307420e5c117822d08b239bc0038653042210b41cb83a1045e08b422c8ebd0f3e4be443f882917bd341e18a8d069ba311e41e64d939cf21b3c7364d8f9ae61b3c6b24d7f9d723b4a67ec1e703ca39aa664c12d062919666d08d8f1b260c1c598465387420e5c29c82330cb2196c32985db0bca0ea422f842d075217842f28cc906f2101c1eb85ea99930e841cb822d046637440dc82ab1992132c6bf8a2c999333f41cb838f1c061b6c3738cc899fb17842e9819b033a0e5c2f285db071e0c5c67e812b0ab537461ce83a126ea080268fc31500dd188e009800f1b1114e629c8623045608442168d1e9b8f01bc6d1c397071e0c5a68fcdd10cfa35fc68f8e8f130e379268fc79f0f26219c9488d1f073a0e5c1d0838f1b8e272c6d14dd187523afc0d0819b1ba2122c04082390cfa35fc551467d855619f26e8c3a91d7e0e841c782551cd22872311c539075208ac75f862326e935fe00480131ab1188e1cb838f083e18cc18b806e8a7314e42168397074208bc22686530cb2188a29cc3a90bca176c208845d0ca64dd429c4bdf882e08345e5c52b05ea01ba50ec5e10ba6066c1cb85e5071e01bc50e83148a73176c2f283a90822117c22e86590cb6194c1158211085a0e3c6bf8bcb027639cc2328bdf1cd614e46e84bdf8422005420a887525a64ac40d88bdf076939ce2fa869c9797176c2f283a90822117c22e822b042206840cd8e73010208e47418d611796082a741c015154539ce21685e50bb60ea4208845d08be08ac6bf848d08ca10b47418d611ce60f949994e8388ca10b400a86389aff10442e981a1033617941d0838f04aa35fc040801b091d35fe1088d7f1d0618446e84d7fa39e18446bf8e9711964b8c4e551cf9be235546e9824114513b8e6ee8df11ba63a36120846f141d37762388611141e08fc74b4623842239d431193431ade0ea42f085e5080e3b3c1f288d703b2079c6ee8ee28c4735bc73a839d074207e47458e8d07ba0fcc1f28ee30c463b3a89ec10309ba0312270c4db09c2179a89dc2f120db09e4100506988624ad2311c5f10c45348e0dc8d230375419e834906d08de419a887c1b30dc5432e25785d9079e334c20250c98d8e082451e50c18a2e16042f3488d911a1dda429c4130aca20d4429854689030f1424050bb8ea61b7285ac5e90cb942ce2608544a1630ef42734bcf84f22f3a390c0150e4142a6005878e8de30b8c37850518482070a827c7530c563c2c39d85a50aee15625becb7d04152dce26580c6853b06ac0f2829d16e5160e06180c70b06057a822c5770b4a179a81cc00703be4c0281bc57908361572424c4bf0d8d11ee424891284ef160c0ae42598026090c0ef847b006d075638885fd003207540e586fd02e21a1c1b7827704b13fd60f781b89fbb015c259807119a902de0788005016d1ab631786ac9f8f15dc28b85a10bcd23f647e86e09ebf10c420b4f53897619727a1c31706c604b2784c14d02593c0e11f824523f13c0627487049dff087451f4edf842e261a76ec5fb0bd53b6615581b89d9b05343a84cc3895e330a58bc005162d1f3600987cc82df1e040b740bd8f02) (q (ReplayFast.packedGroup 6 0x2e044d98ed68c4714e44d48622936714e44d4c62d020d188e29c8659089a1e9c32989a9002a003c31186d11b3126a632c87a7085a1e7c43387a50f4e1964216819d033e28b42658eed099a031470e45398cb21e9c2ed85e50a72117a4c1c1d911c524660238918922b06840ce819f007e26a40218914923b33f43cb87eb167d196632c87a79aca3a7a32cc659001e00540098af31d7619f46cc4659930633f41cb83a1071e1e9c5ab8659007224744d98165128208b418a806f0a562c6c09b867d15e526ce4c187a716ae0e3c1cb839d0742280248ec9830f4e18cc2138465123a379400d8ed30f3e21c41e483e51ae524763678dd719fa1b3c48e84f11d4124763d389830c66109c23287df1d7119664c187a70a7233f41ce839707420e3c32c8d85003637547598dad08ca073c57c465996ae025c688852b0cb11e9e48e87a713060e740d0819d072e0e841c7802500ba36c46c48af914ae318248ec7a7034206740cf802500ba36c406284cb0342067402e89831c862a746de47a78f4e24740ce819f12933734516491d804a260c21884371c863b923d3c9830f4e10c421b8ee5004a390a3d3cab7130633f40d0819b123a0094579803f01e21e7c3c9887f25221e9c72b84151c8611947318a9501011e9e0cd819d1ae61b3c3d3812c928325244a0403f833a067c01f89b295e738643678e08923b260c48e80251c8600943c9929100021ed45798ee50436082c024806112812bce012879f10fe105420b84650a561e74037823905ea4c12129c02104a528065798e4c923b377c0128b92807f06840cf8a01007e24725c9c79f10fe105c721852b1bda01bc10d8e68967f059408d8bcb16352a261088e42929306840cd819d167e2a2401f8948967f06840cd819d008e010c4924ab7967e260c0128e43156e1b446ff887f033606745c984311ebe14f464482171cf12e4e0ce819f1dca39d45488e3915a12ade012819d1726384c7728137086e086c55b4b939bfe21fc0888397071e3d7c2958d1e967f06840ce8b3f004a01746d887932522083c11c879f10fe06840ce805d1306066c5c98d850102119468b8c619c8636f25c9ccfd166214f46da4b3f85ea2e4c0374a7d8342066c3cf930510fe08e420c8465010125060d0819b033a2cfc53e804112812bee0339304932706840ce899318c200fc57d4e2b833a067c4d480411401201e40388749637059458d4e2984823992681cd031d55375e00d8dd69bbb10c49674ddb8c5a198a3c6c78d00d1374e0cd819d124e04b26d3c6530d25367e1ee83be9adf0c1c1034cfd812e33f47154af38d9e2bca6b3c39d074208026b2c6cf1d8133f63678e3299df17842f281070819333e3678ed298a3389c01a4c3584b200025ecc42d0c092e4e2e985db022215622b8c76d0bea15c259ec4731a952b0e0028bb6932b265467e8e90956b2f6460e8067166926560ef81e51cf9025e04b811492eb06840cd8974929724cc4b4804713291e760d0819b033a252c3ce8ab5186a00fc5614ab580c201945c94aaf8a56105c20c8465129500ee01d9302860b00540d74097812e0c144938ea5004a14ac0d0819d1d7e01546d08a9b082e21fc5f98d64953710b42198b3c924f15544c147a78bb6179429c83a908be3a940128da10a56066c0ce812b1d7e0bd439980890f4e198c758467f885a4ad2182c09703420674683830502823a7c29cc1a1033a1a4c29c8056860b025c0cd819f1b420c1474f800f003e3a846b283e519de206c44f84e901da005c157801d1bae27cc7424305812e36842e985db0ab6341c33f8305003e3a8233fc6330422086c75884451c510c1604b8a9b1cda36846838633072e0e3c18a85e507420c14119844512f21d4c39d865d0bde19fc36343058376025c72689790556382409b80170336067453e81a1124e375c1828061155d2a6e04b8da11a0e18cc1cb838f062a06741d0819f034608b49bd83c3012e39342f081a1033a17940cf8e09026e249c4d48d65005a00ac55a8a9b199e103259ece431d612ad60cd819d18a22cf40898ab499f30a5496b425b9bb63a242e981a1033617941d0838f1db6096c24a824712e9334633d877681130e5c1c78088999311141de4cb7800e077c953497992f20c6263cc3fd077d260e18c819b033a0e5c1c78317025525e62f586331a0d0c662e98318812f1b3c04b8d728f9713a444f40978d9a1b3c77c819b033e007400f80171d1e3b4c6f28c79012e03b415787cb170e34647768e990e0e33e23e5cde51da63a3c2e981a10bca0e841c7819f1dea096c24a847912f2284401687ca812f1b3c3668ef9003a3a3c00b8de518f2007c76984e9012e0a2481c8e790cfa4cf470c8ef5000a260a63cc5e5074208e41238ef50bea1db43178b870412369a04bced31d1e025c99e8ef497bf39fc100495b8bea1bf433d861e929706840cd894b17be31e4023894100ce256a63cc1a103360674494806712492f7e0cd819d0086018c0208a7c92972594020894a92cb06840ce8965008e24ba012c0250bfa32da50eca1d19a203445b24a1d81a6033c5c5494383de17cc0eb4683885a1e8a247c0d10fbd01164e5803ba51227ca012c03b008a009408a848f0336067409582f50a5608440d0839707421e8c106842d10523aec95f8233083218a423280811286197434185ea9287) (ReplayFast.packedGroup 6 0x1bc633387688d57085c10c8fe28d27163c24c885289831b3c7fe43838d9e3f9216cc0a505b201d403b8b3685b32d040398c36830f099472240e78a02065c07380ab015a311c6218c3d189216342908781106e312c43e82e10321039e28085dd0d26039c0c38c6d0de21e0405280a70072053c2cc8595168601d463441878a0217740cb858d05b2061c2e480390ff2029c27686ab12bd0b66077878118de14840658c6b0982386a073c501032e1dac2c682d90b921e041c18c57022e039a16cc7f90fae13b407f82d918751dae28085cd032e31546238c5b18da0b643c080e701fe044408987e10fae2cec4f48493031a31a402f807512d61a8613780988d2714040cb877f05c21a4c07f898101ca23c441b858d18b6064463646938efe1c1c27485010b9a17743498039029e061c2cc859516861bc4634807501491a4e0cb80a70d261a8437885690b1a1dac3bf883526461e740558c3d005a25723cec3d9019a03440a3811103162cea3b5cc5f005a25ba378cc5b005a25aa350c6a118ba12ac4b046a1805a129c4b6469398b200b44b4465985d643ca2f3c40107791796412820c8bc345e4184915a8bb74bcc0e144e1801221aa012c02509c1176601290c08ba700948654571804a411229cc0251f8d124601286f0891f0094691444b804a389221dc0250ed5103e012844a87f700947dc43cf804a37aa1e3c0251be50e9e0128e0c874300946fb4397804a34da12dc0251b39094e01283fa836b009421d404d804a01320d0c02513d5067e01288fe833b0094350419b804a17620c4c0250311050601281b4822b00942f340d9804a0e9a04bc3f9087a0ef2044c27d1af501be0288fba808f088c14081b680871f249488479048a428c10586a51a390096207819d03420504012403f8f720df2012c03f004a010c29c879f10fe10b412d819b033a1b3c75284170a5604b201fc025008614e43cf887f085a00fc17a806f0a56105c770403f804a10b401f80430bb6179423085390f3e21fc023862b1dc22f1c20a93051dea11942b840479d7e010e12d804305ea249c0374043881e0094222853925f220a45008043140200fc2078025088a14e467e879f10e24be4414825b008e2834232881e808f1b2c5698f0480872b4c778403f811214ac08a402581b23b0c023853919fa00946d68db509e200fc70f8db0807f096c5ab8eb6804b011c06c825b081e025c2f085d30342066c0ce8397074200945ab825309fe14ac044803f0466342c2328043079e2e545478041129d010e20783bd07ba06840cf8043079e0f1c49143cf99fa13c468143c7833a067c4db804114b1010e29c8cfd01a20f1a01fc0890a7233f44a0803f00c6123c0214025812e17842e985e5004a12444a0865900c613fc01fccfd128200fc06881a1033a252a023c25b0a72066c0ce83c3011214ac09782f504a61a4c3d387bd260a0f0c044852b04a600944a0853919fa1e7c43f92f9105208e403080670f3a00fc06886cf0336067412d83c3011214ac09782f5041a3a9420781a1033a10540238933079e0ef23dec5390336067412d83c3011214ac09782f51b6214ec6e19305048a4cf46e047a78f4e1a4a01fc1a1033e00fc48c89148f4f0f0c044852b0336067412d812f05ea14e4982823f00423a3a349c0d91d85094e12d8b571b8d036612d819b033a04b406c80250a7214ac12982f51d7e1e7c43f87bd0a7229f47704043807e010c7154659833a264c4b2804300822ae2129c25b0336067409540d984b6066c0ce812b04b62d5c6d1408981b2022475080d9199e02261298088873b17c498b438f8bf61bea044c19b033a096c274812b025a0e841c78021004a025c1ce8089059601e41008659036e1e9a06cc0d904a7374c12d40d981b2006c6bf40d981b22bcc207819f033a4dea06ccebf1afe3b0c01280d905ea1a4c12940d98a7233f43c793791b1e03c406c8e830f3e21fc57d841884a714e43cf887f004a0e841c7806f0f7a3b846da8253155d1ef63678ea51b422a6c20b467d99662b6232cc67d0cb233f23d3c9951af235840f08d628cfb33f40cd819f1921196632c80d501a61ef232cccfd0336067c4f780cf165d194e2788b9886331114316865c84b7341c04b839d071e194c1658cfd0bc2174c1cb85e507420c64319831500de4cf412a825b078613fc3d38659092a19f473784791dea1b3c75a47a7881e06840cd8081083633bc1de425b8ca633f412d801b1d423b6c7448bbb1ca5096e329825b0bf625e212dc097073a0e3c1658cfd1d4239c412d4659812e196233ec3a1071e095404b839d059633f46e78e491c9a38a415d89748cb3372c6f846538bfa25e229cc40f033a068429c81418282009402a45398a72280400580030cfa3562311d2bf178d14e66c9800d1401103e29c8dd30a72188c329862d00f233f44d985390c46006c3d38de90cb2194c2268dbb02ca17840d0819b0bca067c2078d79010a251c48b8031127e00846b347a7936614e432c8653089a188c00d87a7085a2e046a88d55001e247469087a70cb210b45c085390ca611340ce819f1aa2003c4a44a019b421b3c6da49b39abe188c3d38659085a2e0473085f10a7237bc329c7a70bb6179432c8da708c5188e32c87a70ca617942ed86230d26118a059c0f114461f4405946238c461e9c32c842d1ad6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27f42928c4b05c21dfc28c8c45068e2ac408585010b9a065419d8c3b07260c7c1ca838900be052c020808f012230fc03f814709da04440898c471672062c06683d90b2a165c6208c4d0e5e40da03fc7f305b64c8c0728387106a10e41a68595167230cc03f8c408297149c4fe802b178a149462582e10a323114085850102961fbc3f987f50fee03944f480fb02e6034c6248c390c3609cc1008d7b186606f4333834d04c60922053c347068a0d045588195067630ec18f839502ae27f40ba85010a4a14640858c4b188a1dfc17080a7014a00e40a587f305b61fe40728439167201cc03a8c3318820d340c38595070e31242e4826109322f1461f861b0caa2a7a0bac39502ea029a20dc113022e2ce42d38c4682eb1d7408a858b06820d140ab89fd068e2ac419d8c3b07260c7c1ca8389014a005c00c806d0036016c1658b3902a230e4089834f015605d20cdc34f02f1055e1c983952692005c0524143828e03ce054810f015502c607583450682021c0588c41067630ec1a783471562044c18f87fd10064c8c4888149028e16bc0798c3d021604542c28581187e310c0208a0512b9042e28f8527015503ce18f80eb068a0cec1a08c3b068e2ac408987fd2646052401c8123010e02c4620877f032a0e5428885c909521284253895d187e312405185850caa1b14245846081d70d141a080870162310419d8c3b069e0d1c55881130efe065418f83950ac216f42b785730ad2310c61f8c470b46106c29c8115188a148c28f89fd187a034417081770ffe276c07287fb12ea00b4018895d178a029403b8c3304ca155c624873101d617aa043c34506760d0461d834f068e2ac408983890b9e177404385730ad230fc623819d097212dc2568c3d12ba3124620860300c605e440088731c1e199c3348c4d0e5e1dda043c497068a0cec1a08c3b068e2ac4089877f032a0e4c18f810b010e1ff44ed9323105e051c28885070a2a02a461e8c4513fa12d414c8a95187d021e24b85d718760d3c089877f032a05e40439323106a14442838c3d188a066c25e8c4100c62572043cc3b069e044c0bc8177092e1dfc18f8149028e02a450089fd02d2145407989b3010e23c44ae84bf097a31240ab8c3c821730ec089877f032a0c7c621850d106a17249918123028e02a450080aa81630d1419d834118760d3c1a38ab102260e5408580b10fde276c0a1449f8e521da4239854682170d041a2849f188a0d1c558856f0216145c62140b186820d1424f8c45067630ec1a783471562044c3bf8393063e051c05480b1188602ac28682991402033450289eb12b902c61a08345093e311419d8c3b069e0d1c55881130efe0e4c18f85810a72145c2ec8c470b563134058851513fa0a640668a9a81630d1419d834118761ca41a783471562044c0ca831f072a02c43498769187e199c3348c490caa1b1224fc34506760d0461d834f068e2ac4089877f032a0c7c1ca850702861ff44ed932315e605244178039093e2be6053895c95e70e541a08345068e2ac419d8c3b02260d3c0a187ff10ae141c2b78c430216148c28f89fd187a03441e284f482170d141a08347156215a46238561021604520a1c17900be018c052895c8163065448589112646200c458814902f2127c01c805f0161042e1a2833b068230ec1a783471562044c18f83950b4216946228c4d0a0e2bcc994890b12224c8c401817902ee017c03180cd01aa03444ae8c3913fa028c08580390152050a579c34506760d0461d83471562044c3bf8195063e0e54333866918921b1436386550c0230fc2b98499105e20d425289db264627f40f88a008b5f162c2d78ab98b4631346238ab78e521d9a54dc17713b61dfc0ca8e5f0152139c54d882f0a2a2abe08789fc9537126c24c8c3d076e30fa54ac0cd068a0cec1a08c3b069e05dc3fe932313b6125c1a38ab1032a0c7c2b981490082257425f84bd189230f43c0882f14fb144452cc6d31895063608981171672311c2d3818c940b0c7c3fe9323029200e41a28341099602ac0548393072a043c2ee80a6940330ec1a78113072605dc06690f293df128441a9323029200e402080b181462572055c0ab13fa02b462140ab816202ac50246ab8d563f5410d914a93d7064c24f80630a8716742a142f385e614a49a349e386c6063a4dec4b900dd26de4db89bd13de03544f149bd819e03445f849b7965e26f40698b248903165424049b3832e145445849958a7215dc25b84270aad23063c088c09327166406a8e5e8d4312ac3504981930246bc10d8fe89303086410b901692f3132c6cf497581a203f24b7c1fd040209e4368496d9e0641aa4b5c33506c203624b4c6b317b925960d783b305222dca4b0cd0b03fe062466447238436229c391820c92bf079c5b888dc929f0f4c257840c836b111c0da494b88de090497b49499eaa1b3c7ae4937926e077c0f391d2928f42b40f290b892833dbc1f18f70927f07847b383e31ed124e60f08f3092673d6449c8f56924f24747b78f7112470f8c7bb491d9aee24661f583f323fd245617f859f060e0c240bb8c830ecd23fe0ef8d1290d7077c0038d82904b085c0068aa2812b08fc1208094903f2e5c90645498a9210a23ebc337062a0e3411647c98d9e3fca3dec6cf20011ee636791d48f4f461c3cec6cf23011dae90384312439) (q (ReplayFast.packedGroup 6 0x310c52c834506760d0403b8c4d068e2ac403a8569188e15bc6218573187e17042da8561063e0e541c480eb1672169c08a851f0a4627f4048807f189102461708c3d18760d44301819102a6239c1378265270e2574619932700e61f9203fc655153e1b142f685eb07f637e422e4077868a0d041a38ab100ea15a46238573187e15bc6218395071216942b8872f0a3e14842918777187a312c4fe80771892195429a8a9e80ef0e241a28341068e2ac42b48c470b4a1cbc3bb85f50cce16fc3018c9b04ca16e46194075812202643898345068201dc621850100ea313407f807f187a029c62484a70122028c1a38ab1032a0e246258603016222c42e4882f11e2237c3fc88510156311405d87770cce1a7c1c0870c81770d1c1a2834115620cec61d871b0e5e311c08b90b281570d1c1a2834115620cec61d831f0a3a27f405580cb09da02ec3978c4681630d141a08075189a02441c480b10cce1ddc397872d188e163462286f30bd502c61a2834100fe30f40538c491896180c03b8075189a03fc04880a3068e2ac419d8c3b063e0e540588c450a3a27f405580cb01761cbc623858f021502ee87e861511d24354991830b028d02c61a28341187a312c3018501094e0e242c68595188e310439787770d2e30cc05d80b111b101de1a2834100ea313403f8c3d014e312425380910712176429080e70a463114625872f13fa180c3bb866719361294132859518661a5c6204075868a0d040538c49012201fc61e8075022a01dc2908c4b0c06048a03bc09100ea04541a2834100fe30f40538c49094e028c1a38ab1067630ec18f8395071203e4625860300ed03e628081950a3614a462289fd0156165c41b85c9029e03943fc8039028e04440898b390316033407c802d15f101d604880a3068a0d0403f8c3d068e2ac419d8c3b063e0e542c285810af630fc6218c470a1601d203bc345068201fc61e85110122028c1a38ab1067630ec18f839500ee04542c2857b187e01d46234077868a0d04091833b18760d4403f8c3d0a22029c62484a70122028c1a38ab1032a0c7c1ca8389025e311428e89fd0156052c2cd8c4102a61854137826511d22574619932300ee023c0a3414b82d2053c137803915f104be2cb88b111e21c22091c345068201fc61e80a71892129c04885810bb2045462285230b2e12944fe410b8a0230ec5588c47187a31242538195015613b43fa932310e620d470780bb0b260b644ae40e7868a0d0403f8c3d014e31242538091068e2ac419d831f072a0e242ec80e681ff01fc053837881cf311429180e713f9029e04883450682029c62680ff0cf60a7a084c0e1053103fe1ca83890eee1d6436240b190fa1c2203ac4a1032a045c39486930b2227bc62085c900be1fe4091819b02922ce4020807512b9029e3b080a701220d0405885ef18ee176437d40b1872a4322053c395014e1d6c51e40a781221d7438c811481470d041a287810ef61dfc6248c4d1896026438b83950d8e28f4314829e81331d7408a4091868a0d0403f8c3d068e2ac419d8c3b063e0e542e585cd0836024461f80a701321e043bd8c49189a16cc0a085a51882311c09784131cb237e421140998942106c2c5819513de172402f812303362ce42d385b30b62311c6268c410e52214a048c341068a0cec61d83471562106c2e6858b0b9601fc61e8195072a02444ae809916720d3c0518913014e02c42e4849b094e310462481410b4619546268c470d8a1ca437840b186820d1419d8c3b068e2ac420d85cd0b9630f41ca87810ef61dfc6248c4d189619540a085a50b5628f4620812f188a183c1e283db1ca9029e1a283410a16144452c8c4281470c7c1ca87f9024605240cd803900be028a04cc58b032a169c2d985b10b5a311c6268c41188a1ca43bd835109360422048c341068a0cec61d83471562106c2c5807f187a06541c9831f0952029c04889fd0a26026459c85a70b66311c62687290ef60d4443d40998b9a162c2e5834f0132018c62081410b523134622877b01a2304204cc1791002276c4f4882f070a0262048c31f068e0d141a08ab1067630ec20d807f187a02440a380a90726029c254858b032a0e540858b39140203fc40080b113d2312c3508099189209ac32a90c31789042e2c585a70b6616b46238c4d188a1ca43bd83510213141443d40ff895217342c585cb032a018c5008c4113b605042d48c4d188a1dec282882e812312a461d8ab1083617342c585cb032a1fbc3fc8091270e214407f8b3900c631040a085a9189a31143bd85050b91029e61d8ab1083617342c5802d13fa4d1c08780cd0152051c3f78091270e276c42880ff16720d3c0bb407f868e0d141a08ab1067630ec1c9831f0eba029c4ae807f022a106c0848147029202a401c8041187e043c05583b70eb6118a084cc3b1562045420d858b0fde4e1c428809101fe2ce41a780631882050455c40ff8b16169c2d985b1188e31346208351093d02463f789db270e30ec558841b0b16066c59c85a70b66311c6268351156d01fe1a08345014e25743ae834715620cec61d831f072a0e242e685010a4a1464293810b189631144fe82e10122017c03f810901fe00e402087e1187e27a43508c490caa28f420184628123023c0a387f301ca03ec21c80cd031e2ce2047c111031901fe1a083450a4e) (ReplayFast.packedGroup 6 0x332410183c10a3e334c08a40e181c2070a0a7c2c3058a0f1a0a5c2f90dc505263b6862f06721a6435c8a9e82870bbc100412f87d61cdc4664123874601a208bc11707c6299208bc99722dd044e09689e30261043e0a6889b0036278c096410b885e1e1a084c1e1060903fe43788110792331c1d840f387c603ca07cc7a5076203ce1f98f8c81d7027c02b40e982b60312073c51d01890386032803481bf05347ee40cba68a420a05dc5970ecd02c61408619219102be3b6862f0d3502ae3198548814f0b440df82c08147065c2b780ad074902662cf80670cde322a048c49d1555023e1aa859d02f5021e19d80d880ff1b2c367916280ef0bc406c407586661f1a039c1950aea2fec191405d8502186c6bd404188060efa016c34506820d1c1c98ab100ea177403f80f3068a0d0403a802d12ba01fc62184b9097e31243c084b3063e0e4c19d8c3b068e2ac4048856f0b9e125c2eb8195008217243fc814709da044462385590ab61cc42134041868a0d0403a802d12ba12cc62084bd187a12fc6248347156201fc621856f0b9e125c0ca833b18760c7c1c4859b0b2a163c2ce8c4d188a311c59c872f0dd21bdc3bb8c4b1872199c16a86030696064499088e904ca4c8c619814700e6023a016c07f00ea0d041a2834715620cec61d8393063e0e2404c802d0b76017461e84b5095e12ec61f8c41189201041ff859b0b2a09bc3fa8c4d188a27a437481730dee312c02f8c3905aa023c1a584d080bb0e2418f8393068e0d041a2833b187601d403f8099005a2ac40488c430ade017404781470fe621f442a80871892028c62084ad00ed028e1a083450b3616542ce8c4d188a2ce437480e9189630e416a8190810f0c7c1a3834506822ac403f8c430ade0cec03a8099071230ec02e808f028e1fcc42a8393012212dc03bcc3f0756135a02ec389063e0e4c1a38341068a0cec61d807500fe026401685bb0b9e125c2eb8ab1032a017c02e8c410b3616542c78c4d188a311c39786e90dee1ddc6258c390cce0b541a58077189212dc3438c3f1baa30cc020855d04c60444268407784de180c990405d895a12c461f8c490082327c1ff402d95620244621856f0b9e125c2eb8195005a032c02e8c490f02053c41785c9008222243fc8c3f028e13b425a81110226023c6238c3d1672017c0c580e10ab231142088077078a11fa02ec0831562310c2b78497097612dc61e8c3f00ba0eac020814f077236a2016cab10122310c2b785dd021e27f404387811ab6312401684bb1879021e2ee8497032a053c2e480410ff230fc0a384b5011e30f402f808717a902661c98ab10bba03ca048cc430ade17742db850b0a1a143c2818c3d189627f462284b5095e12f425d86e9187e31044ae8c49189a0d44334809102860ffc08980a902122ce2048c7470fdd01fe03a8345068201fc62484bb187a29f41a3834506822ac403a807f189212dc61f85730962310425f895d097630f42e78497032a0c7c1c4809101520ffc3fc80990b92124c2cd858f188a3134623872f19a2265204cc34506821dfc52c4091868a0d0403a807f189212dc25d85dd0bae42c2043c02d155d01fe1a2834100fe311c03a8087095a31042c784b5187a12e44ae8347156215a43c085cf092e06541c486d31896144430188b111be383c3338669189a1d5c3bb4087868a0cec1a08c3b068e2ac403f8c47022e15a403a8497063e0e2461f80870b1a163c2c98c4518822ce425984af12ba30f4020826f029232bc3fa805f13d21a5404d802d13f9021e1a28341187e0cec61d8347156201fc62381170ad21e0403a85dd092e06541c9831f0da6312c0438b39013202444ae8041014605245f08c4481230e241a08345067630ec1a38ab100ea125c2e7878100fe311c0488c4d022e15a40ca84bd096630f462085110c0622c434988df0e3602bc3bb81e91865028e3c0819500820524657932300be20d4783851513f902662b48195015213b499188350a2a27244fe4091868a0d0403f8c4714b216441a2833b068230ec3948351068e2ac42b4878100ea125c0ca8393063e021c59c809101521d9c48888b11366141c4fe8109188902462c8872906a202443b3407f8eae01fa048c573092e06544858911264622c41ff851112ba12f461e407f80ea173c2eb8557068a0d043698c4b00ea01fc25a8c3d0c0612e44ae826f095a31042e78497068e2ac40ca833b18760e4c18f8389083e02442f58c4d06a2166c334808726422ce416a82df05c230e45e289fd01be0744165407f868a0d043698c4b00ea17742e785d7068e2ac41c98389187e15cc03f85570122313404c85b70a2a021c4fe89c9167102661a2833b068230ec1a88347156230fc2b9878100ea125c0ca8099084231042cd8a1e81330d141a08df5067630ec1a886d3189601d42ee8497068e2ac40ca831f072a0e242f5810726ea109c37c85d304aa30e461e8c3305aa180c3358265264102466fa877680ff0d141a08c4b0f0201d42ee85cf092e175c1a38ab1032a0cec61d831f07123114283807f189a1ddc44693350c621a2c346855d188230cc0888595069a099404385c902d22ce43fc89fd03e20cc203fc5070f0201d424b8347068a0d045588195067630ec1a88597025e27ec3018669187a12bc6204077895a310203ac341068a0d1c55880750ade))) (q (ReplayFast.packedGroup 6 0xcf406c836306260dac1a8852b032210b4062808101da0bd4108855b00c21e8c81740d1887e112408a854f094d024618a838d0ea61b6c389862b0cba024422a844f022a1dbc39d83510aa63a02056c1e12065018604080d1064a141c2898061015a05dc11140d18102034c068819d0d12419c09b8fb51f5e252c7d640d181a2297c52289cc81a303440568d2480c3141c28980ad151624bc0308ac4844729fc0318928833b141c056851282ef141c289806700ca02b449241299f1e3e847a78a431e51049e1db8421128d02463a986db0c560244180873a8177140c2a440918c5617ac05d8091062a09e41388223044a1d4c36d87130c561974684833d05da18dc38d86e70bf61bbc3768351080a15ec2a68127031a044422f82ad092e02a40948d311a2a34e4280850b0a6504a60c9837b154e2bd45808ad9160e2c3c5648b1305a2142c2ce83550cda1a3a05dc091062a08943a986db0e2618ac32e86370e36380c37385fb0dda0d44202857b0a9a04a4093818d08be2ec45ce8a8f176a2e2c5d98ba7092e1e042cd850b00e502463a986db0c5615ec1808d09062a0cf43a986db05da088c15680a9022209ec13c827104be1c4c315865d0c6e1c6c1a885350a9a154c0938115031a067424b80910dde17aa048c57d0a0605dc048837f0a1a0d5c05d890b121e219442d856d17222d645d1895500ca19bc24040918a06064c2cc80d50a92335c5fb8cdf18fe33ac4bf8cf1078a19bc0308607012105de28181770a1a064c2cc854919be31fc1ac8cf08a1b1434541417782ee0dfc1ab80bb0b2e140c485890d10ca215c27a856d17220f145d1456d8ada1d221bfcbc306f62a620bbc503032616641aa854902ee02644ed856f13260dfc417457d8afa16642c080d506aa05dc3ff8803108e244405d8c23014e32a22c0cad706f633922beca8d06f62eb22a4c77d0ada15222bdc315071a3a022bac5d50bba117a2b8c2ed01b206441b287048ad309f43634405880a12d47a945618d9e3fe22aec6cf22a9156e19e822b0559152641a88650e9103ee28180fa8a8f0dbc02645398c561d4c13e819f1c6e036229ac62b0ea61cec1a885790b4e04a42ac451d8af2168408a44058a4a101218ac7531bfa0c5228ac6cf20c5144e06785131736018464e451380c601945a840cf9332033c4bd450790be247c48b806712350c9682090472076252c81f40d38cfa26b406a80d313490c56721832506a215e4283862b0ea6197c25b81151a12154c99e873b066a0c5204ccb05163e2a5c5668add06ae0262192c753064a1b6a288c6e70e75034605680d08a1b2d9c5b28b6d0b2a126c3be80728a0f1d4c38986da86b70b441ad45018ade15b45884315862a1b1a253c76f06a10c561c6831484d309a425386b089db37f4454837889d70b1416180d889af3e9c10d90608777111468583bb095f0f041de84af004913461228a510d4e10e4267c8bb13421c0a254c24504d512961f2846f1799127e88986cf22210a7615d829c893312f41de40b3800a02ca249c0d904fa05c2248c7110bde062c380877105950ca62a88ee8857b053402a4267a0a203be94492dc806f002412192d3256200dc077896482e7001c0f283eb09e21e540f98869057a0ad412192d3108200d446681af0c16099c0b983292179010e23c862d199211141ee80431b7d02263a983bd1c86022432e447f8d963ffa230c8230f8a1c9433c4439848a280c5268b2a88471ed4958804b076a04d4775437d843a10cc1be442183be079c86340d181a2034c5b4441f8d9e3e0a20dc27d0cae28f21ffd2170d96483a1acc35901310f661ec893307e60f948d643d99eae468c0f29182876f3cec49c8f2e86b71dec27540cf93362534490897d06b6033c04c43a583be07847d04387a31a1b3c8d040fb815a03ea1c2c5850c9e1d7a1c0c5cf0bba13fa1b6c43d02290da63198179982637ec97384af02f107e638885e906f2189414081f886a318ac733434f8bda25a21a3c3bb07f6120c685434585561b4476c913b0dc1030e0a680c28677015c2be8058866310b4721432187160e4c18b431f877e0de425b83fa861f041c2f585fb08190c2e2eb8cda860b120c21340339c4e00ca170c9730e010b7e0f78ed885b717bc6ab42d985760c1c94d42cf8d9e3d52085c015021600244a4427386be0da4095411b92d60db4095410b84e6080c00482cf0da20aac484810b003a3d047ba82030012033408d8f4d029a4d4a08dc0cd040608440b2830712a620a43f6811b026a4d4a085c20305563fd413986d104560b3c004802105a6080c3688211001224f40ad82d50d9e3de40858df51ee50b563678f7a85a71b3c7b842cf80120064160cf27053f1b3c79042999b2e075a139c00f00123c5c3678f1284d711e43f842658c522f94226822b1b8a122c20586608407080c00980090d9e3cca131c1f5036d095612a8013001e0024786425584aa3cd40018fc084ab002c0028f148493080c7c1800521c1080e00980091e7107c643792bf114507a61908287059e213418740fb85a6034c07d419b81b20e8468d81ba83230cd4248418d8b4612b408a418b8bde2f9a0c3c3eb1a9905e631983fb076e153c21441758862133a057c5f5015d05a60dd81b70522076405b89791a99056e50184791055055e21b8d5282a703d45f285a3089a) (q (ReplayFast.packedGroup 6 0x13de3148afe89eb11346ea44d7847e360a25ec05500ae084434144a784362df224ec63f0a3e125e24481148903086c459447b83ca414222fc4471ba9115650d80688873001c0068f128843108491485412431108629e853f244110161228b7a87df07840088a0a87b300445c643b7842e28fa1cfc433001618121bfc21908710dee239843886df0864903436b8c964a2467a436785ea14ac07b40b794461f4405b40bf817e19641509349077d0d8e0f28bfc82830d8c0a0906486c708fc12291e486b710bc94e83b109960f742764359899600aa060c6b701810b5e16b81f703ea03621abcfb1042e417a1a6c7110bde05c431284bb080d0d2e0a6810f025a173c2d88cd507b60e7470241af83ce001c0d7411b871a046a1a4d04f00550cce26e88fc829317d40a4432580121c7a191c2f112dd0c7e48c894080bb01740dd431b8be63b1218ac59f073d0c3e1558396860317b472042fb80260fba176c7110db60d0463b41d58bde07540eb42dd8e0216ac37e42d785521d6c73f42d188b208ac02e8e20851f0c1c14742b9897a351a156c23f08e2070c99d841480bb06dc1e083bd0db21994331862900b9098e06c83c704c500ce00980f1006509c615c81c284c300542178219256a4a74296886310ce4a4442592e9041a082c32492c703620d3413083270e9a0b5c5c2426f877a17bc18f83790e22173c700426d8e0a1bf43c283810b5a146c08a425f8d9e4332116c6cf2395088e365918a83f71b3c8a141e9843a232a0cec4d7042e08647d94197872a05720c6c3072609039e28b80e682f710dc45c417789621a8a0b7c2c7070105061209088826f0aec01d40fd86ce1c2a07dc6cf2381039627b811481a71b3c86c40d18056118a067c4dd005502ee2458a0c814f086481540a38d9e49ba04cc4711799024e0f08091842e099a047c6cf1f3101d61a581e880e72e2441740678c7a05ba015c7530c561b6c18a802b04fa019c2f5860f1df9019e6848315005609f43a986db05da0cf406c807503220d8c03384bf00e6183c86440738056342418a827d0ea61b6c176833d01b201d40c8836300ce0d9431580730b1237f442440678ea618ac6848315067a1b6c176802b04fa0364039806680eb18ac3a98e3680e70dbc1b0873a80cf0c540158d09067a1d4c36d82ed04fa036403387730bea1622033c3150056342419e87530db60bb413e80d90a7218ac2f5860f0d8e175c2e793750ee217ec376835100ce33ec0768081004501be28a906a80cf0cf4155822d17ca1562015c7531bfa00aa030c73f0b4a1cea018c4ad031a05041a8402b8ea618ac32e8d09062a0cf436d82ed0e26034404880d90ee21cec1a883130af2156468487530db60bb418a862b26ea197438980d101221ebc19e80d90ee21cec189836b06a215e40c6836312d606441a486370e36162c2d0802b006201bc039806100ce033417940678a0602640ca856f00ea023c5e18cb91a82019c3c0849d0a85023e3bd8767121a244442b8803116213d4236849d02f62efa03accdf1a5a32843b3847b014d0186281856d11f24e1c4ed884511321d9c03a8061032603540bd854909ea029c2368ca280c31df454c8bc100c22e9203ac77d19c22b7c0308cec80e70cf417680d906920bcc06680730ada23e49c389db0ece34a45da8cad00ce05ea039ccab176634e41ac8d2680df0cf417680d9069201cc0378ba71a6234bc6718b0703261df403a826d05a20ccc5c2407380e60b440478767161632a469a8d330666029c42381951181023e485890d10ca211c0538ac70646329a039cce716d231ec1ac8cdc80df0cf417680d90692033417d80a9055608b401c805100de2b5c18d8ce480df0354168894d151a2eb45d5826f10b900c60378c2117de2cb406a803080df01bc3b3890b12222194401856d18522fdc59a8ab5183a0354047406f985630c460f8c2d155a140c3be8061893a01ca015cd090ea61b6c18a833d05da18ac32e871301a2024406c877106a21cec18985a10b16173c9ba87af06d615e40c6836312d606441a486370e360184015803100de1d9c61589f91862307c6168509032e034a037c90b121a2194072856d185202644fb80fb17ed00c66118b2d17a60d6460c402b8e3601bc0cb8093006200ac18789bd131626244c7898d0176033a049c2dd014604dc07e87db270e1d9c5b7809316b504de284850f174d028e16e80a3026e0e7c48680e501fa14242878d24826f0b746948ca319c2142404940a385ba04dc051806702f61ffc072884701fa029c284850f19c5028e5678cb9195232d43be850f093a028a09bc39f06b2243407280fd0a12143c652406f80de26944d589b506b226ea037c19d00de284c5368359139d01be0ca856f00de05dc09b850314e60d6450a419d832a299c5348a11145e298c199866b04c20d6a0bbc49d14ea0d6450c41378a9214cc53c406f826e2742030cd090ea61b6c18a833d05da18ac32e871301a2024406c877106a21cec2d085710bf6173c4b580af26ea01bc030413793b227544e680bb893a02ea069c49d0a91018618a8d09067a1d4c36d82ed01b218ac39d831306c606441a88579031a25ac17a808100c2141c069910f01c6117c094c40d077d034e11681fb08b226dc2028a1d07b200c449f812880c334243a986db05da18ac39d896b062a) (ReplayFast.packedGroup 6 0x10b434f90130bde497c3789239088a498410e8c8d1f191bc600680f314491a7e2f785f524be07841b49239002a1134930842d0d5e498a348c6f120260034319842b0bde497c0f08d13225a1a7c93083510d22497c9318b8d002e422a34fc00d043a1a7a378c0f506d2498491c80150bde497c10c869f83c21a260d6880b2522255a018c03108c51a0e00381df13c919960068217154917161ef863e87c317ec13043df84c20f7c1f086cf0bea45821f0c5f522ed0f7e341826107be1a242e2869f0d9e11bc1e1866722ba0f848aa86ed0cca429a329c46f0ca51a7e341826107be1a240fd85c5a29217142fe914e8b8b45cc2e2916503c2456c34f83ef21551a7e272810d00560f7434f91748d13098434486ef8d9e17ec8ab468984c217ec8b645c389ca00aa297c45901110f868b085c522ad0f7e2f78260875700542378bcd260e1af495187df0f2e0f841ef858d075614bc2e1425987ca232412c88688ccb11bc0088653a60e131c3ef426184c218fe344863e84c3098436782610ca61992376c4e5021a0f041ee86e9885a4cca329cf4d1c06001c8ba89ff04322afa130c6830cca1ba4130915b220200848ab8f49267a001c32991608dd3007413046898d9e1a222dac42f0b691a1e777872b16fd01d61438e4f1c9601d2130c6e904c21a1a374c261229d1b9e988835a8d1b4a1c949876d0c5e07140e182af04724cc43d586a284c31a34130807f1c06258c0fd86cf1e92213c8af46e38bd61bec3b7872d07f61b6a346c26122921a3434446c7843a323234fc46f12611a36701868c84c31a7c13086830d8e01fa369d15f16ea3d221c2c107110e139417683851bf91b1e99e8e0303f607e4367915722be1a548b0469f8d3e1a22362cbed1a9907e61fe81f88d3f4cf4701869f22911a2e0ef868a84c3098403f86c488270054266879f145a131c43884128d8b098434446bd8f3e2b8a350c0150bc5098635082610ab90de6261889e84c3380c1bc86a103f61a0c38d896303c21b3c7278e4b22be10bc1308219098a4b1c64084168bc709045a443798d4207ec1bc86830d9e15248af4379802a1a0c31580790d9e455c388802b06f2132c1ee85e3138611bc2748d1922c11ae6120846f0d251ac61f183ac8d431a848b286b122911ade0f0851c8d6345cc8ad81e1002a1472357c6a704321d0228ed2f9254e206c28e45c588de1c82077c0ef0c950d9e0078be2869f1db4359834f0b8a119411c8bc9104621dc107836708311a6610c823f0d311a8635091488cf70abc33d46a19c062e1c34fd17522ee09047a682190d332de497188ca8a93086400a842f1462152234bc21919191a56120846f16f2208c349c7c51a7d187e352861e8d1b45cc8ba81e10d191a3e0ef832c8d1b4cb48bb868b848241449448b7888c3090423784610e4e1cac33c86af083111862378241129611841074689a2f21b348ad46878d9e4532312c43113bd104e20983cc8a1310b454444fb886204e21ccc1df190906862fe870105ba00741c0850903410cb61cc905085d30aac2728c77068907e62f78711020e07e4312838b05ca0ba416e86fd12b639fc1968776880717bc08684e5020e100c20083c11bfa0bb42c28385022a0cb427d818a8d0745c436791588d030e4c9a9467d87ca128a33dd293250e0f2c75481c48cdf09743d48b148cdb0fcc2b843798bde0bf43a9871106f20d2473f86250d7a064419a82e90dfa1dc406c4669848e09aa2cbc4650b2d18ee27487071a8618ea332c1fb22910c76002831c8cc311bc120861a875b19841e584c3098e1f741d6466190d221b49588879075a196e2628416805b00b46dc46578d9e422a1cac38d072a0c5a32ac217001a2ca2327c219042e400a31fc07f22b518f622c88868c370fac9848b148c3317e460046158c2a0c24183917e8c2b48cc186915e8c1f136497346039ed63e640f08f5c897712ec66444978906125a2ecc667048225b22e9c6e10ba61b6a13ac4b904e915c6353857086830be43af8341037516ee2dd90228ba70d043af45c9867a08ca2e1c7d1017117060b18c248b7f16fc8108217237d16fe10d82191fd916f613c88ac8b7742640428f9c8b7311441de45938432238a2b8cb15180a15c227cc2190b25039627c80e486db110c1b645b78cba1a042f545b590fe219c20b84c5253916be2788af08b5b152c21545ab8d9e1b2c90545a990362c522d1c6cf2059160600784370b01167621b859c8b3f49fc36692248b3b222c1d8459b8d9a41d22ccc631020d165e58a88b50ae1112610d8952887f112421f81148b2b0c2409b459383ce17922c8c5f709a9162e36792068b03301c195457d8d9e412a2bdc01500123d722b8c1e50c1515be790823f1ec9146600385188adb0a5456841ed83d607b406c444b83d607b4225855b855203622acc445068e0f022a4cc770e8a37f22a1c42f0c91150622880588a7f1d5c36e407784f201da29cd1cb162a3dba29acadb232114ce90e86cf24d914b614880c885c313a4170451d8512071228dc21917fe4a2410641958aca28ca0c9c1df20a104760c981950239146610b8e5a8a2f077c26b45158d9e49da1b0c2170419021e1b080868a07142c2818a4a8a27196c74a450d89721472028c0510e1d028625c80a08a13146427f45078dc6198c26585c28a030d7427b84652581)))) (q (q (ReplayFast.packedGroup 6 0x6248c643cf806e18cc7aa817980120fba070c03720b200f401b8633231e1c0c07083cf231903862c89199037a3d54004893713c900f60708737008600dc8ca90591fca46340bc84af047e11e401e882911a20cac50190a3232e0844352844526e105e601b92f9103605e4257d33d233105e61b18f54807b11e411f886f07460f24034803d04ce4b7430388230f8a428a070c737008600dc8ca90591fca0f8c0078a81179a465c23c82092331010e01b8725231d00de0bc804301c202ac01b84af0c66146c00a8007002e3e0c7a0845f1a01192e38b8f828a37041c28d860f0c95146e08383ef0a351c5e26d80408d4309040e6464ba492078497c8d83101e09040d6924d043213d4925451b8f663e621f7c88f08ca109c2168324833330d486940ab8c6602ac213842b0a9e103a055c489092e103c05540e1895e010c01b817907de1cdc0708015000e3c9c7c18f99077607842c98f9a81c31cdc07086b7212903863c787b125264be440d879f0e6e0fbc319819901c2267c7cc43ef8e6e18cc1f7823f0a3621ac309c0111e71146e1f792f91052146c26b895703c249dc4b092488a374be4414879f133e0c1c5bf895724f2082493b43efa0620fbc84a4429820e488a0ccc23f0332304c1dd84650852077c30d859324ed10a67cc87191f35066611f9249154a08647c1924b0332186a0bcc4af008600dc39b84290c6605e49014429802a18cc3cf899f24450c16309860c844b4cf490441b5820e3dda0cbc44d17ca089470140378d9e00da093c5f50d1a1e3a056ccd5032e029201bc0430c6606d425780370e6e0e941e189270fb100de02180ad024e18cc01b844718260c142448025078100de0568127095e005c88a801500023cf40ef83e5006d049e0218369024d0ee66058b792455049e09383a5802a0cee0038f6e824f1cdc25783a50f1e4a1c3d886330f3e21c44cf907701c23dda056c04306d212bc0568737024e004419d80430f1e4a1c1dc92090c9648121dcc4f50e2d0cee00884cd0f3e219c33e89230945049e8668737015a06f400a8127065a1d0486c41498292109a056c737095e010c056801106760e9683792f9103608fc605920486770044266933d06750d1e0f0907686770f0c3198111145a10b421484270a9e1254259833a815b1cdc25790cd002a0e942fa878f250e1a341a380ac874b00543c79287068e40cc3509034868f08fc60590d4814f041c800409599ee4b5a021c0430c6602541d280a7068e0eec00b8107203e3ffc8108fcf060e0aec28d4347874a029c39b8fc51ffe0fbc80f40a7874a025402184af0e6e029c3ad83bb0e2e1b3c327900101de4012053c011014e11146858465179a0f741a383b88eb70e943678fbe814f4be4407881b10521c5c3ad81e10c96029c0d6475ba05233d48134759a1f2087e1208824812b0e9404a900900860e9404a84af002a18cc3cf92f910ce206c10f870f820e407a10fc64b043e1c3c8114095874a158425780150f3e22fc39b86cf002a1e3c3d880011e2640040ef83e510d61f0401ac60b012a00d23abc3e5119603fc40743a5808618cc00692f9101e041c55483a50e83375424587408e9b2e1c91340438e6e010c3a6872d1f611d36319800d25f2085c407882915524b7499a909c833b2aa400692a480871cdc021823f0d7e407c605881725221a44183930280871cdc0ce84af0e9a08fc35f87bd1816205c9488b79267a1b3c801804320091d362b0823f001a199410b92f9240a20a46b7414583c205123a4cf2103d241e23a3cfb1086e425a070c01503be23241f280e08e8308240a4442388464a8a2dbc4cd152106760ce8737002a12bc34892f9101e20a43a08b270b6e1d1699e92788e8342545548fb08b6f07843c78b8d0b6e1cfe2fa868c8e3f436423e90d6833b18cc39b871f0e5207840ce471f8e6e005497c882910360acc0f0933d047e1c7c10b9029164e400239bc633020d108e14884228e630d64516472d8d9e3ea2395c6cf20dd1ca636790768e4f206c82847258bf60bf2381c5f105f912be17e85fb095d0e9697c880f103620a41d2905107a240a21d2c1df074a1c0c78c419d802a4be43cf92a7101e219c14881ad04220674283c7530a0d1c7e5018207060e48b238cc219154904de18381368e2f375424581488e1f10b46ea470d8d9e1c0690982190d3d12be31984af0bd51a7e4c39070895f12bc34f8701001a1c2a380c69f0e0217bc2fa9019076e499a385c6cf1ff51c262668cf88e031a7c2f787008e07085c96e470184824be4412881b0c96405234fc69f095d1be6265802b24d11a7e319869f002a1bc4045c08b03111a7e31986f901161a7c2f786cf242248548ff81e109ea3754909842d04320c7c46b469f8bde1b3c90880ef04321a7c90946f98bde127636792110de641c20c4cdfb088e304c0c48428811737ec9738c130116127237bc6cf24291bc636791fe895f0bf42fd84ae8d7f003476f469f889a08945f24691a4461a267ff866520e916de8118665213112be90782fd0c661a442a7869f0d12404c2f7925f084e16dc91c84af07de43a22dbc69f0bde497c31984270de210dc93087531c8642d42db85690d7e3bf2344c2fd0d3e18cc21385ef24be089434492608de7078426b468983c20da491c801504321a22112c7531c8642d41128efc8d3f) (q (ReplayFast.packedGroup 6 0x6f42c890990bb23c9c0ef903905121f9a01ec031006e010c0e6803d141a2d5c5b0855508ca111c03a924b043208fc105882310424bbc969806b12e2058c78490e080eb00c401b8043014e00f6319818900ea164401e9176839b41d40e6818916ae111c90141898c6606248b241cd802a456c5b081b5933a489203ad16d002a08fc3cf80ef0f26267c8bb929122e611f45bc9174808700c40da804306ae3ec400692f9157a2b42021c03100ea010c5ab8633047e1afc804844520422de4411928718161c3a01fc21d007e07a203ac031002a01d40218a0d16ae119421681b5039a2f8c0fd8737212907ee11f86091dbe3f3a0e6c03100860054053908b06ae164440e9098814f28342aa8465002a081a021c03700623f7c021905280eb005401880a700ea28345ab8465085a2f8c49d87371f3106d639b8690821f041c8b940a78062029c00f908a814f007c01890130cca1cdc92f4075806e00c482980151dbe3f7a01ec6831e9900c6018803d141a2d5c232842d088e01d405381b50176005c087918d234e0f3c88241b5814e01d4018803d16ae111c50684650c6606d482d823f1eae186c08391a2836b00f4053807516ae10b45068465021f1b3c49d8f54814f01d401e8a0d0c0e01d4018803d16ae111c506846516c2043c053919d20b646948c691050b22469c57e87032345029e3678075007a00c45b09059232e463c11f85910e0646640538f54821f1b3c03a801f231d029e336919480eb00c401e8b57088e28342328b610c6601d405380bb021e1b3c9039209048207340839204821f2d5c2168a0d08ca18cc49d88850d9e06d2053cb57088e2d8405386cf01ff41bc7b78699240d029e506846516ae10b4367893b002a3c844ce8f7880eb00c401e8075141a121c05d8b610d9e484c7b8868b242901d6018803d16ae111c05380750de21644367906f1ede1a0c9044075941a15545b0863300ea1644242810f00f203fc36781df002a135c81e902d107241da07fc6cf1e423ddc7bd83d91e65029e018803d16ae111c5b0801f014e41fc7bf86992475029e00f8075802a1c3201ec03d03f600c41b4803d0062029c03a80ff0ab9065e00a83ee81ff00541e186330e6e045c07f880f032e1b3c36984f522c1065e129801507ca0d5203ac075014f00f405380150ab9029e01e8031014e065c826878f25f208fc26b80ef105207848b58b7922ce45a42f68be50d6611945e44197807a00c4053857d0c6608fc3cf92f9133e20a45bc8737032e45ea1aac0ff03be1c9a077c98708f2086405ec241130e0f443cf84d70f1e2e34687821506aa234c0ee92ef214602f403440a78c661bbc2f54031806203bc1c1805f014e28345ab80bb0b0e111400b864f0d9e3f940018f548c9f119432786ab1fe20f3c7e546ab88ca4be43ef882909e22a14886869f84364b72327c1cf2205161e01880ef014e2d5c50684650d9e10b47f2918d001e2f8c39b9194870700c41c1803111e6029c50684650aaa00c41038003059d03be07780310b0e2834303c48711dd161e0778031007a006c8a340ef8b0e029c01886cf01de463a2c3c031070600c40538a0d0aaa1b3c2329059231a003c103c23f260a3a6c1e840a7807a07ec018c1bd0062017c0538207141a2d5c05d85550912120c222823106da161c00b8607004a010403e807b00e207f43608133050a067c08282a5018d181e3198607020e1b3c7df864f200240140088aa08c0f1194319800d042e1f7c97c84f1101e20a455492dd020e29722c3c20716ae029c018844500362604385800d0176006c3198107147e20749334207814e00c401e85590d56081c5a742538d9e3d22103c633001a000497c92d310522aa496e933d020e45f2053c031014e28345ab80bb08ca081c2c38561002e094a2c3c42d002a25121e7c241079d094e006821725f21f7c41484f125ba44a2103c0a700622834243870b0062029c5068487042e323416940a7806200f40538fd900363f6c00a86330e6e1ecc7f040a7807a029c2ae8217001a18cc3ab879f040e267c7a742078c661e4c0bc929125ba2e1c7a840a7806201d601e801b174100c63198075040e2d5c01884450d9e3ea4801859303c2029a018c20716ae10b4506846500ea00c431986cf04a50f3e15d84f10f59094e7fc8885014d081e01e8b4f00eb01d410b800d16ae10b43c987b7009604d497c88290aaa23dc0984075807a01d2068c10722b901d6006821725f2203c4148aa925ba010c82b8b8720a9010e00692f91052206c10b871b047e135c4f9820703b601d456840318d9e00c40218b57088a0344077cb57141a121412984ad07f60efa068cffb1302003434f4043807a18cc077859101a2010c0068fd681df00f48ab40d19f4a415c10b80ef00f24152018c6cf079e181c018872523fd00c600a8b57085a28342568555145a132c01881130b0e0342018c4ad0b9617340184607807a455401e91570b223f5c00a82170c0e207482b4607802a3b7a1e7c6cf079d0f4611f8790879f00f41e78a0d08ca007c7b890711ff6077c042823f07a230bc03443cf803e455a021cedf1fad00f63678037007a010c30380ab079e183c8c64607806e464c021803d1fca3d5401b86330006041c8ca83eb0a371f6400b9102895f0f8c3cc89de81c30f9407f403d81c200f401b8633079e) (ReplayFast.packedGroup 6 0x254c839403f806200fc03e81450222062429e8ebd211a07840f481cd20fd07a63158459266a02220e6c02b0692132c17a92b50a1217920c4c03100fa04120a2c075125901f603e81450311065e367921a83134be4414881b130a08fc605818d245505160c4814483272f645154189a5f220a44c2879f10fe2cf411f818d170e48c20a2c03125f220a44c2921d164e2e1c93a407d80e63af424e40438de6496201fc04300fa00fc84b8f270d8e3ec201fc07d008600c40a28189032600fc7ff86b7203d00fe0cb8433007e3e6435b8f74832f3bfc9354193a4ee2e349ae927c83133b7c78b8683170e408a0a2d01324c200c492b8433007e3e3203ec04300fa05120b6c6cf20f1051697c8829028a3ea44ab8fb2828b4be440786cf0e9104fe7958193213d01f602180310f3e21fc03e813f028a05b459e935d20521adc802416d82124d7480e4145a5f2203c0a2935d16121e7c43f8b3d02931b3c918414582124d7493a814524e504fe97c8829027e1afc03c862f2056255c802413f8f3e21fc59e868302731b3c7b9407d808600c403e81391ff61adc80a4139a5f2203c09c8b09169904e692d814524b101f65c3813900fa406209cc79f10fe2cf43418f8a80fb49745849268808701f40218ebd027104f60de81df0c0504e6809920f00021f3c01584cb09ca33e4874407d806201f409c8ebd1f5904e63cf887f1d7a404459e933d203101f675e892d008600c475e807c82132e343418f9480fb1e5c3f5807d0a7a0444015834909ca0bd49708ba880fb01cc92c8b8d267a4972039c62b020d010e018804300e601f4804923f2106492c219803f1f0501f603e8fab133a402a03ec07d21022c24843407d80fa2c242c5407da5f220a44c2924280e7010c03992390c5601e492486b7240501ce0218ebd0de1010e021803100e6042475e81391f6236cc80d8db720424be421787970f3e203c5168a25261621fc26583dd0a16105c20a85370a6211942348473107a408c37285f700fa007c1ed82911f9e13a45aa80c6827300c409c8faf0e3a3eca09cc79f10fe13045868b3d26ba40aa084c073021210c409c813d0d7e425c10e8423000104f62188604827310c4398410980e6010c01880010f6a042475e8532823b1a0c90f4109843a2a4455992a3099604d429640a19d7a425a039c07301423f147ff8295196e3c5a050c0310f3e21fc00087b525f2231438d80a1086228b4512850b02122254950821d1566105c98e849b0b1e385c2a1813f027a0e42084c031014210c451684cb00021ed40848217253d042601590f6814348642b690ec80e700c43cf887f008601cc0508ddd021234ec39641098d9e4cf480240a189820284082c6cf20e5028600087cf25f220a4050898521de1c2490e40a182220d2417a87e90d9e434203ac62b00f101ce018853d098214f400092b10f9e13140278a911d7a43bc67c876a8087010c018879f10fe01d403990131ebe495a03eccb702120fd2039c7970fd604743cf887f25be0004958811100fa40446d78fad161a405c1a4802b05ea132c5988121023e013c25184c902da15cc039407d8f3e21fc7af8b5280eb00c43cf887f015201d4809908b24ae10c429b8531145a289428584cb1da23b5401584d324c24e5c51a889480eb14f45a9407389421414039404380621e7c43f80010f9e010c03a8295254601f4367901280fb4b5c10e84cb099a00ac9304075a1ce43a47e18b0d086243ac1ac8138808748347fd803da41e433c01bc431099a04e2018c0370062028401e807d0e6e46f40829149141a02ec5b08465002e47048df910b0d4e1f8a01ec0a1006e00c482f823f0e6e46f4082914916ae2d8422391bf2342010c8d580750079010e2c880432381041601880370e6e46f403e933d23822c9c411928708f63d72050c031006e1cdc8de8fed1eba000c050863300364be48d5881b1156041423d8465234247046858148820b003c25740a1806200dc7f6905f047e02847ae8003010a1cdc8de83eb03ca09c2053c00f0e95028601b803120be08fc7f681bd2356164412b807d0e0646f47ae81fd000602140f28959031a02845ab914880fb00dc018919280eb19a41ee83e31bf64682021c66d1eb9010600188aa807b4cf48e04037806200f401b8a0d16ae02ec2328487085a01042238b610e6e010c926924b0d424922021c01500ea497c931926103c21aba020c0370aaa283401e8465017600c40208737031207fc0219023203e1a848104043806200dc2aa8a0d0e6e00f405d8041031207fc24186c1046216fc02181bd03fa0034506848916ae0db42aa842d090602ec053802500fa01ec0388285026604b40cf8135020a012c06387b711850626804924d01264922053c56d0eb1010601b8a0d16ae10b401e848708ca02ec0188737008201d6442893b1f310106809925f0126498a01bc043007a00dc018807522ca01040538fde8083003410f917706ea37542a7843d06da15b435b90ab22e6009402040a78c1e02aa03ac03d006e00c4319801b22da065c7a64043807a00c40218b570176489c12080a72406111c03a40a7941a2d5c243920f085a11943198885085101d64128ffe808700dc018915a807b010c01b80310c66073401e9053141a2d5c5b08465085a111c84b90830432005403a908b17c6041c84a4075802a))) (q (ReplayFast.packedGroup 6 0xc41ef92f9103620a415b81a50e990afe00d920e856f414459381df1ee906d623781b520a106fe1f28398834b4be441f8829031a14744a981bf034a0a3a10fc6b303fb18ac015875309962a4c32e416b8d9e05aa0c9c76d0e22064a0b5c03107be00fc0b580071ee614f400d8f71002e3cf427892bb170e3dea0b5c03107be05ac3cf887f043e07f4142cb871ef617bc70186972461087e10f933d243d087e97c882904824c1467a82f5069248720b5c03f170e0524347801b2429052600d8f708233006c90641098bda0d3a022c6c50f29010e3cf93071122219c26483c5094500fe0218007007e0a14793403f8086001c018803f07be05ac1428045029204640848f928233004408c90ec83831bb40ca4149801a046480d4045850a05ac0228043000e08fc0ca8f991816205c94889851f1a3e6c3158148832b001c309407d800e003478b40458086001c022803100fa06543678f93023308fc0f88118832b01f40218011002a00c401f83df050a06548708109247d06560068015201101f6021800700220034018803f07be0a140b58f8d0be228ac63c801f1e723c5c2bf84db08a2039403e811482d70a14021809b800e00547c1407d8aa60d2a021c0450086087c03e8043008a00c4367908f0f1e1b3c2f7933d0d72426203ec043008a0a1415b4043808a00c401f871b00860654367807c8087011401881c100861b3c11f92f9103620a460589851d7a49da021c23f25f2206c6058043013605aa0e0c0310d9e0afc11f92f9130e4c1440d8219038232dc75e8f9a857f2e5c4c3809b043217bc99e8e0324d1026e97c8829130a026a0a3c56d0d9e1e7c97c800110fe219c40787b5028d0ade845801f208623fc79342938ea639fa144c9d32061065611f84710d9e182468682b7260e0f440ca8638850b1b3c0224235847e4c141468d0c8383069414381c0828f085c2188f5f25d6012c0278c7d0ac60a4c0a3850b112e134a0f4c6cf21e9051611a8132808b01140038f21006201141d2800700223ccc7b981e91eee07842c985c31ef104260a6823f08e2042429581451135094e99e8f7a83d3059409f8f7082cb139463c4145825a0bd42e040ef89e2224a05ec4510aa60092022c031008a02f4077907320f241dc0f0836b043241ec0d685e5101e202c17a92bf2522082c11c811d8c5e17d43b687bf01ed03be02280bd25f2051205ec045017a03bc83a907704a62d2c0f4907081ff3c2c51b8e4281df1bcc05e8045047e03bc3b6862b16961d4c1a892110e7614ac2388c0881df18dc04d922c817b01140188164808b2e1c0398031008a0f0c6d580ef133a02f4918404580e60114077d07b20f2090410c8b7910424b4c4658f20808b011403981bd0e0207e407f84d70a92077c7bc4045806241cc08e803101de01142e8921c808b17b410c8045055e1db466640ef81de487a138cbeb06290476018811d20e5071e12081c6823b00c408e920d1c2a487a08ec0310cce0472129c5e320f508c699e8f9c843f1adc3679094843b4cf49134207a67a48520ffc6cf211d05960b2907283fb11bc6a541dd88e610520edc3e5186907360038176836b4bb4464417783be147208ec11d1ee505b6317876d0bea05dc057416ba67a499a0b2c78f250e073204dc473017900fe01f800701363c9c367809b007e001c79041498bd60f5c086413f88e21bb204dc09b007e001c0088015027e3ce47c1823f060e0b641078f4110464a1c60584031f3104fe04d803f000e3dd208cc81b10520acc0d3820a813700fc04d81190a7a0426238823f021104663678031007e001c7b9410991aa10640d38877250e0aca04dd33d013504163679200813700fc0038031020a042404d86f71d7a04fc7d0410996a63af408c8108820b001c01885ef0292026c0828e031f4505260038015037a3e040fc8b52827f07842c981488233164c0f0819681371b3c04d4109800e3e5a082c007002a261441492bf0c9a10b47c88a2b1f0d026e29e8007001a2cf412384731a5621dc0b2816b25de4a1c3e2806917fa4b6c33a84ab03ba076c04d82bf0f8500fe018803f020a042484790750f1e1e4c9488119213217d434681e1212a17d44ab834f212d04663c792870f3e21c46f18de708de1af49428bcd260e14141ee84a10a6e14c427989671a260b6c84a4109807e00c4082807d08e208fc98383d102324c1203ec07d0f1e17bc09f926f036a0b6c3464105807e00c4084810502da07a63c786cf0ca641dc0f4907a82db04143cf887f1a9611bc3678b8720f5042601f816d15ee04220fdd20903d24812084c78f00620424367921b243e07a60f0873e839b2d7490d416d806200fc57b816c836b0f745e6889f08ca13a419c86171a3105b63c785ef0e2204fc0b6876d032734640c4c6fd09d219ea0b6c6cf243d04fe2f792f911a21e3c23c82471a1e1f7c5e482af09d21a9433b8704814311e4123869280f3130c251403f80f200fc845813f212a078483a83070bca0864050413f80ea425c10c8c8d1e4d01e601f8079027d051611f881b10520ee209fc23f031a06d203cc03f00f208fc0c686f3244501f6379926a80f318ac03c823f031a483a01fc07d007e04fc0b692f9101e20a410c8957068e06b209fc03f00fa00c40a2892d03261cac5c3860525f210bc40d813e828b424c10c92f91052) (q (ReplayFast.packedGroup 6 0x12261469304890f1b3481244858d9a1b3c92744838d9a47ea23ec6cf23bd11a60098352887b077495f836e8233046401f91bc8877190c91744298d4e129a211d33d2049107e00f9136882716ac4dc440584320232200c00f080105a610881688807003c834440188624b0c7af43f9a22a1b3489543f580122eda1f7c2a101b10f6e1868b2287b30c1c5bf43d786122dfa1d1d1330d9a44621ccc3a307310f461fc85b88723080c1e8438387220e0a1e8d0e3000a3e1a1e7d1a700123d821e2c3c5000a002c78943c59e66000c7df43b981aa3ccc00390ae81ab004406a43b79f7a000c79843ad88e610121d5c2031ede001486643a5a352001c7c4433b867600540048f5486770cec8c6437593c20dd21d1c00500163c3a1cccf2d00063eda1c8c009001e3c4a1c1cf6f00063fe21baca4f23050dbe40d882918a50dae0dc906d03750d561a780c886a7261c4d384d6869f06e45e781ba868f0a840dc434188e62e0a16cca510f250afe2658291016d0ad62178b8080932254219832b00ca012209ec1a302790a6e007859c82370e2c08d41f9804207e2147c585068108f62bb8788843b11146ed42158a1e140a109c62b1c7d08160048d7c807f068c01f40898c5602220fdc009094906a63cf886709860eca0b9c3e3029310c41d6403583ca0fcc53080351629046601f8119267a47048c981490036417c0938473048e00fc590881b074601a40138f5c8293046401f9193267a47045d78127803e442a090cf5d00063fb208fc1e5024d046601f91ab267a470401f86611eb903560028f54808741446028a20807f00fc08f80d50086001c7cc403f823e001c008800d002a035401f81191e7205240668f831e2e03160a684e5021a032406282a52691046601883df023e001c08c80d5007e04840a4c0171e81048615d8967102e206494892d112a606a4147411f8242010c06a811f25f21e3c40d813d20a21cfc93c4121807e047c06a80430036497a08fc6b70233010c06a92230062486408c8f750cc2087208cc0d5057e00fa084c62b0a5d03563678347008600fc01880d5000e3dcc08c84f11eee078408482528233001c0a440d581aa0d1c01f878f252604642f183b7147e086408f84f1138a1f641ee812119d23de2090d0030412401208fc01b2426082490a4119868e00c401f804302321e4c43c878f25264be4414880f0036484427887d9250a0f74916811f200233a47bb922b03be325208fc21705b2209208cc05f1d463a9c08c921a81ab0e940b9804306aa178c3c78a3f043203549049207169607ec8ff40d5868e4be440d8bff056a07849538291147e2d24102823d0432085410982110f1e4a4c1db85e3007e00c457280d507be047c14d8121029a31cc1a78c670672137421d429b8f1e4a4c5728b8f0291048614d8e0b1c0e209a08fcffb20062d2c80240d58f2e1fac29e8121023e03541a984cd11060a6a1aac347008600fc902878f2526006c90884f111b63dda0b9c347008600fc02f803124023a8c753921b002a04661db811902e63dca1a3c347007e0d541b580171e7a198499e912086db005c88a436b8086447400b803e86ab00fc018834d802e44621a5c4650dd101e603c83ca868f00fc00d803f002e445a142c86f257e087e2378bc711420f220b5c71107ba10043e586e2828f38bc53b81708213090423785da808700fc0b580430212051c14286cf043d0a1600b801b075206f43678f41050a003478b814d0c960ce427f810709220a9467942858c12090411841bfa67a3d120a3c109007e051c0df821f800e077c689886b0482005c5c39138837f3ce400892f9101e25c42f78e031f35051e3678109807e010c01881470036042490c920f0e9a11bc3764109807e00c4084800702923dcc2f7933d1c063dec34a8f78828f051c00880071e65051e0848f75191a21ac10c8241244a11f491341098212051c3298284828f00fc00d8149191a08640399212821300fc018871b02323dcc083821f1a9d010e0218015000e107c1d2804382d600c4021810902ee107c0888199037e0f0c36781471e2e14740ec8e2f069a147c2938764837f1b3c1a341998d9e3e4a084c10900623dbc9008c8d06de32343cf886b042221fc11c82410a024822084c03f0062066415f8f75243204240df92248213077c0da8109244d06660cc834b07ca000444f84c3256219f21a5c03f069632341a7c2190036484a1a5c62b196e0004646829125620844283421f83be08644658a291012090439f921e83330d2c0cc879f0ca616d47bd81091ef106667b880750a923de2021c16b0222010c0cc821f21c20d547c1421f80620d3c0bb8f931aea3ce414a92a3075608647ce821f1f350d3e0188177069d0d5614a8cb6869f3e4c1a3cf8d0be2380c2a48f9a8333010c90183471eea0f940cc43479eea323410c922500ea483a021c6cf00863dbc0ef92f9103641440edcb872411010e1a380430d9e00c486881db069700c47b94347868e1b3c01f801b219e13347b88c8d14ae28b4108833124250d1e367803f0062046216cc23905b2083219cc553030a04b218ac4cb18e1010e367879f0ca616d4021871e85b715fc27342d985ea047215bc4310f3e28b443f81a5898a3d7a021c4cd0826010a0b5c1a502d600c41ef803f000e3dd400b8f4117762e1c7ce41a582d6) (ReplayFast.packedGroup 6 0x848c744a788ca2bac5be449d84ba0084838849d0be6129c284ce032425129e7b8800704324cf45a29214893b008412e85d100420974269920d242241c410c837b269e485212ec0210a12008432b802104ba1b3c2f98e031f1a49844ff821910522e1c501926286ff007493183ad225909769a786490d9e1274269802106fe184c12e8f8d0c0627fc3cf8793005620a443f84ef0996129c91e880d24cd097630983df1f1a1e7c1ec89ed10ce48f493382190df209721bfc10906fd192636784d30042495a301c9ff0f3e1e4c43f882909de129c934884f24cd10a61228428893b1b3c01090130d9e00849a7849d24c50dfe92f926324c2180c1bf452398ce148c0614643810a314230dc44516ad185e218842f1fdd01267f380492349184e00a80071efd09d613a8f5a8c0f1b3c87646058d9e3ce2301cb63211517de2aa8a0d025a16c408945e38d9e3d32097d2231eea04bc90745db854a42ea2ecc2190c9117469bb921280c318ac015875300c20fea2e0cd91190e2f1a2b4cd711aea20ba26dc42f064906c601584dd09c6136c0aa41af8362085c80f81af1e2d087610e8569063116e631693748b5f020c8e042618bfa09822d6d271007648a22d5c4370649167629791928adb4a042b6927a8b2f10c4192459581aa46aa2c7c1850aad162e18b83350d01161e3678d0481af03c406b8a228b0b1b3488d457da1f649fc4eb922881b713c406d45738d9e2f5a2b6cf9f12be49fa2aec54f241e1b34932454f8d9e2d1a231c5ad08c6109a29ac3eb12bd14c655d911a8107199c2ae8535077214c428190591eaa09143cf878f0f2621fc9779291140608442a7847303ba141c034842d01063f922a7d1910c6600c49a191808a6b14c428185350a9d159e0f284d68a6b17fc17e85348abb006c298454f8d9e14bc01891868a6b1b3c297453181aa14b2297c03b23690bb64768dfd05da1d7a296d18f0a131b3c8d544078a421bea1c3c4510bcd09d60018fea81ab035413a91a723820f3c7b081a987ca06a444f42cf880e388a13ac2750a6207ec4a4427581aa09d42848387059e46d47ad855d22110b3e1678f5d0af645241f283ed20be00648c380311836470a167c54f059e0024297450984ea0354284919f1eb600241f283ed002e4172284c0170a1214b428482cf0012007429745099eae416c8a2918d048a11e41ec83071646208c94992ef0a1114be3c992910d9e450c8c080310c86466a13ac53501aa14bc13a452d9eba417c2bd852c8abb00244704275870e157413a9193230e00c44e042758d9e09d22b1ca0d16ae1194216893a8abb042c2a791931eba0f945e68465141a13122a7c10b059e0f943ec86cf220514ce23c82450a0d14be00b801d0a6614bc01887a68a5f0354298854f08ca14ba299c0d5141a14c4299852f0a9f15ec29bc6cf067514ce23c84c520b114c606a83868a5f223c7b18f1f07ae3d52296c3e507d9147601884c48a0732ec4e340fb8a7a16ba06ac0d501f512be9488879094d03562819193095e140c23780d50dda42ba06ac0d50ca512be28184af2321142e15e806d1d9114261e4802900d1087e3cf887110fe087a283c003010a1e32281c4af0d9e46d42378f5d0dda42dc00284ff979a228431c40fb81f6466227ccad300064bea26dc4970a9e3362264c003113912be26484af09a6131636684c4899312bc264919b09a718cc9ba44c98d96464a257c7a7082209d401884af098b1b3c8e144c387d615c2257c4110d9a09d2255c24102ed115e23c90a2887f139497343f187d6165c1e4427584ea46421f6c479179909d68c080311962464a0bbc9dd10520caa0aac62d092e10fc21340838106016209bc45702a9049e367803a817b0d6c93f403b82ee049c0bb8f5d00763fb400180bd175e1b348e0933d238502f60bb8021230d00ee0bb8f5d0042461c00f910b0076001436691c307e2046201dc1770042461c09b82752342007c88582bb216e006c82f85950076470c17a8119113628ac05e8c7884eb05dc7ae80390042461c2bd878f0f621e7c45f928710ce00d48de8275237e0fb425743f1975e1b348e08b8723850fb62b38073238509d60bb8f5d0af61e7c433887f1cee39ec09b8111085e2a7468b88eb082e0fc41f6801b0ac6163c417905f10a2159c2a24177898600840bb82750956001c28c86b703f2407a13acff704ea3dac00382170f2615b494890c5041a0c242e191fa84eb47dc7b58433163229220bbc0210956001c0bb8021098604dc25589ff101e131467483fd23ea09d45b590c4898b008425589ff1052001c8fb8219041a0a2c95144c38042130c25580070d9a05dc75e91fa84eb053400d801f04ea32dc646829104224d4c1cd8ecc84eb001c00092d30f264a44277879f10fe292425391f90c5209d4108820d119a0c248fa8b8723f509d600d8c73057a10b413a840b0c7211946c644c3804212ac003817723be47dc2a4842f043224ac8fa44ab8d9a12aa260c00713fe2afa253cd3b08e609147568b22826f10441f08021094e04dc8c344af8036417a09bc01f0036442c09b905e894f008420883e1060e1b34255800702ee47ec2fd8e0323ee129c2a481f923bd12ae7b5803f1f3d129e00391f709f247d2252c6cb245d128e36590da893b085c0068b4489371b2c83e435585560d52248c2352129))))) (q (q (q (ReplayFast.packedGroup 6 0x4fe3678486821f13bc25740b58ea61ab204dc471260e131c70f406b8136001c160809b00d602d419d83b90872007406240b5816a19dc04d40b584ba02d4238809b0d9e070205ac09b000e023400384d30331026e04d80b520ea04fc04d80b520ea043c05a809b20f6194c12e410f813602d40879072827f4d3c47a410f813602d483a806b11ea09745068465039e007481e40b5816a097408784710136223c2388f75039e01e205ac10f016a026c901825d08e20074097c1cf222903a664c9226816b097404d810f016a18649bb8157244e1a1c91440b584ba043c238809b00d60f0c074934f03ce04fc0ed90d3244a48a41be82191ffe007409782ed0b0a132c51180f1260e2ca43e8852b05ea2ccc05a41db88e21b2c0e7801d2245055e3298c9881d3097404d810f03b6055c2388653039e03a20edcf750ca63dea087c09b021e18dc2fe93751bde353c3659218821f026c12e810f03b637d40d741db83ce055c64c86cb03b648ca0f3c6031ee906be65f921882af48940ed9226821f026c12e934f0e3617f49ba82fd1a9e3dcc0ed921e81d30074890409b81d2026c12e810f0cae1b3c84185fd02ae426460086cf09b6425a0abc6cf03f6420a087c0e90136097424e934f0d9e42649bb846f212e1bb410c82888213076433840e9813607fc04d825d0d9e3c9c480934f26ee397484c90970a6a4252068c3eb2481026e12e806b01d203443678471022218e404d930681a3097403580e90e361b3c23881110c724c1c216852b01f603442388639260e15943cf88711c3e02642c685050942151442885691192130410c924a81a311c431c842d260e14ac07d87930e364d3c44380d121f2294487b40d188e218e4983856500021f3c97c880f052a25c4574927d1f363bcc06840fb9e16390c17a8bb881d3097403580e90d9e1e7c97c880f01f606bc08485b91a09042608481570c621b34242810f1f3d055e940864b24f903ee9bb886701f648fc9368f9302ae08644b8867d20364a8c18a90ec81f7231c72e8555141a2d5c3198465085a193c93b82190bb226c459440e984ba1b3c07480fb035e18644fa41af8f1e4bbc23c824516fe0f5c5e6806905163e7c01792a681f71b3c07492f9105203ec5eb84d5021349b4325927081f709141eb8b7924fd03a697c880f269e03a42e18e030be604243098295035d03a640780e924de3e7493e8e5d11ba49e2074c829048a2de4269926c81a31e3c9499285013216341f483e714dd026e2b286cd1c3e02647cf8efb1dee16341f484a114dd02363678cfe80d7097404d806b06760ee421c80071e423d242728f7525ce3dcc07d8079803a3cf2035c09b00d6412c12e82611e9201e48aa879f10e2110c8b0863101a101e67a4904b00f2023426a9160811b2dfc0ed826880f339741b48fd701d24572035c09b04ba01ac03c907320ea229497c907b105217e49a78c0120fa101483c4079813601ac83a84d3093501ae12e809b00f24be441481e708422c0c7b9922100d602342fe921f0432300413841e7a69e079c90f8af7244d079e97c8829048a2dfc5bc82f5069209c203cc09b04ba4be4414807909a617f46f781e7068748cc365922483cf08640ed808d1bea48d203cd2f910521e7c43388711eea079c7b780791eee3974301407987860c7c03c41e783ce280c0468f7b269e3df2138d21d15ee48920edc2191406056c0ed8821005e3302134c9610c29079e10c89611ef1076e23c824508aa280a035c78f25de4be4468882908f209141f683db1406115c4558b790cf201ac138826881a31e7c4cf80d0832b482c0ed9204821f0f9443888671192331c63e40e987d6043a04dc0e9000e065404d8656832b03a400385e2813703a412e809b0cee19b40ca863d0d15065600381e708e2057c183821912ae47cc414842d257e0f046a584e50329079e003819882bf1b3c7cd409b802a134c04d815f088e4b9c6fd8cc309ca137c056c0ad068633520afc007001a19ea04dc09b0d960e92074c0e90cc203a412e849d0f264a444ab879f10ce195c0af87932522255c3679097210618ac9a7934d13da04241ab415f8cfa132c01586cf212d03a612e80e904c24be44148957060e0f643cf887f02be079c10784710c9a2bdc4f6823924fe3e7c94082110a0222ac93d41e7a5f220a44ab83d90d9e49bc104926c82bf4be4414895707b2057c238863915ee27b421682111c864d3c93e415f87b21b3c9a7926e821f079c32140e984ba03a40af86cf1e9a45943cf8871088645dc318899f021d110e23c88c882bf03a412e879f25f220a436783d912ae37d493e862d0d1903a64b080e90bc61b3c8ba8219109e2ca48b98e5d0bc103a600e89610afa043427292e70782110c074934907260a940af80c88afb4be441486cf07b2255c93e934f0d9a15f22f4c78f25de1e7c4698479048a2dfc0e78679122a01aa045c5e901151a36926899f020e49e2345c6cf03291a0e36792788d031b3c7ce467b8d9a3c6a33bc6cf013519b6367807c8cc31b3c82946578d9e3c9a327c8ab133e3e0a326c4710f35184e87c8f3921ea11e445544d58bf2135212ec25d0042184c1ff437d912a1eec1be464b86122b9a324c6cd0a9e4992309c6cd0c26008412e92648c27008412e854e8c071b2c7be45d1a0fa1b2c83a449d8d9e240212ec49d04ba) (q (ReplayFast.packedGroup 6 0x16a49114275824202343669025126a0c94232842d086210dc0498bdb24fd048610186cb0d9e436c7be9007099a0f9413a40ff8dae1bfa07ac0ff0b05008e07a82ab0242008c2fd85eb049e03d415586d1042200b420981bd044a388431482e1103a2f5a127c01b11e9008e07a8023012603d41558121005a104c12789031db207640de82251c420b8400b85311a26483c149820917ad093e07a854f0d9e1b2c15580f5037a08947be8e2107ca0524803402381ea0aac09081bd1bea008c6318bd6804723d400b802300e20892119c47909c108961558ed90da2305c112834480471b4476c82ab061e37bc4d483330c5a17ec1a2832309c61b74011849705f2109a112c323049d02c631485f50eea162434d84b1083602c436e41f3829a3d0c44d4173854e282207fce5126a503d607f817318c60aac76c86d1267a048407a907a82e703fc3678c6305563b64368933d0242426407ac1b101ea0ccc05540f584f218cc2f582331d2a16f4288853e80e303d45f280711b8903fe63180ff055605cc9ae801b024241ea0b9cc6301fe05cc10340ff98c61b3c11281f30da208441558173005a0d1c1ab935d24c203fc14443578d9e498c00d812121310d1e63186cf02e63af499e9262861f09e41198e9507262f7a112c173005a48e49ae8c63249907ce0b981f3241a4d7471d41f382e61b3c92b935d18c649ba0b9c1730da23b6411581d9061e08941a381f318c6205411c816d244e48c4916842f0d6107ce90d921d07c607cc021921e868f1b440168815047209040b69208844b0c3c76c81d902e61b4411586cf068e08946318815047205b4367927d24f210bc5c08f9c844b49b4935822507c6010a1a3c6d1005a205411c824102da493218ac36f08de3a72112d26b03e649ba0b9c30f0da23b6410881d9062a0894133817303e61cfc911921b2002218443b800f086206941da4173a43e489c91681732009089618a8ed903b21b44108802d04ce089218aced903b20c3c367831518c60d1c36781f30e7e407c007878e868f49bc93c862520450c5676c81d90da208440168267059d0c3e01683c301fd0a4e237836f052621bc95f8431079a10642638ffe8527188c1b740ff85560a4c07f4035801200d2184c0d9033e0c160c18ec8824306e409081ba85c3003c0048f1684cb0f1c0db40f584ca2f946e28dc901e90b3e99e924c851310bc14484a7141d07ce1f185f50eda07cc15793310c761bf20f9c1c503e6204c274884106090a2611c816d815e05b453d42818a56281a13acdff0d51097600480e081ff3b640fa82ab01fe17bc63b871104ba137468c853f0eda036437e82c7061e42941fb425d8bde31dc38884dd0a7e03643b8818b0dfa05bc16741afa5ea1e84629402d805a00fc0d7825d052e14b2091c23f06de11cc09142618482351212ec02d007e09840d7c1bd05d106b622880ea82cb08841e3819f02fe3b220a1c281040102fe3b280bf18cd04f63658c990d9e0c6447a854f0cd248ba049c587035d01f689084f1242900b60a5802d0776050c016807d070a082409e863d003605943669227012606ba0b2d2291596409209ec63d021a221c1ee842d027a26bc3668688827b16b493892650f0e426a049c461241d01f60a1802d070a01f431e8c990d961b3c8038093245d01f6104802d85120e1403e8143027a13940868887096a1034292859f04321b6c3708291005904f61c282e080fb01f42c8801b02ca050c21f810d07ba06b42df813d0ada238c2cd41ad837a1b3c0f3831911ea24dc2c9407d82ca050c13a83150b5a16fc09e807d04ba06b42f2880f10160c2495f9291109648647ff83418e46376218cc6cb0d9e48ca13ac16502860c5412e8219027a16b413a83e1061a1794366800703cd0976936825d24490c560b282e182861b2c36781e72466213c9174285850a0dba160c44f0bcd0a56237908e8297139436888870556052a10ec465065d050e0a1821d052a0a5c36582090b2908760a191c9052e08748d942978036012214ac6cb237d050e0de86370286140a147d2111ee211ec90a4289837a050e144814285170abc2fa81e507d60b844e241438da23b64123827902850a26272810d1db2221c155861d051e1b7a090c211130501f603e812084e3000c32141378bae04da134c62b1b35049e0d1812684bb068c01d424785560a5a0fbc0d523610776035918681ff07dc1a3406b803201aa024c04920be23cc024c269009246ac035918701fe00c42ce40ff938e0126035879d04d223bc14480490106313a024ccbb051201ac12e80ff0a6e00c46138247006211cc6ca83df25f21e3c3c993071052234497787b710f214ac33c834103ba1d840b183511e12012207fc0312376469c1e78f61047e4be43c9879f260a261c40d88c510f2219c17a8211162a03fc8e2835b238d09760188887021a10b41fe8c4f04ba077443b928704e22ff212ec10d07fa091c08683dd1eb646dc1b18571103646e431e825c84e31b3c1384289a6ba32ea13ac01f018909c649b8f548093185c02441db83b61062134c06b04d2461c4e380d5006246d45c3811884d332ec130d33d01a9097613a92f8843b082406a41fb8a420c020edcf4b10ed073e2d3818e83830c6425d821c80d701ac0e79193038232c20e7c06b098a070612e806b269e03520abc4a321a5) (ReplayFast.packedGroup 6 0x19241214293882611a424e428985120a4a137c02f048609bc04680050d9a25dc97c886706de098c1f2893511d611943678bd724fe0cbc16b80e284c72954367841305a20e1c2f78711182e0bb414882a909960fec05b826305ba0b1c29842ad86a61272137c243011a001497c836f0d9e26bc1378bd68487090c1ff42a7800a0d4a121c243054e00bc009879f25f221fc1b782ad01c608ac0ec8d830472140407442ad80261e7c43382ad07ca23ac1a142ad9ef2233c7ba4243854e00bc009803d06a602e683a9077171e3c8201ec013007206f401e879f0f2e3884071822b10ce1f441488a5b04fe289c02c8135085a02e43d284cd244500f6000824325f2206c3cf88bf10ce00f41f2803511d648aa01ecf79007a3dda153c2a7082600bc15682b1057f0d4c2e842b1802e0b440f382bf0d960ac489142bf85a2446c158c2ed057e305a153c2a708250a4e2388292854f0ab410f82b1191e0a9a158c1e704de0a2a156c00503cd0a9e1429226851307c41444293855a269c507428f8d9e05c2146c2531ef90a2e2529222851320a445e89a1139509e60028e27162d09be0f2879f17f221c445f828a84cf1e7c43380f9144a220492f423d840608f47c0424f804609245db423d8406001486f423ba1da00147c941e39586498a0b8c1e302e23ce2118c1bb03720dac1788c0c80e301c46e280e317ca006c6a4421b804606bc1c8417183c6002c78b41698fa21ec40b44149869e0cfc6c38d8b078104961208674818300147bf40a7824a020203ac35909f500f621787a4806f4cf487c402f805e00dc01183c503ce4be41b78252806f00bc04686cf00463ce478b800b25f20dbc118402f806e008c1e28353005e00f4025c35325f20dbc9ae801b20f500f613a879f25f221fc463882906de093c03a402f804600dc1e2802f007a012c1a992f906de4cf4913921520f64014053922d099201fe00b807c809700dc01183c5004609d43cf800125f221fc46387b510520dbc03a86cb1932436c6fa8209244248cc10d84f908660e7c02582f5082e01fc09a852b026101d691492271bea08240498341244900f601e91ff08264cf403a403d80460f147fc92f9219a42a44219287252606f41b79209082618bc2fa873f07e207649028171037206dc38886b3018100de01b80230d9e078c367835302924cf436792f906de006c84c4037806e1b3c011803d267a05dc0f1c00500063f120d5c1e507d6010a0bbc6cf06a6008c00092f904860dbc931909921f2029c93c8b170243005c89c40a7820e18ac0b5403d8d9a008c01e81210d9a1b3c0539280824300140018fc8807b37d436686cf204a000c97c881b00021ed43cf88c710fe199c36686cf24ca49c48128ef721f6082401e927e806f1b3c0178023006e26e480490e126ba3af492684ab249500de0118255005e00dc6fa8120806f008c12a802f006e048201ec21b09f205dc14682ff05ee08ec0d5803c82431b3c053924c806f095497c881b0f3e22fc43886cd0d9e00dc090862f170e17d491c83f12491048697c881b00021ed43cf88c7248e495480790e51d963b1c21988a7043613e40bb812100960c9c1bb82ff04762e1201bc48500561d4c01b41c7a67a43c20e2d33d226106a61a9907a80eb008c0de90cd1ff248248548241250e14e40bb920500ea481a0d2c3fd04dd05ee23985068183056406085c882d717bc0b5826e807b00f4090c2b103c6071201ec433112a012c23393210c8e1df45c28376806f17d4356876d0aee08f420384e6805f008c01b802f007a04847898f331ee23dd412987251d7a09047b98f7915aa233a090c02304061b3c7c6935d1f3a2ebc07dc01f1e8100f601780370046080c07d803d0e4a008c0908fbf1ffe3ff42668a9d1d7a400a090cbf325f221fc41480231d7a4cf4090817b21a216dc90e417b834a13ea090d2250d3e489a01ec0231ff6433c0d48ffb241a008c01e40fb81f61b3c017871b0242108c1fa90228243008c10186cf0bf64cf497c88290242006c130832a81f700bc01b8023040603ec10186330d9e37d408392f924c6497c40d847a81f71b3c80980230d9e495c5f980fb0862219c4638b8106b6497a017c02f02f302340f3402f806e008c10181790aba17ec13a81c7012616446f7802f0d960c642db90da805f2f5c9128241043616040bd802f04cd071e21881c684eb11fc80341c78046071c365895121b5071e011820300360d4c48141a99bea485412090a902ee4a1c90989a9051d05e610186cf0c9208d40a4c01b12050486701927d175e107a07dc79f10fe0ea492b92611ebe00ac29580fb01c315d416d40a7a5f2206c1208489038d00de011820301c200dc05381211e2e3e4c21884fb1bfe277c51284cb118e3e641ee802b09da3e6a090c3e502423f1480d83250f0610bc265802b204104861f28dff064a219c218843707660d6493640a78046038401b83c3040618cc0908f751ae235d478b8f39020e1e7c6fa8f9910e2219c7ce80f307920bec07c80a7175e11ac23a843509e504863198178806f080c367812102920f947898f33006e3dca0a4c8e50d9e43440a48fbe82431b3c1e18203075218cc2f581a91e263ccc6ff84cd0bde219c7bb831f076503860118203024209d47ff8f7501c2165c90c40e187ca37d491382410b02489431689a901c2))) (q (ReplayFast.packedGroup 6 0xbc01482211bea01c40de82310546296c1e3804b007a10240f3891d002e022c911921101471f3488e408b83ca00a40178071004619644f380f1223e010c890404b8116111c9738dfb0c1e137c36b840d092e03f40d6809f1986029c212403d805200bc03892071ede47fc90481ab240900e61a883651e1500de011807e806b2edc0744029804600d401b8029006a008c01e80390be2380c03f803d005200e42f88e03005e05dc01182d1006a433479983ab21a6436c29d83f5260e087486c403d805200bc115802305a200e40bb803d00560504721403d807a008c01a807e807b008c01a8029005e08ac01c817701c6076416890cf219a3ccc0da83e521b213dc1a5832e807300a401781bd004600d408f807f004600d40de802f0052047c0ab4029804600d401480378c0e4342014c029007200d401b80230d9e092400d8235206100de01b802f007200d4367802321d21b343678177004643ec38885ef0ee2028c07e86fd02d60d7c43b811c806f00e401a8037004600f201bc0390d9e008c01a802921c243d42178b811e7100a601c86cf006a00a401190f6805300bc01b83d1005231e40bb84df009500a601b8039006a008c36786cd21ea3ce487d801b26ba098481890f90ae20d4c0148122814705bc0ec80b880ff1b3c03f4037807200d401186cf0d9a43a487d8285006d01fe36690fa807b1b3c87b4039806a008c86b8039219a10bc86983ab145a1e4c43c865a8073008c01a90d700723ccc00d902d007a43540ab8b87034900f601190d303ca1b2c86d935d21b2135c0918029008500e601a8023219e0a1486c85f5265a055a01ac03d0072006c01a807f06a607fa03fc035000a0662025c1a50e221dd4072838e807300f401a8039003641ca01cc035054e3dca01ac039005e00f401a804b0d9e038c0ec822b00460b44124801b0f1e1e4c9438879038608e42808260809700d40178177004600e4168803d0be2380c1d5804b00360d4c24d404ba4063dd41a983f520ea489c246832e807300d40178039007a012c9ae807f000a4be4367801b06a60dbc84c407fa6ba05dc01186cf1f3a069403f8241049213f4304835300363c72025c02f007200d40518013011a25dc43388c70095028e131808c80971b3c36680bc807300bc01a803d004600e41d5804b0c0225dc97c80a30e364d7407d801b07ea06a207dc36f0329028e463886708260d4c1ad801b20f1012e01183ab06a6028a01cc03d07a200f401a8039145610b463c84df12ee21fc20a846501ca0e7201cca2b085a006c7ba8f210d9610f41464035809606f401a802f023e0a2c0a3808c806b00f400f804b007a06f4017803905a2038c08f81d9006a02340028124806b008c1d581e712ee4be43c78867117e206c3d880350825012e02580fb011e051e00292f90d9e26bc1b7874481f7012c01e80fb000a007c0f281259a264be4367853126ba0dbc89c40fb824a033436780fa824b008c367808d1e823e6c9ae82bb1f3a2ebc1b782410d4e06bc12492bf253627c445f88c711a60bd44d08673082e0a04320404b807a04940a386cb007a012c00d835320f9051e00d835320e904960028f771ef2079c12986a7035e234c09284730147006c790403d807a207c01780a301c6057c0bb814703b20b4401e86cf012648fc7c983e50311057e01780a3007a06f408f8092828f00bc05182d1007a480407181d9028e05dc7b983e50315051e01e802f0146038c0ec82d12402004c26b90732432486c3c5834c814700f440f802f014605dc0af80b903b2051c0b7c7110bde1dc403f81890dfa0f740b78e228317024c0c4c7110bde1dc403f8c930df9028e01e881f007a057c0c480a3007a2b82051c03d01460904367926d09863e4a051c03d02be028a0c4d21d2436487c12084c31ee5057e2fa932d028f00f404940b9828e06da01ec02f017205dc1218023007a0b443158753005608ac33181418afe1e2403fc771031500f603f82b1028200f203fc02f017205dc158803d048601fc2f7871102be1dc43c781890df505de52a83c704ca06ec0fa855a82bf1c442f780230722086c23783150482234c33a83dd0c3d01fe14286cf00fe3e720a1c6cf247211a484540b9856200f405c81418d9e078c7c6411f8c561d4c71080e30456197c151814281f31b3c3a240b9807a00bc12181770172064c97c836f0d021a0c3c787b125f2206c3cf88bf10ce00e40de8b17162a00d48948017028102e60de80b903260d4c3c780f9023e057c28a411f8f3e219c3c7811f1472421439f81d9036e294c132825102d9057e0f2873e81f31e7c0af886701f23e142da8f9881f31b3c7c1842f01f1064e01186cf049102e631780b882ef090c01e933d032600140bb4193850a1a0205cc7531c42038c115865f05461ad4100403d848600f405c8b87242a2b0c7b840b9805e090c01e80b900460eac3cf92f90f1e219c1b7816b24123dec91385b507ca133491883af0c561d4c1158d5c82d717b40c940b985a22e1c1428f7b170e01fe002816a807b00f41218f71000a2edc103403d807a008c03f83ab06a602e4837403d805e01fc01e92051ede09e41b6407f805e090c03f82d1267a0a1483d9231245a08fc144407f84860a14137879f10e20ac47bd9227245a01fc4e242b1a67a090a137c2850e360014146424384de) (q (ReplayFast.packedGroup 6 0xb8c06140b385ea04c4099813502c602cc14380d682df11cc12281da82d709140bd416784d21aec030412b8262073c095413d827a47ba0afd0bf14ae47520abc65d045d054e65e91ee828f051c8f4847323d9051e23c847123e1050e11691de828303548c2413d885e47da092d1df23d60f8c8fa4123a6ee0242050d36b074202840db411d8ca2047479141218d4a0c6a08ec3e507d64212022c3eb008903f60b981f281f7008c01f804881f345b4845926307b2483a068c3e501a103ce8f78023007e46d2074c51f09cd02f600283b681730fac13840ad9212112c13240a7804600c2041c083231102860f683a111f5025e30d91de811b1b3c0174035802a00d201dc03b23dd022e36791ea80971b3c241404388a20452017c04300960054017801b0115012e021803f0826012c016804300460ee4045c03f0122145c0f3404b803600ba021c023052e00ba01ac0091eb100be017804b006900de00782b6806b008c8c7402f805e010c0458035002a00fc01b809109ae1e3c0f08096806f00fc00a808d0c7e4be401b882904320d0c31684f513521ecc21d80e8811b00fc046821104320d0c5f2844d13521194639872121aa09640f3408d807e023407482411452079a046c03f1baa10b474981e6806b010c01f802f002a00d2045c043007e00bc0458275042e023404886651396208c04bc28b0b3217bc05080e8812323d4481408d81160ea401f8275011a18fc32a8825033a0c34120922f0b3203a2046c03f04ea209411c824101d218c42458dd50bea082434e84b708c5022e01f809304ea10c410b8e8d02ce03a414585490e220d0c1808907046d010e017802300920ea48c9833b1eaa0f9428d402f805e010c011808b0091010e011802f0092010c025c03f07fd010e011802f0092010c6fa804a80870234011802f009200fc049847103e2206c4148042811b00bc0118049007e1742021c4ff0566069c4e5402f805e010c045c03f0825010e01f83ff0086022c025c08d007e03a40f38241145208640258153063102369138f7503be02448288fff1026054c9698b768117117c025c03f03ce146413a4043804600b41dc803f006b00d402180930ca603a2021c03f2432489c2309228806b010c01f86cb041248cc10c8034808708249128219006f00fc01acc8d03cd00be011918f01aa464c99a862f197500a606a919c804700d401780370052041c3198df50046080c5db8572806b00bc0148df5006e041c3198023040600d2017c0291bea00dc01780710172041c3198c170366012c02180590909010e0148df5006e00bc03880b9020e18cc60b81b302ee012c1c4802300861212025c02f006e00a40388df5020e02e43198c170366012c0ec802f0052008c02c83ab09ae41ba02cc4471bf60ae402c404b805237d401b802f00e202e40838633182e06cc0bb81d90712008c021920907560cb2021c44725ce183c1c384df00b6125c1fd832904ed00f6045828a806f00a4011803d006e1c9400d8043004601fc0118029005e0234799902d0756159a01bc023007a00dc0f490d48087300c86a4037805237d4017803d0096008c01b83690c0a07943678023005200bc03890f721c243e40798042806f00a46fa803d006e012e014802f00e2008c86b90d9219e06ac799403d805200f400d87250096008c014802f0526023622392e71bf6025c26f83d307f60ca4056404b80521c940f38005057d00f601e804b011a023c00286cf092102360148df50096023401e8029005e0da4053800503ca135c014802f00e21b3c0a18261212e130c84c408d811a001402582ad00790236046803c809700f402580bd005200bc1b486cf049e03e205ec029009600f46fa80bd01f60a743678029005e0da4127812081f71b3c014802f06d201c492582cf035648e205ec029009600f46fa80a78d9e00a40178369049e3e72025c03d0096022e36789ae809700a401781bd00e208c40258df5007a02340f28485053a0fcc014802f00e21b3400b808a80970a8c6fd860f009610341e3809f0a81022e89f8043228100f60148df5005e008c0de808b014e0da401e80fd017a488c9088f77245a41dc2668232817b0a8c15480291bea00bc1b4803d081201c401181bd063e02f40f280fb036e080413f87790ac6484c021921481f700a46fa802f00e2088436180fa81fb18cc6fa836b03721c5417287550dc21b742ea85dd0b9a1e2424a86ff0e5e10aa07dc1bd005237d412b802f054606cc1e38771181e2f4460a823f0cd641ea05ecf7104a63c847bc856f04d5029e04580291bea00bc03881bd04620a8c0538201036e08440f380fb123a02f207dc0291bea022c0f3802f037a01c411882a3014e08040db82111bf60f7405ec13d017a079491140bd805200bc038813d11c641d2053c029005e0e34110826503b209fc02c842d088e00f405389512445029e01e8023075600a40178071063e0ec44309287038604f4130408b805237d40178023037a022c6c081b703b2080413f8059002e10b422383ab007a028c18f80bd076221843d892871a9a03ec58a408b805237d40178221014e0da4055803d0e26005c05180bd01161b842658c650cde03ee1209120811700f400b80a3037a296c04540a3a44648440518f768117005c204831f011602f601e8f711eea1e2c00b8f3c814f) (ReplayFast.packedGroup 6 0x60a9803901161b3c0278f0b05ea0094044806d218a004c0158b290f26000410888792562390c216845b0f4a2f1c07484e723ea07ec8fc404f804a01b41ac854d0a560224015875309ce148436e82910d9e4314009804f2226005c581806e809f02dc7b54039813a01b40278753010200e411483a105461b7403b81b8813b01d40a9852b06b2100c045c06d08f9013e02780758d9e3fda027c15300ea01b423e802b099610c4027840310c614ac9488f0b05ea0d8203ac15300da01d48c140899d7a4ddc04540818056390c36880e080c30184227816680f71b3c8e9406d8c5601b4015875307f6154c3b7873880a30edc05e805080db0b04227933d0111016e01186cf217d01460058f10809b01ac85f404785d24314025933d009a3fdc4ee8829060e27b422487e9042247dc2958d811c06084c0398039008e066a026d1f902220da402881530c72013423791ea80ab1b348e84051885a453c8e88887218a0f04028821103760aa413b805a80a33dac00289ec809b47e4025801f06d2006c8898153075a01ba021c5f51c0500d63d991f4805300bc8e6402580520af40ca8025006a010c061806d1d920e54052804d07160152026c04300520af40a6806d032a00947648395014a005c2c54043806a0094014819518e60af40268579022a169c764832114760e3402180550149010e0a68025009a00a40ca803518e615e408a85a71d9228ec13985a5057a143407f8764806b067401a8ec90052010c2914035806a0094014852314760e347664035806a0672026c02511360cd40f940358a52148c028806b029a039c00b8131005200942858a3b06ca1bfa012c029032a31cc01a85790aa6045402680250eca040c062404d805231cc01a8555032a15e42a98115019e117201ac14d025a01b4014803509ca0132036c029032a31cc15e8c670186148c2bf8115030a0604052839b268d00d60a6812d005200d4026c76500870bac0c4403591360c4c188814d025a00a40ca8c73057a15fc15280d905061374109811508ba16c4506402980520e2401a889b062607ca01ac211006a14ac02185a71d920bd4026842d0aa61e8c049404d8052010c2d085a50b9a173c0a682730716013407f80c319aa015600b93468087010c2ea85d70aee15e4026c14d1996005c66a4043806a01440148389071a08bc02683130c563b241b88de0806b01440148389071a08bc22680df17c900a60a68029006a04ac19b83170bee00d40628035029a00a4028806b042204ac17a8337062e03ec02a842d02a61e8c29581130b9604b42d9804306a2117202ac0430052053466a404380520144035814d006a04ac19b831701f60bd410885cf022614ac1ea87330aaa054c3d1842d00ae05dc25f8156806b00a401a80430dea0152021c06d054a0144035806d052200d40c08029027608440a680d9227a05dc13e807b026e010a03dc181081e007c0a6807b022a1d8c06e876480f710b4028804900d6175c256804d01f602fc0a9806f13c2051c403841480db00d402ac0dd018501362ab81f2806b007c028806b005204ec108814d1d9204b417a8337062e14ac2aa87350a9a154c07d8153006a148c0c98114806b0a94014805100d63b2419b831701f60534096855502a614ac17a80d904f612f2014c017029a00a402a8035013e015c25682a5009a020201ac14d005204b4764858b0a9a0ce42aa805500f60452014c14d005217542718cca80530614028806b00aa0564148801b04220534036811b013a332c08a84cb035a027c02b82a50dae10b422984ad02a212dc0268627017e00a401f88310332054a014c06b028207dc06a8029220e463c01a8bae817f18bc739409d80da046c02a85dd00f7033c028874f018a05ea036c18500aa0cf40a681f30aae01b403d805717ca103c26e87650a52174a02ac051029a319c061852309c6005c9a982f307360e4c11785db062e3b240d2818502a901460a6805100aa226c096818302fa162c3688221078e22bc15080fc80ab1b4402a85a71d92154c028814d044e0c5c1c5801726c1015602a8577034d015605f8c7300a2015404e80ed01d6155c08a85230542067c18283c6817f014402a809d01d615e44de855702e63604184405581da03ac0a6805500ae08ac2bc80bf08b903b6028814d0bba027c02b8017095a332c07680fd81864d6476c40eb80a2053407e8551020211040754101820203f6028814d025a03f408dc07b141904062a581150556148a076c14d00aa014415083c70306046c0404051829a0404028805500ae089c0f980ed0af2173c220855681db053402880570202015411381f30af2088411581a908ba154420780e702ca040c0bf80c31d9206440764165829a014402a8101044e4d8c0c5405182ca01443684165820231cc11581ab003a0892080c1ab0202059415e81951a8e06da080c1010542030a0d5c14d05563b6406182ef26a502fe0a681ab004a04543b28103017d06ae228849900ad06a627281a78556319a0d2c89b1d9215dc2c7419d89ba1d920ccd1e123ca478c2e091da82ff03740bf83ef0185064e0c9806e832b0af425c8c72832712f4106840b096620a420e92bf028e10620c5c3170255062606e814d057a01b43a89347071a2bba0bdc45d02ef053402b827b18e5058e04591cc8263053413982cb05ce)))) (q (q (ReplayFast.packedGroup 6 0xbd4520407580464d748fc8473149101ce01180bb0c663dac004807300e247dc8e881070bd63b748fa85f5005204948fc856304ba1a9c8a788bd016e182a039c02301763fdc0118f6b001218cc8e88edd0052158c8a789ed0b560c94108833123ed015601d804d80461b2c02a403b80d603ac01d86cf03b900ee04691a1005e00ec2978029236a16542bd8f5d07ca1e7c49a886708ca01344758031237e0d740008239031a4522026c4c5005d00ee28e802e80570084014401181820312006c01b00dd001e0d1800d23a200ec003400d8d9600343dc80bb1d7a001a006c00d0056050a006c04d03461b2c05d800d02a6004401481f900e5013600880290346474401dc03b001a012a008c3c3002100d630888a102b500ae003803504320ea431b86cf0d9602ec0158153085e152406c402b83461c0c015403583464744003803b0b223dac8fc883b23ea1c0c025402b814e01ac2c880350d9e00aa01ac06b014e477c8fc91f723ea20ec7b5402ba3aa472c07e91d310763d92006c725014e01ac99e8141014e1c94003c029000e0034367800702a600440768029001a1b2c05d8633020e268c8e940118052001c00681530056068c36580bb1bea18cc1b4801101fa041c8ea91d30a6a3d92015c029000e1b3c0064011888a2d5c03087d71c8500360a991d1001a00441b4804a8023068c8ef83750d9a02ec31981070069003604f91d0800f00448e8804b0822068c0038ff7001a085c4f6804d0b89001e00891d10096001c015804d80022b048fb402ba3a210440d185c513da2b0410891f71c8600ac2168459099628b48ef4007800e3daa008c6cf00224534014804d000e3d92026c6cb0176229405440118102068c014804d002201d2054d33d23ad0206014800d0d9e01d636580bb267a194c07e4029805201ac03a816280c34cf4067875300c2070203ac029010202348d540298052045c01180750d9e48348e6855d1ff6044490880a90002484c2198207003210a483840a9804601d436791cd0bfa15748ab8509022e01d4367920d0a7a008c8e68f71022248440148ffb073e201486780c523fd01d60149013241e3e34001807522da0c1c05484f901f2082493040a9804600648f54075804647ac7c6855d0052404c08b92570002498421984810032422a014c117004601d401492570152483c2ae8025022a43a400c932d1f1a422c9318005021e1e4a054c029241e00a48b6811724ae01d401181150aba0064845932d06fd00a6014811716a500a60148ba901521b3c5f4921280530b4c05480290d9e484c90882d1171e47fa060c247110e04342938451081902a601480a90d9e47fc90882b51ee102a603a8029022e006405486cf242241c490a8dab09a102a699e854e80eb008c0b140298046058c0148d6900ea02a406092f91052053c0794075822e07bc03a8ed921cd01d60f780751db23cda03acd69042207bc07180fb00ea3b6487540fb80523b6486e40758216291c217884b01f62892014c023005247ac0f78d6900323e34108908b241e1b349328ed921d200145a28b8724c500a60148075003a2e7a03ac1ef1db2006436790cf1ee241c403a92150d964d3c90b41178046157431982fd022a4dd48e641158d9e17f48f54113866a123a088c06b03de075416182c51fea0aa42498d6882071dd413683728203042c08081170bbd04064f6879f124e1aa2062c4e5018a0d5207fc34f26a503f601791d681f719141ee812081e7250c45b8d688183080c06090dc81db00bc8e540eb805e4602074c191072d039e0ec80b881c322cc4508270817302442ae803d02f202e406a400f801e002c8ef80df85d2431206ec3eb063901367f980250099025e99e809681b33d9449591d281ab04fc13a40cf80020d22018c1bd006103162e1814a8187008c0a940bf87ca021401940bd86f20eca05dc04b23b102de4d389ec816b17f417e8412814b07ac15484ea813f2b2c7fb409da67a131204bc6cf198900a63678028812b425480f82711f31022e36783c481130aa429f4081807e157203dc019024501de017911080eb0014511878f02d22d12039c1271eca213c8e940438bfa075a00ac043002a003c3e44015800200ac70184cb002a01cc87f89bf0bde4542039c00122a600048a685e900db005c03740158056132c3e4801502a614f420140158056132c70180150f3e219c2f78d3d23f900561e1802b09960ea400a81410d9e01b40268cf70abd01b60d8806f25f211e40fe88d10d4a428a00ac01503621b4403782111689005601584cb1c060ea42f7807b07c60ecc43386cf0fa6025485f400180e63af49bb800102c6008c01f88ef006100069bb806d00ee0054040847d00ee00549bb808100022d5c2168b6100ea0c947b6407596ae10b4506846506ce01d2040d37700da472c8e98081141a2d5c5b08465085a0d9c7f94081a6ee01b48e591d307c647440a980811fe6003c20084c7113a3d92040d377023d005603b937700da020404491d12396474c00a83e30116054c04b8ff3004a239485f409787c605d4200846f0a5602d48eb408b80da472c0408a0d120a2d5a044c6cf26ee01dc0008b57085a28342328081012e22148fa408181aa01248c080bb000101de9bb802f0d9e00c60118031023203ca027c01d00320514095818f0b96058201cc2550f3d) (q (ReplayFast.packedGroup 6 0x6e40ec80091fea00ec4148a03041a0bd401e84710f0e13fc02081031f39010600283eb21e900f693590ed1f260374897403b804a4be40f8823a807301ac7fa83c1077e1144010840d1b4a1b82012c06b110e139436882ab018a014c0644011837e3d1a004c01900420444164802500220abc2fe8029001200dc3cf879710e221fc98588a3007600e486a922301b6447201cc02907d60fb401c92191bea489a01cc6cb007100ee7b982fd02f100e601483eb113a20b41f6807d265a448a01bd0751e4241dc416903c804b00440358009006e0f12008c06b006e0024014801100d606dc1088d6d03721b3c366802500fe0354162800b13da28ec0279178804b1b3c03581b704224d3c08881710d9e00cc0128012806742545a29278804b1b3c1f580251f6242642fe82fd052a0102012c15b0132134c93740139e4e2d147ce4011801201ac0ec81eb03de00441de83dd0d9e02e40b8809518ea01ac3068707011213aa008c06b03d603a40f781d9002201ac01281bb0a26084421681eb01d207440e481ef03b2002400986cf01721b740b8816d0dd61cf43cf8aa30a5621fc20b908f048a49ba012c0a500d5004e17e80b88023018405c400980d60b7c008400180760024009803d00aa01c4000802900660f8c1f282c90222023c01240338002019c0008203005201b415785fd05860b24162811121e602b4204803904ce02645e6889f10ce11b423b84e9076615ac10a807300c601d4019807f05fa43b203ace351c6213ca031c17905fa3e4a019c03300c6035a039d11b21a63dd405f8ffe80db2a1c36787d905924282033c0290406048c03380910bfa0b1417e80ad144a171c367874680cf044432840558012007401d8009002600f403681ef03b200041018071005201cc3cf805510ce019c03a83e5017901d6014809b0d9e3dcc6fa8f7a80cf00a4000820300aa099c0338179269e3e72033c79f10ce4be445e83e5111e0b3462883b308ee143c032856b1546019c305913501e243d2039c029023a01cc36790311e4e0c7482140739e4240b483a9077106640f2038c021001101b6000820325f220a42fe81d7047229aa02ac79f10e238443cf887107860fb422189270bd23e62021c02101720764021403d8032002201bc2c50159009605190d48003007416f803700aa009400c81230002035401e81790da217f46f7808507e6084450b809280ab00dc9b580a107120aac0364037803a00ac16f83c30da20aac484821101fe009408084cb0dc20bcc0634013801200ec009805500e601c401b82ab12123dbc20985fd003a445407f9353004a006409a9155265a41bc29e8b1b2412009c0b740738d9e01c600e92030bfa24241558485006e449c07f802500324594841932d075a493202ac009002600dc02a924b00e200a41249203090a4d74926879314a200648414071806e0f0c08892491f06092445580190195015612f8009003a002401b8055000a1b3c88a879f10e200ac00287d901de006453840558d9e3dba01bc037016a2bb201bc0b52401004e004803b002601cc03a802900ee00640918055003a35a4108822b0d9e48047fc80370c5a331c45940558012004c03a802900e60154278801d224a17f417e83f880ab00ec004801300ee01ec02a807500520204922925100e227145fa900c810300ec00480130032048c03a80291ba221b49488bbd140501ee02a807b0b72491203dc019024601d401484790bfa37bc068823d1799015603a80290bea01ec00e8081045609545dc805505ea0bf4067408180f602841268ed9055602c203dc1b703b20064091807500e601ec04086cf12390206138856080f701cc038810480ef3dbc00486cf00e501d603981050bfe37ba039d2030d9a4ddc9274013801200ec039801322ca01d49018f8300ee2fa436890090422000c4f64077824617f412483d9090a4cb4926407580be01ea039c03b00121b3c03983ab17d20e0a039c01322aa14f40398029160601ea039cebd082501b671080f480ab015436692031ede4454416920480ab493c7c49253105a44aa01bd203070604ba009c001082500260048013007500562aa80b28027008c0a140098076008c02a80bb0012004c0618633002a3b74014803700b6008c17e85f50d9e18cc8ea80fd020e474c1f1878b095201b403b403780460bf42fa86cf0c661b4415591d501fa08441998725020e00a48e983e30d4e12a414d806f01563fca00ac0230176030c0048071002a3af40144013807601540048023017600dc00083590d9e453429e84031fe608ac5f4805b1c86004c33f403780760154004803700461b3c0af40378076015400480730046009436780371fe501ce01d80550012008c05d86d105560844367914d23aa2c34217887510fe4c443d085430c8a082c3a186a5047239fc05791d31b2203f2004c023017601cc0118153001210b409e84311c8608ac7fb40098046054c0408863010e3af403a8f6b23ee1054004820510ea1b9c8fa4087804600a40438465013d021e0118153010e027e49d8f6a810f008c237847123f201bc2fa862f0eda1a8c11c82510496021c295841710fe1e84107820b05ea084439d81bb036e1b6436a83a6810f17d43b680f70d5a03a43ea80868103008c9488879082e1054295846500ea00a45e391f90bea18bc3b680f70d46) (ReplayFast.packedGroup 5 0x4428186cf0061006600480968027077400080090d9e03aa008c04900020024008802d0036050499e83848023000400480110106077499e8222802300bc046809d0b5d002600484d300d600446b48009003206dc02c802101cd0026009802100d600240088d690376068402e8da50dae113c0944013802601ac00881b71ad21b240358011036e06ec15481ed049a00742fa802100121dd4382841d07021e1412d40138bfa00742f58635004201ac00881b703760aa40f680091ad21dc438286fd0702369436b8128802300ac2fe8011004a00dc1478037006a00cc00980110422002400e8aa3168a1b3411c81d703b203847e8932d1fa500de01a803300260044108802500120f1400e8fcd154604240704035802601e4012803300260044147879f0d9a21c443f88a3003a3cfc17e8f468067006403580090022009400982111212048c0a480330712044c00e812b07321a145944033963a0a62009c01300324cb4048806b00264cb40048019002200cc01c82391286010a019c013004a01ac0668011042200240b88aa30f3e08e4438887f1286075c45181d91bea00f2009c02500220844088803500be00dc0b8801300662d143c783eb0b7643e43d88858806f004401280390d9e09141e28f7b105a48b201ac03502220334008802500321b3c1e2803680730094008821101162a8a01ac02500220844004817100d62a8c3c782390f62250c0eb801903b23c9c8188187212900460048011006a0f741de83bf08a21b5c1fd85fd05b900d62fe806b002206cc01080290422242400481d70472151c105882325263c041e5401180d6089c48483c705a20064108802503723fd40ec803909b2137c00883bd07ba0ae401080570052103400e894f02ba0e0401d815b006a42547939031212e410c5108621030d00d603581b903a607647fa83bd07ba009400e80210052056c00c8009008200d42378e4710da4a4443c820d08320bd4295813306061c12020c2fd11e900ee012806b003a06e40e5802100523fd416886c903b200640228041213243e401d8f9c808301ac0dc81d90032009402040458eea1072020c0d305aa0c74823803b800a2a8c5e6806518a1004603581b903b23fd448483c700320844012842d088e008400e81d3039600a4008803b212a3c9c81880dd208500ee00c8025006a0a7c01d83eb0e5100ee01286cb192e00ec824934f208d00ee18e85a2806b40bc7929091008a4102008c02900d606e40ec8ff5004a00ec0088139006a0fac0cb403582b600d40e283a2806b0c740e3807f21a1004601284710f0e00d44c886cb09fe13c45af83eb002100ee014802500d6))) (q (ReplayFast.packedGroup 4 0x6c0088023000200240018ff723a2004c00a8a2b085a007c8898c791ed60e1c00780c300de0c2c072839d08ca105443b887f25de1b343cf80bb004e2e1c4b68068802b0044011800100123dac0088023000200240148013001e030c8e88015000a1b3427f80bb08de2e1c8fc401580020024008802301bd000e00880230002002400a91f91ed6000c00780c302d601bc00d821f0051005600080090022008c00b40138022000400482e9000200240088023218a004c014800f0186474436680bb267a47e423784ff000a3daa009c0010012004401180131d7a0052009c011004600040048013002f4cf400a40138022008c000800923ee47d400780c323f21a9c0098a5106f63c0c23984ce80270044011800100120032007c0010012004401180130e4a0052005c001001200441748023001e002c02d4013802e00a4008802300020024009806f1bea007436791f91fee14cc7b5401d8022008c000800901fa3fcc2998f64802f004401180010012005a009c0290002004401180090026005e1b480158176000400880090099004e00980010022008c0048017093d004e00880230002002417480510ab2004c36786cb1eca02ec41682fd0bde474a009c01100460004004805123a23fdc7b591f7218a012c02384f9002a453a008c013005e) (q (ReplayFast.packedGroup 2 0x343298028801b000400480030d9e0044011801901fa00147f9800f01863d940b5800c800b000c00880010012003c061802305a2004c014801b00de1b3c00c82e91eca475485f80fd000a0b62009c0030022000400482e90d9e000c00880010012003c06180231eca42fc00284ff08de025c07e4003802a) (ReplayFast.packedGroup 1 0x28003000207340bc8003007e0002002c02f0007000c0038000800701ac0d18001800a000c00880010012003c06180230d9e00647f980fd0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41794 : (runProg 6 (evenMask 217) (s41794,get4 s41794 0) p41794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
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
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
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
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h66 h67 h68 h85 h89 h105 h114 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s41794 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3464,(R Z6986 u89 89),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z1040 u68 68),Z4957,(R Z7689 u89 89),(R Z1040 u68 68)⟩,⟨Z1856,Z5367,Z1856,Z1856⟩,⟨Z2628,Z6180,Z2628,Z2628⟩⟩,⟨⟨(R Z350 u69 69),Z3671,Z7129,(R Z350 u69 69)⟩,⟨(R u96 Z1245 96),Z5060,(R Z7829 u105 105),(R u96 Z1245 96)⟩,⟨Z2002,Z5534,Z2002,Z2002⟩,⟨Z2819,Z6384,Z2819,Z2819⟩⟩,⟨⟨Z594,Z3877,(R Z7296 u89 89),Z594⟩,⟨Z1479,Z5166,Z1479,Z1479⟩,⟨Z2242,Z5733,Z2242,Z2242⟩,⟨(R u123 (R Z3049 u121 121) 123),Z6670,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z763,Z4848,(R Z7490 u89 89),Z763⟩,⟨(R u32 Z1636 32),Z5266,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2386 112),(R Z6016 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6840 u68 68),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3517,(R Z7017 u105 105),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1133,Z4979,(R Z7711 u89 89),Z1133⟩,⟨Z1911,Z5397,Z1911,Z1911⟩,⟨(R Z2676 u114 114),Z6216,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨(R Z401 u68 68),Z3735,(R Z7177 u89 89),(R Z401 u68 68)⟩,⟨Z1347,Z5077,Z1347,Z1347⟩,⟨(R u48 Z2041 48),Z5564,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2838,(R Z6498 u89 89),Z2838,Z2838⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4744,(R Z7349 u89 89),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1520 32),Z5193,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2280 112),Z5815,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3109,(R (R Z6737 u68 68) u89 89),Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4900,(R Z7524 u105 105),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z5288,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),(R Z6058 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3328,(R Z6870 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z262,Z3564,Z7060,Z262⟩,⟨(R u21 Z1161 21),Z5006,Z7742,(R u21 Z1161 21)⟩,⟨Z1954,Z5435,Z1954,Z1954⟩,⟨(R (R Z2755 u50 50) u53 53),Z6280,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z504,Z3810,Z7217,Z504⟩,⟨(R Z1385 u59 59),Z5104,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨Z2084,Z5610,Z2084,Z2084⟩,⟨Z2887,(R Z6542 u105 105),Z2887,Z2887⟩⟩,⟨⟨Z689,Z4769,Z7394,Z689⟩,⟨(R u96 Z1558 96),Z5214,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2315,Z5871,Z2315,Z2315⟩,⟨(R Z3157 u121 121),(R (R Z6772 u68 68) u105 105),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4923,(R Z7548 u105 105),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5309,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2463 48),Z6086,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3388,Z6907,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z308,Z3633,Z7090,Z308⟩,⟨(R u32 Z1206 32),Z5031,(R Z7777 u105 105),(R u32 Z1206 32)⟩,⟨Z1974,Z5473,Z1974,Z1974⟩,⟨(R Z2783 u114 114),Z6326,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z545,Z3832,(R Z7250 u105 105),Z545⟩,⟨(R u32 Z1432 32),Z5138,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2180,Z5686,Z2180,Z2180⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z6602 u105 105),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z723,Z4803,(R Z7440 u89 89),Z723⟩,⟨(R u96 Z1600 96),Z5242,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2348,(R Z5974 u68 68),Z2348,Z2348⟩,⟨Z3211,(R Z6802 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z993,Z4939,Z7591,Z993⟩,⟨Z1820,Z5345,Z1820,Z1820⟩,⟨(R u112 Z2483 112),Z6140,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3436,Z6940,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3489,(R Z6994 u105 105),(R u1 Z39 1)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4967,(R Z7693 u89 89),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1867 u68 68),Z5375,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2648,(R Z6190 u89 89),Z2648,Z2648⟩⟩,⟨⟨Z357,Z3680,Z7133,Z357⟩,⟨(R u57 Z1258 57),Z5064,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2018,Z5541,Z2018,Z2018⟩,⟨Z2823,Z6414,Z2823,Z2823⟩⟩,⟨⟨(R Z613 u68 68),Z3881,Z7312,(R Z613 u68 68)⟩,⟨(R u21 Z1484 21),Z5173,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2249 48),Z5745,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3073 u58 58) u59 59),Z6698,(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨Z772,Z4860,Z7497,Z772⟩,⟨(R u96 Z1643 96),Z5270,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),Z6034,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6847 u68 68),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z154,Z3524,Z7023,Z154⟩,⟨Z1139,Z4991,(R (R Z7717 u89 89) u105 105),Z1139⟩,⟨(R (R Z1922 u69 69) u97 97),Z5406,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2708 113),Z6244,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z459,Z3758,Z7192,Z459⟩,⟨(R u122 Z1351 122),Z5083,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2048 48),Z5571,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2843,(R Z6504 u89 89),Z2843,Z2843⟩⟩,⟨⟨Z660,Z4754,Z7358,Z660⟩,⟨(R u32 Z1530 32),Z5198,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),Z5827,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3121,(R Z6742 u68 68),Z3121,Z3121⟩⟩,⟨⟨Z900,Z4906,Z7530,Z900⟩,⟨Z1712,Z5293,Z1712,Z1712⟩,⟨(R u112 Z2432 112),Z6063,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3337,(R Z6890 u89 89),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3579,Z7067,(R Z270 u5 5)⟩,⟨Z1173,Z5014,(R Z7748 u105 105),Z1173⟩,⟨Z1958,Z5439,Z1958,Z1958⟩,⟨(R (R Z2759 u50 50) u53 53),Z6298,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3818,Z7223,(R (R Z510 u66 66) u73 73)⟩,⟨(R u123 Z1406 123),Z5109,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5649,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2892,Z6566,Z2892,Z2892⟩⟩,⟨⟨Z695,Z4775,(R Z7404 u105 105),Z695⟩,⟨Z1572,Z5222,Z1572,Z1572⟩,⟨Z2329,Z5887,Z2329,Z2329⟩,⟨(R Z3179 u58 58),(R (R Z6782 u68 68) u89 89),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z967,Z4927,Z7560,Z967⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5319,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6104,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3395,Z6916,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3642,Z7099,(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1216 32),Z5035,Z7787,(R u32 Z1216 32)⟩,⟨Z1981,Z5483,Z1981,Z1981⟩,⟨Z2795,Z6348,Z2795,Z2795⟩⟩,⟨⟨Z557,Z3859,(R Z7258 u105 105),Z557⟩,⟨(R u96 Z1450 96),Z5142,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z5697,Z2189,Z2189⟩,⟨(R u123 Z3031 123),Z6616,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z737,Z4807,Z7448,Z737⟩,⟨(R u96 Z1604 96),Z5251,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2352 48),(R Z5992 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3235,(R Z6809 u68 68),Z3235,Z3235⟩⟩,⟨⟨Z1015,Z4943,Z7597,Z1015⟩,⟨Z1827,Z5351,Z1827,Z1827⟩,⟨(R u113 Z2511 113),Z6146,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3445,Z6950,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3496,Z7001,(R u1 Z43 1)⟩,⟨Z1095,Z4971,(R Z7699 u89 89),Z1095⟩,⟨Z1871,Z5379,Z1871,Z1871⟩,⟨Z2660,Z6196,Z2660,Z2660⟩⟩,⟨⟨Z366,Z3706,Z7146,Z366⟩,⟨Z1307,Z5068,Z1307,Z1307⟩,⟨Z2025,Z5545,Z2025,Z2025⟩,⟨Z2830,Z6426,Z2830,Z2830⟩⟩,⟨⟨Z618,Z3885,(R Z7321 u89 89),Z618⟩,⟨Z1502,Z5181,Z1502,Z1502⟩,⟨(R u48 Z2259 48),Z5771,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u123 (R u122 Z3080 122) 123),(R Z6718 u68 68),(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z777,Z4867,(R Z7514 u89 89),Z777⟩,⟨(R u96 Z1647 96),Z5275,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),Z6040,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3320,(R Z6852 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z161,Z3530,(R Z7046 u105 105),Z161⟩,⟨(R Z1144 u85 85),Z4995,(R Z7723 u89 89),(R Z1144 u85 85)⟩,⟨Z1931,Z5417,Z1931,Z1931⟩,⟨(R u113 Z2719 113),(R Z6265 u105 105),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z478,Z3762,Z7205,Z478⟩,⟨Z1362,Z5089,Z1362,Z1362⟩,⟨(R u112 Z2064 112),Z5581,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2866,(R Z6514 u89 89),Z2866,Z2866⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4761,Z7373,(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1534 32),Z5203,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2304,Z5841,Z2304,Z2304⟩,⟨Z3139,(R Z6751 u68 68),Z3139,Z3139⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4911,Z7535,(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5299,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2436 112),Z6070,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3352,(R Z6894 u105 105),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z289,Z3614,Z7074,Z289⟩,⟨Z1194,Z5018,Z7755,Z1194⟩,⟨Z1963,Z5454,Z1963,Z1963⟩,⟨Z2769,Z6310,Z2769,Z2769⟩⟩,⟨⟨Z519,Z3824,(R Z7240 u89 89),Z519⟩,⟨(R u32 Z1418 32),Z5116,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2158,Z5666,Z2158,Z2158⟩,⟨(R (R (R u57 Z2916 57) u58 58) u59 59),(R Z6573 u105 105),(R (R (R u57 Z2916 57) u58 58) u59 59),(R (R (R u57 Z2916 57) u58 58) u59 59)⟩⟩,⟨⟨Z704,Z4779,Z7417,Z704⟩,⟨(R u32 Z1576 32),Z5228,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2336,(R Z5954 u68 68),Z2336,Z2336⟩,⟨(R Z3184 u58 58),(R Z6789 u68 68),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z971,Z4931,(R (R Z7581 u89 89) u105 105),Z971⟩,⟨Z1797,Z5330,Z1797,Z1797⟩,⟨(R u112 Z2475 112),Z6114,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3417,Z6928,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3651,(R Z7119 u89 89),(R u67 Z333 67)⟩,⟨(R u96 Z1229 96),Z5044,(R Z7802 u105 105),(R u96 Z1229 96)⟩,⟨Z1990,Z5505,Z1990,Z1990⟩,⟨(R (R Z2808 u51 51) u53 53),Z6364,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z567,Z3863,Z7268,Z567⟩,⟨(R u96 Z1457 96),Z5146,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2204,Z5707,Z2204,Z2204⟩,⟨(R u123 Z3035 123),(R Z6634 u105 105),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z741,Z4811,(R Z7461 u105 105),Z741⟩,⟨(R u96 Z1608 96),Z5258,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2362 48),(R (R Z6001 u68 68) u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u123 Z3250 123),(R (R Z6830 u68 68) u89 89),(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩,⟨⟨Z1022,Z4947,Z7608,Z1022⟩,⟨Z1833,Z5357,Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z6154,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3452,Z6955,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3503,Z7005,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u21 Z1102 21),Z4975,(R (R Z7705 u89 89) u105 105),(R u21 Z1102 21)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5390,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2672,(R Z6206 u105 105),Z2672,Z2672⟩⟩,⟨⟨Z378,Z3716,(R Z7154 u105 105),Z378⟩,⟨(R Z1329 u58 58),Z5072,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u48 Z2032 48),Z5550,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2834,Z6436,Z2834,Z2834⟩⟩,⟨⟨Z634,Z4736,(R Z7345 u89 89),Z634⟩,⟨(R Z1515 u89 89),Z5185,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2273 112),Z5787,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u122 Z3092 122),(R Z6725 u68 68),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4876,(R Z7518 u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z5284,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2408 48),Z6046,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3324,(R (R Z6863 u68 68) u105 105),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z247,Z3542,Z7054,Z247⟩,⟨Z1148,Z5001,(R Z7734 u105 105),Z1148⟩,⟨Z1946,Z5431,Z1946,Z1946⟩,⟨Z2748,Z6272,Z2748,Z2748⟩⟩,⟨⟨(R Z484 u9 9),Z3794,Z7209,(R Z484 u9 9)⟩,⟨Z1372,Z5094,Z1372,Z1372⟩,⟨(R u112 Z2071 112),Z5586,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2876,(R Z6532 u89 89),Z2876,Z2876⟩⟩,⟨⟨Z677,Z4765,(R Z7379 u105 105),Z677⟩,⟨(R u96 Z1548 96),Z5209,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2311,Z5862,Z2311,Z2311⟩,⟨(R Z3152 u121 121),(R (R Z6757 u68 68) u105 105),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4916,Z7541,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5304,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2458 48),(R Z6076 u105 105),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3378,Z6902,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3618,(R Z7084 u89 89),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1198 u85 85),Z5023,Z7770,(R Z1198 u85 85)⟩,⟨Z1969,Z5467,Z1969,Z1969⟩,⟨Z2776,Z6319,Z2776,Z2776⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3828,(R Z7244 u89 89),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5132,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u122 Z2176 122),Z5671,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 Z2991 122),Z6580,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z715,Z4785,(R Z7436 u89 89),Z715⟩,⟨(R u32 Z1580 32),Z5233,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2343 u105 105),(R Z5962 u68 68),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3193,(R Z6797 u68 68),Z3193,Z3193⟩⟩,⟨⟨Z989,Z4935,(R Z7587 u89 89),Z989⟩,⟨(R u67 Z1809 67),Z5338,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2479 112),(R Z6128 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3427,Z6936,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3665,(R Z7123 u89 89),(R u67 Z343 67)⟩,⟨(R u96 Z1238 96),Z5056,(R Z7819 u105 105),(R u96 Z1238 96)⟩,⟨Z1996,Z5524,Z1996,Z1996⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6374 u105 105),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z587,Z3873,(R Z7274 u105 105),Z587⟩,⟨Z1472,Z5156,Z1472,Z1472⟩,⟨(R u123 Z2232 123),Z5714,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u123 Z3045 123),(R Z6650 u105 105),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z748,Z4818,(R Z7473 u105 105),Z748⟩,⟨(R u32 Z1629 32),Z5262,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2376 112),(R Z6006 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3264,(R (R Z6834 u68 68) u89 89),Z3264,Z3264⟩⟩,⟨⟨(R Z1036 u68 68),Z4951,(R Z7614 u105 105),(R Z1036 u68 68)⟩,⟨Z1845,Z5362,Z1845,Z1845⟩,⟨(R u113 Z2614 113),Z6174,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3458,(R Z6982 u89 89),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3465,(R Z6987 u89 89),(R u1 Z36 1)⟩,⟨(R Z1041 u68 68),Z4958,(R (R Z7690 u89 89) u105 105),(R Z1041 u68 68)⟩,⟨Z1858,Z5368,Z1858,Z1858⟩,⟨Z2645,Z6182,Z2645,Z2645⟩⟩,⟨⟨Z353,Z3672,(R Z7130 u105 105),Z353⟩,⟨(R u96 Z1247 96),Z5061,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2007,Z5537,Z2007,Z2007⟩,⟨Z2820,Z6386,Z2820,Z2820⟩⟩,⟨⟨Z595,Z3878,(R Z7309 u89 89),Z595⟩,⟨(R u21 Z1480 21),Z5167,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2243 48),Z5738,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u123 Z3050 123),Z6672,(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩,⟨⟨Z764,Z4854,Z7491,Z764⟩,⟨(R u32 Z1638 32),Z5267,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2387 112),(R Z6026 u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6841 u68 68) u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u68 68),Z3519,(R Z7018 u105 105),(R (R u67 Z139 67) u68 68)⟩,⟨Z1134,Z4981,(R (R Z7712 u89 89) u105 105),Z1134⟩,⟨(R Z1918 u97 97),Z5402,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2677 u114 114),Z6230,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z403,Z3739,Z7182,Z403⟩,⟨(R u122 Z1348 122),Z5078,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u48 Z2044 48),Z5565,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2839,(R Z6501 u89 89),Z2839,Z2839⟩⟩,⟨⟨Z647,Z4745,(R Z7352 u89 89),Z647⟩,⟨(R u32 Z1521 32),Z5195,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),Z5816,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3115,(R Z6738 u68 68),Z3115,Z3115⟩⟩,⟨⟨Z883,Z4903,Z7525,Z883⟩,⟨(R u96 Z1656 96),Z5290,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),(R Z6059 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3331,(R Z6874 u68 68),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z263,Z3566,(R Z7061 u105 105),Z263⟩,⟨(R u21 Z1162 21),Z5007,Z7743,(R u21 Z1162 21)⟩,⟨Z1955,Z5436,Z1955,Z1955⟩,⟨(R (R Z2756 u50 50) u53 53),Z6290,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3813,Z7219,(R (R Z506 u66 66) u73 73)⟩,⟨(R u123 Z1395 123),Z5106,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u57 Z2086 57),Z5611,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2888,Z6548,Z2888,Z2888⟩⟩,⟨⟨Z692,Z4770,(R Z7400 u89 89),Z692⟩,⟨(R u96 Z1559 96),Z5217,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2316,Z5872,Z2316,Z2316⟩,⟨Z3158,(R Z6773 u68 68),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4924,(R Z7551 u105 105),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1765,Z5312,Z1765,Z1765⟩,⟨(R u48 Z2466 48),Z6098,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3392,Z6908,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z309,Z3635,(R Z7096 u89 89),Z309⟩,⟨(R u32 Z1209 32),Z5032,(R Z7778 u105 105),(R u32 Z1209 32)⟩,⟨Z1976,Z5476,Z1976,Z1976⟩,⟨(R Z2785 u114 114),Z6330,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u67 Z546 67),Z3833,Z7253,(R u67 Z546 67)⟩,⟨(R u96 Z1440 96),Z5139,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u122 Z2181 122),Z5687,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),Z6606,(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z724,Z4804,(R Z7443 u89 89),Z724⟩,⟨(R u96 Z1601 96),Z5247,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2349 48),(R Z5978 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3232 u59 59),(R Z6805 u68 68),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩,⟨⟨Z997,Z4940,Z7592,Z997⟩,⟨Z1821,Z5346,Z1821,Z1821⟩,⟨(R u112 Z2484 112),(R Z6141 u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3437,Z6941,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3491,Z6996,(R u1 Z40 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4968,(R Z7696 u89 89),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1868 u68 68),Z5376,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6191 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z359,Z3684,(R Z7138 u105 105),Z359⟩,⟨(R u57 Z1261 57),Z5065,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z2019,Z5542,Z2019,Z2019⟩,⟨Z2827,Z6418,Z2827,Z2827⟩⟩,⟨⟨Z614,Z3882,(R Z7313 u105 105),Z614⟩,⟨Z1485,Z5177,Z1485,Z1485⟩,⟨(R u48 Z2253 48),Z5746,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3075 u58 58) u59 59),Z6700,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z773,Z4862,Z7500,Z773⟩,⟨(R u96 Z1644 96),Z5271,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,Z6035,Z2401,Z2401⟩,⟨Z3317,(R Z6848 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z158,Z3525,Z7027,Z158⟩,⟨Z1140,Z4992,(R Z7718 u89 89),Z1140⟩,⟨(R (R Z1923 u69 69) u97 97),Z5407,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2712 113),(R Z6250 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z471,Z3759,(R Z7195 u105 105),Z471⟩,⟨(R u122 Z1353 122),Z5085,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2050 48),Z5575,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2844,(R (R Z6506 u89 89) u105 105),Z2844,Z2844⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4756,Z7361,(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1531 32),Z5199,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,Z5834,Z2295,Z2295⟩,⟨(R u57 Z3124 57),(R Z6743 u68 68),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z904 u17 17),Z4907,(R Z7532 u105 105),(R Z904 u17 17)⟩,⟨Z1723,Z5294,Z1723,Z1723⟩,⟨(R u112 Z2433 112),Z6064,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3339,Z6891,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3589,(R Z7071 u89 89),(R Z272 u5 5)⟩,⟨Z1184,Z5015,(R Z7749 u105 105),Z1184⟩,⟨Z1959,Z5440,Z1959,Z1959⟩,⟨Z2763,(R Z6305 u89 89),Z2763,Z2763⟩⟩,⟨⟨(R Z511 u66 66),Z3820,Z7226,(R Z511 u66 66)⟩,⟨(R Z1407 u89 89),Z5110,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2136,Z5653,Z2136,Z2136⟩,⟨(R u57 (R u49 Z2910 49) 57),Z6567,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z697,Z4776,Z7406,Z697⟩,⟨(R u32 Z1573 32),Z5223,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2330,Z5895,Z2330,Z2330⟩,⟨(R Z3180 u58 58),(R Z6784 u68 68),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨(R u67 Z968 67),Z4928,(R Z7578 u89 89),(R u67 Z968 67)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5327,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),Z6106,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3397,Z6918,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3644,(R Z7100 u105 105),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1218 32),Z5036,(R Z7797 u105 105),(R u32 Z1218 32)⟩,⟨Z1983,Z5490,Z1983,Z1983⟩,⟨Z2796,Z6350,Z2796,Z2796⟩⟩,⟨⟨(R u67 Z558 67),Z3860,Z7260,(R u67 Z558 67)⟩,⟨(R u96 Z1451 96),Z5143,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2193,Z5703,Z2193,Z2193⟩,⟨(R u123 Z3032 123),Z6628,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z738,Z4808,Z7449,Z738⟩,⟨(R u96 Z1605 96),Z5253,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2359 48),(R Z5994 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3236 u59 59),(R (R Z6811 u68 68) u105 105),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z1016,Z4944,(R Z7598 u105 105),Z1016⟩,⟨Z1828,Z5353,Z1828,Z1828⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z6148,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,⟨Z3446,Z6951,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3498,(R Z7002 u105 105),(R u1 Z44 1)⟩,⟨(R u21 Z1096 21),Z4972,(R Z7700 u89 89),(R u21 Z1096 21)⟩,⟨Z1873,Z5380,Z1873,Z1873⟩,⟨Z2661,Z6202,Z2661,Z2661⟩⟩,⟨⟨Z372,Z3708,Z7147,Z372⟩,⟨Z1312,Z5069,Z1312,Z1312⟩,⟨Z2027,Z5546,Z2027,Z2027⟩,⟨Z2831,Z6428,Z2831,Z2831⟩⟩,⟨⟨Z621,Z3886,(R Z7325 u105 105),Z621⟩,⟨Z1508,Z5182,Z1508,Z1508⟩,⟨(R u48 Z2260 48),Z5776,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u123 (R u122 Z3081 122) 123),(R (R Z6720 u68 68) u89 89),(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4868,(R (R Z7515 u89 89) u105 105),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),Z5277,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),Z6042,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3321,(R (R Z6856 u68 68) u105 105),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3531,Z7047,(R Z163 u3 3)⟩,⟨(R Z1145 u85 85),Z4996,(R Z7726 u89 89),(R Z1145 u85 85)⟩,⟨Z1934,Z5418,Z1934,Z1934⟩,⟨(R u113 Z2724 113),(R Z6266 u105 105),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z480 u9 9),Z3763,Z7206,(R Z480 u9 9)⟩,⟨Z1363,Z5091,Z1363,Z1363⟩,⟨(R u112 Z2065 112),Z5582,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2867,(R Z6516 u89 89),Z2867,Z2867⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4762,Z7376,(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1535 32),Z5205,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2305,Z5849,Z2305,Z2305⟩,⟨Z3141,(R (R Z6753 u68 68) u89 89),Z3141,Z3141⟩⟩,⟨⟨Z920,Z4912,Z7538,Z920⟩,⟨(R (R Z1736 u33 33) u50 50),Z5301,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2437 112),(R Z6073 u105 105),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3359,Z6896,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z293,Z3615,(R Z7075 u105 105),Z293⟩,⟨(R Z1195 u85 85),Z5019,Z7758,(R Z1195 u85 85)⟩,⟨Z1966,Z5455,Z1966,Z1966⟩,⟨Z2770,Z6314,Z2770,Z2770⟩⟩,⟨⟨Z522,Z3825,(R (R Z7241 u89 89) u105 105),Z522⟩,⟨(R u32 Z1419 32),Z5122,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2159 u58 58),Z5667,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 Z2984 122),(R Z6574 u105 105),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z705,Z4780,Z7419,Z705⟩,⟨(R u32 Z1577 32),Z5230,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2337,(R Z5956 u68 68),Z2337,Z2337⟩,⟨(R u122 Z3189 122),(R Z6793 u68 68),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨(R u67 Z972 67),Z4932,(R Z7582 u89 89),(R u67 Z972 67)⟩,⟨(R u67 Z1798 67),Z5333,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2476 112),Z6118,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3420,Z6931,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z334,Z3656,(R Z7120 u89 89),Z334⟩,⟨(R u96 Z1232 96),Z5046,Z7804,(R u96 Z1232 96)⟩,⟨Z1993,Z5508,Z1993,Z1993⟩,⟨(R (R Z2809 u51 51) u53 53),Z6366,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z568,Z3864,Z7271,Z568⟩,⟨(R u96 Z1458 96),Z5147,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2212 u59 59),Z5710,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u123 Z3042 123),(R Z6635 u105 105),(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨Z742,Z4812,(R Z7468 u105 105),Z742⟩,⟨Z1624,Z5259,Z1624,Z1624⟩,⟨(R u48 Z2363 48),(R (R Z6002 u68 68) u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3252,(R (R Z6831 u68 68) u89 89),Z3252,Z3252⟩⟩,⟨⟨Z1024,Z4948,Z7611,Z1024⟩,⟨Z1834,Z5358,Z1834,Z1834⟩,⟨(R u113 Z2605 113),Z6156,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3454,(R Z6960 u89 89),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3505,(R Z7009 u105 105),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u21 Z1105 21),Z4976,(R Z7706 u89 89),(R u21 Z1105 21)⟩,⟨Z1899,Z5394,Z1899,Z1899⟩,⟨Z2673,(R Z6207 u105 105),Z2673,Z2673⟩⟩,⟨⟨Z379,Z3719,(R Z7157 u105 105),Z379⟩,⟨(R Z1330 u58 58),Z5073,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u48 Z2035 48),Z5558,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2835,Z6446,Z2835,Z2835⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4737,(R (R Z7346 u89 89) u105 105),(R (R Z639 u5 5) u9 9)⟩,⟨(R Z1516 u85 85),Z5186,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2274 112),Z5788,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3105,(R Z6730 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4888,(R Z7521 u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z5285,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2409 48),Z6047,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3325,(R (R Z6864 u68 68) u105 105),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z258,Z3555,Z7055,Z258⟩,⟨(R u21 Z1149 21),Z5002,Z7736,(R u21 Z1149 21)⟩,⟨Z1950,Z5432,Z1950,Z1950⟩,⟨Z2749,Z6274,Z2749,Z2749⟩⟩,⟨⟨Z497,Z3795,Z7210,Z497⟩,⟨Z1374,Z5097,Z1374,Z1374⟩,⟨(R u112 Z2073 112),Z5588,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2878,Z6536,Z2878,Z2878⟩⟩,⟨⟨Z678,Z4766,(R Z7382 u105 105),Z678⟩,⟨(R u96 Z1549 96),Z5211,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2312,Z5865,Z2312,Z2312⟩,⟨(R Z3153 u121 121),(R Z6758 u68 68),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4920,Z7542,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5305,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2459 48),Z6078,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3380,Z6903,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3619,Z7085,(R (R Z298 u66 66) u69 69)⟩,⟨Z1199,Z5028,Z7771,Z1199⟩,⟨Z1970,Z5468,Z1970,Z1970⟩,⟨Z2780,Z6320,Z2780,Z2780⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3829,(R Z7247 u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5133,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2177,Z5679,Z2177,Z2177⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),Z6586,(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z719,Z4799,(R (R Z7437 u89 89) u105 105),Z719⟩,⟨(R u32 Z1581 32),Z5234,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2344 u105 105),(R Z5963 u68 68),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R u122 Z3202 122),(R Z6798 u68 68),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z990,Z4936,Z7588,Z990⟩,⟨(R Z1812 u97 97),Z5340,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2480 112),Z6134,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3432,Z6937,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3666,(R Z7124 u89 89),(R u67 Z344 67)⟩,⟨(R u96 Z1241 96),Z5057,(R Z7822 u105 105),(R u96 Z1241 96)⟩,⟨Z1997,Z5525,Z1997,Z1997⟩,⟨Z2815,(R Z6375 u105 105),Z2815,Z2815⟩⟩,⟨⟨Z588,Z3874,(R Z7277 u105 105),Z588⟩,⟨(R u21 Z1474 21),Z5157,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u123 Z2234 123),Z5720,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨(R u123 (R Z3046 u121 121) 123),(R Z6651 u105 105),(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨Z749,Z4819,Z7474,Z749⟩,⟨(R u32 Z1632 32),Z5263,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2377 112),(R Z6008 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6835 u68 68) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1037,Z4952,(R Z7617 u105 105),Z1037⟩,⟨Z1846,Z5363,Z1846,Z1846⟩,⟨(R u123 (R u113 Z2615 113) 123),Z6175,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,⟨Z3460,(R Z6983 u89 89),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3467,(R Z6988 u89 89),(R u1 Z37 1)⟩,⟨(R u21 Z1044 21),Z4959,(R Z7691 u89 89),(R u21 Z1044 21)⟩,⟨Z1865,Z5373,Z1865,Z1865⟩,⟨Z2646,Z6184,Z2646,Z2646⟩⟩,⟨⟨Z354,Z3675,Z7131,Z354⟩,⟨Z1250,Z5062,Z1250,Z1250⟩,⟨Z2014,Z5538,Z2014,Z2014⟩,⟨Z2821,(R Z6406 u89 89),Z2821,Z2821⟩⟩,⟨⟨Z607,Z3879,Z7310,Z607⟩,⟨Z1482,Z5170,Z1482,Z1482⟩,⟨(R u48 Z2247 48),Z5743,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u123 (R Z3051 u121 121) 123),Z6686,(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨Z765,Z4857,Z7492,Z765⟩,⟨(R u32 Z1640 32),Z5268,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2388 112),Z6030,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6842 u68 68),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z152,Z3521,(R Z7021 u105 105),Z152⟩,⟨Z1137,Z4983,(R (R Z7713 u89 89) u105 105),Z1137⟩,⟨(R (R Z1919 u69 69) u97 97),Z5403,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2678 u114 114),Z6234,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R Z404 u68 68),Z3741,Z7188,(R Z404 u68 68)⟩,⟨(R u122 Z1349 122),Z5080,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u48 Z2045 48),Z5566,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2840,(R Z6502 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z648,Z4751,Z7354,Z648⟩,⟨(R u32 Z1522 32),Z5196,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),Z5817,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u57 Z3117 57),(R Z6740 u68 68),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z894,Z4904,Z7526,Z894⟩,⟨(R u96 Z1657 96),Z5291,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),(R Z6060 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3333,Z6886,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z265,Z3572,Z7062,Z265⟩,⟨(R u21 Z1164 21),Z5012,Z7744,(R u21 Z1164 21)⟩,⟨Z1956,Z5437,Z1956,Z1956⟩,⟨(R (R Z2757 u50 50) u53 53),Z6292,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3816,(R Z7220 u105 105),(R (R Z507 u66 66) u73 73)⟩,⟨(R u123 Z1404 123),Z5107,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u57 Z2089 57),Z5612,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2890,Z6552,Z2890,Z2890⟩⟩,⟨⟨Z693,Z4773,Z7401,Z693⟩,⟨(R u96 Z1560 96),Z5220,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2318,Z5879,Z2318,Z2318⟩,⟨Z3167,(R Z6775 u68 68),Z3167,Z3167⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4925,Z7553,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1770,Z5314,Z1770,Z1770⟩,⟨(R u48 Z2467 48),Z6100,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3393,(R Z6910 u105 105),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z310,Z3639,Z7097,Z310⟩,⟨(R u32 Z1210 32),Z5033,(R Z7781 u105 105),(R u32 Z1210 32)⟩,⟨Z1977,Z5479,Z1977,Z1977⟩,⟨(R Z2786 u114 114),Z6334,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u67 Z547 67),Z3854,Z7256,(R u67 Z547 67)⟩,⟨(R u96 Z1444 96),Z5140,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u122 Z2182 122),Z5691,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 (R Z2998 u114 114) 122),Z6610,(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨Z735,Z4805,(R Z7446 u105 105),Z735⟩,⟨(R u96 Z1602 96),Z5248,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2350 48),(R (R Z5986 u68 68) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3233 u59 59),(R (R Z6807 u68 68) u89 89),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z999,Z4941,Z7593,Z999⟩,⟨Z1822,Z5347,Z1822,Z1822⟩,⟨(R u112 Z2485 112),(R Z6142 u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3439,(R Z6948 u89 89),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3493,Z6997,(R u1 Z41 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4969,(R Z7697 u89 89),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1869 u68 68),Z5377,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6192 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z360,Z3688,Z7139,Z360⟩,⟨(R u57 Z1267 57),Z5066,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2022,Z5543,Z2022,Z2022⟩,⟨Z2828,Z6420,Z2828,Z2828⟩⟩,⟨⟨(R Z616 u68 68),Z3883,Z7315,(R Z616 u68 68)⟩,⟨(R u21 Z1486 21),Z5178,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2254 48),Z5749,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3077 u59 59),(R Z6714 u68 68),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z774,Z4864,(R Z7512 u89 89),Z774⟩,⟨(R u96 Z1645 96),Z5272,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),Z6036,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3318,(R (R Z6849 u68 68) u105 105),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z159,Z3527,(R Z7042 u89 89),Z159⟩,⟨(R Z1142 u85 85),Z4993,(R Z7719 u89 89),(R Z1142 u85 85)⟩,⟨Z1924,Z5414,Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z6262,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z472,Z3760,Z7202,Z472⟩,⟨(R Z1354 u89 89),Z5087,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 Z2058 112),Z5576,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2864,(R Z6510 u89 89),Z2864,Z2864⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4757,(R Z7363 u105 105),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1532 32),Z5201,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2300,Z5837,Z2300,Z2300⟩,⟨Z3133,(R Z6748 u68 68),Z3133,Z3133⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4909,Z7533,(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5296,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z6066,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3341,Z6892,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z287,Z3591,Z7072,Z287⟩,⟨Z1192,Z5016,(R Z7750 u105 105),Z1192⟩,⟨Z1960,Z5442,Z1960,Z1960⟩,⟨Z2764,(R Z6306 u89 89),Z2764,Z2764⟩⟩,⟨⟨Z512,Z3821,(R Z7238 u89 89),Z512⟩,⟨Z1413,Z5113,Z1413,Z1413⟩,⟨Z2145,Z5658,Z2145,Z2145⟩,⟨(R u57 (R u49 Z2911 49) 57),Z6568,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z702,Z4777,(R Z7412 u89 89),Z702⟩,⟨(R u32 Z1574 32),Z5224,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2331,Z5934,Z2331,Z2331⟩,⟨(R Z3181 u58 58),(R (R Z6786 u68 68) u105 105),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z969,Z4929,(R Z7579 u89 89),Z969⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5328,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),Z6108,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3399,(R Z6921 u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3645,Z7103,(R u67 Z331 67)⟩,⟨(R u32 Z1219 32),Z5041,(R Z7798 u105 105),(R u32 Z1219 32)⟩,⟨Z1984,Z5499,Z1984,Z1984⟩,⟨Z2797,(R Z6358 u89 89),Z2797,Z2797⟩⟩,⟨⟨(R Z561 u73 73),Z3861,(R Z7265 u105 105),(R Z561 u73 73)⟩,⟨(R u96 Z1452 96),Z5144,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2198,Z5704,Z2198,Z2198⟩,⟨(R u123 Z3033 123),(R Z6630 u105 105),(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨Z739,Z4809,(R Z7454 u105 105),Z739⟩,⟨(R u96 Z1606 96),Z5256,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2360 48),(R Z5996 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u123 Z3248 123),(R Z6812 u68 68),(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩,⟨⟨Z1017,Z4945,Z7601,Z1017⟩,⟨Z1831,Z5355,Z1831,Z1831⟩,⟨(R u113 Z2602 113),Z6150,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3447,(R Z6952 u105 105),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3500,Z7003,(R u1 Z45 1)⟩,⟨(R u21 Z1100 21),Z4973,(R Z7701 u89 89),(R u21 Z1100 21)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5381,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2664,Z6203,Z2664,Z2664⟩⟩,⟨⟨Z374,Z3710,(R Z7152 u105 105),Z374⟩,⟨Z1315,Z5070,Z1315,Z1315⟩,⟨Z2028,Z5547,Z2028,Z2028⟩,⟨Z2832,Z6432,Z2832,Z2832⟩⟩,⟨⟨Z622,Z4733,(R Z7343 u89 89),Z622⟩,⟨(R (R Z1513 u85 85) u89 89),Z5183,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),Z5777,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u123 (R u122 Z3082 122) 123),(R Z6721 u68 68),(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4870,(R Z7516 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),Z5279,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2406 48),Z6043,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3322,(R Z6857 u68 68),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3533,Z7049,(R Z164 u3 3)⟩,⟨(R Z1146 u85 85),Z4997,(R Z7729 u89 89),(R Z1146 u85 85)⟩,⟨Z1942,Z5422,Z1942,Z1942⟩,⟨(R Z2731 u85 85),(R Z6267 u105 105),(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨(R Z481 u9 9),Z3764,Z7207,(R Z481 u9 9)⟩,⟨Z1368,Z5092,Z1368,Z1368⟩,⟨(R u112 Z2067 112),Z5583,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2870,(R Z6518 u89 89),Z2870,Z2870⟩⟩,⟨⟨Z671,Z4763,(R Z7377 u105 105),Z671⟩,⟨(R u96 Z1546 96),Z5206,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2308,Z5852,Z2308,Z2308⟩,⟨Z3147,(R Z6754 u68 68),Z3147,Z3147⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4913,(R Z7539 u105 105),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5302,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R Z6074 u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3372,Z6897,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3616,Z7076,(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1196 u85 85),Z5020,Z7762,(R Z1196 u85 85)⟩,⟨Z1967,Z5459,Z1967,Z1967⟩,⟨Z2774,Z6315,Z2774,Z2774⟩⟩,⟨⟨Z531,Z3826,(R Z7242 u89 89),Z531⟩,⟨(R u32 Z1420 32),Z5127,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2161 u58 58),Z5669,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u122 Z2985 122),(R Z6575 u105 105),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z706,Z4782,(R Z7434 u89 89),Z706⟩,⟨(R u32 Z1578 32),Z5231,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2341,(R Z5958 u68 68),Z2341,Z2341⟩,⟨(R u122 Z3190 122),(R (R Z6795 u68 68) u89 89),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨(R u67 Z979 67),Z4933,(R Z7583 u89 89),(R u67 Z979 67)⟩,⟨(R u67 Z1800 67),Z5336,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2477 112),Z6120,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3424,Z6932,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z335,Z3661,(R (R Z7121 u89 89) u105 105),Z335⟩,⟨(R u96 Z1235 96),Z5053,Z7808,(R u96 Z1235 96)⟩,⟨Z1994,Z5511,Z1994,Z1994⟩,⟨(R (R Z2810 u51 51) u53 53),Z6370,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z574,Z3866,(R Z7272 u105 105),Z574⟩,⟨Z1466,Z5151,Z1466,Z1466⟩,⟨(R Z2214 u59 59),Z5711,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u123 Z3043 123),(R Z6638 u105 105),(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨Z746,Z4814,(R Z7469 u105 105),Z746⟩,⟨(R u32 Z1627 32),Z5260,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2364 48),(R (R Z6003 u68 68) u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u123 Z3255 123),(R (R (R Z6832 u68 68) u89 89) u105 105),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z1028,Z4949,(R Z7612 u105 105),Z1028⟩,⟨Z1843,Z5360,Z1843,Z1843⟩,⟨(R u123 (R u113 Z2612 113) 123),Z6166,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,⟨Z3455,Z6961,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3506,Z7012,(R u67 (R u65 Z128 65) 67)⟩,⟨Z1114,Z4977,(R Z7707 u89 89),Z1114⟩,⟨Z1900,Z5395,Z1900,Z1900⟩,⟨Z2674,Z6210,Z2674,Z2674⟩⟩,⟨⟨Z382,Z3724,Z7159,Z382⟩,⟨(R Z1332 u58 58),Z5074,(R Z1332 u58 58),(R Z1332 u58 58)⟩,⟨(R u48 Z2038 48),Z5559,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2836,Z6448,Z2836,Z2836⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4742,(R Z7347 u89 89),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5189,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),Z5810,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 Z3106 57),(R Z6732 u68 68),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4894,Z7522,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z5286,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),Z6048,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3326,(R (R Z6865 u68 68) u105 105),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z259,Z3559,(R Z7057 u89 89),Z259⟩,⟨(R u21 Z1159 21),Z5003,Z7737,(R u21 Z1159 21)⟩,⟨Z1951,Z5433,Z1951,Z1951⟩,⟨Z2750,Z6276,Z2750,Z2750⟩⟩,⟨⟨Z498,Z3799,Z7214,Z498⟩,⟨Z1377,Z5100,Z1377,Z1377⟩,⟨(R u112 Z2074 112),Z5597,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2879,Z6538,Z2879,Z2879⟩⟩,⟨⟨Z679,Z4767,Z7384,Z679⟩,⟨(R u96 Z1556 96),Z5212,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2313,Z5868,Z2313,Z2313⟩,⟨(R Z3154 u121 121),(R (R Z6768 u68 68) u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z936,Z4921,(R Z7546 u105 105),Z936⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5306,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2461 48),Z6082,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3384,Z6904,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3620,Z7087,(R Z299 u66 66)⟩,⟨(R Z1200 u85 85),Z5029,Z7772,(R Z1200 u85 85)⟩,⟨Z1971,Z5469,Z1971,Z1971⟩,⟨(R Z2781 u114 114),(R Z6322 u105 105),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R u67 Z543 67),Z3830,Z7248,(R u67 Z543 67)⟩,⟨(R u32 Z1430 32),Z5136,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u122 Z2178 122),Z5680,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),Z6598,(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z720,Z4800,(R Z7438 u89 89),Z720⟩,⟨(R u32 Z1582 32),Z5236,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2345,(R Z5964 u68 68),Z2345,Z2345⟩,⟨(R u122 Z3203 122),(R (R Z6799 u68 68) u105 105),(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨Z991,Z4937,Z7589,Z991⟩,⟨Z1818,Z5342,Z1818,Z1818⟩,⟨(R u112 Z2481 112),Z6136,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3433,Z6938,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z3668,(R Z7127 u89 89),(R u67 Z345 67)⟩,⟨(R u96 Z1242 96),Z5058,(R Z7823 u105 105),(R u96 Z1242 96)⟩,⟨Z1998,Z5528,Z1998,Z1998⟩,⟨Z2817,Z6378,Z2817,Z2817⟩⟩,⟨⟨Z590,Z3875,Z7282,Z590⟩,⟨Z1476,Z5160,Z1476,Z1476⟩,⟨(R u123 Z2235 123),Z5724,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u123 (R Z3047 u121 121) 123),Z6656,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨Z761,Z4842,Z7475,Z761⟩,⟨(R u32 Z1633 32),Z5264,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2378 112),(R Z6012 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6838 u68 68) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1038 u68 68),Z4953,Z7619,(R Z1038 u68 68)⟩,⟨Z1847,Z5365,Z1847,Z1847⟩,⟨(R u123 (R u113 Z2616 113) 123),Z6176,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,⟨Z3462,(R Z6984 u89 89),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3488,(R Z6991 u89 89),(R u1 Z38 1)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4966,(R Z7692 u89 89),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R Z1866 u68 68),Z5374,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2647,(R Z6189 u89 89),Z2647,Z2647⟩⟩,⟨⟨Z356,Z3677,Z7132,Z356⟩,⟨Z1255,Z5063,Z1255,Z1255⟩,⟨Z2016,Z5539,Z2016,Z2016⟩,⟨Z2822,Z6410,Z2822,Z2822⟩⟩,⟨⟨(R Z612 u68 68),Z3880,Z7311,(R Z612 u68 68)⟩,⟨(R u21 Z1483 21),Z5172,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2248 48),Z5744,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3052,Z6688,Z3052,Z3052⟩⟩,⟨⟨Z771,Z4858,(R Z7494 u105 105),Z771⟩,⟨(R u32 Z1642 32),Z5269,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),Z6032,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6844 u68 68),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z153,Z3522,Z7022,Z153⟩,⟨Z1138,Z4985,(R (R Z7714 u89 89) u105 105),Z1138⟩,⟨(R (R Z1920 u69 69) u97 97),Z5405,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R Z2680 u114 114),Z6236,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R Z405 u68 68),Z3756,(R Z7191 u89 89),(R Z405 u68 68)⟩,⟨Z1350,Z5082,Z1350,Z1350⟩,⟨(R u48 Z2047 48),Z5570,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2841,(R Z6503 u89 89),Z2841,Z2841⟩⟩,⟨⟨Z654,Z4753,(R Z7355 u105 105),Z654⟩,⟨(R u32 Z1523 32),Z5197,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2286 112),Z5826,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u57 Z3118 57),(R (R Z6741 u68 68) u105 105),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z895,Z4905,Z7527,Z895⟩,⟨(R u96 Z1658 96),Z5292,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),Z6062,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3335,Z6887,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z267,Z3575,Z7064,Z267⟩,⟨Z1167,Z5013,Z7747,Z1167⟩,⟨Z1957,Z5438,Z1957,Z1957⟩,⟨(R Z2758 u53 53),Z6294,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3817,Z7221,(R (R Z509 u66 66) u73 73)⟩,⟨(R u123 Z1405 123),Z5108,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u57 Z2095 57),Z5624,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2891,Z6565,Z2891,Z2891⟩⟩,⟨⟨Z694,Z4774,Z7402,Z694⟩,⟨(R u96 Z1561 96),Z5221,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2319,Z5883,Z2319,Z2319⟩,⟨Z3168,(R Z6778 u68 68),Z3168,Z3168⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4926,Z7557,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5317,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2468 48),Z6102,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3394,Z6912,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z320,Z3641,Z7098,Z320⟩,⟨(R u32 Z1215 32),Z5034,Z7783,(R u32 Z1215 32)⟩,⟨Z1978,Z5480,Z1978,Z1978⟩,⟨Z2787,Z6346,Z2787,Z2787⟩⟩,⟨⟨Z548,Z3858,Z7257,Z548⟩,⟨(R u96 Z1445 96),Z5141,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2184 u105 105),Z5692,(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨(R u123 Z3030 123),Z6614,(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨Z736,Z4806,Z7447,Z736⟩,⟨(R u96 Z1603 96),Z5250,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2351 48),(R Z5990 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3234 u59 59),(R Z6808 u68 68),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z1005,Z4942,Z7596,Z1005⟩,⟨Z1825,Z5349,Z1825,Z1825⟩,⟨(R u112 Z2487 112),(R Z6143 u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3443,Z6949,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3495,Z7000,(R u1 Z42 1)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4970,(R (R Z7698 u89 89) u105 105),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1870 u68 68),Z5378,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2659,Z6194,Z2659,Z2659⟩⟩,⟨⟨Z365,Z3703,(R Z7145 u105 105),Z365⟩,⟨(R (R Z1275 u9 9) u17 17),Z5067,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2024,Z5544,Z2024,Z2024⟩,⟨Z2829,(R Z6422 u105 105),Z2829,Z2829⟩⟩,⟨⟨(R Z617 u68 68),Z3884,Z7316,(R Z617 u68 68)⟩,⟨Z1489,Z5179,Z1489,Z1489⟩,⟨(R u48 Z2255 48),Z5760,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3078 u58 58),(R Z6715 u68 68),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z775,Z4866,(R Z7513 u89 89),Z775⟩,⟨(R u96 Z1646 96),Z5274,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),Z6038,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3319,(R Z6850 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z160,Z3528,Z7045,Z160⟩,⟨(R Z1143 u85 85),Z4994,(R Z7722 u89 89),(R Z1143 u85 85)⟩,⟨Z1930,Z5416,Z1930,Z1930⟩,⟨(R u113 Z2718 113),Z6264,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z475,Z3761,(R Z7204 u89 89),Z475⟩,⟨Z1360,Z5088,Z1360,Z1360⟩,⟨(R u112 Z2061 112),Z5579,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2865,(R Z6512 u89 89),Z2865,Z2865⟩⟩,⟨⟨(R Z668 u69 69),Z4760,(R Z7370 u105 105),(R Z668 u69 69)⟩,⟨(R u32 Z1533 32),Z5202,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2302,Z5839,Z2302,Z2302⟩,⟨Z3134,(R Z6750 u68 68),Z3134,Z3134⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4910,Z7534,(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1734 u33 33),Z5298,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2435 112),Z6067,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3351,Z6893,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z288,Z3613,Z7073,Z288⟩,⟨Z1193,Z5017,(R Z7753 u105 105),Z1193⟩,⟨Z1962,Z5453,Z1962,Z1962⟩,⟨Z2768,(R Z6307 u89 89),Z2768,Z2768⟩⟩,⟨⟨Z518,Z3823,(R Z7239 u89 89),Z518⟩,⟨(R u32 Z1414 32),Z5114,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2151,Z5665,Z2151,Z2151⟩,⟨(R u57 (R u49 Z2913 49) 57),Z6570,(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z703,Z4778,(R Z7416 u105 105),Z703⟩,⟨(R u32 Z1575 32),Z5225,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2335,Z5951,Z2335,Z2335⟩,⟨Z3182,(R Z6787 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u67 Z970 67),Z4930,(R Z7580 u89 89),(R u67 Z970 67)⟩,⟨Z1796,Z5329,Z1796,Z1796⟩,⟨(R u112 Z2474 112),Z6110,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3412,(R Z6925 u105 105),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3649,(R Z7118 u89 89),(R u67 Z332 67)⟩,⟨(R u32 Z1221 32),Z5042,(R Z7799 u105 105),(R u32 Z1221 32)⟩,⟨Z1989,Z5503,Z1989,Z1989⟩,⟨Z2807,Z6362,Z2807,Z2807⟩⟩,⟨⟨Z565,Z3862,Z7267,Z565⟩,⟨(R u96 Z1456 96),Z5145,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2202,Z5706,Z2202,Z2202⟩,⟨(R u123 Z3034 123),(R Z6632 u105 105),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨Z740,Z4810,Z7455,Z740⟩,⟨(R u96 Z1607 96),Z5257,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2361 48),(R Z5998 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u123 Z3249 123),(R (R Z6829 u68 68) u89 89),(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩,⟨⟨Z1019,Z4946,(R Z7605 u105 105),Z1019⟩,⟨Z1832,Z5356,Z1832,Z1832⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6152,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,⟨Z3451,Z6954,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3501,Z7004,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u21 Z1101 21),Z4974,(R Z7704 u89 89),(R u21 Z1101 21)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5389,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2671,(R Z6205 u105 105),Z2671,Z2671⟩⟩,⟨⟨Z377,Z3715,(R Z7153 u105 105),Z377⟩,⟨Z1328,Z5071,Z1328,Z1328⟩,⟨Z2030,Z5548,Z2030,Z2030⟩,⟨Z2833,Z6434,Z2833,Z2833⟩⟩,⟨⟨Z628,Z4734,(R Z7344 u89 89),Z628⟩,⟨(R (R Z1514 u85 85) u89 89),Z5184,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),Z5785,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u123 Z3086 123),(R (R Z6724 u68 68) u105 105),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4875,(R Z7517 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),Z5280,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),Z6044,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3323,(R Z6858 u68 68),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3536,Z7053,(R Z165 u3 3)⟩,⟨Z1147,Z4999,Z7733,Z1147⟩,⟨Z1943,Z5423,Z1943,Z1943⟩,⟨Z2734,Z6270,Z2734,Z2734⟩⟩,⟨⟨(R Z483 u9 9),Z3793,(R Z7208 u105 105),(R Z483 u9 9)⟩,⟨Z1371,Z5093,Z1371,Z1371⟩,⟨(R u112 Z2070 112),Z5585,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2873,(R Z6520 u89 89),Z2873,Z2873⟩⟩,⟨⟨Z676,Z4764,(R Z7378 u105 105),Z676⟩,⟨(R u96 Z1547 96),Z5208,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2310,Z5859,Z2310,Z2310⟩,⟨Z3151,(R Z6755 u68 68),Z3151,Z3151⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4915,Z7540,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1749,Z5303,Z1749,Z1749⟩,⟨(R u48 Z2457 48),(R Z6075 u105 105),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3375,Z6901,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3617,Z7078,(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1197 u85 85),Z5021,(R Z7769 u105 105),(R Z1197 u85 85)⟩,⟨Z1968,Z5460,Z1968,Z1968⟩,⟨Z2775,Z6318,Z2775,Z2775⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3827,(R Z7243 u89 89),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z5131,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2162 u58 58),Z5670,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z2988 122),Z6578,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z714,Z4783,(R Z7435 u89 89),Z714⟩,⟨(R u32 Z1579 32),Z5232,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2342 u105 105),(R Z5960 u68 68),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R u122 Z3191 122),(R Z6796 u68 68),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R Z984 u81 81),Z4934,(R Z7584 u89 89),(R Z984 u81 81)⟩,⟨(R u67 Z1801 67),Z5337,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u112 Z2478 112),(R Z6126 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3425,(R Z6935 u89 89),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z336,Z3663,(R Z7122 u89 89),Z336⟩,⟨(R u96 Z1236 96),Z5055,(R Z7818 u105 105),(R u96 Z1236 96)⟩,⟨Z1995,Z5521,Z1995,Z1995⟩,⟨(R Z2812 u51 51),(R Z6373 u105 105),(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨Z580,Z3868,(R Z7273 u105 105),Z580⟩,⟨(R u21 Z1471 21),Z5152,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u123 Z2223 123),Z5712,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u123 Z3044 123),(R Z6649 u105 105),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z747,Z4817,(R Z7470 u105 105),Z747⟩,⟨(R u32 Z1628 32),Z5261,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2375 112),(R (R Z6004 u68 68) u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3261,(R (R Z6833 u68 68) u89 89),Z3261,Z3261⟩⟩,⟨⟨Z1030,Z4950,(R Z7613 u105 105),Z1030⟩,⟨Z1844,Z5361,Z1844,Z1844⟩,⟨(R u113 Z2613 113),Z6168,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3456,(R Z6964 u105 105),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3512,(R Z7016 u105 105),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1121,Z4978,(R Z7708 u89 89),Z1121⟩,⟨Z1905,Z5396,Z1905,Z1905⟩,⟨(R Z2675 u114 114),Z6212,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z383,Z3733,Z7163,Z383⟩,⟨(R Z1333 u58 58),Z5075,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2039 48),Z5562,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2837,(R Z6494 u89 89),Z2837,Z2837⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4743,(R Z7348 u89 89),(R (R Z643 u5 5) u9 9)⟩,⟨Z1519,Z5192,Z1519,Z1519⟩,⟨(R u112 Z2279 112),Z5813,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3108,(R Z6734 u68 68),Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4897,Z7523,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),Z5287,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),Z6050,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3327,(R (R Z6868 u68 68) u105 105),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z261,Z3560,Z7059,Z261⟩,⟨(R u21 Z1160 21),Z5004,(R Z7741 u105 105),(R u21 Z1160 21)⟩,⟨Z1953,Z5434,Z1953,Z1953⟩,⟨Z2754,Z6278,Z2754,Z2754⟩⟩,⟨⟨Z501,Z3800,(R Z7216 u89 89),Z501⟩,⟨(R Z1383 u59 59),Z5101,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u112 Z2076 112),Z5603,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2882,Z6539,Z2882,Z2882⟩⟩,⟨⟨Z680,Z4768,Z7391,Z680⟩,⟨(R u96 Z1557 96),Z5213,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2314,Z5870,Z2314,Z2314⟩,⟨(R Z3156 u121 121),(R Z6771 u68 68),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z941,Z4922,(R Z7547 u105 105),Z941⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5308,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2462 48),Z6084,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3385,(R Z6906 u89 89),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z300,Z3632,(R Z7088 u105 105),Z300⟩,⟨Z1201,Z5030,(R Z7776 u105 105),Z1201⟩,⟨Z1972,Z5470,Z1972,Z1972⟩,⟨(R Z2782 u114 114),(R Z6324 u105 105),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z544,Z3831,Z7249,Z544⟩,⟨(R u32 Z1431 32),Z5137,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u122 Z2179 122),Z5685,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 (R Z2995 u121 121) 122),Z6600,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z721,Z4802,(R Z7439 u89 89),Z721⟩,⟨(R u96 Z1599 96),Z5237,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2346 u105 105),(R Z5970 u68 68),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3208,(R Z6800 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z992,Z4938,(R Z7590 u105 105),Z992⟩,⟨Z1819,Z5344,Z1819,Z1819⟩,⟨(R u112 Z2482 112),Z6138,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3434,(R Z6939 u105 105),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z346,Z3670,Z7128,Z346⟩,⟨(R u96 Z1244 96),Z5059,(R Z7826 u105 105),(R u96 Z1244 96)⟩,⟨Z1999,Z5530,Z1999,Z1999⟩,⟨Z2818,Z6380,Z2818,Z2818⟩⟩,⟨⟨Z591,Z3876,Z7294,Z591⟩,⟨(R u21 Z1477 21),Z5164,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R Z2237 u105 105),Z5727,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R u123 (R Z3048 u121 121) 123),Z6660,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z762,Z4847,Z7482,Z762⟩,⟨(R u32 Z1635 32),Z5265,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2385 112),(R Z6014 u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6839 u68 68),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1039 u68 68),Z4956,(R Z7688 u89 89),(R Z1039 u68 68)⟩,⟨Z1852,Z5366,Z1852,Z1852⟩,⟨(R u113 Z2617 113),Z6178,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3463,(R (R Z6985 u89 89) u105 105),Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41794 ok41794)
