import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s13761 : Store4 := (node (node (node (node (node (lf 2113540) (lf 17114325175) (lf 3211529) (lf 7231889380094826070054)) (node (lf 1252047977422454807) (lf 44535388921925) (lf 7822194198753371848744) (lf 1252047977422454807)) (node (lf 57727112241189) (lf 14564368537) (lf 111060741341206) (lf 57727112241189)) (node (lf 11879702701) (lf 16040943819) (lf 8707745986390446866446) (lf 11879702701))) (node (node (lf 40134926016521) (lf 125908377247941) (lf 3260709) (lf 7453376411968333201450)) (node (lf 972878684850651272) (lf 131405532717255) (lf 1114120) (lf 972878684850651272)) (node (lf 128104447385737) (lf 14832853205) (lf 107763548586026) (lf 128104447385737)) (node (lf 12416622757) (lf 62129856700463) (lf 7453160227091591118868) (lf 12416622757))) (node (node (lf 43433863553039) (lf 48933166964805) (lf 3178821) (lf 130855037943876)) (node (lf 120958896808084) (lf 14027432137) (lf 8707628889501600137224) (lf 120958896808084)) (node (lf 1053944579064422538) (lf 14966972575) (lf 1622086) (lf 1053944579064422538)) (node (lf 12416639129) (lf 1085497268139327664) (lf 84672461881366) (lf 12416639129))) (node (node (lf 114910844559497) (lf 119310502109321) (lf 3539297) (lf 114910844559497)) (node (lf 1026919682362613892) (lf 14832803989) (lf 90169483231246) (lf 1026919682362613892)) (node (lf 97318524510375) (lf 15369543845) (lf 7231862345302922264590) (lf 97318524510375)) (node (lf 12685107381) (lf 17114718431) (lf 107762206408726) (lf 12685107381)))) (node (node (node (lf 1409359877) (lf 1564857) (lf 3244303) (lf 8707745999584586399782)) (node (lf 118209782210711) (lf 130305886871749) (lf 8043564137036567134252) (lf 118209782210711)) (node (lf 57727112224777) (lf 52232909840411) (lf 1261594) (lf 57727112224777)) (node (lf 11879686313) (lf 15772246187) (lf 8781541969884674048014) (lf 11879686313))) (node (node (lf 756688309946753156) (lf 1026937276696404100) (lf 3211559) (lf 8560199070791429079082)) (node (lf 1270046982769180699) (lf 122609439662223) (lf 8559928836122088685576) (lf 1270046982769180699)) (node (lf 8560081976655523119240) (lf 14832804045) (lf 130853293113386) (lf 8560081976655523119240)) (node (lf 12148056213) (lf 1144046262788374734) (lf 91269397528596) (lf 12148056213))) (node (node (lf 96216999387275) (lf 57730333745221) (lf 3342661) (lf 127556905664586)) (node (lf 999886538786652302) (lf 14027399313) (lf 7453376393276635529224) (lf 999886538786652302)) (node (lf 97318390292645) (lf 1827025) (lf 129757942218856) (lf 97318390292645)) (node (lf 16711622837) (lf 16711876792) (lf 8781388851895389683734) (lf 16711622837))) (node (node (lf 1220629) (lf 7969930299079227113608) (lf 3285391) (lf 1220629)) (node (lf 1324087980348211239) (lf 14564384967) (lf 127552879132686) (lf 1324087980348211239)) (node (lf 96218744414351) (lf 1621357445551554600) (lf 7305658328797149446158) (lf 96218744414351)) (node (lf 12685058221) (lf 3162371) (lf 127553416003606) (lf 12685058221)))) (node (node (node (lf 4630683653) (lf 1515697) (lf 3277079) (lf 111061815083046)) (node (lf 117659959279767) (lf 61028197556295) (lf 81372987424776) (lf 117659959279767)) (node (lf 128104447402149) (lf 1827035) (lf 127554355527716) (lf 128104447402149)) (node (lf 16174686377) (lf 139104396091621) (lf 8781559984283183562766) (lf 16174686377))) (node (node (lf 900812294652559497) (lf 179226167279687) (lf 3162411) (lf 8781713122063677227050)) (node (lf 981886983952629915) (lf 8191291231262545068174) (lf 7453160220494521352200) (lf 981886983952629915)) (node (lf 163830319906859) (lf 16980353181) (lf 127556503011396) (lf 163830319906859)) (node (lf 12416639127) (lf 1144045712696787118) (lf 7453367392674450538516) (lf 12416639127))) (node (node (lf 927828394321764490) (lf 128106595147973) (lf 3293511) (lf 927828394321764490)) (node (lf 1351717) (lf 1786068) (lf 8707773004689676255240) (lf 1351717)) (node (lf 1062952877763674276) (lf 122060556402896) (lf 1949806) (lf 1062952877763674276)) (node (lf 12685107371) (lf 15772377275) (lf 7231889371298733047830) (lf 12685107371))) (node (node (lf 99516339626117) (lf 181425459003467) (lf 3482023) (lf 99516339626117)) (node (lf 100617059377319) (lf 14430036119) (lf 107762072190996) (lf 100617059377319)) (node (lf 131403384938639) (lf 1117024664621449384) (lf 7305676343195658960910) (lf 131403384938639)) (node (lf 16980091037) (lf 3252619) (lf 93468823470106) (lf 16980091037)))) (node (node (node (lf 13221568645) (lf 1459208065542299652) (lf 3391773) (lf 130853024677926)) (node (lf 84122774184073) (lf 114912858300615) (lf 108860778528776) (lf 84122774184073)) (node (lf 128105521160359) (lf 14698504347) (lf 93469628776486) (lf 128105521160359)) (node (lf 1523892) (lf 139104127393965) (lf 8781713106670514438158) (lf 1523892))) (node (node (lf 11476885643) (lf 13826064583) (lf 3326251) (lf 108864805060676)) (node (lf 1279072875734867988) (lf 14027448525) (lf 7231889363602151653384) (lf 1279072875734867988)) (node (lf 102816082649227) (lf 14967070879) (lf 111063962566726) (lf 102816082649227)) (node (lf 855785096552431766) (lf 132507192107217) (lf 8781541973183208931348) (lf 855785096552431766))) (node (node (lf 1187857) (lf 128107668906183) (lf 3244363) (lf 1187857)) (node (lf 1315079681447600132) (lf 5704818709) (lf 129751499767816) (lf 1315079681447600132)) (node (lf 61026049810471) (lf 15638241477) (lf 7453151216593801478158) (lf 61026049810471)) (node (lf 1564859) (lf 138554170359994) (lf 8781415873493153955862) (lf 1564859))) (node (node (lf 954862087519273109) (lf 1053955576194228362) (lf 3416479) (lf 954862087519273109)) (node (lf 12215238823) (lf 16711885015) (lf 130851816718356) (lf 12215238823)) (node (lf 8781442908838841073806) (lf 16040960235) (lf 93468018163726) (lf 8781442908838841073806)) (node (lf 12819325087) (lf 3326211) (lf 8781415881189735350308) (lf 12819325087))))) (node (node (node (node (lf 1138821) (lf 12819226783) (lf 3293449) (lf 7305676356389798494246)) (node (lf 1252047979033067543) (lf 59928551710789) (lf 9150359772062875484200) (lf 1252047979033067543)) (node (lf 57727112241161) (lf 16711885001) (lf 130851950936086) (lf 57727112241161)) (node (lf 11879702697) (lf 16040943787) (lf 8781532962685419290638) (lf 11879702697))) (node (node (lf 9740205152083120300036) (lf 1026937276964864197) (lf 3309861) (lf 8560181056392919564330)) (node (lf 1269787) (lf 131406606491851) (lf 6051171642093026263048) (lf 1269787)) (node (lf 128104984289417) (lf 14832853197) (lf 108863060230186) (lf 128104984289417)) (node (lf 12416622741) (lf 1648379043718479918) (lf 82473304375316) (lf 12416622741))) (node (node (lf 1216014783430656015) (lf 57729259987013) (lf 3195205) (lf 8560199086184591867974)) (node (lf 1302559) (lf 16174948557) (lf 7305793433487435923464) (lf 1302559)) (node (lf 1417261) (lf 1585318752055656528) (lf 127556905664586) (lf 1417261)) (node (lf 16711622839) (lf 991285) (lf 6272631657866327261206) (lf 16711622839))) (node (node (lf 114358941237384) (lf 128106595131529) (lf 3211625) (lf 114358941237384)) (node (lf 1026919682631049348) (lf 14295802005) (lf 107761669537806) (lf 1026919682631049348)) (node (lf 131403519221931) (lf 1062977070777794724) (lf 8707601871202370748430) (lf 131403519221931)) (node (lf 12685107373) (lf 17114718399) (lf 8560199059796312801302) (lf 12685107373)))) (node (node (node (lf 2483101701) (lf 1564849) (lf 3293455) (lf 8781532975879558823974)) (node (lf 100066162573463) (lf 1062970472298815690) (lf 8855364992568851546158) (lf 100066162573463)) (node (lf 97318121824421) (lf 1810651) (lf 93469494558756) (lf 97318121824421)) (node (lf 11879686289) (lf 1941613) (lf 108861181181966) (lf 11879686289))) (node (node (lf 900803498022609028) (lf 1026937276964839556) (lf 3227943) (lf 8781559999676346351658)) (node (lf 1270064576834289691) (lf 131405532684431) (lf 8707502788712033533960) (lf 1270064576834289691)) (node (lf 8560118005452542083208) (lf 16980353237) (lf 1392682) (lf 8560118005452542083208)) (node (lf 846777897163456660) (lf 1144046262788374702) (lf 7305676346494193844244) (lf 846777897163456660))) (node (node (lf 113809185431691) (lf 57729259970569) (lf 3162439) (lf 8781713139655863271498)) (node (lf 999903581552459926) (lf 16174948497) (lf 8707754990291166740488) (lf 999903581552459926)) (node (lf 130303739125925) (lf 1810649) (lf 130857453863016) (lf 130303739125925)) (node (lf 12416524441) (lf 136904768684216) (lf 90170020102166) (lf 12416524441))) (node (node (lf 10182981059645284720644) (lf 8560262142083443753096) (lf 3309935) (lf 10182981059645284720644)) (node (lf 161631296618535) (lf 14564384919) (lf 1163278) (lf 161631296618535)) (node (lf 131403384971431) (lf 1621361843598065704) (lf 8560036925811680657422) (lf 131403384971431)) (node (lf 12685058205) (lf 3195139) (lf 129752439291926) (lf 12685058205)))) (node (node (node (lf 4630814725) (lf 104466222612656) (lf 3408153) (lf 8707908129171172032550)) (node (lf 1253401) (lf 43435743043599) (lf 90169080578056) (lf 1253401)) (node (lf 97318121824393) (lf 14967070875) (lf 129753378816036) (lf 97318121824393)) (node (lf 16174686353) (lf 132507057627309) (lf 111060204470286) (lf 16174686353))) (node (node (lf 10403045515) (lf 179226167328839) (lf 3195179) (lf 129753781469226)) (node (lf 981886983818403978) (lf 8781587041621250719886) (lf 82472499068936) (lf 981886983818403978)) (node (lf 163831125213227) (lf 14967070935) (lf 129755526299716) (lf 163831125213227)) (node (lf 12819292327) (lf 1974385) (lf 107762072190996) (lf 12819292327))) (node (node (lf 927837190414786698) (lf 110514274869385) (lf 3342663) (lf 927837190414786698)) (node (lf 24741763391493) (lf 1786070) (lf 8781559980984648679432) (lf 24741763391493)) (node (lf 1062952877965025444) (lf 1925349) (lf 6051198666989325418510) (lf 1062952877965025444)) (node (lf 12685107355) (lf 139654890078426) (lf 7453250300183650320406) (lf 12685107355))) (node (node (lf 117110136348821) (lf 181425459019851) (lf 3252619) (lf 117110136348821)) (node (lf 100067236446375) (lf 999917878962077846) (lf 108861583835156) (lf 100067236446375)) (node (lf 131404458745999) (lf 1080992018976014504) (lf 7453250295785603809294) (lf 131404458745999)) (node (lf 4228309023) (lf 3260675) (lf 91270471270436) (lf 4228309023)))) (node (node (node (lf 11074183301) (lf 1459212463588810756) (lf 3178789) (lf 8560172049193664806954)) (node (lf 828746454143238280) (lf 131405666967755) (lf 111059801817096) (lf 828746454143238280)) (node (lf 128104447402121) (lf 1794203) (lf 129753513033766) (lf 128104447402121)) (node (lf 1523894) (lf 9298240007368015970476) (lf 129751902421006) (lf 1523894))) (node (node (lf 13624369291) (lf 14362935495) (lf 3350935) (lf 8707773037675025088580)) (node (lf 121508719730837) (lf 14027448521) (lf 7305676339897124077576) (lf 121508719730837)) (node (lf 837765199746654346) (lf 14967038159) (lf 127556637229126) (lf 837765199746654346)) (node (lf 3825655833) (lf 132507192107185) (lf 111060607123476) (lf 3825655833))) (node (node (lf 97316511015049) (lf 128106595147913) (lf 3293515) (lf 97316511015049)) (node (lf 810742502202318980) (lf 14564368581) (lf 130851011411976) (lf 810742502202318980)) (node (lf 34637770743823) (lf 15638241445) (lf 81373390077966) (lf 34637770743823)) (node (lf 12550758555) (lf 139653681987770) (lf 93468555034646) (lf 12550758555))) (node (node (lf 954862087250813060) (lf 1053962173263995018) (lf 7600842263873569800208) (lf 954862087250813060)) (node (lf 1384489) (lf 14564384921) (lf 1212436) (lf 1384489)) (node (lf 8781505959783715618958) (lf 1941739) (lf 7305793436785970806798) (lf 8781505959783715618958)) (node (lf 17114325179) (lf 3350935) (lf 107763145932836) (lf 17114325179))))) (node (node (node (node (lf 1130628) (lf 1441185969646010416) (lf 3326217) (lf 8560054953404329705510)) (node (lf 1252047979033116695) (lf 114912724082885) (lf 9297933724652820332584) (lf 1252047979033116695)) (node (lf 57727649128485) (lf 14564270233) (lf 1228822) (lf 57727649128485)) (node (lf 11879702673) (lf 1925323) (lf 107761669537806) (lf 11879702673))) (node (node (lf 9740205152083657170948) (lf 954875284611965060) (lf 3326245) (lf 8781541985277836836906)) (node (lf 50029859676187) (lf 131405532717199) (lf 7231763262812585050120) (lf 50029859676187)) (node (lf 6789194545579406164104) (lf 16980353243) (lf 111062083518506) (lf 6789194545579406164104)) (node (lf 12685058213) (lf 132507192090799) (lf 84672327663636) (lf 12685058213))) (node (node (lf 1216014783430770703) (lf 40136939708425) (lf 3227973) (lf 8707773038774536716358)) (node (lf 17044242358287) (lf 14027432081) (lf 7453367386077380771848) (lf 17044242358287)) (node (lf 33538124898341) (lf 1827037) (lf 130855440597066) (lf 33538124898341)) (node (lf 12416622761) (lf 8389599317) (lf 7231862349700968775702) (lf 12416622761))) (node (node (lf 114361021636750) (lf 128107132035209) (lf 3309929) (lf 114361021636750)) (node (lf 1368103) (lf 990910679573102740) (lf 108861181181966) (lf 1368103)) (node (lf 97318524477583) (lf 1908841) (lf 90169483231246) (lf 97318524477583)) (node (lf 12685107357) (lf 140203773386943) (lf 8707773012386257649686) (lf 12685107357)))) (node (node (node (lf 4630585349) (lf 1548473) (lf 3277077) (lf 107763280150566)) (node (lf 117658348617879) (lf 1062970472298815684) (lf 9150512897748741242926) (lf 117658348617879)) (node (lf 101716168335525) (lf 14832853147) (lf 107763145932836) (lf 101716168335525)) (node (lf 16174686381) (lf 62129722466349) (lf 8560199055398266290190) (lf 16174686381))) (node (node (lf 900812294115631236) (lf 1630279) (lf 3309863) (lf 111062083518506)) (node (lf 87421711769739) (lf 131406606491791) (lf 8781289765007005958152) (lf 87421711769739)) (node (lf 8560118009301034107016) (lf 14832803997) (lf 108864805060676) (lf 8560118009301034107016)) (node (lf 1499191) (lf 1080995317913600174) (lf 93468420816916) (lf 1499191))) (node (node (lf 113811198713999) (lf 114912455614661) (lf 3211591) (lf 129755928952906)) (node (lf 999903581552459918) (lf 14698602709) (lf 8781541966586139164680) (lf 999903581552459918)) (node (lf 1062946280693907620) (lf 1810641) (lf 1900648) (lf 1062946280693907620)) (node (lf 16711622825) (lf 17114833115) (lf 8560036930209727168534) (lf 16711622825))) (node (node (lf 99516071190661) (lf 1663051) (lf 3342703) (lf 99516071190661)) (node (lf 161631833489447) (lf 14967038151) (lf 90169885884436) (lf 161631833489447)) (node (lf 131404458746027) (lf 132506789388457) (lf 91268994875406) (lf 131404458746027)) (node (lf 16980091061) (lf 3219847) (lf 130851950936086) (lf 16980091061)))) (node (node (node (lf 10000343173) (lf 1613893) (lf 3244315) (lf 127554489745446)) (node (lf 13745439023113) (lf 61028197556239) (lf 93467615510536) (lf 13745439023113)) (node (lf 128104984289447) (lf 14967070923) (lf 130852890460196) (lf 128104984289447)) (node (lf 12550856885) (lf 139104127590605) (lf 8781695092272004923406) (lf 12550856885))) (node (node (lf 11476787339) (lf 118211393167559) (lf 3244331) (lf 130853293113386)) (node (lf 33537051025429) (lf 8781650092016033906830) (lf 84671522357256) (lf 33537051025429)) (node (lf 163831125229611) (lf 14967070927) (lf 130855037943876) (lf 163831125229611)) (node (lf 12819292311) (lf 62129856946281) (lf 7453376399873705295892) (lf 12819292311))) (node (node (lf 927837191354318991) (lf 128107132035271) (lf 3162443) (lf 927837191354318991)) (node (lf 1315075283132653572) (lf 1744981) (lf 111059801817096) (lf 1315075283132653572)) (node (lf 1433647) (lf 1917156) (lf 6272559595874242691086) (lf 1433647)) (node (lf 1548475) (lf 139654890078394) (lf 8560054944608236683286) (lf 1548475))) (node (node (lf 810733705035423876) (lf 120410416455883) (lf 3187075) (lf 810733705035423876)) (node (lf 11678318759) (lf 14564384981) (lf 111060607123476) (lf 11678318759)) (node (lf 7010555477762724118670) (lf 1117020815994978472) (lf 8707628892800135020558) (lf 7010555477762724118670)) (node (lf 12819325111) (lf 3293443) (lf 7231889378995314442276) (lf 12819325111)))) (node (node (node (lf 13221666949) (lf 1459212463857246212) (lf 3195173) (lf 8781532978078582079530)) (node (lf 972878684850667668) (lf 131405666967751) (lf 127552476479496) (lf 972878684850667668)) (node (lf 97318121808009) (lf 14698504347) (lf 130853024677926) (lf 97318121808009)) (node (lf 1482805) (lf 9298240007367613317292) (lf 130851414065166) (lf 1482805))) (node (node (lf 13624500363) (lf 14362984647) (lf 3473729) (lf 111063828348996)) (node (lf 120956816408724) (lf 16174948559) (lf 7453250292487068925960) (lf 120956816408724)) (node (lf 1053944579064430763) (lf 17114587351) (lf 129755660517446) (lf 1053944579064430763)) (node (lf 12416639157) (lf 132506789224625) (lf 129752305074196) (lf 12416639157))) (node (node (lf 114908697059465) (lf 128107132035269) (lf 3342667) (lf 114908697059465)) (node (lf 1026919682631073957) (lf 14564368533) (lf 81373390077966) (lf 1026919682631073957)) (node (lf 61026049810447) (lf 15906676933) (lf 7231799294908138962958) (lf 61026049810447)) (node (lf 1532075) (lf 16980484285) (lf 8707745990788493377558) (lf 1532075))) (node (node (lf 954862087519248516) (lf 1053962173398212746) (lf 6420241642551826022428) (lf 954862087519248516)) (node (lf 31338833174565) (lf 14564368585) (lf 93468555034646) (lf 31338833174565)) (node (lf 8781505959233624260750) (lf 15906726059) (lf 7453367389375915655182) (lf 8781505959233624260750)) (node (lf 12819292335) (lf 3547567) (lf 111061680865316) (lf 12819292335))))) (node (node (node (node (lf 1089541) (lf 1564861) (lf 3211535) (lf 93469628776486)) (node (lf 118209782161559) (lf 121509793849541) (lf 7600842277067709333544) (lf 118209782161559)) (node (lf 57728185999397) (lf 1794139) (lf 90170288537626) (lf 57728185999397)) (node (lf 16174686383) (lf 1925291) (lf 7453376396575170412558) (lf 16174686383))) (node (node (lf 92918464454789) (lf 1026932878649892996) (lf 3162407) (lf 108863060230186)) (node (lf 50031738740763) (lf 131406606491847) (lf 7453124191697502322696) (lf 50031738740763)) (node (lf 8560118009301034123428) (lf 14832853149) (lf 127554758180906) (lf 8560118009301034123428)) (node (lf 12685058197) (lf 140203773255855) (lf 90169885884436) (lf 12685058197))) (node (node (lf 87420906365067) (lf 57729259986953) (lf 3293509) (lf 8781560015069509140550)) (node (lf 855771350710796430) (lf 16174948553) (lf 107761266884616) (lf 855771350710796430)) (node (lf 59926403964965) (lf 1827033) (lf 1654858) (lf 59926403964965)) (node (lf 12416622745) (lf 16712007896) (lf 8707601875600417259542) (lf 12416622745))) (node (node (lf 114361021636744) (lf 8560262142083443769540) (lf 3244399) (lf 114361021636744)) (node (lf 1324087980348211239) (lf 1761367) (lf 111060204470286) (lf 1324087980348211239)) (node (lf 131403519221927) (lf 66528037642313) (lf 7231871352502177021966) (lf 131403519221927)) (node (lf 16980091067) (lf 140203706269886) (lf 111060741341206) (lf 16980091067)))) (node (node (node (lf 2483200005) (lf 1548465) (lf 3211543) (lf 108862791794726)) (node (lf 117659959230615) (lf 1695823) (lf 78074452492296) (lf 117659959230615)) (node (lf 92919941079177) (lf 14832853195) (lf 108862657576996) (lf 92919941079177)) (node (lf 11879653521) (lf 132507057873069) (lf 8707773007988211138574) (lf 11879653521))) (node (node (lf 900812294652502148) (lf 179225630408775) (lf 3326247) (lf 127554758180906)) (node (lf 102814874558603) (lf 8781650092566125297862) (lf 78074452492296) (lf 102814874558603)) (node (lf 1400875) (lf 14832738461) (lf 111063828348996) (lf 1400875)) (node (lf 12416639143) (lf 1144046262788145326) (lf 7305793440084505690132) (lf 12416639143))) (node (node (lf 783713206245908618) (lf 119310502125765) (lf 3227975) (lf 130855440597066)) (node (lf 999903581552427150) (lf 1753300) (lf 8560199052099731406856) (lf 999903581552427150)) (node (lf 1062952877965025450) (lf 1777873) (lf 1933420) (lf 1062952877965025450)) (node (lf 1531963) (lf 17114554555) (lf 91269531746326) (lf 1531963))) (node (node (lf 117110136316053) (lf 181424653697099) (lf 3457393) (lf 117110136316053)) (node (lf 161631833538599) (lf 14967038103) (lf 93468420816916) (lf 161631833538599)) (node (lf 105015105872015) (lf 1117024664621449416) (lf 7231889366900686536718) (lf 105015105872015)) (node (lf 12684992669) (lf 3227907) (lf 91269800181786) (lf 12684992669)))) (node (node (node (lf 11074084997) (lf 1459212463857270853) (lf 3277083) (lf 129753513033766)) (node (lf 10330573028832560971784) (lf 61028197523471) (lf 107761266884616) (lf 10330573028832560971784)) (node (lf 101716168335497) (lf 1794251) (lf 1343524) (lf 101716168335497)) (node (lf 1491124) (lf 139104127590573) (lf 127552879132686) (lf 1491124))) (node (node (lf 13624270987) (lf 117661570236615) (lf 3309867) (lf 7453376426261984362564)) (node (lf 51129237069845) (lf 7583965201) (lf 91268592222216) (lf 51129237069845)) (node (lf 102816082665643) (lf 17114587355) (lf 1605700) (lf 102816082665643)) (node (lf 12282290327) (lf 13577312604388730732592) (lf 8707754996888236507156) (lf 12282290327))) (node (node (lf 927837191354310794) (lf 114912455614601) (lf 3195211) (lf 927837191354310794)) (node (lf 1315079681179164676) (lf 48933972254741) (lf 127552476479496) (lf 1315079681179164676)) (node (lf 25841409253391) (lf 15906709733) (lf 7231790287708884205582) (lf 25841409253391)) (node (lf 12819325099) (lf 139654889947322) (lf 8707628897198181531670) (lf 12819325099))) (node (node (lf 954848893111279748) (lf 1053962173398221003) (lf 3219847) (lf 954848893111279748)) (node (lf 12215189671) (lf 14564384969) (lf 127553281785876) (lf 12215189671)) (node (lf 8781505959783715651750) (lf 1117024664621220008) (lf 8781415869095107444750) (lf 8781505959783715651750)) (node (lf 12819325103) (lf 3318163) (lf 7305676355290286866468) (lf 12819325103)))) (node (node (node (lf 13221798021) (lf 125907840344261) (lf 3227941) (lf 107763548586026)) (node (lf 972878684850667656) (lf 114912858267791) (lf 130851011411976) (lf 972878684850667656)) (node (lf 128104984289445) (lf 6241869853) (lf 1359910) (lf 128104984289445)) (node (lf 3557072917) (lf 1957999) (lf 6272568606372032331796) (lf 3557072917))) (node (node (lf 909820593553129611) (lf 1646665) (lf 3522881) (lf 129755526299716)) (node (lf 120958896808090) (lf 14027448465) (lf 8560054936911655288840) (lf 120958896808090)) (node (lf 1053944578930204810) (lf 14967038111) (lf 130855172161606) (lf 1053944578930204810)) (node (lf 12416639145) (lf 1085498367919390896) (lf 130851816718356) (lf 12416639145))) (node (node (lf 114910844559503) (lf 114912455598217) (lf 3318163) (lf 114910844559503)) (node (lf 1026915284316102788) (lf 14832804037) (lf 82472901722126) (lf 1026915284316102788)) (node (lf 61026049777679) (lf 15906676901) (lf 82472901722126) (lf 61026049777679)) (node (lf 1532059) (lf 139104060407996) (lf 8781532967083465801750) (lf 1532059))) (node (node (lf 1237015) (lf 1679437) (lf 6420241643651337650206) (lf 1237015)) (node (lf 22542605918217) (lf 16711885013) (lf 107762206408726) (lf 22542605918217)) (node (lf 7583703057) (lf 1958123) (lf 8560172033800502018062) (lf 7583703057)) (node (lf 12819292319) (lf 3178761) (lf 129753378816036) (lf 12819292319))))))
set_option maxRecDepth 524288 in
private def p13761 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ea61bd86ae8f4f007c06f470b828e1c2a3d2c03f00091e8e0dc81968f3b003c3ce47398e7201123d0c03d027d1bce00b86f28f3f0404075479d833e035a3cdc1ad033a065a3ccc37906a91e5e1be83548f2b0df43c54793820203b23c8c15f01d5116e22d8436873b0a441ce478f821e03d23c6c65f02691e2e1af83548f130614032406380060194031818f005d1e1e05e80bf03d601ea3c2c32d03ca02fa3c1c01f044d1e0617e82f5046d1dfe18d82d0889b1134117465b8332065c0e781ad0cb51df60c280668ef70a44137477985060874138c27105aa0c1c1684777835206623bac2d5059d1dce18d82d28e37050c38d47718196015a3b7c1e90302084a3acc3db07aa0c943ac476d8d1e04c2158c01f06c20ac40c8822705860f023b5c1a50e291da6180809c8ecf06341df4765857a08e23b1c11101e90ac600f8361056206440c680de8ec30d6c090825b06e50e36137838d07451b361fd846c8d6f098c35b447785e21b3411d82bb08ed0db61b683ac88ef08ec16982590e8d08661f78219086a11da3afc2d1059e0ba43a3475d853a1cca3adc3d907aa080437641e787b60f4c0f383de8eb307b41ef475783860f223aac29d04aa08e23a4c2d1059e089418887488ea7029c0224751839e0f6a3a7c72104391d3617082d088ef08fc23b474b860e0b9c169474985ee0bca3a3c30b06220d423a2c3d907be081c1f342198e4208623a1c45104651d0600483f28e7f0af41df473d82ce1cee08a80f48e73102c21b473787920dc239ac01904a608a2399c24d04711cc612882388e5f057409846b780321ada396c00b07ed1cae0ab80ee8e53094411d472785f20f22218c43102611c961ac83548e47026400a802e8e431104000471f860e09c238ec15702611c6e07d80de8e33043c06d4717812a0024041c08308220fca38ac1d503310cc619881f101811c4e0b38711821603d2386c1470e191c3e15e870e88ef11dc11c470f83220f02386c10900160352385c3ef0002197c20d870982660364383c1cf087d1c160b880f48e0706dc0cd46e382621ab607d815501e9180e04c807688ef0a3c137446983be0662231c3eb0cc208c222fc253005510fe0ce8198887b0a4c119443b803210f220bc1c50d590fe621d83f8880b10ec202440388be100a206c469082d1006234840c87fb11dc23143e988ee1002000c3e900010fe61fc800087d70fac0004275866a09d209bc1e3026d0d0e00b86e2840b08141a183fd087d0ad6155823c8567057c0ae860282fb0ad41a482b282f305e4105817c828300e40ed814087e70fcc000470182d203e2369c6d3045d1bfe009821a842f090c10b440b88be102a37ec2430896110410b46fb820603b218cc31904f91be611984738cc210ca233c44f08e6119a1fac00107ea10b237bc233089b0004226847707d51bd614782728d171a2c07746f3821e037a378c1dd07a919ee0d4867a8ceb0314204c045000219d420446ef83160192376c33707cd1bae0da819b03f2022a13ac2b904e91ba6160832306a11b9e1648064826f04dc36144198316053a20ac01906b21062054c001082a02a2372c2fb01391b8e02d811d005910be21780ec85170894114835d05151b860db81968dbf06dc048406d80da001236ec01904a6089a21ec253005d0ede21e83b68db7005400246d9806e0012336c087013d0e76336826e817300741154097812e0e7405c44798132023a20cc263044d104e01a8004873b106423c841287370e741a9839a8daf005c00246d58242037a369c21b0882112a368c06905c91b3e009821d0892109406c4439887203b2223c45f088d1a260ed819a88eb077c0cd43ff800200941f4847507fd10be217868904611b36178823c815f02bc00246cb838e065a230c32d08c11b260f281f504251b1e0e381c1032d1b161b080e08d8706040a742b1858e0f0213ac27505611b060ab80e68d7f07f40cd43b5876a0e8a35ec1ff03f2066a230c07301810ff61fe84608d7707140df81968d730cb405f440f88ee103a35bc35904511ad60ec81b303351ace0f181988d630e1c1aa46af86ae0d52356c1e90312084a355c37b06a91aa6180809e8d4f0ca417246a5860a027a063c1f9018d101e203847708ad1a8e022869d089d1a8632b84568d3f0e0c1aa469d88e6102234dc1bd03711a561c381dd028111c61bf835488df06b434a443d840a11bc238843c8d330b8c168469782ae19a421981308d2b073c0cd441188d21042228c45f08a119de33b82728d271a3c09a43ef87de0002348c157026910e620d8426882b19d420a43fb87f610e2347c43707ef00041fac3f707e919b6336822e8d1b0fec217468b885e08cc344c3fb08a51a1e23b84068d0b0bc404844598032001221ac47308b10fc621a80d507e2107a212c3fb08491a0e06c8431883610c2331c0010cc60362340c25106dd19fe0ac81308cfb057c077467b803601f220dc475083519e600e82e300f919de00084590ceb11cc1f746738026035222dc2730853117c22d43ed87da10a4335c66b033519c6148866f84e608cc336c66108ad110623a84408cd706b4077466987da10a4075466781ae19960008663883611d41f4466188ee113232fc4730869197617882d28cb7194c07786598866195e23b84288cab0a44119465382b204d2328c0f1024d) (ReplayFast.packedGroup 6 0x4ca43cc297046521de0ab80ea90eb06840cb487385f60272026c04d006121c616982d105ea0cec179486f87be0c2c19582d087970bcc40242f987960be4436c2ff059d21ae07b818301f11f2e1bd875a8ddb044c0b280f48323059c07a81910f950f9e1f386ed067a0b4a17dc2fb06020b3a434c257005920660c780668dab0d6c36a41ff85ea0cac1a840c983fe023c0644087810e06e2056c0ad019920060fe88188fd70d8406f40af815e1e12388c149023a037a039c19505a60b4403980b1016600cc04446b981621aa60f5832c82470704091469582ca1c42201c1bd0d521fac34a40258806111c012821b01260b5403d466d80ea1ae403d4405839e0662132c2d90809048e17d866c80c3018409182650061058e0b681628d8b007c362427d900209f2433c1af10ca065a34dc19b0d360662432c1b1038e022a1c7c10b071d0d06027834100a5218e0db80f290c3076c01c813a903f032c02a438f82c203d20c3c1fd030e084a06ec11106b603741c7876280d70254004806a84fb0bd413e444d848e1132082c10501ad0c8619082f50dd30ccc1a8422b845208ac37482d08f7f08a411382f50f7d1d9612a876506dd141e30e815f0c01030601d850680e301c406047b3870a1eca354c387103d117e00c845e84f700ec13d431980760c62182c3050d51058e0b1821290bf009c411485d854208f242dc2c70ecd0d2e04f834b017d215e00b80e088cf0ed4233822e84f70e1413d4319870a0c62161c2c310ad21661ba885783220efa42ac1ad01091e4621687908cd319a41f54853831e049a1fac3f50cf9214621c80d4909f0f9c1e94085818a02141f940ab818a02ac1f947b7817e01e2042c41101091016008824b02061a2c20287b68e370564098871b01d51f0e3e1878f021e1bcc07b80e1030207f4426c7d70425212e15587d490931f5c3b741fb83f60f9a13cc38104f1211e14a883e8d1f1a3c32946438c8a0d5c321482d820220b2022c15f008921160ab8674908708fc16a821a9083051c09843ff8496025408483fe907f057433a483d82ba04d2416c3f50f210b5e154829f06a1092612482d7043509ee18e827a8edb0fdc416440d82ba1db2055c40d015520ee00882d90e9d20e6149867683f307e4065466f852619ba41bc2e70879209e007882686830d040654835802213b2032c18f00c90eae0b883aa906700a4373802e90630a5c0af8674905f002c38646e3828e1a0a339c147084610dc3718672905b10dc38e482b852e1bda414c1470e39209e0cf866280b30164021482586a60ec21b6c35302e20db4382482381ea03e40df812c884310843ce4821848a08ba40fc1dd027d072e0e5802c903b03c440dc09b00511c36332870c9033061410948178e421a2a101c203019520560d780f88137026c04e83050059204e178823a84330a0c10c4811828e198a407c1c705f6027a172c2f505c91f7e0d581dd0fbd1fae0fe876e8f9f07d40fb80f88e1f0ba43e782ce84fb09f43f5870e868f0d141a382e487230d4c1d4839107a520361a983a907220f52405c3530776059c1d6480983820272402c2cf100a0b4a403c29d07721f2a402c32105c9096617482590475200e0b580f484f30a8413e87c704f12006190832904f508c612182308fff0bac16747fd83ba06623d9c3170f631ec43d9827c8ff70c841a847f984b608ea38fc4350e3e0b4a3fbc1db03311a9604f86a50d530bec11b465b80ea1aa403e437d82b2196a0a7c1bf029d04ae1be87f6825304ac1088128871f06041c747b1870a1ec23dac35b0f690e9616583a48f070d843c1468b801a092c10d41cb83960272032c2bf00c90ede14b815f0d150ade0c0817482ff05fc15b83b68fef052c09e46af86f21aba3fac38707b11fce1c2835483a7074c0cc426b84d60b1c160839a8fe3071c037830101411fbe0b480f4874705741d147b9864e02fa1c4c3890f711fb611d82bb04791a0e34181328e731ce409a47eb84f60ae413e47e9834a06623f3c01904491f96129823a8fc70a5433b4413802e104a3f0c1990fbf06f40cd47dd870a079a3d9c2b90f560b4c3d982d08843100421047db84a20d641b947d983aa0f52026c2bf00991f5e0e281bd01ed1f5612d82388fa700a401782c90ddd05460cb81e1033505360a6820f02a11f4614986f6829f084410681bd01c2036c1af814e818f1f4c0cd80c703f2033417787d08fa707fc04480cd0fa30ce416947cf85fa0bd411d47cd84020cf41f347cb86fe0eb23e4c381054a09e21e0c10f002e0d6c3b180e10de603dc0fe81bd0edd070e08881c301ed01360c2804d00c90ec61d483b1030e0f023e3c239047a1ba619986e881830cbc060432d865a03023e2c2d305a20bd417947c3802e043c3de47c182e203e23dfc32906a11ef606f81e901c11eee08880f68f7300f413c4719802e1c62202c40508911ede04a80248f430c5c16941938596064c03246e985ee1ba2067c29504e502260ff8089067e033a203c29504e6101c02241e387121e820c4c18903c6084a3dac11106e902e600a835d05c602e411482cf05a2098419986e88f670bd4387c33b06a10eae1d583b10e1e03d23d8c31704f50be617c83ca8d6707a435947af80aa014c19f808903fe00cc06543a58326019a1c7c38f074a0efa3d6c31705a11eae191832905a1)) (q (ReplayFast.packedGroup 6 0x7ae1ae8537002603ec332406f913e141417682e905ce0b941a8801504ae08e403782d7057e03e40d984eb005a06b40428117034e1422037c23505da0ba444f82e506a2005436d82bf005a07ac35d812700de082c3d143fd8fc20e6a1f8c02d00620f0e00a86e487670b542a7835d041214dc1d984a086630cc428443b38026205a1d0c2ff00e90d5e0cc819b0d3606f410381aa86630c6c1984075815a15042a783570a9a090c009807486d70f0c1b540eb8a3e150410480eb0f2610b42288447015a004c1f8436986a602cc1e940eb81d608262a783570a9903ae28f80ad035a03aa0e2c78d083d03ae0cb8101033a21fc20e85410cae03ac0aa83fd0cc20d4c121822f06d20a3c1d983a1075a1542056c54f06ba14da03ac3f908c6112417387750dfd011e04c8203005e063c02381270412071405680748dcf1e3c08780488d7311bc0734443835a2142128c10100260944221818588a60fc2024c003005e00a402481850dcd0c760cd83d907ae0dfc3e6427b840e083c0ea81b107ae0dfc1f340b390de07b438a40718006077c234827b063a01c405946a982262292198c35303be0cc401986b8834f069c0e9407385a2066c0cc80b300e61aa2198c0a103be0c6c1ec833101651be614b86f91079099e3ff8266815f000c0d4807b033202bc03a46b985a20b4c0cd8199011201cc35c48bd87f21174139874b0ded10fe1fb86930846073c21f80d68f37004c000c00107d6106c32b879b01ad22ee0ab83f7085a222e07781ad1116066a212c0fb10650946346842504a11e6e3cd80ec91730fbc1fc84350ef311243bc4125837e049242cc20b10b122ae08b80f48cd3055c33448a186a6077444ec13d082e066244dc2e306c5222638a8197035e084a0d8c19b07b206640f681bd0425068e45a8213034606c40cb424f849e0ba411d42a385460d4242cc18f06810ed614a83b48ccb19943ce47418e82100403542c386ea0b0c1b7450790b20dba22ac50708aa159a283c50702ae05743054041808201f2092c18301e20492070c0e10331213e084800b01ad20fe0df883e85f31e2417c4711802e1c423f4c1d10fd11f0e00b87c28493004412447e1837e2272155c2ab04711dbe17e889a8e13065c037808a8dd31f6c4274569801e004428644558b0605642b744038ad205642b843fb8e8e0b4a0fdc33d03f50cde1ec833707a907de0fb876e86470c8c374431391620c4c1a841db88ba0fec22a841b028e1c2209fc0b708061ff201cc03903b605043f0813e80830104167486b87f2118c22488a0909b0e1418b82768ea70a543a980ce8e5f00dc13c444388921094221865704a303b43cd887e845304841318228831309440c446cd847e2222101c09903d50146028820300a50ed60ae872f0d9a0ed20f5c003005501c60f580708f9f06dc07c4339850a0d4219ac8ab0eed0c8600183350672015a11ec277064208f207cc0f9032d09f614c873280f3048c03a807900060b3413e41e183c21f3c435884c916f0d6444848b5834e1c52459c0370f650236178808d059d22c616982d1115f0bb4456c2df06a122ae0d480e181c2065a454c3e707a50fc612188a1046106261ac823b04720fc41ac8188914f0264045489385ee0b3a153c2a711251b263c481a9114e06640cb865b03ea03840f286c906be20fc1c780db0d8603d244bc013112d229e0d486e088cf0a5c233411f823e037a43ac87500220034248487589e2002424b483f8372042c10947bf852e20fa3c4c1af10e91ade0d0876e882b046c20a430386060f220c4c33b0f7d038e1ac80190ff21adc36e87d505ea0ca419d83f106a103860fa80e301c206fc0c4441581ea098c00c8415005a0b1400280490f1122960b280f2860321cc18088090d951ffe16e87fe88e71cbc14b8473045d1d6e0ca875a8047008c0754267802a026413344398872035a451c03d0f65099e01780290592099a450c2e70eea086a44fc2f105fd203e171877e8f0f1e1c03b4041901e01da011c04100450bfe17f82d28fc306643f0876e8fb707641ed820103351ca612982388d030b7c16841cd86b21a043ed81cd0e4e1ca244ec1f50311226e19482c106a11fae2878523028e14f207cc0f910d61f5c0cd81e103ee084a362c01f01ea03dc36287eb03fa212244cc2bf1031225e0068492912b0aec1a84893853a0d42066c013001e187c17185ac819303240664891803a0b8c11540a1863611d40398468811b0234048830101411fee19c833f05a51fb604c808c822f044c08b821287e30ae412e822682670fc4099439384b600b2115c22b059d0dde187835085ff08f419a87ed059e1c3c3fd4229803e1fac362835b0f0608a41c9837705fe07241e441c1811a02860e080a09027094c409488f852609ca3d3c3610f4d22361ae87988deb0fbc21a86f487bf0d741ef426f852a09ba36ac0170da91c7e13f874e8d1f1c7c22243ed8d1e05641f581cf07d9222e0e786928f9300dc3e44683839e1a0a3cbc3570f2d081617182ce816f07740cd40b5816e02d4102488984fe1e0a1c1c3830e49221e22b845d0cae22161fd88838e5611bc348488180220fe243fc01301ad04e61c3813902d61d6a38ec00b01fe199a217c0fb047e10ba32cc71d0cb21caa43ec1cf0d350de61bc878a90f70dec3c5445b88b604c2202c65f080a) (q (ReplayFast.packedGroup 6 0xc5c3d0832f083f0cf43ee441d8016101607f83f7085a0f6607681ad032e09160ce871c8047004c07f8821048a008a1e9c013072a00f21cfc437085a220a1cac31705a20b5416982e70dee1d3c147827f10990e2e05987db115107ee1e981fb07b10df625c861d017a15ba182c0130a6100060808000814b029438e407980c21c240ca807882f30c5c16982d105ea0e143d88003051209f414340bd81fe1cb43c840a5833a0df201ec0bd080a0e7c07283170f5222cc3d987ad1146079c01e85230fd613940a6839f01ca05e42448659035a028c063837d02a211fc23080a508f9079e3d687a1062e0e1417681e6817b02f420242b782020c1404140bd873e084405e429980261482108c7f30f420bb418b87ad070a1ba405981ff072a0a6442640bd8fe61ecc45187ad11660c5c072803d0a460e7c07281790146031c1be80bd06c60e2c03a40bd81461a6419d82df017a08443f5847d0912029423f41e783ce0cac1ec82b707a510162a0807b0aa1088611082df0449100e409873504a6006416d8301039610ec35d885287f707b40d5436b8e5a0daa1f8c21f0ff9072600783b280cb0f243ab81c9032d00be17182cf0d320b9c1838670805703e4127801904f2094c0028809047200ac032802e879b1d74457875e8787059439d43b3852222f21d8c291075319543a5827286d70424211846506d6213a0b0c1af05fe1ad445a821302c20ace185874c82c30bb417483510566059402f87ae82730dec09f81dd0ffa02dc35a87d7027203d420b813c8273058409c83dd042501be1bd8355071601ba1d2c6b1016604fc05b86b5073604e4450880287370e1c05987fd0eb602da12ac35104aa0b021c9c86503550e2644382728647051c19143818e9610f219fc1cf0cd50c8e0ac867f0866195c3cf42f7835a02da101c0b30de1011e101804684f301f417187e505ee1c3c176832304f1011e4538479067e011a1bbc4430325088e111875e86770d74355428b838e0a2a138c143027904d60e7813482db1ac40ee8387113e05b434d87cb03fa0e5c09e41db828e0a0c00981da843b1c1c09a416d83ba0e1c44f870f0d3605b43ed88070e8d076e0ed827104390b06160823a81e3067407843398d620774104869a8327065c0cd819d0d05012e00b81210faa1d841c9804b0325080e1018723031e06fc093433580360cd2175c42100d5068e12286fe80c30bac11e81a301320182193c035027d0b5e3b5821285830acc11c42618e8e22c212bc351054e095c11c41c784c20b02079c6a9022e0064002821301e6071c02441cb839600aa08ac213022a06e2159c2e905ad0a8e12b83508537170c32e85f6849b1afc35b4225870209dc14d82a2842307a40d5821102a501f600e82e3040a0894129801d0e1e0b8c17682f1044a093411a88b106a20c9c03e403d806e00f4159840285fb0bf444941c1915e0fea048c1c10121025626a80950b75009e0c782c5004e019a199c6bd01950cbe17a88ac863309343c1405d8032097c02e802a862b0b8c18742bf857e1ca2187c01904a60bdc11287ab05150c160a3869683230a7410482b90336066434d8191037a084c3ae87550ed60d8a15cc29d06fe0f3c1d482c70471088e12682b904450bde12687e705730ae439941e783ce07ec3a242c184be0d42143c28705be213444a8226856f01ec0fd405180a2019c3be820b0ee10a1e143833885432024365809c851b019c40c83a504221cda13ec333067609da13cc68106a108f61a8874705de0b4a10fc7df016e07c60f6875a83c711743bc41758d1a221203ec07d02ea01da03dc07b047a1eb205dc351051a0ccc13b407b854208e442e82f707021fcc03d827d043e0d741d8827707c20dda03dc2a10472217417b807b0f5a1a9c426407b85420e04397807b01760e2413b8315061e08e442e82f706a20b1c1268255075a0ea41f183cd06aa078c1cd81a906c507be28681e58016125a0f1c849056d05d60e386a481e303fc43f40bb8542217419787ac80f709e41508319040e083c1d9807b00fa0c140f781e503e202ec0f180f104721f1c16083d707c20d42078c2a1060a0e043978277062a08e442e8351058e095c1d6812302ea03c407b431984f20c641d9c2a110ba0cbc42641318262051c286432f84720bb43b7423d85420e041d986af0eaa08f4194828c84f3000c13c431985420c641c0807d017e1ee4197827687670a84398410b8216043410943a1835e207210ec21d0d9e11140ce840481e303c40cb433183061942170c3530eb108261a981d903360664100875883f31fec0fc41eb83a207a409e4137810a1d2c05540db907e036a06cc1470862036204dc0f9035e1f3c36b878f021e005c373813703520694400809a826f1c6409b81988127006c36440838a9e01be02683530f16145a032c04b00c9013610480750a9e0e84026806e8063095c11c82bf006200b436383c280df0b4417682e905ce227c185835100de03e40d7808301f60424250825704720afc1f8408386ba14dc00980f9035a0b44185889f0a0a0cc40518667010606740cf80930e2a1edc27d406f8a3e040428f835d0f3614da026c20906ca153c03a83a1113e0d7406882d5076614dc009806f05c20c0427d819f009a147c0808666809b0d7429b8013009a08fc39086fe809b08e40f5804d01e9) (ReplayFast.packedGroup 6 0x2e407f807907d6195c00080ef00d2227c38e819d032e06640d681cf01ce04dc0ab85d4817300ec021804700f202f204ac0b702da0ce203cc8b7017203fc03c83eb0cae03bc06087a908ee02540ab86b90d25025607783ef0cbe1c740ce8197033206b40e78137012a22e42eb40ef848a1ff205cc8b700f2039405c87a908ee0ce40788471041203bc0ab887d0d2503be07784b881e30fdc1cf837d01df22e426040b98182130c05b88b9035a132c1fa86af099901e61f7865f017203fc1f5865700f211dc38e819d032e06643fe81ad039e039c09b81570ba501e61fb842300f218dc07887fc8173039426487a908ee134441483390979011e05c8393008d02360f98001097d011e021804701de028c063800101fe0fac32b83f7024e023438e819d032e06643fe81ad039e04dc12b4127873e03b417b862281df011c02180bd8002135a05cc03b0086011c02cc3f70846016407f80d7033a0fac32b8001032e1ff40d686c10c51016600084ce808f011c1c98047008600ec1fc83eb07ee114c1f48657084601641bf87250172008c26a40b9898a0a242d8405980b20fbc32f803b0172192c07188290c5502e601d80fd017a038c25e405987d6195c01d805901fe02f443b821f0c55016601d84d3043e03f425e4047808600ec02380590172034e3d4872506b20dfc11182db039a07041de873f0e6102e61fb84230f52010c05c88b9065e16ca05cc5bd0512136204ac33f0ba1016602c835908e2010c1fb80e3073e189405e84ba80b3030401d8043072a011e02c8047018a0fcc20882ff05ce0254040404788ee168402384b080b316d4264804781fe1cb4211879c8087011c05180e500860acc45a80bf01a6004c29b813f00060b8c05c86030671010e02387fd016e06f40d6813f000607741c38043007603940698013001e13c427a82930fbe081c10781eb03da06c40aa817b066e0c2c0778383038e10b4093802d08160162069c1f3008f011c069401581ca1fb400a827105de071a023c03b02a5005600a822d01ca1fb436d88a704ce0b9c02381ad085d054e051828481a7010c01d8153001e13d42d680d3073e0c1c228883705a5054e021839302a600ec000864882a7010c0a9839300760fbc32f83970d5e18b4414864c872f0fdc1cf85d3106218aa0a9c04302a60e4e14988bc82a7028c01d80c707d6195c316872b035a065c0a883928087028c02180070026003c1d183b7070e03943fe81dd016e227c34d8207041607f4100813d07aa054c1cb87df07e3224429b43b781ca14b427982e301720acc3c3809906710e8e02180a300760d9600387a4867b0f3c1a7882485e3049c4194043808607ce3fe80b703ba0e1c1f5865703e5010e021800105e1033e33e86a1019d0bc61fb839f0c5d095e1cf85d481931974178809904ae0c44064425785e21fb20f3c70f05fe0bb412b406987ee00041cf86228087010c45b835908e201a4071c38707e101a607180c0808700ec07281e700860d9419e8069072b087c29688b90a790d961fc81e701821ea43ea828f00e218cc0f1861e85c30b840cc40c187ee0e7c313404381ca010c19e804309e6028c0638061016e1ff40ce81dd070e039434d81fd0181087e3fe83870d5e087a021c03b03ce028c02187d5051e0a1403885ac814f1a4c05386768087079c0518285008501861598060808716bc2d581db0b6e1abc2dc82950085079e0f3853901ca0cf623b87a90671018604c86eb00c21fb20f3c3ef0cbe01e423b87a90faa0a3c316882903cd01e61b2862102ae0fbc1fb865f00f221043214285807e1b6a069c29302ae034a139c03f08b1034e22d827301a6115c32b887684e3007402386da80e3055c33b8071014e1a4a112c37f0e4908462c7870b0ae507ce0d6819d01de055406041e7908a179203cc4710c8e0fd41cf81ad00f105fe0d6819d08710306138866280f302dc310403b916601e401d80c10f6501e60f381f300f20c5c01d82d305a20b9c16d82df050a2134112828f0422145203cc1f303ce0c5c01d833d09c210ec3a682d305a20b9c16a82f500f217ec288817f046214542258225088209fc10b4079862e00ec19e82d305ce15a427081f3045a079c051817f00f2145219ec03b072a17ea03cc6af08e20c5c16982d105ea031c0598369063a0cf43c282f30b4e0c5c1c287db05a20b4c3a68078872b0e540f942118e86064a0f9c1f300f701ec10841f38076143a0f3c03b1146142a01ec07b0f52079a01dc03b007a14220bfc3b708de1be207ec76d052e051c021c1590eda01c41fc866907d620b41fa814503e611b407e8687074605fc021407182ae102201dc03b00e2001221dc8350a1910ce249800909d910860ac888a87a707640cd433f8bba20a42ae432f898e0a2607f879c807b22cc01e4193886e10b40ac833f0ca500f6451803c82631abc31f403d88420f4c01e84e909c6040418b8699065e137201ec421007a08b414481310fe601d40a38659056e06b4219800f032510ce27b83170d3104c6144815708420f4c01e822d0a621e7c215865f026201d43f9428988420a242938101062e1a64277832f801e1992194c35d062e08241b487a10f5a0f9c17a8220851310841e982990002186a142c28506520a2419744318e4a16121c5c385062e05e41c5442187a60e143928536865f)))) (q (q (ReplayFast.packedGroup 6 0x158c09985c681ab035409f870b01aa04fc3d480d308ee08641d285d0827f1ea423b85ea81ab034c09f80d51172010c28481290f520e942b7413f8f52166c099c0430a1204a617f80f905ce215206ac3f7028e108c21b80d50d5a2102093c0d30f52048e034860c82330b6c143411585b60882080c1bf022903f63ed81b081ef060c42c404d868a0132011c023078d03c614c850a81d30d740bc40e7849a066204dc35f0135035e16d88ae81a31ad444440b9802620d2056c1bf0661029644b81ee800303440004025801a009203ac2e900e900e6344803903fa0502051c60b0fc6159a034c8b90c2d01660ed851a809b0c940ff82d0808f04cc0a3808280770c4c18688b080470f243ab811901ed007601180b6802b0a7c3994001802a08b400e807f008600040038013001e13ec29b869906220b8c16782b300b21e1a000c00101d10056023801d00fe005401d80430002001c009800f0016013445a82b3014602fc03482e304f20102051c03b002a001c009800f0016013445a8043056614b405f82e30d3201dc167831100b30bec179404d89e613c42488253061e0b7c1604047808e00ec02c80a3009a002c182853b062a1272051c0470146003c27b40a3808e0164026c3ed0e1602e200ec50500860054193804d008e0394074810104a203c405180a5116a0acc3ff889105c6007405f83c7015a0d741ef8603028e05340948483090a0f1424040a581d2039c27d40a381d2094429b4059802a0c9c023862e809b035c02680150a820164051850305560ad417e83cd09fd028e00a80a503b6028c28140a5864e176a02cc89f0a810136074810101e20c8c02380e5014a0164009800f01fa01341f840fd89e601342788403092103c600a83270a5503a6023854c81af03c401d80010026003c005852f09ea126c13c853880b3056402c81ad01d2109c215841b0cbe087406b40f18076011c2a140ef80ba0d4205cc549009a1e642a540a3809a11c203ac2ed04a9011e00a8327008e003c003803b00ea0d640c488b708e213bc27a84f3014613e203ac04700d3004c29b4047802a0c9c01d8069008e02e407780a306b201d2077c0b906b211c4075c3b30a5102e61ac84710a4a0fb42a24069808e034c1ac847100d20fb429f406981a6148a023c015064e01a4023803b0a5e0ecc05c85210e1614ca05cc6af0a6901a600a832700d1028e148819308a210a41d44069808e01a445c83b3009a01d6238855080d3011c1fb822d007602e403480a300ea1c2c292407580ea11c2051c0a30c5502e61fb803b0d5e193c034c1930c59011e05c8069080a1ea402340b9802a030431c8015064e005405c80c190961f5412d87f9053e0aa43d482c105d21d7c185832b017b019437483530a0d02e603480e5017211c445c80ea81730fdc216853f0842148a034c015064e00ec29280690f521c2c31d40698076005405c8525017a1ea41fc844900d21d54155823f0dfe0b543af40bd899203fc05286470d5e19140a3837681730054193803b002a149405c884b0a7102e601d87a900d1028e385864a80b7016c014406987ee1c2c21684210c9501861d98576802b005428480438ee60c6c234847503be028418e81bd07f5008e0d683f4802b10740218023002a02f40308007002601a401d8593045a03942c282e30d322244017859d06ba082418882cf0e920bcc34d8275067901a60308013004602f445b858480c300ec0118043017a01a445b858501720ecc0604015817a0acc02180230146031c077801300c200542574061916e018425240ef817a028c01d80c70566010c01180ef002a000425440ef8146031c45b8061094e12941d988b9095a1abc25540bd804603bc01180bd00d1039e0078000817b010c011803b017a039c077c00f09b9039e05183b3018203bc073837f0861039e2c1839b01cd03be357821f0b06039e13984ac818322e42cd86af0b3902f601d80230ab2003c05cc1f307ee10b42b9821108421abc2c840438046010c05e803b0046010c2c584770f52034c00580e50672084405c88b90b3502f600580688087008c021848f001e004c011858b0ab609e42c24043804612bc021802300d2028c063803b01ca018436d87a9011b0ce401f40438086008c07280bd0182023427240c180860064051803b0f4902f61ac847101c6034c1ac84710b120fb42b840438046010c2bd80b9000215fa05cc0e50f5211dc2c083390e1615ba021c023008601a2046c0b70ffa06f409f800303ba227c34d887304160bc2034c0010b2d010e021802301ca023403483870ffa02dc0de81ab040e083c0f581ed0fb205ec1d387d509c902360ed87a90b3501a62b887a9043215d2021c0230076161c01d802301ca010c44f813f0ffa077405b8003037a1a6c034887304161092021c04300021632021c7a90421008e0118043011a02e4159800b000e028c05e82e3059e030405b81230f0d03064488495056e127205ec01303c902e6009800b116e131a046c043004601e6007800b092101a63fe817f016d01660cb819b033a073c0e280d6808f136445c84c680470fac32b83e907f2114c0238043007601a403c8059052610f403882e7040a0234011844d01de186a03cc3eb0cae01e407f83d880f30e4c1f7865f00f207cc25e407981fa20a426986af09a101a602380430076) (ReplayFast.packedGroup 6 0xc2c13d407b9132013a020c2ff05da0ba400e82a30581007603d801d0a8d00ee358813903ba0b8201cc30306e1007600e8007011a00e4020836104560b6c01d808d007209b402083610d3e0d9400e409389f2002424f403980820074003808d06c203840d2889f012600e443d8133012900e601c839a812b0074003826d0f49024e35a810b0d890106046801d000e227c05a804100f90236058889f012a0de400e800704da049c03188750172023400240898112066a018c3350062026c04940b981361f0a058c0950ed602e4050877f06361dcc0ef8475065a022604480b0817309b404a801d000e227c0318875000a00fc1cd835f0072052c37940638ed60cd40d4835f0412065c3fe8063029e20fc36180f50371025600e80a500d61b6c003826d116a0acc05080b9007e032404a40b985fe03e435a82e905da06bc455811706a2200443440418566203c1718699059e01043c382e90f72083404f40b5913e0074003826d04f2094c18782db03960afc16d826080fb01e4219407180e21584007855680e3004c008855280d715a405c84f080d3138400984e2805700ac2518013094900ae005800d0ac1008e250800909f5007644f801d0056157a00ec01d00fe00ac01180e500d201c401c806a80e3008c034839b005601ae2bc83ed0b3901a600e802b08e20de41b081050b35018e0d4801b01b6065a022c42d086e1c6a015c069003a008c072802b00d60dec44f8039016a018c022406b804601a40158133113e17b41cd80638b820a5403885da808b22ec2ec402b80d2007401180e500fe00ac1bd80b50072011414a815f0cea0fb42f84045917618d201cc7fd016e07740d081b903fa04aa015c07f00d2008c00e839b00c600ac1b0801f04560384180819d00720112031c33500c61dda015c02b07da0fdc1cf863111721872034c01d004603942388379113e082419c869b00c7073c1b083f7086e1a44015404586c2007c11582d505b60fe41f9845d080201142df806b09b501163f1826f060e09fc18c88b08073094c36e845f000a0b140314031866a06a43bb801b06a6227c0cb81f503720834363814f003606a401c866c803b008c00085650062008c000804500d2011402180c700461424000822d052a01c400e85c305361a1418381ad019d01a644f85c8808b008c0218509018a0fbc34e804507ee01fc018800101ca0e7c04a85f8808b0a540224031804600042b28023000200c4072889f012a0fdc1cf80d30be900c600083f903c60504289402b8c3e22e4319402380d203e40d781b3113e008c3b5810b01ea2004015801702120e82015c02300d203e40d9876b02161b1443d889f012600ac2f585e103c622042d1402b80d2008c04980f903661dac08586c510f6049c0d682ff05ce00ac083807c8057169438b84b48047035403482ff05da0ba444f80f900560dec0118123022600c43a38351009a1ba2091c1af036603440f88212821303e40d982ff05da0ba444f88b50566045c0188350804701a4015813901aa227c01181230abe172c2f684b30bb60574084843e8247008c034802b0676049c28481290b0a12bc2b2824b06d500ae03481270a12035444f83a5004601f409a8129024600ac2c2857903b6159209ac55f0b9617b42ed81470769048e0948579095e20bc2b2402380d2049c284889f0046165c09485e8820f01a409481059172161207ec38f0fd2084a06ac06901f206bc0d982ff05d2008c1bf847101a604141b181070246083c0ea86b307ba03f418581e701a9048e07c81af03660bfc17482130356202c1dd816703320a7415380f5009a1eac1fe410788e203e40d781b305fe0ba445a82b304260a9c40541058e260b5a06ac26b01a9028e1098167115501f644f859b025217aa01dc75d007501a644f807d00d2048c2e7837b020d01f6091813300d204142e74069870e077405b869b03fa04f43ed83070ffa048c3ad81ed00d20e6c09583990fbe01f4051412380d2048c19d860c8247173c2b68471012a082434d81cf024e181c2f78137035a065c0ce86171022048c1b085f2820f02d4082c1070bdd02d618d877303be11d43e683da80d3049c44f80b50bde173c0348105020f15b430388470c3104160b680b6816b04fc0938135113e0dfc0a98157059a1f6c2f7869b039e0774034887b0ada173c2f985a90c0e03141fb80ab07f220ec0cf86930152108c18484490502199c082815b0492041c05a4157913e11c4168875f0572064443d835682a7085416982cf100a0c1c37a8780827f008c30a412780861dcc43d8126826b227c15981e7014211c445c83f707f2142421b8449027e0b9c17482ed054e0d4409a815305a2064415c869b07c620320a9c2d50d1612da09ac89f06fe008c2b585cd0c2602141dc81ad075a02dc0cd8155026a181209fc2cf027e0b74153414d82ba101a0a0c0830f3104fe1678843046d035e0a781b881ab08ec11c82e9054d034e3ae82ff01ae1d7a011c0d50046034a099c773024f0c6c0ef80b30639008e1ad811104b21eec07a878906aa008c3b2837101ba06940c340d381aa0d6c06987a90d6211c409385670c12180422a860b07ee0fe4206829508d611741c641278f5201a2025c0170096001206ac12701a611dc06a813f026622e42e2413381aa04fc06988b90266158209fc7a908ee)) (q (ReplayFast.packedGroup 6 0x10c00a8638801b0184006806d05660cd4026803f116a028405f867b05aa01a410b82e70d1d00fe19a835b0a990036036833500e20d7c07281a9116a02841048197035a003401f84d480e30d6c2a1406d808614da035c243073901a637e8230802706a43ed80af032e1b1c043400d801a004c37d4045808a114421483b080c71ddc0ec81dd035211a40cb88b5007d01860ee8776807f006c01f866c809b0a0c04140258206092c0124043800222441b0851680830d84148804508a210a411786cd0ef500fe04c80d6807b0e1c101403b802a1f12017c78901f900ae00a887080271a34061400f85260232005c517001e002c3e784de801f004c020800f001600bc01d802b014601c201dc3f90b0a030c01e87a90b2d00be005802f00260104007806907f21c2c01d87a9007e030c2c683b30b2900fe2be83b30b0500ee060858e802700bc007800b008600fc00986b507ce00ea021c00b00d100ee01d80610ae500f6385859a805f003c005806900fe005418b87ad070a21c413b82d504fe1d3c271400f805e2234007812f0016010c05d822504e6034a017c02f06ba2244005803d007e164c2ce81c90ab500be005800f007a00fc273859b0b3a051c01788270ab5003e005800f0af20d74448888d01c5003e007800b0027033c2bc400f8026002c020804d001e0e6c2bb802f0aa90136005804107360182020c00b007f00542c54013801600f42c9400b8086010401f804d08e20324009800b00d50136020803f01fe018c446812f044a09cc02682e7059e0b4c171830700f220e406d404d911a11c43e78225009a025406d4063817200fa023c0fb008d010601f80ff0176033c02082e7059e0b4c31683070526033433b404188e21f3c020804d802a19bc18387c510e20f841c88368808302ec067862c807f010c07f80810a12018c09780c7009a01042f681b70dc2219c0458151035600fc03640418d6a0f9c14b8041010a004c053882b05ce0b3c16a86d30486178c3d480b10bc90216042800f012e0b9c16785e105c6168a04bc15d0df221e4227869d086a1d4c2804085814e179a040c063018e013407f80150d6a0c5c3d683850f4200f41f381fb05aa0bd41ed82e7020e0bcc0e780b504fa1be413f874f0bbd018e07f804d018e018c04080f10f9e1762040c081002603c404286df05ce0352042c3b30ba5020607887cf0ba6174401781c90b3d018e02680c7062e1eb41c288a30f4200f40fd810709f9013602180630026041402680ff0a120fe43df845d01020b9c169864f060e223a040c01307d6103c1fc8449018a085403f8015010a02040d681bb032e066c0ce81cf0cc602ac0548145060e0c7c16982d10f8a0b5417a83450436068c12086d1012d018e0218105009a03fc284806305ce0b3c16983070212193c320883905c6003c2df4109818a05342a3406381fe013428480630aa1041608480130209042602680ff02120b9c3d041098d6a0c5c1c2803d07ce0f6c0e786f90a69013602680ff0212004c0788635076618b2084c0f10c6a18b430f802f039216b2026c0ff11461e8401e804d0c69041603f810481bb03740cb40bb86fe11c43e78015062e1eb43d080b90f8a21c417a834506920f841c880ba814f057414a80a7052a05740a68739060e073c1eb83db06f602ca083c32b036e1c241724105802a0c5c3d683850f421f1416a871f04f903fe00a854081e31ad41f3803a80d701ac05184c681bb066c0ce81cf0dc501060ae82970e06073c39c80410df1036e26a86490e1a193206ac7d1105618aa051c6b5116a03e40d780a281a7166c2cb882f095d033e35a837f02d6077444e880281931c2c04140c388920612060c3b30b3102f616f83170f42107c08c40b988e20c5c08a87ac816b004c27f40b187ee19ca04ac00b0935009e01386d8806b02c404a803502d21c043f78815036603dc10981d1033207a409d40b1836e1c0201cc03906e5009e01b82a502e21f24029802701e902560b486890fee21840d984170fdd02360ba838908a60e02026c0f1009901d616881fb06560b92031c0c5052e0574351823280b71d4437c404d85ce20aa025c00306420ccc02b404181860b9c36f403d86520e2a018c24310d500761238462802b227c018801d049e00541304031806200f42a380310082007401a8797000a001c29b88b90a9d01060188041003a0bfc03a834d04b20d6c1aa8095024e012a020c04d008200c401e805b00c618f426a85fd0bce16ec07f819f05b20baa031c04100d6016c018806300621ea400082190bfd018e035861f0bf60fb438581310c81016e28f804d00820232026c01d018200c2020c031003a0bfc159807480630134020803100b614dc282854d0942099427d405b809a00c4020808d0a3d010602680b900810136028805b00c60134046c2ff01f20b9c0d6850509421c5c27d40638a3e00740b080f880b7023428f80518002145a026c06b0c1a18542f985a90b9e0ffc25b404b803a0bfc03a834d009a0bb4025835b04b21dac3d4847106160a3418e80bd03b207e411a805100aa000c0bb86c3023d010600e801700c61dac20982ff008221ec174830b01660a8418e81d901ae065c0d08213023a016a04ac35b0f1204443b1869507920dc40b78213034a0372046c01d05fe03e43768041035e06cc1a6804d0426) (q (ReplayFast.packedGroup 6 0x226c03b400780020dfc2388005001605c400d80f9035e1f3c0378873000e0d6401483ab00060f8401d830b079e06640d5820f10460174011828a800f0004238800500161c1407d801b0f9e01bc1b1873d02360db406880a5051e067403183070cce19dc2fe4005800a03443898000800b03e40d98001035e06943898212800300040cd819703c2004a000c025001a0184000826d001a001c0288385062e1e84275851d05ce1f3402d4001804a0034030800d0002183400686110012145c037804c800300940048517001a00141ac889100de000401f85a880130024006c005001e06bc006800b07860342007c00f035e0074002800d00160f0c0d987cf00de00541ac8415002d003e0d9819507ce01bc17081af003a0014006800b078606cc3e7806f001e046c0084007803203e40034019800a001c03781af001a002c1e1801f0236007400c800e803f001400381af001a002c1e181b30f9e01bc00a801d003e0d6400bc00f024a0084033812700860d0400b803700550086002835900de0d2412e803b05860dbc113873f059600cc025401f800a001c0d7800d00160f0c3e781b3002200661a98122802f206402a4011803a084c002806f001e0494008850706de010415e82cb034e0112008c01505fa09a415d82c9069200cc40f400f807200d41ba400d800a01bc00a835b0782044401c801d002e1ed43d382c705fa09a2002c00501fd001e012802e800b004c002800b0aa201cc00a84eb02ba0a5c0088361001e05f435a878905f21dac08582130f4e062c0c0800d0286063423d848d090e122c239836700421272002c013002201cc03780b3024e1ad41f3801f0a2e00141a980f905c20da43ec803d0eb606bc0e787b900a619e407a807d008d00160098011001e049c00f806f0a2e01cc35a80151122009c0d781b7008600140038003003200c40168165009e015c02f802b80560c44157402d81a2067407a8155005900c607b812c800b004c03980110d6a007c28b806f1122009c0db81af07ce02cc1158005015a0d54018819503560f5c1078311004604b2018c1270d6a010c0cc80d107a2063c0158054800b0044448801300e61ad400f851700de009c0db822b035e1da400280310e2a014c07a40318a2e067407a8155009201f4016c0d90a9d009e037819702a203cc03e80dd0a9d007e35a806f01661e2400f83610ed6009c070821302161d6c4524011802214da009c0250a3d00462a6806d00e60094016854703b601ac28b851d024e1f3c009801109f100b6036802d00ca00c2016c073004a090c27580710a3a1f3c0164073800214aa038c15d08cd01ae141806a80db01bc2a7402d80de00b2034c2fb013d019600386d88013002428f40618002181a02cc07b00ad014e0b2816f042501464598610809b009402c404580aa010e3fd80ca805f005430740298f821c140b88005036603dc42f8340800300a40048517000200a6014802f0a3d01061a48068806b0b1c1df402f805e06cc0eb819a805300d428f4017802e0d6c088803910b600a43b3401786b6005c0e1885b0f69005e0868040801b005c006402385c6008a01fc03f104d01060e18370804f1a541c38361003e1ad407c87cf0ed620fc013403f8a32051c28d4029869e0f243da40278f7a053c109400d81c21e2400686f3021e218c0fb80e6801b1e2408780270de606a40064011802222e2009c76b066a026c0094027821e215a00dc0270015003e00788b30015003e014800e80271e2400d81a90025003640d87d3001a1bba01ec00b01f21bb40914035806a002a019c03300a500b618b801505a61eb417a82f3068a107a012c00900a1008e18082df05b603ba007c361008500361a7809c80130034004800f03be1dfc18d877300e60cb40198088803b0194393886c801f06940e94009802a1504026801f06c203840d2822b05b60034072800903ba02dc1938795018e02cc01e87f504020b3403a80910d350026026833b009a01e42958361003e00240218547001e007c0208550801f14ac1b0801f00860384115800d003a008c275800f0a8d008e00f836101c206840d2822b05b60b7c011887300da08f4109825f0685008e00f8361004a0174158811d06a20184109401d833a0b543f8803f004612841fb801d02061d0421682e701da14140d6808e80130d8400f8043044a00b42a880090a4a01c40754009803e0d84021804507da002424d402d86c200b2038c01f001a0024049804109290136038804c80eb005c38880e10342084a038c76b070e077405b87fd03421e5401e82010426052409e81630735013603f80150c4e020c006807f009a0204042807100ea1492041c081001a01fc0268083010b00c4293408380e203aa040c61f00ff03fc03f85370102020a03ac317070a01d43d0408387da1542040c07f00e20fe4061854c80ff14dc0088079801a13ea038c35b08e101a61a7806880db06d41e94069802a0f2a031c2d1068e00ea030c173055a0f941d7404d8a420044277402d8452005c09086d504c61ef420c802c808703a405e87ac807f08942a6402980061eca012c0df0f7a10640144013804a19b2006c0e5066a0d4c00683170f42004c3d940258696196a006c00d01ca009403180150931009619a835b001a00fc0d48197035a006c00a853b0df60094216403f801a) (ReplayFast.packedGroup 1 0x9428f81270002001400581710e0a03e40d987cf008606bc0378471000e028c15988b500d2016408080bf0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13761 : (runProg 6 (evenMask 217) (s13761,get4 s13761 0) p13761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h50 h57 h59 h67 h70 h73 h89 h115 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u16 := (R (R (R (R Z6093 u6 6) u59 59) u70 70) u123 123)
  have u80 := (R (R (R (R Z6094 u6 6) u59 59) u70 70) u123 123)
  have u64 := (R (R (R (R Z6095 u6 6) u59 59) u70 70) u123 123)
  have u128 := (R (R (R (R Z6096 u6 6) u59 59) u70 70) u123 123)
  have u58 := (R (R (R (R (R Z7034 u6 6) u59 59) u70 70) u122 122) u123 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u61 := (R u58 (R u57 (R u49 Z2898 49) 57) 58)
  have u41 := (R u58 (R u57 (R u49 Z2901 49) 57) 58)
  have u105 := (R (R (R (R (R Z7020 u6 6) u41 41) u59 59) u70 70) u123 123)
  have u125 := (R (R (R (R (R Z7036 u6 6) u59 59) u61 61) u70 70) u123 123)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s13761 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R u96 Z1605 96),Z3352,Z7568⟩,⟨(R (R Z534 u3 3) u9 9),Z1925,Z5320,(R (R Z534 u3 3) u9 9)⟩,⟨Z993,(R u112 Z2281 112),(R (R Z6924 u6 6) u70 70),Z993⟩,⟨(R u96 Z1229 96),(R u113 Z2719 113),Z7132,(R u96 Z1229 96)⟩⟩,⟨⟨Z160,Z1755,Z3493,Z7652⟩,⟨(R Z617 u80 80),Z2015,(R (R (R (R Z6729 u6 6) u59 59) u70 70) u123 123),(R Z617 u80 80)⟩,⟨Z1031,(R u112 Z2375 112),(R (R Z6972 u6 6) u70 70),Z1031⟩,⟨(R u89 Z1335 89),Z2797,Z7180,(R u89 Z1335 89)⟩⟩,⟨⟨Z310,Z1820,Z3632,(R (R Z7764 u59 59) u123 123)⟩,⟨(R (R Z723 u70 70) u80 80),(R u112 Z2067 112),Z6824,(R (R Z723 u70 70) u80 80)⟩,⟨(R Z1094 u81 81),(R u112 Z2436 112),(R (R (R (R Z7007 u6 6) u59 59) u70 70) u123 123),(R Z1094 u81 81)⟩,⟨(R u96 Z1445 96),(R Z2892 u128 128),(R (R Z7305 u59 59) u123 123),(R u96 Z1445 96)⟩⟩,⟨⟨Z398,Z1859,Z3764,Z398⟩,⟨(R Z933 u81 81),(R u105 Z2169 105),(R (R Z6887 u6 6) u70 70),(R Z933 u81 81)⟩,⟨Z1175,(R u113 Z2558 113),Z7085,Z1175⟩,⟨(R u96 Z1546 96),(R u125 Z3251 125),(R (R Z7360 u59 59) u123 123),(R u96 Z1546 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1644 96),Z3385,Z7592⟩,⟨Z557,Z1956,Z5426,Z557⟩,⟨Z1005,Z2310,(R (R (R (R Z6944 u6 6) u59 59) u70 70) u123 123),Z1005⟩,⟨(R u96 Z1238 96),(R u113 Z2726 113),Z7141,(R u96 Z1238 96)⟩⟩,⟨⟨(R Z188 u67 67),(R Z1762 u97 97),Z3500,Z7661⟩,⟨(R (R Z639 u5 5) u9 9),Z2021,Z6742,(R (R Z639 u5 5) u9 9)⟩,⟨Z1038,(R u112 Z2385 112),(R (R Z6978 u6 6) u70 70),Z1038⟩,⟨(R u89 Z1341 89),(R Z2834 u115 115),(R (R Z7225 u59 59) u123 123),(R u89 Z1341 89)⟩⟩,⟨⟨Z329,Z1832,Z3641,(R (R Z7806 u59 59) u123 123)⟩,⟨(R Z772 u80 80),(R u112 Z2074 112),Z6848,(R Z772 u80 80)⟩,⟨Z1122,(R u112 Z2474 112),(R (R Z7022 u6 6) u70 70),Z1122⟩,⟨(R u96 Z1452 96),(R (R (R Z3101 u122 122) u123 123) u128 128),Z7316,(R u96 Z1452 96)⟩⟩,⟨⟨Z459,Z1866,Z3823,Z459⟩,⟨(R (R Z958 u17 17) u51 51),(R u105 Z2217 105),(R (R Z6895 u6 6) u70 70),(R (R Z958 u17 17) u51 51)⟩,⟨Z1186,(R (R Z2651 u50 50) u51 51),Z7098,Z1186⟩,⟨(R u96 Z1556 96),Z3317,(R (R Z7386 u59 59) u123 123),(R u96 Z1556 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u96 Z1652 96),Z3427,(R (R Z7610 u59 59) u123 123)⟩,⟨(R (R Z564 u67 67) u73 73),Z1989,(R (R Z6714 u6 6) u70 70),(R (R Z564 u67 67) u73 73)⟩,⟨Z1019,(R u125 (R u105 Z2333 105) 125),(R (R Z6953 u6 6) u70 70),Z1019⟩,⟨(R u96 Z1245 96),Z2771,Z7148,(R u96 Z1245 96)⟩⟩,⟨⟨(R Z192 u67 67),(R (R (R Z1789 u3 3) u33 33) u51 51),Z3517,Z7678⟩,⟨(R Z667 u73 73),Z2025,Z6771,(R Z667 u73 73)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u112 Z2390 112),(R (R Z6995 u6 6) u70 70),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u89 Z1389 89),(R Z2839 u115 115),Z7249,(R u89 Z1389 89)⟩⟩,⟨⟨(R Z348 u67 67),Z1847,Z3649,(R Z348 u67 67)⟩,⟨Z883,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z6858,Z883⟩,⟨(R Z1146 u70 70),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R (R (R Z7032 u6 6) u59 59) u70 70) u123 123),(R Z1146 u70 70)⟩,⟨(R u89 Z1497 89),(R u125 Z3151 125),Z7333,(R u89 Z1497 89)⟩⟩,⟨⟨Z502,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3830,Z502⟩,⟨Z967,(R u105 Z2230 105),(R (R Z6907 u6 6) u70 70),Z967⟩,⟨Z1193,(R Z2676 u115 115),Z7109,Z1193⟩,⟨(R u96 Z1561 96),Z3322,(R (R Z7432 u59 59) u123 123),(R u96 Z1561 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1735 u33 33) u50 50),Z3452,(R (R Z7628 u59 59) u123 123)⟩,⟨Z593,Z2004,(R (R Z6722 u6 6) u70 70),Z593⟩,⟨Z1024,(R u105 Z2339 105),(R (R Z6959 u6 6) u70 70),Z1024⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z2780,Z7163,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1814 u67 67) u97 97) u115 115),Z3525,(R (R Z7739 u59 59) u123 123)⟩,⟨(R (R Z697 u6 6) u16 16),(R u112 Z2058 112),Z6819,(R (R Z697 u6 6) u16 16)⟩,⟨Z1082,(R u112 Z2431 112),(R (R Z7001 u6 6) u70 70),Z1082⟩,⟨(R Z1411 u123 123),Z2869,Z7261,(R Z1411 u123 123)⟩⟩,⟨⟨Z353,Z1852,Z3665,Z353⟩,⟨(R (R Z908 u17 17) u50 50),(R u58 Z2156 58),(R (R Z6876 u59 59) u123 123),(R (R Z908 u17 17) u50 50)⟩,⟨Z1161,(R u113 Z2551 113),Z7045,Z1161⟩,⟨(R u125 (R u89 Z1505 89) 125),(R u125 (R Z3156 u121 121) 125),Z7339,(R u125 (R u89 Z1505 89) 125)⟩⟩,⟨⟨(R Z508 u73 73),(R Z1920 u97 97),Z3875,(R Z508 u73 73)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u112 Z2274 112),(R (R Z6913 u6 6) u70 70),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1197,(R u113 Z2708 113),(R (R Z7116 u59 59) u123 123),Z1197⟩,⟨(R u96 Z1601 96),Z3327,Z7508,(R u96 Z1601 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u96 Z1606 96),Z3357,Z7569⟩,⟨(R (R Z536 u3 3) u9 9),Z1930,Z5324,(R (R Z536 u3 3) u9 9)⟩,⟨Z999,(R u112 Z2285 112),(R (R Z6928 u6 6) u70 70),Z999⟩,⟨(R u96 Z1232 96),(R u113 Z2720 113),Z7133,(R u96 Z1232 96)⟩⟩,⟨⟨(R Z164 u3 3),(R Z1759 u97 97),Z3495,Z7654⟩,⟨Z618,Z2017,Z6734,Z618⟩,⟨Z1034,(R u112 Z2376 112),(R (R Z6973 u6 6) u70 70),Z1034⟩,⟨(R u89 Z1336 89),(R (R Z2810 u51 51) u53 53),(R (R Z7186 u59 59) u123 123),(R u89 Z1336 89)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z1821,Z3633,Z7770⟩,⟨Z724,(R u112 Z2070 112),Z6839,Z724⟩,⟨Z1095,(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z7010 u6 6) u70 70),Z1095⟩,⟨(R u96 Z1446 96),(R u58 (R u57 Z2950 57) 58),Z7308,(R u96 Z1446 96)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z1860,Z3794,(R (R Z401 u70 70) u80 80)⟩,⟨(R Z934 u81 81),(R u105 Z2171 105),(R (R Z6891 u6 6) u70 70),(R Z934 u81 81)⟩,⟨Z1178,(R Z2574 u122 122),Z7090,Z1178⟩,⟨(R u96 Z1547 96),(R u125 Z3252 125),Z7371,(R u96 Z1547 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1645 96),Z3388,Z7593⟩,⟨(R (R Z559 u67 67) u73 73),(R Z1974 u70 70),Z5562,(R (R Z559 u67 67) u73 73)⟩,⟨Z1016,(R u125 (R u105 Z2327 105) 125),(R (R Z6947 u6 6) u70 70),Z1016⟩,⟨(R u96 Z1241 96),Z2734,(R (R Z7143 u59 59) u123 123),(R u96 Z1241 96)⟩⟩,⟨⟨(R Z189 u67 67),(R Z1763 u97 97),Z3501,Z7663⟩,⟨(R (R Z644 u5 5) u9 9),Z2022,Z6743,(R (R Z644 u5 5) u9 9)⟩,⟨Z1039,(R u112 Z2386 112),(R (R (R (R Z6980 u6 6) u59 59) u70 70) u123 123),Z1039⟩,⟨(R Z1359 u122 122),(R Z2835 u115 115),Z7229,(R Z1359 u122 122)⟩⟩,⟨⟨Z330,Z1834,Z3642,Z7808⟩,⟨(R Z773 u80 80),(R u112 Z2076 112),Z6851,(R Z773 u80 80)⟩,⟨Z1128,(R u112 Z2477 112),(R (R Z7023 u6 6) u70 70),Z1128⟩,⟨(R u96 Z1456 96),(R (R Z3103 u123 123) u128 128),(R (R Z7318 u59 59) u123 123),(R u96 Z1456 96)⟩⟩,⟨⟨(R Z483 u9 9),Z1870,Z3824,(R Z483 u9 9)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u105 Z2219 105),(R (R (R (R Z6899 u6 6) u59 59) u70 70) u123 123),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1187,(R (R Z2652 u50 50) u51 51),Z7101,Z1187⟩,⟨(R u96 Z1557 96),Z3319,(R (R Z7390 u59 59) u123 123),(R u96 Z1557 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3433,Z7618⟩,⟨Z565,Z1990,(R (R Z6717 u6 6) u70 70),Z565⟩,⟨Z1021,(R u105 Z2334 105),(R (R Z6954 u6 6) u70 70),Z1021⟩,⟨(R u96 Z1247 96),Z2776,(R (R Z7150 u59 59) u123 123),(R u96 Z1247 96)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1791 u3 3) u33 33) u51 51),Z3519,(R (R Z7680 u59 59) u123 123)⟩,⟨(R Z669 u73 73),Z2026,(R (R Z6777 u59 59) u123 123),(R Z669 u73 73)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u112 Z2428 112),(R (R Z6996 u6 6) u70 70),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u89 Z1397 89),Z2840,(R (R Z7255 u59 59) u123 123),(R u89 Z1397 89)⟩⟩,⟨⟨(R Z349 u67 67),Z1848,Z3651,(R Z349 u67 67)⟩,⟨Z895,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z6859,Z895⟩,⟨(R Z1147 u70 70),(R u113 Z2507 113),Z7039,(R Z1147 u70 70)⟩,⟨(R u89 Z1498 89),(R u125 (R Z3152 u121 121) 125),Z7335,(R u89 Z1498 89)⟩⟩,⟨⟨Z504,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3854,Z504⟩,⟨(R (R Z983 u67 67) u81 81),(R Z2240 u123 123),(R (R Z6908 u6 6) u70 70),(R (R Z983 u67 67) u81 81)⟩,⟨Z1194,(R Z2677 u115 115),Z7110,Z1194⟩,⟨(R u32 Z1578 32),Z3323,(R (R Z7499 u59 59) u123 123),(R u32 Z1578 32)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1736 u33 33) u50 50),Z3488,Z7646⟩,⟨(R Z612 u80 80),Z2006,(R (R Z6723 u6 6) u70 70),(R Z612 u80 80)⟩,⟨Z1025,(R u125 (R u105 Z2340 105) 125),(R (R Z6966 u6 6) u70 70),Z1025⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z2784,(R (R Z7165 u59 59) u123 123),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1815 u67 67) u97 97) u115 115),Z3613,Z7743⟩,⟨Z716,(R u112 Z2061 112),Z6820,Z716⟩,⟨(R Z1089 u81 81),(R u112 Z2432 112),(R (R Z7003 u6 6) u70 70),(R Z1089 u81 81)⟩,⟨(R u32 Z1419 32),Z2870,(R (R Z7270 u59 59) u123 123),(R u32 Z1419 32)⟩⟩,⟨⟨Z385,Z1854,Z3668,Z385⟩,⟨(R Z930 u81 81),(R u105 Z2164 105),(R (R Z6879 u59 59) u123 123),(R Z930 u81 81)⟩,⟨Z1162,(R u113 Z2552 113),(R (R Z7051 u59 59) u123 123),Z1162⟩,⟨(R u89 Z1509 89),(R u125 (R Z3157 u121 121) 125),(R (R Z7341 u59 59) u123 123),(R u89 Z1509 89)⟩⟩,⟨⟨(R Z509 u73 73),(R Z1922 u97 97),Z4818,(R Z509 u73 73)⟩,⟨Z989,(R u112 Z2275 112),(R (R (R (R Z6915 u6 6) u59 59) u70 70) u123 123),Z989⟩,⟨Z1199,(R u125 (R u113 Z2712 113) 125),Z7128,Z1199⟩,⟨(R u96 Z1602 96),Z3328,(R (R Z7529 u59 59) u123 123),(R u96 Z1602 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R u32 (R Z1642 u16 16) 32) u64 64),Z3359,Z7572⟩,⟨(R (R Z538 u3 3) u9 9),Z1951,Z5325,(R (R Z538 u3 3) u9 9)⟩,⟨Z1002,(R u112 Z2286 112),(R (R (R (R Z6930 u6 6) u59 59) u70 70) u123 123),Z1002⟩,⟨(R u96 Z1235 96),(R u125 (R u113 Z2724 113) 125),(R (R Z7135 u59 59) u123 123),(R u96 Z1235 96)⟩⟩,⟨⟨(R Z165 u3 3),(R Z1760 u97 97),Z3496,Z7656⟩,⟨Z622,Z2019,Z6738,Z622⟩,⟨Z1036,(R u112 Z2377 112),(R (R Z6974 u6 6) u70 70),Z1036⟩,⟨(R u89 Z1338 89),Z2817,(R (R Z7200 u59 59) u123 123),(R u89 Z1338 89)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z1822,Z3635,Z7771⟩,⟨Z735,(R u112 Z2071 112),Z6840,Z735⟩,⟨Z1100,(R u112 Z2472 112),(R (R Z7012 u6 6) u70 70),Z1100⟩,⟨(R u96 Z1450 96),(R u58 Z2958 58),Z7310,(R u96 Z1450 96)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z1863,Z3799,(R (R Z403 u70 70) u80 80)⟩,⟨Z936,(R Z2188 u122 122),(R (R Z6892 u6 6) u70 70),Z936⟩,⟨Z1180,Z2628,(R (R Z7093 u59 59) u123 123),Z1180⟩,⟨(R u96 Z1548 96),Z3257,Z7372,(R u96 Z1548 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1648 96),Z3417,(R (R Z7595 u59 59) u123 123)⟩,⟨(R (R Z560 u67 67) u73 73),(R Z1976 u70 70),Z5563,(R (R Z560 u67 67) u73 73)⟩,⟨Z1017,(R u105 Z2328 105),(R (R Z6949 u6 6) u70 70),Z1017⟩,⟨(R u96 Z1242 96),Z2750,Z7146,(R u96 Z1242 96)⟩⟩,⟨⟨(R Z190 u67 67),Z1765,Z3505,(R (R Z7665 u59 59) u123 123)⟩,⟨Z646,Z2023,Z6744,Z646⟩,⟨Z1041,(R u112 Z2387 112),(R (R Z6992 u6 6) u70 70),Z1041⟩,⟨Z1360,(R Z2836 u115 115),(R (R Z7236 u59 59) u123 123),Z1360⟩⟩,⟨⟨Z336,Z1845,Z3644,(R (R Z7810 u59 59) u123 123)⟩,⟨(R Z774 u80 80),(R u105 Z2110 105),Z6852,(R Z774 u80 80)⟩,⟨(R Z1144 u70 70),(R u112 Z2478 112),(R (R (R (R Z7025 u6 6) u59 59) u70 70) u123 123),(R Z1144 u70 70)⟩,⟨(R u96 Z1457 96),(R u125 Z3134 125),Z7326,(R u96 Z1457 96)⟩⟩,⟨⟨Z499,Z1871,Z3825,Z499⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u105 Z2226 105),(R (R Z6903 u6 6) u70 70),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1189,Z2667,(R (R Z7105 u59 59) u123 123),Z1189⟩,⟨(R u96 Z1558 96),Z3320,(R (R Z7393 u59 59) u123 123),(R u96 Z1558 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1712,Z3445,(R (R Z7621 u59 59) u123 123)⟩,⟨Z567,Z1993,(R (R Z6719 u6 6) u70 70),Z567⟩,⟨Z1022,(R u125 Z2335 125),(R (R Z6955 u6 6) u70 70),Z1022⟩,⟨(R u89 Z1281 89),Z2777,Z7159,(R u89 Z1281 89)⟩⟩,⟨⟨(R u65 Z232 65),Z1796,Z3521,(R (R Z7683 u59 59) u123 123)⟩,⟨Z677,Z2029,(R (R Z6791 u59 59) u123 123),Z677⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u112 Z2429 112),(R (R Z6997 u6 6) u70 70),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u89 Z1398 89),Z2841,Z7257,(R u89 Z1398 89)⟩⟩,⟨⟨(R Z351 u67 67),Z1850,Z3661,(R Z351 u67 67)⟩,⟨(R (R Z906 u17 17) u50 50),Z2136,(R (R Z6861 u59 59) u123 123),(R (R Z906 u17 17) u50 50)⟩,⟨Z1148,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z7041,Z1148⟩,⟨(R u125 (R u89 Z1499 89) 125),(R u125 (R Z3153 u121 121) 125),Z7337,(R u125 (R u89 Z1499 89) 125)⟩⟩,⟨⟨(R Z506 u73 73),Z1899,Z3866,(R Z506 u73 73)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u112 Z2269 112),(R (R Z6909 u6 6) u70 70),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1195,(R Z2678 u115 115),Z7113,Z1195⟩,⟨(R u96 Z1599 96),Z3325,Z7502,(R u96 Z1599 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1737 u33 33) u50 50),Z3489,Z7648⟩,⟨(R Z614 u80 80),Z2009,(R (R Z6725 u6 6) u70 70),(R Z614 u80 80)⟩,⟨Z1027,(R u125 Z2341 125),(R (R Z6967 u6 6) u70 70),Z1027⟩,⟨Z1307,Z2786,(R (R Z7168 u59 59) u123 123),Z1307⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1817 u67 67) u97 97) u115 115),Z3617,(R (R Z7746 u59 59) u123 123)⟩,⟨(R (R Z719 u70 70) u80 80),(R u112 Z2064 112),Z6821,(R (R Z719 u70 70) u80 80)⟩,⟨(R Z1090 u81 81),(R u112 Z2433 112),(R (R Z7004 u6 6) u70 70),(R Z1090 u81 81)⟩,⟨(R u96 Z1440 96),Z2885,(R (R Z7285 u59 59) u123 123),(R u96 Z1440 96)⟩⟩,⟨⟨Z386,Z1856,Z3670,Z386⟩,⟨(R Z931 u81 81),(R u105 Z2166 105),(R (R Z6884 u6 6) u70 70),(R Z931 u81 81)⟩,⟨Z1164,(R u113 Z2554 113),Z7058,Z1164⟩,⟨(R u125 (R u89 Z1510 89) 125),(R u125 Z3193 125),Z7357,(R u125 (R u89 Z1510 89) 125)⟩⟩,⟨⟨(R Z510 u73 73),(R Z1923 u97 97),Z5088,(R Z510 u73 73)⟩,⟨Z991,(R u112 Z2279 112),(R (R Z6920 u6 6) u70 70),Z991⟩,⟨Z1200,(R u113 Z2714 113),Z7129,Z1200⟩,⟨(R u96 Z1603 96),Z3339,(R (R Z7544 u59 59) u123 123),(R u96 Z1603 96)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u96 Z1643 96),Z3384,(R (R Z7576 u59 59) u123 123)⟩,⟨Z548,Z1955,Z5332,Z548⟩,⟨Z1004,Z2295,(R (R Z6932 u6 6) u70 70),Z1004⟩,⟨(R u96 Z1236 96),(R u125 (R u113 Z2725 113) 125),Z7137,(R u96 Z1236 96)⟩⟩,⟨⟨Z179,(R Z1761 u97 97),Z3498,(R (R Z7658 u59 59) u123 123)⟩,⟨Z634,Z2020,Z6740,Z634⟩,⟨Z1037,(R u112 Z2378 112),(R (R Z6976 u6 6) u70 70),Z1037⟩,⟨(R u89 Z1339 89),Z2833,(R (R Z7213 u59 59) u123 123),(R u89 Z1339 89)⟩⟩,⟨⟨Z328,Z1828,Z3639,Z7772⟩,⟨(R Z771 u80 80),(R u112 Z2073 112),(R (R Z6846 u59 59) u123 123),(R Z771 u80 80)⟩,⟨Z1102,(R u112 Z2473 112),(R (R (R (R Z7014 u6 6) u59 59) u70 70) u123 123),Z1102⟩,⟨(R u96 Z1451 96),(R (R (R Z3099 u122 122) u123 123) u128 128),Z7315,(R u96 Z1451 96)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z1865,Z3821,(R (R Z405 u70 70) u80 80)⟩,⟨(R (R Z957 u3 3) u17 17),Z2189,(R (R Z6893 u6 6) u70 70),(R (R Z957 u3 3) u17 17)⟩,⟨Z1181,Z2645,Z7097,Z1181⟩,⟨(R u96 Z1549 96),(R (R Z3262 u123 123) u128 128),(R (R Z7375 u59 59) u123 123),(R u96 Z1549 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1649 96),Z3424,(R (R Z7603 u59 59) u123 123)⟩,⟨(R (R Z562 u67 67) u73 73),Z1977,(R (R Z6713 u6 6) u70 70),(R (R Z562 u67 67) u73 73)⟩,⟨Z1018,(R u125 Z2329 125),(R (R Z6950 u6 6) u70 70),Z1018⟩,⟨(R u96 Z1244 96),Z2764,Z7147,(R u96 Z1244 96)⟩⟩,⟨⟨(R Z191 u67 67),(R (R (R Z1788 u3 3) u33 33) u51 51),Z3506,(R (R Z7676 u59 59) u123 123)⟩,⟨Z652,Z2024,(R (R Z6746 u59 59) u123 123),Z652⟩,⟨Z1042,(R u112 Z2389 112),(R (R Z6993 u6 6) u70 70),Z1042⟩,⟨(R u89 Z1388 89),(R Z2838 u115 115),Z7248,(R u89 Z1388 89)⟩⟩,⟨⟨(R Z347 u67 67),Z1846,Z3645,(R (R Z7813 u59 59) u123 123)⟩,⟨(R Z775 u80 80),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z6857,(R Z775 u80 80)⟩,⟨(R Z1145 u70 70),(R u112 Z2481 112),(R (R (R (R Z7029 u6 6) u59 59) u70 70) u123 123),(R Z1145 u70 70)⟩,⟨Z1466,(R u125 Z3147 125),(R (R Z7330 u59 59) u123 123),Z1466⟩⟩,⟨⟨Z501,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3829,Z501⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u105 Z2228 105),(R (R Z6905 u6 6) u70 70),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1191,(R Z2675 u115 115),Z7108,Z1191⟩,⟨(R u96 Z1559 96),Z3321,(R (R Z7421 u59 59) u123 123),(R u96 Z1559 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1733 u33 33) u50 50),Z3446,(R (R Z7625 u59 59) u123 123)⟩,⟨(R Z591 u16 16),Z1996,(R (R Z6721 u6 6) u70 70),(R Z591 u16 16)⟩,⟨Z1023,(R u125 (R u105 Z2338 105) 125),(R (R (R (R Z6957 u6 6) u59 59) u70 70) u123 123),Z1023⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z2778,(R (R Z7161 u59 59) u123 123),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1812 u97 97) u115 115),Z3524,Z7733⟩,⟨Z678,(R u48 Z2050 48),(R (R Z6816 u59 59) u123 123),Z678⟩,⟨Z1070,(R u112 Z2430 112),(R (R (R (R Z6999 u6 6) u59 59) u70 70) u123 123),Z1070⟩,⟨(R u89 Z1400 89),(R Z2866 u64 64),Z7260,(R u89 Z1400 89)⟩⟩,⟨⟨(R Z352 u67 67),Z1851,Z3663,(R Z352 u67 67)⟩,⟨(R (R Z907 u17 17) u50 50),Z2151,(R (R Z6872 u59 59) u123 123),(R (R Z907 u17 17) u50 50)⟩,⟨Z1160,(R u113 Z2549 113),Z7043,Z1160⟩,⟨(R u89 Z1503 89),(R u125 (R Z3154 u121 121) 125),Z7338,(R u89 Z1503 89)⟩⟩,⟨⟨(R Z507 u73 73),(R Z1918 u97 97),Z3868,(R Z507 u73 73)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u112 Z2273 112),(R (R Z6911 u6 6) u70 70),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1196,(R Z2679 u115 115),Z7114,Z1196⟩,⟨(R u96 Z1600 96),Z3326,Z7503,(R u96 Z1600 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1750,Z3491,(R (R Z7650 u59 59) u123 123)⟩,⟨(R Z616 u80 80),Z2010,(R (R Z6727 u6 6) u70 70),(R Z616 u80 80)⟩,⟨Z1028,(R u48 Z2352 48),(R (R (R (R Z6969 u6 6) u59 59) u70 70) u123 123),Z1028⟩,⟨(R u58 Z1327 58),Z2787,Z7176,(R u58 Z1327 58)⟩⟩,⟨⟨(R Z244 u70 70),Z1818,Z3619,(R (R Z7761 u59 59) u123 123)⟩,⟨(R (R Z721 u70 70) u80 80),(R u112 Z2065 112),Z6823,(R (R Z721 u70 70) u80 80)⟩,⟨(R Z1093 u81 81),(R u112 Z2434 112),(R (R Z7005 u6 6) u70 70),(R Z1093 u81 81)⟩,⟨(R u96 Z1444 96),(R Z2890 u128 128),(R (R Z7288 u59 59) u123 123),(R u96 Z1444 96)⟩⟩,⟨⟨Z389,Z1857,Z3756,Z389⟩,⟨(R Z932 u81 81),(R u105 Z2167 105),(R (R Z6885 u6 6) u70 70),(R Z932 u81 81)⟩,⟨Z1167,(R u113 Z2555 113),(R (R Z7066 u59 59) u123 123),Z1167⟩,⟨(R u125 (R u89 Z1511 89) 125),(R (R Z3210 u122 122) u128 128),Z7358,(R u125 (R u89 Z1511 89) 125)⟩⟩,⟨⟨Z512,Z1924,Z5208,Z512⟩,⟨Z992,(R u112 Z2280 112),(R (R Z6922 u6 6) u70 70),Z992⟩,⟨(R u32 Z1221 32),(R u125 (R u113 Z2718 113) 125),Z7131,(R u32 Z1221 32)⟩,⟨(R u96 Z1604 96),Z3351,(R (R Z7559 u59 59) u123 123),(R u96 Z1604 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13761 ok13761)
