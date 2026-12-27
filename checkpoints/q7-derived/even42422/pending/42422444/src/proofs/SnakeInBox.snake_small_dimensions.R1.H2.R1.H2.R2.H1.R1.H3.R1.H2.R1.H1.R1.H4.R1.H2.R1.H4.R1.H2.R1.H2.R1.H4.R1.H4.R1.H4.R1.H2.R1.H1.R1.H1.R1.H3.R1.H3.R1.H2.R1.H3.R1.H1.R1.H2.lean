import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s36847 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3359103) (lf 9224263847445717893170) (lf 1204357)) (node (lf 12684992653) (lf 9298113870836938735660) (lf 12684992653) (lf 12684992653)) (node (lf 119860593516738) (lf 1044916484390002708) (lf 119860593516738) (lf 119860593516738)) (node (lf 1117020815994978472) (lf 8560036924712169029644) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 82209907356971112272592904) (lf 8043708236831480463376) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64324987297813) (lf 9150503897146556252218) (lf 64324987297813) (lf 64324987297813)) (node (lf 49483795300435) (lf 1125991177113255974) (lf 49483795300435) (lf 49483795300435)) (node (lf 134706483601589) (lf 8560090969007209201678) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10330573028833030774792) (lf 6862999529118679597084) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1531963) (lf 9150566958536455831630) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 1071933684510195720) (lf 14564384981) (lf 14564384981)) (node (lf 140204578857179) (lf 8560090972305744085012) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1319065) (lf 7822257243650597011486) (lf 1319065) (lf 1319065)) (node (lf 499769) (lf 115459526115336) (lf 499769) (lf 499769)) (node (lf 6376054815) (lf 1098976173398310920) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 9224480007033692536858) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4899086345) (lf 1135014319085289502) (lf 9003056051943247773766) (lf 4899086345)) (node (lf 16040452239) (lf 9150512897748741242926) (lf 16040452239) (lf 16040452239)) (node (lf 120960038027404) (lf 1157522971104264218) (lf 120960038027404) (lf 120960038027404)) (node (lf 69276749652014) (lf 8560235083095773691916) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 1728659) (lf 9150296712871999160344) (lf 1728659) (lf 1728659)) (node (lf 134702322458773) (lf 9298140900131284402234) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327672045651) (lf 1157540566243360838) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 9076707889463073259534) (lf 2023543) (lf 2023543))) (node (node (lf 120407060603027) (lf 9297996768450533867548) (lf 120407060603027) (lf 120407060603027)) (node (lf 138001528610971) (lf 9150566962934502342742) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072694859) (lf 1125977980355592200) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658288700) (lf 9076707892761608142868) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 810742502202318980) (lf 9371873817837565493278) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 2105521) (lf 1157536164304470028) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 1044950569250865160) (lf 761945) (lf 761945)) (node (lf 3506473) (lf 7748524313849688014884) (lf 3506473) (lf 3506473)))) (node (node (node (lf 86321394720901) (lf 7379382255796850196496) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879686289) (lf 8855392017465150701620) (lf 11879686289) (lf 11879686289)) (node (lf 131405532717255) (lf 1125988427864424474) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856913457) (lf 6051225688587089690638) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136283283) (lf 9371846792941266337816) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669491) (lf 9150566955237920948296) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364884) (lf 1157560357721391178) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310192311) (lf 6125012668180596998164) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85837127663781805736230924) (lf 9298239962830412316700) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107381) (lf 9372063014101892137072) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855819) (lf 891797393312530440) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711704186634747966) (lf 7748371185964799000602) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 57727112241189) (lf 8855274917277769089064) (lf 57727112241189) (lf 57727112241189)) (node (lf 47284235075655) (lf 891790796242821134) (lf 47284235075655) (lf 47284235075655)) (node (lf 1777825) (lf 6051171644292049518604) (lf 1777825) (lf 1777825)) (node (lf 3457353) (lf 7305712385186817523750) (lf 3457353) (lf 3457353)))) (node (node (node (lf 3154255887) (lf 7379472327789397770256) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 9150512902146787754038) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436465169) (lf 891803990382395425) (lf 5436465169) (lf 5436465169)) (node (lf 16846315731) (lf 8781388847497343172622) (lf 16846315731) (lf 16846315731))) (node (node (lf 10671562899) (lf 7822131141761518780444) (lf 10671562899) (lf 10671562899)) (node (lf 8120639543) (lf 9298122895628379537484) (lf 8120639543) (lf 8120639543)) (node (lf 14430134471) (lf 1157562559160598638) (lf 14430134471) (lf 14430134471)) (node (lf 136905641238713) (lf 8781388850795878055956) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551960982613844549658) (lf 6862999530218191224862) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 8523341871) (lf 88520215609352) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 1107975676205760520) (lf 8389369885) (lf 8389369885)) (node (lf 2105599) (lf 9002902905366661087258) (lf 2105599) (lf 2105599))) (node (node (lf 1044936280432255142) (lf 8855419032465845207080) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1044953874766045382) (lf 1125977980355747854) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 66527500509225) (lf 8559955859918876213260) (lf 66527500509225) (lf 66527500509225)) (node (lf 3482023) (lf 9002920926362240368678) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 10000375941) (lf 3473791) (lf 8781596032871411892274) (lf 10000375941)) (node (lf 61026049777679) (lf 9372026947921477763116) (lf 61026049777679) (lf 61026049777679)) (node (lf 630859) (lf 1071945231933227028) (lf 630859) (lf 630859)) (node (lf 7583932461) (lf 7305712370893166362636) (lf 7583932461) (lf 7583932461))) (node (node (lf 97316511015053) (lf 9298275985030361579536) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702591025331) (lf 8043708259921224646714) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410953392339) (lf 909824992068845618) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205973) (lf 9224173755661961019406) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14564139161) (lf 8043591149838238384156) (lf 14564139161) (lf 14564139161)) (node (lf 67624193450011) (lf 9298239990318203011150) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368585) (lf 666610811518697480) (lf 14564368585) (lf 14564368585)) (node (lf 1144052860663513306) (lf 9224173758960495902740) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 2953117733) (lf 9150422816960100646942) (lf 2953117733) (lf 2953117733)) (node (lf 1564857) (lf 141303619682312) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 945864778902454280) (lf 14967070935) (lf 14967070935)) (node (lf 3375389) (lf 7748380198661611896868) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541666230281) (lf 981896882039767116) (lf 8781596046065551425610) (lf 22541666230281)) (node (lf 3288719405) (lf 9298276001523035996206) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556295) (lf 1157536165243994138) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735727) (lf 5682263785514463297550) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 7379481339386699038744) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 9372026955618059157562) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385237) (lf 1098987171535028294) (lf 5973385237) (lf 5973385237)) (node (lf 69826975031351) (lf 9002956941965119864846) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 837756402579759250) (lf 8043681221830785957916) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845856923) (lf 9298239994716249522262) (lf 16845856923) (lf 16845856923)) (node (lf 104576584825608357357895706) (lf 801722100888010760) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975676) (lf 9002956945263654748180) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1026919682631049348) (lf 9150566932148176764958) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1663171) (lf 1157555955514064908) (lf 1663171) (lf 1663171)) (node (lf 106390194915959185433296928) (lf 1126015363751493640) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506485) (lf 9076689887159191650340) (lf 3506485) (lf 3506485)))) (node (node (node (lf 112711552868493) (lf 7526974222785304559632) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 8855419039062914973748) (lf 1466419) (lf 1466419)) (node (lf 131405532717199) (lf 891802896977936420) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192074417) (lf 7453178238191565750286) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117108257235077) (lf 9298239960631389061144) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819292339) (lf 9372062992111659581512) (lf 12819292339) (lf 12819292339)) (node (lf 65426781003847) (lf 1157555960211685458) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050661371592886) (lf 7748326146669990330388) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 121508719730843) (lf 6862945487022662680606) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685058221) (lf 88520216551438) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675210) (lf 1071941381091704840) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578889967) (lf 7453232287984164061210) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 57727649128457) (lf 9298059825442386935848) (lf 57727649128457) (lf 57727649128457)) (node (lf 117661167575234) (lf 909815644944941070) (lf 117661167575234) (lf 117661167575234)) (node (lf 1990885) (lf 7748272099076415275020) (lf 1990885) (lf 1990885)) (node (lf 3424597) (lf 9002812839971183280166) (lf 3424597) (lf 3424597)))) (node (node (node (lf 351306061715734543) (lf 9371765723749927010320) (lf 351306061715734543) (lf 351306061715734543)) (node (lf 1089973376486105234) (lf 8855419040162426601526) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14027448525) (lf 909818394999078950) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 6567788565847425204238) (lf 2007157) (lf 2007157))) (node (node (lf 14429708441) (lf 9150296715071022415900) (lf 14429708441) (lf 14429708441)) (node (lf 8120639529) (lf 9150666036628746534988) (lf 8120639529) (lf 8120639529)) (node (lf 16577650887) (lf 1126035157578367094) (lf 16577650887) (lf 16577650887)) (node (lf 9445854496202495295672) (lf 6567788569145960087572) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12819095707) (lf 8043591150937750011934) (lf 12819095707) (lf 12819095707)) (node (lf 12819325087) (lf 141297176444936) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 909818389160312840) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 8560199061995336056858) (lf 3416479) (lf 3416479))) (node (node (lf 12483674284) (lf 9298275998224501112872) (lf 12483674284) (lf 12483674284)) (node (lf 1044953874766045382) (lf 1157509776561881108) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 65977744687144) (lf 7453178237092054122508) (lf 65977744687144) (lf 65977744687144)) (node (lf 3408249) (lf 8781596026274342125606) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 122889) (lf 878288799225069596) (lf 9002920943954426413126) (lf 122889)) (node (lf 11879702671) (lf 8043618181331607306286) (lf 11879702671) (lf 11879702671)) (node (lf 761933) (lf 1157560354097512468) (lf 761933) (lf 761933)) (node (lf 7516815404) (lf 8560181039900245147660) (lf 7516815404) (lf 7516815404))) (node (node (lf 936845490254913678) (lf 7379400274593406222360) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 134702322573477) (lf 8855392020763685584954) (lf 134702322573477) (lf 134702322573477)) (node (lf 8043744303020015894674) (lf 1157552659529269298) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664461493) (lf 8781541969884674048014) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 50029859676187) (lf 9371765730346996776988) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107379) (lf 9150566961834990714964) (lf 12685107379) (lf 12685107379)) (node (lf 14564270233) (lf 801718802353078280) (lf 14564270233) (lf 14564270233)) (node (lf 1144052310303523002) (lf 8781541973183208931348) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 95119098552453) (lf 9150485867354883948574) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548473) (lf 137447611514888) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 1107994367903711240) (lf 14967038159) (lf 14967038159)) (node (lf 3490077) (lf 9076545771971115532324) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155085) (lf 1144027568137027662) (lf 9224471026222716846154) (lf 1155085)) (node (lf 3288670225) (lf 8043618184630142189620) (lf 3288670225) (lf 3288670225)) (node (lf 61028197523471) (lf 1157552657918656538) (lf 61028197523471) (lf 61028197523471)) (node (lf 139654084812974) (lf 7305577264003856629774) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 46732801187861) (lf 9371765728147973521432) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 9298077857433082495048) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530389) (lf 1126008769299300422) (lf 119311307530389) (lf 119311307530389)) (node (lf 69277219209270) (lf 9003056021156922195982) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 981886983952621714) (lf 9371864809538799108124) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4094124077) (lf 9372081014206750490710) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139083) (lf 1044916484389896200) (lf 138003542139083) (lf 138003542139083)) (node (lf 2089087) (lf 9003056024455457079316) (lf 2089087) (lf 2089087))) (node (node (lf 29689901285415) (lf 9298239963929923944478) (lf 29689901285415) (lf 29689901285415)) (node (lf 622664) (lf 1157506477624295438) (lf 622664) (lf 622664)) (node (lf 2105567) (lf 1126027458379579400) (lf 2105567) (lf 2105567)) (node (lf 3506491) (lf 9002920925262728740900) (lf 3506491) (lf 3506491)))) (node (node (node (lf 112711552966797) (lf 6862900443329807499280) (lf 112711552966797) (lf 112711552966797)) (node (lf 3892740147) (lf 9372026952319524274228) (lf 3892740147) (lf 3892740147)) (node (lf 8781650092566125297862) (lf 1157540563961659428) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011328954544) (lf 9002704740385986658318) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 117110136348821) (lf 6346391615862070296604) (lf 117110136348821) (lf 117110136348821)) (node (lf 16577388723) (lf 9150512914241415659596) (lf 16577388723) (lf 16577388723)) (node (lf 135804250415315) (lf 1157555961688080488) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393817) (lf 9076491719979493965844) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 6936696433977169445004) (lf 8043555122140730982430) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980091053) (lf 141302814277665) (lf 16980091053) (lf 16980091053)) (node (lf 9224362949183415074970) (lf 747687700647411720) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881521099733975230) (lf 9002758790178584969242) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 101716168335525) (lf 9298077839840896450600) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047028807) (lf 1157552657113350158) (lf 7047028807) (lf 7047028807)) (node (lf 16443580645) (lf 9076437672385918910476) (lf 16443580645) (lf 16443580645)) (node (lf 3375457) (lf 8560181054193896308774) (lf 3375457) (lf 3375457)))) (node (node (node (lf 113260302041231) (lf 7527172381168909221904) (lf 113260302041231) (lf 113260302041231)) (node (lf 64325255864371) (lf 9372026953419035902006) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027432137) (lf 1044926383820439590) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 8560036925811680657422) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429905043) (lf 7379454319987958022172) (lf 14429905043) (lf 14429905043)) (node (lf 12416639129) (lf 9372062994310682837068) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 693631310173929480) (lf 8120901719) (lf 8120901719)) (node (lf 68727731871803) (lf 8560036929110215540756) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8191210140627843104910) (lf 6863008537417445982238) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325175) (lf 91270269943816) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 1098969576328445960) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 9224281848650087874586) (lf 3547567) (lf 3547567))) (node (node (lf 1417261) (lf 8043618180232095678508) (lf 1417261) (lf 1417261)) (node (lf 49483258363979) (lf 1157516373631746068) (lf 49483258363979) (lf 49483258363979)) (node (lf 128108474212521) (lf 7305649320498383061004) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506553) (lf 9003056034351061729318) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 581647) (lf 878304192522305566) (lf 8781596043866528170054) (lf 581647)) (node (lf 11745419407) (lf 7600977388355065577518) (lf 11745419407) (lf 11745419407)) (node (lf 120960239378634) (lf 1157515274522755098) (lf 120960239378634) (lf 120960239378634)) (node (lf 69826572574767) (lf 9224263826554996965388) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013707411) (lf 7379409281792660979736) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 9298122885732774887482) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 1157562555134066738) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618382004) (lf 7748542316153569624078) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 49481915809819) (lf 7896044218846057807900) (lf 49481915809819) (lf 49481915809819)) (node (lf 138001394393243) (lf 9372026969911710318676) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626206978075) (lf 1044913185854963720) (lf 67626206978075) (lf 67626206978075)) (node (lf 8389615709) (lf 7748542319452104507412) (lf 8389615709) (lf 8389615709))) (node (node (lf 125905424130181) (lf 8043708244528061857822) (lf 125905424130181) (lf 125905424130181)) (node (lf 1515697) (lf 725164211797442572) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 1071967769371164680) (lf 14966972575) (lf 14966972575)) (node (lf 3490079) (lf 8560090981101837107236) (lf 3490079) (lf 3490079)))) (node (node (node (lf 42334217805837) (lf 1117024662070427760) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702697) (lf 9150503893848021368884) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300559) (lf 1157559254988521498) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211049) (lf 8781316789903305113614) (lf 7584211049) (lf 7584211049))) (node (node (lf 86321931657363) (lf 7822320290746845429784) (lf 86321931657363) (lf 86321931657363)) (node (lf 11437512784544570728498) (lf 9371873840927309676616) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1098999269854716114) (lf 1157552661139882058) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204444672183) (lf 9224443971639603740686) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 85835946946058649289785356) (lf 8855419025868775440412) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107765) (lf 9298276025712291807322) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356819) (lf 1125981278890524680) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827243663455) (lf 9224470996535902896148) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 12215189671) (lf 7379508369780556333096) (lf 12215189671) (lf 12215189671)) (node (lf 47834058006599) (lf 1157516373229092878) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105565) (lf 1126034055449444360) (lf 2105565) (lf 2105565)) (node (lf 3473729) (lf 8781596025174830497828) (lf 3473729) (lf 3473729)))) (node (node (node (lf 918828892453732493) (lf 8855148803294062952464) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 133602810945683) (lf 8043618185729653817398) (lf 133602810945683) (lf 133602810945683)) (node (lf 8781650092566125265038) (lf 1157560355171254308) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 7305649321597894688782) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230220957885309074) (lf 6862900449926877265948) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651925158) (lf 9150539935839179931724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631495) (lf 1157562558757945448) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955257345633878072) (lf 7305649324896429572116) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1302559) (lf 8043564129339985739806) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 88520081375240) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 945846087204503560) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 7453376403172240179226) (lf 1056895) (lf 1056895))) (node (node (lf 128104984289445) (lf 8855364989270316662824) (lf 128104984289445) (lf 128104984289445)) (node (lf 7047028745) (lf 1157559254183215118) (lf 7047028745) (lf 7047028745)) (node (lf 1908841) (lf 6567707499954620760076) (lf 1908841) (lf 1908841)) (node (lf 3490145) (lf 9224263840848648126502) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9346855575561) (lf 9371846788543219826704) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412517) (lf 8043681238323460374586) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 1098969579348983846) (lf 14027399313) (lf 14027399313)) (node (lf 68177573347380) (lf 9224119712466432475150) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 117659959230610) (lf 6715398554930970476572) (lf 117659959230610) (lf 117659959230610)) (node (lf 16711622837) (lf 9150548944137946316878) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 891789696731021320) (lf 5973385241) (lf 5973385241)) (node (lf 68177976049722) (lf 9224119715764967358484) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 270361) (lf 9371765731446508404766) (lf 270361) (lf 270361)) (node (lf 516157) (lf 108862456250376) (lf 516157) (lf 516157)) (node (lf 8523604059) (lf 909824986230177800) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 8781695098869074690074) (lf 3490065) (lf 3490065))) (node (node (lf 11879686309) (lf 9150503889449974857772) (lf 11879686309) (lf 11879686309)) (node (lf 120410416455883) (lf 909815645347594260) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835670185) (lf 6567788564747913576460) (lf 136904835670185) (lf 136904835670185)) (node (lf 3416479) (lf 7453376416366379712562) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 1597573) (lf 3383707) (lf 7748542335944778924082) (lf 1597573)) (node (lf 103915460010125) (lf 8855419034664868462636) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 1044923634168954900) (lf 1679437) (lf 1679437)) (node (lf 1117024664621220008) (lf 8781397853597086302220) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 82209907429036952849072140) (lf 9371873810140984098832) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93091568025198314593222676) (lf 9298077849736501100602) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5772050515) (lf 1157562554328760358) (lf 5772050515) (lf 5772050515)) (node (lf 139104933028069) (lf 8781451897892126474254) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 84628054252200188107194376) (lf 7379508363183486566428) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67624059232307) (lf 9298140911126400680014) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564384969) (lf 1098955282677071880) (lf 14564384969) (lf 14564384969)) (node (lf 140204578857147) (lf 8781451901190661357588) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1319057) (lf 7896044219945569435678) (lf 1319057) (lf 1319057)) (node (lf 466993) (lf 141301337702408) (lf 466993) (lf 466993)) (node (lf 8523604047) (lf 1107983372787269640) (lf 8523604047) (lf 8523604047)) (node (lf 3473689) (lf 6567788577942053109796) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2751668233) (lf 1144021519950659638) (lf 9003083073541012045894) (lf 2751668233)) (node (lf 131404458746023) (lf 9371873826633658515502) (lf 131404458746023) (lf 131404458746023)) (node (lf 120960239378572) (lf 891801247240732698) (lf 120960239378572) (lf 120960239378572)) (node (lf 61580100878382) (lf 8781596011980690964492) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 12013756563) (lf 9297870665461944008728) (lf 12013756563) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 9371927876426256826426) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852433491) (lf 1044943976006484038) (lf 7852433491) (lf 7852433491)) (node (lf 69827109511255) (lf 9224281842053018107918) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120409073885339) (lf 9371783744745506291740) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824091) (lf 9298140915524447191126) (lf 12550824091) (lf 12550824091)) (node (lf 50033349713947) (lf 693635708220506120) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245757) (lf 9224281845351552991252) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1026919682631073957) (lf 8043735266125826129950) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105505) (lf 945844441829752844) (lf 2105505) (lf 2105505)) (node (lf 729169) (lf 1071972167417741320) (lf 729169) (lf 729169)) (node (lf 3391789) (lf 8560181053094384680996) (lf 3391789) (lf 3391789)))) (node (node (node (lf 95117487743109) (lf 5829873768000938803216) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174686381) (lf 9150539922645040398388) (lf 16174686381) (lf 16174686381)) (node (lf 113813078204559) (lf 1157562553523453978) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584161873) (lf 6125012664882062114830) (lf 7584161873) (lf 7584161873))) (node (node (lf 86321931657349) (lf 9371864807339775852568) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639143) (lf 9298239987019668127816) (lf 12416639143) (lf 12416639143)) (node (lf 1098999269854716052) (lf 1126010968322555978) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1144050661371822294) (lf 6567734525950431543316) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 86322065875085) (lf 9372026939125384740892) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107373) (lf 9372081028500401651824) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 909811792090447880) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138711704186634616894) (lf 9224110711864247484442) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 57727112241161) (lf 9150422822457658785832) (lf 57727112241161) (lf 57727112241161)) (node (lf 118211393167559) (lf 891801246435426318) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105553) (lf 6124958620587021942796) (lf 2105553) (lf 2105553)) (node (lf 3359055) (lf 7453286337776762372134) (lf 3359055) (lf 3359055)))) (node (node (node (lf 25840603766799) (lf 7527046280379342618640) (lf 25840603766799) (lf 25840603766799)) (node (lf 837769598330101906) (lf 9371900852629469298742) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 5436448841) (lf 891803996489564198) (lf 5436448841) (lf 5436448841)) (node (lf 16846315699) (lf 9002749776382260445198) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282175635) (lf 7895918118056491204636) (lf 12282175635) (lf 12282175635)) (node (lf 3825639449) (lf 8855419052257054507084) (lf 3825639449) (lf 3825639449)) (node (lf 16577650899) (lf 1108019659557224564) (lf 16577650899) (lf 16577650899)) (node (lf 136904835801273) (lf 9002749779680795328532) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 86441664369572614550798350) (lf 7379508364282998194206) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341855) (lf 78073982730248) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 1125990074983677960) (lf 14832853205) (lf 14832853205)) (node (lf 2105597) (lf 9076689881661633511450) (lf 2105597) (lf 2105597))) (node (node (lf 1044936280432255140) (lf 9150566937645734903848) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 118761216090310) (lf 1125988427059118094) (lf 118761216090310) (lf 118761216090310)) (node (lf 65978214719560) (lf 9002677717688710758412) (lf 65978214719560) (lf 65978214719560)) (node (lf 3506545) (lf 9076707902657212792870) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 11074117765) (lf 3506559) (lf 9002956961756329164850) (lf 11074117765)) (node (lf 11142328850567662002190) (lf 9372080991117006307372) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5167996941) (lf 1157555956050935828) (lf 5167996941) (lf 5167996941)) (node (lf 8389238829) (lf 7748434228663000907788) (lf 8389238829) (lf 8389238829))) (node (node (lf 114910844559503) (lf 9372080975723843518480) (lf 114910844559503) (lf 114910844559503)) (node (lf 103915996995749) (lf 9298086856935755857978) (lf 103915996995749) (lf 103915996995749)) (node (lf 133605361361107) (lf 1157536166854606898) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641205941) (lf 7453376396575170412558) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 972878685320454292) (lf 9371756723147742019612) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 67623924949019) (lf 9298276019115222040654) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885013) (lf 693632409685573640) (lf 16711885013) (lf 16711885013)) (node (lf 1144052860663513274) (lf 7453376399873705295892) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 3489988645) (lf 9297996769550045495326) (lf 3489988645) (lf 3489988645)) (node (lf 1564849) (lf 141303753916424) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 1044943972181000200) (lf 14967070927) (lf 14967070927)) (node (lf 3391773) (lf 8560036937906308562980) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133852274697) (lf 1144026468625399884) (lf 9002956974950468698186) (lf 40133852274697)) (node (lf 3288719377) (lf 9372080992216517935150) (lf 3288719377) (lf 3288719377)) (node (lf 43435743043599) (lf 945844442769276954) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507191861423) (lf 6051198666989325418510) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 29139004497941) (lf 7379508360984463310872) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 9372080998813587701818) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852433429) (lf 1157559257941311558) (lf 7852433429) (lf 7852433429)) (node (lf 69277286588502) (lf 9076743918260092289038) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 981871590655615122) (lf 8043699236229295472668) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9224227824150620029082) (lf 9372026971011221946454) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439179) (lf 891794094777597960) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345000124) (lf 9076743921558627172372) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368103) (lf 9298140884738121613342) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 1157559254048997388) (lf 1728707) (lf 1728707)) (node (lf 1827037) (lf 1071984262045827080) (lf 1827037) (lf 1827037)) (node (lf 3359031) (lf 9224263839749136498724) (lf 3359031) (lf 3359031)))) (node (node (node (lf 95118293049477) (lf 8043483056850111528976) (lf 95118293049477) (lf 95118293049477)) (node (lf 32439284441139) (lf 9150566944242804670516) (lf 32439284441139) (lf 32439284441139)) (node (lf 131406606491847) (lf 1157533966891794468) (lf 131406606491847) (lf 131406606491847)) (node (lf 1153054011731804336) (lf 7748326143371455447054) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 117110136316053) (lf 9372026936926361485336) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505322675) (lf 9372081006510169096264) (lf 135802505322675) (lf 135802505322675)) (node (lf 12617996333166656897094) (lf 1157559258746617938) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1144050111280234678) (lf 8559982885914686996500) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 103914386137229) (lf 7379454321087469649950) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 88520619204628) (lf 12685058205) (lf 12685058205)) (node (lf 8191345281055680184474) (lf 1098962979258581000) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204578824383) (lf 7748380193164053757978) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 89464347826477860678582280) (lf 9371846801737359360040) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 117661570228418) (lf 1157536164438687758) (lf 117661570228418) (lf 117661570228418)) (node (lf 1876163) (lf 8559928838321111941132) (lf 1876163) (lf 1876163)) (node (lf 3359063) (lf 9224173768856100552742) (lf 3359063) (lf 3359063)))) (node (node (node (lf 113811198713999) (lf 7379535378184181071888) (lf 113811198713999) (lf 113811198713999)) (node (lf 1089973376620322962) (lf 9371927874227233570870) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14027448521) (lf 1157536166049300518) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867093) (lf 7305658328797149446158) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429905049) (lf 9297870667660967264284) (lf 14429905049) (lf 14429905049)) (node (lf 8120639513) (lf 9298239989218691383372) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571270) (lf 1157562559697469558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 7305658332095684329492) (lf 2056315) (lf 2056315))) (node (node (lf 14966579355) (lf 8855247890182446678046) (lf 14966579355) (lf 14966579355)) (node (lf 17114325179) (lf 88521021014024) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 945847186716147720) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 8781559990880253329434) (lf 3449251) (lf 3449251))) (node (node (lf 1425580) (lf 9372062974519473537064) (lf 1425580) (lf 1425580)) (node (lf 127557846040777) (lf 738678859507204116) (lf 127557846040777) (lf 127557846040777)) (node (lf 132506789388457) (lf 7748326142271943819276) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424633) (lf 9002956955159259398182) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 319497) (lf 878304192388087836) (lf 9076707920249398837318) (lf 319497)) (node (lf 16040468655) (lf 9297996778346138517550) (lf 16040468655) (lf 16040468655)) (node (lf 630797) (lf 1125988427461771284) (lf 630797) (lf 630797)) (node (lf 8322121772) (lf 8781541968785162420236) (lf 8322121772) (lf 8322121772))) (node (node (lf 936845490254913676) (lf 8043483061248158040088) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 134702322573461) (lf 8043744288718243676218) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 1157555958064201778) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664330421) (lf 9002902898769591320590) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50031738724379) (lf 7379535384781250838556) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399648923) (lf 9298140914424935563348) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711884953) (lf 891790796242665480) (lf 16711884953) (lf 16711884953)) (node (lf 2072701) (lf 9002902902068126203924) (lf 2072701) (lf 2072701))) (node (node (lf 125905692598437) (lf 8043699237328807100446) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548465) (lf 141304022384648) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 1126008766681628680) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 9224119724561060380708) (lf 3359007) (lf 3359007)))) (node (node (node (lf 24740957921293) (lf 981902379597906006) (lf 9224480033421971603530) (lf 24740957921293)) (node (lf 7583703081) (lf 9297996781644673400884) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644900102929432590) (lf 1071945232335880218) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131957436039342) (lf 7453151216593801478158) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 46181367611413) (lf 7379535382582227583000) (lf 46181367611413) (lf 46181367611413)) (node (lf 65425170161715) (lf 9371864833728054919240) (lf 65425170161715) (lf 65425170161715)) (node (lf 134705007206611) (lf 1157562556476244038) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775538391) (lf 9076842997451894620174) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1286173) (lf 8043708243428550230044) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 9150666044325327929434) (lf 4094124061) (lf 4094124061)) (node (lf 121510733373595) (lf 1071938082556772360) (lf 121510733373595) (lf 121510733373595)) (node (lf 69827243729007) (lf 9076843000750429503508) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 100617059377319) (lf 9372026940224896368670) (lf 100617059377319) (lf 100617059377319)) (node (lf 688200) (lf 725164211931660302) (lf 688200) (lf 688200)) (node (lf 1826977) (lf 1099009158747635720) (lf 1826977) (lf 1826977)) (node (lf 3375425) (lf 9076707901557701165092) (lf 3375425) (lf 3375425)))) (node (node (node (lf 774704907479523460) (lf 7379409277394614468624) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3892756531) (lf 9298276004821570879540) (lf 3892756531) (lf 3892756531)) (node (lf 8191291231262545068174) (lf 1157552658589745188) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 9076491716680959082510) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283269) (lf 6420178592157042720796) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292327) (lf 9298086866831360507980) (lf 12819292327) (lf 12819292327)) (node (lf 14564384979) (lf 1157559260223012968) (lf 14564384979) (lf 14564384979)) (node (lf 66528440393785) (lf 9224065672569438814228) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8117414157133615939732) (lf 6641611579735509680158) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228341815) (lf 141303619682337) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956382669815962) (lf 801730896981164040) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099197104318) (lf 9224119719063502241818) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 128104447402149) (lf 9371864816135868874792) (lf 128104447402149) (lf 128104447402149)) (node (lf 4899528713) (lf 1071945231530573838) (lf 4899528713) (lf 4899528713)) (node (lf 15638241445) (lf 9224011624975863758860) (lf 15638241445) (lf 15638241445)) (node (lf 3408225) (lf 8781541983078813581350) (lf 3408225) (lf 3408225)))) (node (node (node (lf 113261375783055) (lf 7822320286348798918672) (lf 113261375783055) (lf 113261375783055)) (node (lf 33538661834789) (lf 9298276005921082507318) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948557) (lf 1157552658723962918) (lf 16174948557) (lf 16174948557)) (node (lf 68177774944340) (lf 8781397854696597929998) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 14429905055) (lf 8043537106642709839900) (lf 14429905055) (lf 14429905055)) (node (lf 16711622839) (lf 9372081008709192351820) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 738667307118723080) (lf 5973401625) (lf 5973401625)) (node (lf 69827243499579) (lf 8781397857995132813332) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1318945) (lf 8043600158137004769310) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 141298384551944) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 1107976775717404680) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 8560235090792355086362) (lf 3383707) (lf 3383707))) (node (node (lf 4094009381) (lf 7527172396562072010796) (lf 4094009381) (lf 4094009381)) (node (lf 5235114059) (lf 801729254290505748) (lf 5235114059) (lf 5235114059)) (node (lf 136905372803273) (lf 7453223273088327909388) (lf 136905372803273) (lf 136905372803273)) (node (lf 3539321) (lf 9224416963235979001894) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 581671) (lf 927848736225869854) (lf 9002956972751445442630) (lf 581671)) (node (lf 16040452263) (lf 9298077843139431333934) (lf 16040452263) (lf 16040452263)) (node (lf 990906280989769868) (lf 747686059164614682) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129856700463) (lf 7748542315054057996300) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14161191059) (lf 7600770210677578252312) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 9371909862027747311674) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385299) (lf 909835981346619425) (lf 5973385299) (lf 5973385299)) (node (lf 9150688575524852891828) (lf 8560199055398266290190) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 102815008792731) (lf 8043618171436002656284) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325107) (lf 9298276022413756923988) (lf 12819325107) (lf 12819325107)) (node (lf 52232909905995) (lf 1071934784021839880) (lf 52232909905995) (lf 52232909905995)) (node (lf 8389615677) (lf 8560199058696801173524) (lf 8389615677) (lf 8389615677))) (node (node (lf 99517413499013) (lf 8855364983772758523934) (lf 99517413499013) (lf 99517413499013)) (node (lf 1515681) (lf 1157509776025010188) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 1098989367538040840) (lf 17114587295) (lf 17114587295)) (node (lf 3522847) (lf 8781451909986754379812) (lf 3522847) (lf 3522847)))) (node (node (node (lf 41783321034765) (lf 1144046259834699888) (lf 41783321034765) (lf 41783321034765)) (node (lf 11879702673) (lf 9371864822732938641460) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967751) (lf 1107974029354909722) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211025) (lf 9002677718788222386190) (lf 7584211025) (lf 7584211025))) (node (node (lf 99516071190675) (lf 8043681219631762702360) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512784544570728486) (lf 8855401035659521736776) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 990910679573217428) (lf 1157555959674814538) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 136905775308983) (lf 9076897040647423164430) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 85837127537679366701088780) (lf 9150566931048665137180) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094009373) (lf 9372063002007264231514) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356811) (lf 738675003700232200) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827243663423) (lf 6125057707475405668378) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 12215238823) (lf 9371765736944066543656) (lf 12215238823) (lf 12215238823)) (node (lf 5302198343) (lf 801718802353233934) (lf 5302198343) (lf 5302198343)) (node (lf 1810593) (lf 1126035154961088520) (lf 1810593) (lf 1810593)) (node (lf 3506497) (lf 9002956954059747770404) (lf 3506497) (lf 3506497)))) (node (node (node (lf 918828892453707908) (lf 9150296708473952649232) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102816619585683) (lf 9371846809433940754486) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 1157562554194542628) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846348531) (lf 7453223274187839537166) (lf 16846348531) (lf 16846348531))) (node (node (lf 7822230218758660702340) (lf 7379409283991684235292) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825655861) (lf 9298113888429124780108) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068499) (lf 1157559260625666158) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775554793) (lf 7453223277486374420500) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 34636696870927) (lf 8855220868584682405918) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228309023) (lf 76974471086088) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 1044925280483049480) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 7748524308352129875994) (lf 1056893) (lf 1056893))) (node (node (lf 128105521160357) (lf 9150512894450206359592) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877768) (lf 1107963581577830414) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 7305577262904345001996) (lf 66528037642313) (lf 66528037642313)) (node (lf 3514795) (lf 7748542329347709157414) (lf 3514795) (lf 3514795)))) (node (node (node (lf 26939175854093) (lf 9150503874056812068880) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412501) (lf 8855337977568157040698) (lf 64324987412501) (lf 64324987412501)) (node (lf 8855378520966094717072) (lf 1157559255793827878) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905641320629) (lf 7305712371992677990414) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 117659959279768) (lf 6862972507520915324956) (lf 117659959279768) (lf 117659959279768)) (node (lf 12416524441) (lf 9298122896727891165262) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 909804095508938760) (lf 8120901705) (lf 8120901705)) (node (lf 69277487677498) (lf 7305712375291212873748) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 270353) (lf 7379535385880762466334) (lf 270353) (lf 270353)) (node (lf 516153) (lf 141300532297736) (lf 516153) (lf 516153)) (node (lf 6376087583) (lf 945853783786012680) (lf 6376087583) (lf 6376087583)) (node (lf 3522833) (lf 9076843004048964386842) (lf 3522833) (lf 3522833))) (node (node (lf 11879686285) (lf 9371864818334892130348) (lf 11879686285) (lf 11879686285)) (node (lf 981897982156300482) (lf 1157536164841340948) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1117024664621449416) (lf 7305658327697637818380) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3473789) (lf 7748524321546269409330) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 1597587) (lf 3408255) (lf 9076707909254282559538) (lf 1597587)) (node (lf 846773498580074636) (lf 9298140892434703007788) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436448843) (lf 1044916486068305940) (lf 5436448843) (lf 5436448843)) (node (lf 8389533773) (lf 9002758782482003574796) (lf 8389533773) (lf 8389533773))) (node (node (lf 82209907429036952849072136) (lf 9298239956233342550032) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101716973740197) (lf 9371864826031473524794) (lf 101716973740197) (lf 101716973740197)) (node (lf 6040485971) (lf 891810593559330866) (lf 6040485971) (lf 6040485971)) (node (lf 139104933028053) (lf 9002812826777043746830) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416393365) (lf 7527082315773431414812) (lf 12416393365) (lf 12416393365)) (node (lf 67624059232283) (lf 9371927887421373104206) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885015) (lf 1107962482066030600) (lf 16711885015) (lf 16711885015)) (node (lf 140204578660539) (lf 9002812830075578630164) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1351717) (lf 8043618172535514284062) (lf 1351717) (lf 1351717)) (node (lf 96718788214909369626001440) (lf 141302814277640) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 1125997771565187080) (lf 6375989279) (lf 6375989279)) (node (lf 3490073) (lf 7305658340891777351716) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4899151881) (lf 981891933633462330) (lf 9224480031222948347974) (lf 4899151881)) (node (lf 131403384938639) (lf 9371927869829187059758) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 1157533966220705818) (lf 1695823) (lf 1695823)) (node (lf 69276682272814) (lf 9224317869750525509644) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 14161240211) (lf 7379454317788934766616) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 9150666026733141884986) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933397) (lf 1157552660871446598) (lf 5704933397) (lf 5704933397)) (node (lf 69827109511223) (lf 8560235084195285319694) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120409073901723) (lf 7527172387765978988572) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845856947) (lf 9371927891819419615318) (lf 16845856947) (lf 16845856947)) (node (lf 67626072694811) (lf 738671705165299720) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067049149) (lf 8560235087493820203028) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1026915284316102788) (lf 8043744273325080887326) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 9445588753034933305504) (lf 1157540562351046668) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056857) (lf 1098993765584617480) (lf 1056857) (lf 1056857)) (node (lf 3359023) (lf 8781541981979301953572) (lf 3359023) (lf 3359023)))) (node (node (node (lf 112709673787525) (lf 6862891436130552741904) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879653521) (lf 9298113875234985246772) (lf 11879653521) (lf 11879653521)) (node (lf 131406606491851) (lf 747687708901818404) (lf 131406606491851) (lf 131406606491851)) (node (lf 7584161841) (lf 6567734522651896659982) (lf 7584161841) (lf 7584161841))) (node (node (lf 99516339658901) (lf 9298113859841822457880) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669479) (lf 9372026963314640552008) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 1157562556744679498) (lf 1761367) (lf 1761367)) (node (lf 1144050661371822262) (lf 7305604288900155785236) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 103914386186389) (lf 9298275991627431346204) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107357) (lf 9372081032898448162936) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855771) (lf 945840589646282760) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711704186097745982) (lf 6567788572444494970906) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 57727649128485) (lf 7600959370658021179432) (lf 57727649128485) (lf 57727649128485)) (node (lf 963883583378350274) (lf 891790800202547214) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1712289) (lf 7305550241306580729868) (lf 1712289) (lf 1712289)) (node (lf 3539279) (lf 7748434242956652068902) (lf 3539279) (lf 3539279)))) (node (node (node (lf 43432789811215) (lf 7527082309176361648144) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089973376620331187) (lf 8855401025763917086774) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5436416017) (lf 891803994342080550) (lf 5436416017) (lf 5436416017)) (node (lf 16309182643) (lf 9076536752677232869390) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429659283) (lf 8043492070646436053020) (lf 14429659283) (lf 14429659283)) (node (lf 8120639541) (lf 9298140910026889052236) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 1157560360539963508) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302812229816) (lf 9076536755975767752724) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10551960982613844549646) (lf 7600869293167915466782) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819325111) (lf 141296773742600) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 801731996492808200) (lf 14832853197) (lf 14832853197)) (node (lf 2105593) (lf 9224263834251578359834) (lf 2105593) (lf 2105593))) (node (node (lf 12550791341) (lf 9298239969427482083368) (lf 12550791341) (lf 12550791341)) (node (lf 127557309112518) (lf 1157562552718147598) (lf 127557309112518) (lf 127557309112518)) (node (lf 65978214719528) (lf 9224038646573628030988) (lf 65978214719528) (lf 65978214719528)) (node (lf 3539313) (lf 9224281855247157641254) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 11074183301) (lf 3539327) (lf 9003056040948131495986) (lf 11074183301)) (node (lf 91277957943850287122137102) (lf 7379508373079091216430) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5167996941) (lf 1098966829697499156) (lf 5167996941) (lf 5167996941)) (node (lf 8322416716) (lf 7453376395475658784780) (lf 8322416716) (lf 8322416716))) (node (node (lf 792721505079378060) (lf 5829873772398985314328) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 134702859460787) (lf 9371873833230728282170) (lf 134702859460787) (lf 134702859460787)) (node (lf 133605361377491) (lf 945853789087875122) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641074869) (lf 7748524301755060109326) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1269787) (lf 6863008536317934354460) (lf 1269787) (lf 1269787)) (node (lf 11585104751533025091634) (lf 9372062995410194464846) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564368537) (lf 738668406630367240) (lf 14564368537) (lf 14564368537)) (node (lf 1144052860663316666) (lf 7748524305053594992660) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 3490021413) (lf 9371783745845017919518) (lf 3490021413) (lf 3490021413)) (node (lf 1564833) (lf 137447141023752) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 1071965570347876360) (lf 17114587355) (lf 17114587355)) (node (lf 3440925) (lf 8781397866791225835556) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926016521) (lf 981897981551394894) (lf 9076870052035007725642) (lf 40134926016521)) (node (lf 3288703017) (lf 9371765743541136310324) (lf 3288703017) (lf 3288703017)) (node (lf 61029271330891) (lf 1157540563290570778) (lf 61029271330891) (lf 61029271330891)) (node (lf 140203773255855) (lf 6124985643284297842702) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46731190542357) (lf 7822230218754297856024) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 8855355999663247949896) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 1107994370789785670) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69277286588470) (lf 9224317870850037137422) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 981886983952629915) (lf 8855355975473992138780) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548349) (lf 9298276023513268551766) (lf 1548349) (lf 1548349)) (node (lf 138003542139091) (lf 909808493555515400) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606779068) (lf 9224317874148572020756) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 30239724216359) (lf 9371927861033094037534) (lf 30239724216359) (lf 30239724216359)) (node (lf 5704884297) (lf 1157560353560641548) (lf 5704884297) (lf 5704884297)) (node (lf 1827033) (lf 1099005860212703240) (lf 1827033) (lf 1827033)) (node (lf 3522871) (lf 7748542328248197529636) (lf 3522871) (lf 3522871)))) (node (node (node (lf 112710479093893) (lf 6420178585559972954128) (lf 112710479093893) (lf 112710479093893)) (node (lf 31889461510195) (lf 9298140896832749518900) (lf 31889461510195) (lf 31889461510195)) (node (lf 122609439662223) (lf 1157536165915082788) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011731607728) (lf 8559982882616152113166) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 99516339626117) (lf 9372080980121890029592) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388647) (lf 7822347340931912024140) (lf 12282388647) (lf 12282388647)) (node (lf 12618104422856315822150) (lf 1157560358258262098) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 2039929) (lf 8781343814799604269076) (lf 2039929) (lf 2039929))) (node (node (lf 121506572181645) (lf 8043537107742221467678) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091061) (lf 88521021857818) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675162) (lf 1107970178647539720) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099734106334) (lf 8560036932408750424090) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 89464347826477860678565896) (lf 8855355982071061905448) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1646665) (lf 945844441963970574) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 8781289767206029213708) (lf 1990851) (lf 1990851)) (node (lf 3490135) (lf 7453376409769309945894) (lf 3490135) (lf 3490135)))) (node (node (node (lf 113811198828687) (lf 7527109330774125920272) (lf 113811198828687) (lf 113811198828687)) (node (lf 1482805) (lf 9150666024534118629430) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 945847192018108454) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 7453232281387094294542) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282224787) (lf 9371657643955939688476) (lf 12282224787) (lf 12282224787)) (node (lf 12416639157) (lf 9372026965513663807564) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 639588113840177160) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979483) (lf 7453232284685629177876) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 122606218076303) (lf 9150395795362336374814) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819292335) (lf 90170758299656) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 1044926379994693640) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 9002920919765170602010) (lf 3482023) (lf 3482023))) (node (node (lf 1523884) (lf 9372080988917983051816) (lf 1523884) (lf 1523884)) (node (lf 1663051) (lf 1157515274120101908) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 9002704739286475030540) (lf 136904835899593) (lf 136904835899593)) (node (lf 3449251) (lf 9224317884044176670758) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 581641) (lf 981891931620196380) (lf 9224281872839343685702) (lf 581641)) (node (lf 131403519221927) (lf 9371783754641110941742) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082829) (lf 1157562553120800788) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 9002902897670079692812) (lf 1957999) (lf 1957999))) (node (node (lf 1220755) (lf 6420178589958019465240) (lf 1220755) (lf 1220755)) (node (lf 101716973625493) (lf 8855401027962940342330) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929206032956583854226) (lf 1157559256599134258) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513108) (lf 9076689875064563744782) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 50031738740763) (lf 7600896313666168111132) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107355) (lf 9150666041026793046100) (lf 12685107355) (lf 12685107355)) (node (lf 1794139) (lf 909805195020582920) (lf 1794139) (lf 1794139)) (node (lf 8389615733) (lf 9076689878363098628116) (lf 8389615733) (lf 8389615733))) (node (node (lf 99517145063557) (lf 8855355976573503766558) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548449) (lf 725157614727577612) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 945866977925742600) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 7305712384087305895972) (lf 3408159) (lf 3408159)))) (node (node (node (lf 42333143965709) (lf 1080983770423492698) (lf 9003056058540317540434) (lf 42333143965709)) (node (lf 7583703057) (lf 7822338320538517733428) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300615) (lf 1157555956453589018) (lf 114912858300615) (lf 114912858300615)) (node (lf 139654017433774) (lf 7748299121773691174926) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 46182978224149) (lf 8043618169236979400728) (lf 46182978224149) (lf 46182978224149)) (node (lf 65424633258023) (lf 8855365006862502707272) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330785941) (lf 945866983227408458) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775538359) (lf 9224416950041839468558) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15944730714125) (lf 8043735265026314502172) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107771) (lf 9298239996915272777818) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139035) (lf 1098959680723648520) (lf 138003542139035) (lf 138003542139035)) (node (lf 69827243728991) (lf 9003083046053221351444) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 100067236446375) (lf 9298275992726942973982) (lf 100067236446375) (lf 100067236446375)) (node (lf 688204) (lf 738678859104550926) (lf 688204) (lf 688204)) (node (lf 1810649) (lf 1126030756914511880) (lf 1810649) (lf 1810649)) (node (lf 3408193) (lf 9224281854147646013476) (lf 3408193) (lf 3408193)))) (node (node (node (lf 918820095555379332) (lf 7600770206279531741200) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102816619602099) (lf 9372062981116543303732) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781587041621250719886) (lf 1157555957124677668) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16846332147) (lf 6125057700878335901710) (lf 16846332147) (lf 16846332147))) (node (node (lf 6641530511650192507012) (lf 6641539521041959993372) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505322663) (lf 8043735291414593568844) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 1157560359734657128) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950812216) (lf 6125057704176870785044) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8117414157133615939724) (lf 6862972508620426952734) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341807) (lf 137449759055994) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 891802890870751240) (lf 6241869909) (lf 6241869909)) (node (lf 9445881518900173848766) (lf 7305712378589747757082) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 128104984289447) (lf 7896134297435675148328) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259986953) (lf 1157555955648282638) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 6051198665889813790732) (lf 16443547813) (lf 16443547813)) (node (lf 3440993) (lf 9002902911963730853926) (lf 3440993) (lf 3440993)))) (node (node (node (lf 927837191354318991) (lf 8043681215233716191248) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 64325524299827) (lf 9372062982216054931510) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027432081) (lf 1071947981584711718) (lf 14027432081) (lf 14027432081)) (node (lf 68177774944308) (lf 9002758783581515202574) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 100066162573458) (lf 7379472334386467536924) (lf 100066162573458) (lf 100066162573458)) (node (lf 12416622761) (lf 8043744299713359953998) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 747674506507681800) (lf 5973385289) (lf 5973385289)) (node (lf 69277555056730) (lf 9002758786880050085908) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 270367) (lf 8855256897381701435422) (lf 270367) (lf 270367)) (node (lf 17114325167) (lf 97867339808776) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 1125991174495322120) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 8781596019677272358938) (lf 3440913) (lf 3440913))) (node (node (lf 3020201997) (lf 7600977387255553949740) (lf 3020201997) (lf 3020201997)) (node (lf 6040420427) (lf 1157522970701611028) (lf 6040420427) (lf 6040420427)) (node (lf 136905372803241) (lf 8560027917512914272268) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375485) (lf 9003083055948826001446) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1677860873) (lf 981891931754414110) (lf 9076743949046417866822) (lf 1677860873)) (node (lf 12819226767) (lf 7896134300734210031662) (lf 12819226767) (lf 12819226767)) (node (lf 114362968260748) (lf 1157516374034399258) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826438094895) (lf 9076707888363561631756) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1269907) (lf 8043492068447412797464) (lf 1269907) (lf 1269907)) (node (lf 134702859460773) (lf 8855419042361449857082) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327403610195) (lf 909835985037639750) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298262528114529304756) (lf 8781559984283183562766) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 120407194837147) (lf 8855274910680699322396) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325083) (lf 9372062998708729348180) (lf 12819325083) (lf 12819325083)) (node (lf 52232909905947) (lf 1098956382188716040) (lf 52232909905947) (lf 52232909905947)) (node (lf 8389566557) (lf 8781559987581718446100) (lf 8389566557) (lf 8389566557))) (node (node (lf 125906229502117) (lf 9150512888952648220702) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105529) (lf 747686058225090572) (lf 2105529) (lf 2105529)) (node (lf 778329) (lf 1107996566926999560) (lf 778329) (lf 778329)) (node (lf 3424553) (lf 9002812838871671652388) (lf 3424553) (lf 3424553)))) (node (node (node (lf 41784394776589) (lf 1144052856904466556) (lf 41784394776589) (lf 41784394776589)) (node (lf 16174686383) (lf 7822347327737772490804) (lf 16174686383) (lf 16174686383)) (node (lf 114912858267791) (lf 1157560354500165658) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210993) (lf 9076464695083194810382) (lf 7584210993) (lf 7584210993))) (node (node (lf 117108257235091) (lf 8855337958876459368472) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957927) (lf 9298122893429356281928) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 1157559258209747018) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310421719) (lf 9224470993237368012814) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 85837127663781805736280084) (lf 9298140883638609985564) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107757) (lf 9372081016405773746266) (lf 8389107757) (lf 8389107757)) (node (lf 122610245001371) (lf 747682203089190920) (lf 122610245001371) (lf 122610245001371)) (node (lf 69826975227999) (lf 7305649328194964455450) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1384489) (lf 7379535391378320605224) (lf 1384489) (lf 1384489)) (node (lf 5839069255) (lf 801729253887852558) (lf 5839069255) (lf 5839069255)) (node (lf 1777873) (lf 5460875833932270125068) (lf 1777873) (lf 1777873)) (node (lf 3522881) (lf 9224317882944665042980) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1171471) (lf 9297870661063897497616) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 9371864823832450269238) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465225) (lf 801732003941990438) (lf 5436465225) (lf 5436465225)) (node (lf 16577880275) (lf 7748371179367729233934) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230220957683957892) (lf 7526983236581629083676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825655849) (lf 9371900864724097204300) (lf 3825655849) (lf 3825655849)) (node (lf 14967038163) (lf 1157560360137310318) (lf 14967038163) (lf 14967038163)) (node (lf 136905775554777) (lf 7748371182666264117268) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 52228882915343) (lf 9150368773764572102686) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341879) (lf 141296639508488) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 1071946878649925640) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 8560181047596826542106) (lf 1056889) (lf 1056889))) (node (node (lf 828759099802173604) (lf 9298113868637915480104) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 128107132035271) (lf 1107974028549603342) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642281) (lf 7453151215494289850380) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539297) (lf 8560199068592405823526) (lf 3539297) (lf 3539297)))) (node (node (node (lf 44531361898509) (lf 9298077826646756917264) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864357) (lf 9150485882748046737466) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 1107976778603741222) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 7453286324582622838798) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117659959279762) (lf 7379481341585722294300) (lf 117659959279762) (lf 117659959279762)) (node (lf 16711622825) (lf 9371909873022863589454) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 945832893064773640) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140467) (lf 7453286327881157722132) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1319071) (lf 7527109338470707314718) (lf 1319071) (lf 1319071)) (node (lf 516145) (lf 111061479538696) (lf 516145) (lf 516145)) (node (lf 6376054863) (lf 1044932977064558600) (lf 6376054863) (lf 6376054863)) (node (lf 3375385) (lf 9076870025646728658970) (lf 3375385) (lf 3375385))) (node (node (lf 12684992677) (lf 7896134299634698403884) (lf 12684992677) (lf 12684992677)) (node (lf 113263389532354) (lf 945844442366623764) (lf 113263389532354) (lf 113263389532354)) (node (lf 1117024664621449384) (lf 7453232280287582666764) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3506557) (lf 8560181060790966075442) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 13020315780) (lf 3441023) (lf 8560235103986494619698) (lf 13020315780)) (node (lf 1433647) (lf 9150666019036560490540) (lf 1433647) (lf 1433647)) (node (lf 6241755211) (lf 1157552657516003348) (lf 6241755211) (lf 6241755211)) (node (lf 8389533741) (lf 9224119711366920847372) (lf 8389533741) (lf 8389533741))) (node (node (lf 82209907429036952849055752) (lf 9372026932528314974224) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 101716973740181) (lf 7896134307331279798330) (lf 101716973740181) (lf 101716973740181)) (node (lf 6040502355) (lf 1157533967831318578) (lf 6040502355) (lf 6040502355)) (node (lf 139104933028021) (lf 9076599803072016171022) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14563877013) (lf 7822230220953321111580) (lf 14563877013) (lf 14563877013)) (node (lf 67624193450035) (lf 9150666037728258162766) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384921) (lf 1125976880843948040) (lf 14564384921) (lf 14564384921)) (node (lf 138005018534075) (lf 9076599806370551054356) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 29140078370853) (lf 8855274911780210950174) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564861) (lf 141303216979976) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 909835981346619400) (lf 8523603999) (lf 8523603999)) (node (lf 3522841) (lf 7453232293481722200100) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4899282953) (lf 981894683016511560) (lf 8560235117180634153034) (lf 4899282953)) (node (lf 8781505959783715618958) (lf 9372026949020989390894) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028331806795) (lf 909815645750247450) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203907735759) (lf 9003056020057410568204) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161436819) (lf 7379472332187444281368) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759956) (lf 9298239979323086733370) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158293) (lf 1157555959406379078) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440148023) (lf 8781596013080202592270) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120409073868947) (lf 7822320292945868685340) (lf 120409073868947) (lf 120409073868947)) (node (lf 138001260109979) (lf 9150666042126304673878) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626072629275) (lf 747678904554258440) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153060609606975708) (lf 8781596016378737475604) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1026919682362613892) (lf 8855419026968287068190) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1630403) (lf 1157552656979132428) (lf 1630403) (lf 1630403)) (node (lf 729121) (lf 1108000964973576200) (lf 729121) (lf 729121)) (node (lf 3424565) (lf 9002902910864219226148) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112710479126669) (lf 7379400270195359711248) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686377) (lf 9371900851529957670964) (lf 16174686377) (lf 16174686377)) (node (lf 122609439694991) (lf 1157522971775352868) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279995991730552880) (lf 7305604285601620901902) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 99516071190661) (lf 8855419023669752184856) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642841255) (lf 9298276015816687157320) (lf 105015642841255) (lf 105015642841255)) (node (lf 65427317907539) (lf 1157552661676752978) (lf 65427317907539) (lf 65427317907539)) (node (lf 1117028513516011702) (lf 7453178241490100633620) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 121506572230805) (lf 9372080982320913285148) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980091067) (lf 17247248392) (lf 16980091067) (lf 16980091067)) (node (lf 138003407790235) (lf 1044919782924828680) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711701987074490430) (lf 7305658335394219212826) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 57727112224777) (lf 8043681228427855724584) (lf 57727112224777) (lf 57727112224777)) (node (lf 113263121064130) (lf 1157533965415399438) (lf 113263121064130) (lf 113263121064130)) (node (lf 9445732885817342951584) (lf 7453124193896525578252) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391829) (lf 8560090982201348735014) (lf 3391829) (lf 3391829)))) (node (node (node (lf 43433863553039) (lf 9297969740255699828752) (lf 43433863553039) (lf 43433863553039)) (node (lf 1089971177462849682) (lf 9298122883533751631926) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7583965201) (lf 1157533967026012198) (lf 7583965201) (lf 7583965201)) (node (lf 9224480056519836713138) (lf 9224110705267177717774) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282224793) (lf 8855148809891132719132) (lf 12282224793) (lf 12282224793)) (node (lf 3825541145) (lf 9371927886321861476428) (lf 3825541145) (lf 3825541145)) (node (lf 14967038151) (lf 1157562559563251828) (lf 14967038151) (lf 14967038151)) (node (lf 9445854497302006923448) (lf 9224110708565712601108) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10671579279) (lf 7822230222052832739358) (lf 10671579279) (lf 10671579279)) (node (lf 12819325103) (lf 88520618311688) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 891803990382395400) (lf 16980353243) (lf 16980353243)) (node (lf 2105585) (lf 7748542322750639390746) (lf 2105585) (lf 2105585))) (node (node (lf 12483674284) (lf 9372026945722454507560) (lf 12483674284) (lf 12483674284)) (node (lf 127557845983430) (lf 725164212334313492) (lf 127557845983430) (lf 127557845983430)) (node (lf 61579698176040) (lf 7305604284502109274124) (lf 61579698176040) (lf 61579698176040)) (node (lf 3375481) (lf 8560235097389424853030) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 90169886736517) (lf 878288798419763216) (lf 7748542346939895201862) (lf 90169886736517)) (node (lf 11879702695) (lf 7822230230848925761582) (lf 11879702695) (lf 11879702695)) (node (lf 663629) (lf 1157559254585868308) (lf 663629) (lf 663629)) (node (lf 8322416684) (lf 7748524300655548481548) (lf 8322416684) (lf 8322416684))) (node (node (lf 7674638256168252850316) (lf 6862891440528599253016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 99517816152213) (lf 8043735281518988918842) (lf 99517816152213) (lf 99517816152213)) (node (lf 120410953375891) (lf 1157540564901183538) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664461525) (lf 8560181040999756775438) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 32437673631771) (lf 8043600157037493141532) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751533025091610) (lf 9372081009808703979598) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711885001) (lf 747675606019325960) (lf 16711885001) (lf 16711885001)) (node (lf 1135045111048782010) (lf 8560181044298291658772) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 99517413531813) (lf 8043681222930297585694) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105535) (lf 137449758998536) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 1098987168514752520) (lf 14967070879) (lf 14967070879)) (node (lf 3473693) (lf 9002758795676143108132) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926082057) (lf 1135020368882270286) (lf 9076897073632771997770) (lf 40134926082057)) (node (lf 3288702993) (lf 7822257255745224917044) (lf 3288702993) (lf 3288702993)) (node (lf 61028197556239) (lf 1044923634571608090) (lf 61028197556239) (lf 61028197556239)) (node (lf 139654084813006) (lf 6567707501054132387854) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 46732801155093) (lf 7379517368183718068248) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 9150503904843137646664) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 1157560357452955718) (lf 134704738771155) (lf 134704738771155)) (node (lf 65978684325942) (lf 8781695092272004923406) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 981886983818403986) (lf 9298077833243826683932) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4094124085) (lf 9372062999808240975958) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439131) (lf 945837291111350280) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609204125884) (lf 8781695095570539806740) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 3691323431) (lf 9150666011339979096094) (lf 3691323431) (lf 3691323431)) (node (lf 5637767240) (lf 725160913396727822) (lf 5637767240) (lf 5637767240)) (node (lf 1827025) (lf 1108013059601661960) (lf 1827025) (lf 1827025)) (node (lf 3359035) (lf 8560199067492894195748) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112711552835717) (lf 6641539514444890226704) (lf 112711552835717) (lf 112711552835717)) (node (lf 3624304691) (lf 9298239976024551850036) (lf 3624304691) (lf 3624304691)) (node (lf 131405532684431) (lf 945846092506480676) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464106941382832) (lf 8781343811501069385742) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 117108525670533) (lf 6198817663272125448220) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968418983) (lf 8855365009061525962828) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748167) (lf 1157562557281550418) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393833) (lf 9002704743684521541652) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 121508719730837) (lf 6862963501421172195358) (lf 121508719730837) (lf 121508719730837)) (node (lf 12684992669) (lf 141300800765985) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029609626) (lf 1125984577425457160) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099734106302) (lf 8781397861293667696666) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 97318121824421) (lf 9150503887250951602216) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436416071) (lf 1157540562485264398) (lf 5436416071) (lf 5436416071)) (node (lf 16242213058) (lf 9002650696090946486284) (lf 16242213058) (lf 16242213058)) (node (lf 3391835) (lf 7748524314949199642662) (lf 3391835) (lf 3391835)))) (node (node (node (lf 95668115996815) (lf 8043618164838932889616) (lf 95668115996815) (lf 95668115996815)) (node (lf 31339638579237) (lf 9298239977124063477814) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448465) (lf 1157540564095877158) (lf 14027448465) (lf 14027448465)) (node (lf 66528305913909) (lf 7748380186566983991310) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429708435) (lf 6862945485923151052828) (lf 14429708435) (lf 14429708435)) (node (lf 12416639145) (lf 9298276018015710412876) (lf 12416639145) (lf 12416639145)) (node (lf 5973401673) (lf 666609712007053320) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979451) (lf 7748380189865518874644) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12819095695) (lf 9297969747952281223198) (lf 12819095695) (lf 12819095695)) (node (lf 12819292319) (lf 91262015512584) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 1071947978161569800) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 9076707896060143026202) (lf 3514795) (lf 3514795))) (node (node (lf 1523886) (lf 9371765739143089799212) (lf 1523886) (lf 1523886)) (node (lf 50033081294923) (lf 747686058761961492) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835899561) (lf 6125057699778824273932) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473785) (lf 8781695105466144456742) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 319503) (lf 878297595452440606) (lf 8560235114981610897478) (lf 319503)) (node (lf 12819226791) (lf 7600959373956556062766) (lf 12819226791) (lf 12819226791)) (node (lf 121509793849485) (lf 738678859909857306) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574799) (lf 9076689873965052117004) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403094675) (lf 6862900447727854010392) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025317) (lf 9150548933142830039098) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929206034056095482002) (lf 1157560356110778418) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513076) (lf 9224263827654508593166) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 49481915793435) (lf 7822257242551085383708) (lf 49481915793435) (lf 49481915793435)) (node (lf 16845873339) (lf 9298239993616737894484) (lf 16845873339) (lf 16845873339)) (node (lf 67626206978123) (lf 945833992576417800) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732084797) (lf 9224263830953043476500) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 125906229469349) (lf 9298077834343338311710) (lf 125906229469349) (lf 125906229469349)) (node (lf 2105533) (lf 1157506477490077708) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 1044946171204288520) (lf 17114587343) (lf 17114587343)) (node (lf 3440927) (lf 7748434241857140441124) (lf 3440927) (lf 3440927)))) (node (node (node (lf 42334217707533) (lf 1144034165206794330) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702701) (lf 8855355988668131672116) (lf 11879702701) (lf 11879702701)) (node (lf 131405666967755) (lf 1098966830100152346) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 8559955861018387841038) (lf 1974385) (lf 1974385))) (node (node (lf 46182978256917) (lf 7600959361861928157208) (lf 46182978256917) (lf 46182978256917)) (node (lf 11437260579666835947558) (lf 9150512912042392404040) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 134704470319253) (lf 1157540566511796298) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204444672215) (lf 9003083042754686468110) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 51129237069845) (lf 8043744272225569259548) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094074909) (lf 9372026973210245202010) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066955) (lf 1107966880112607240) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827243728959) (lf 9224443974938138624020) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 11678318759) (lf 9372080983420424912926) (lf 11678318759) (lf 11678318759)) (node (lf 1630279) (lf 747686058359308302) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 1108019656671526920) (lf 1810641) (lf 1810641)) (node (lf 3440961) (lf 8560235096289913225252) (lf 3440961) (lf 3440961)))) (node (node (node (lf 918828891648401540) (lf 8043492064049366286352) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 100617462112403) (lf 9372080995515052818484) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092566125297806) (lf 1157559255659610148) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662547) (lf 6567779558648170446862) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822122132367603810436) (lf 6715326497336932417564) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16577388711) (lf 8855392030659290234956) (lf 16577388711) (lf 16577388711)) (node (lf 14564384967) (lf 1126027460996972648) (lf 14564384967) (lf 14564384967)) (node (lf 113643749955258445145505848) (lf 6567779561946705330196) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117414157133615890572) (lf 7600842271570151194654) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228341791) (lf 76968028635144) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 909817289648668680) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 7453286331179692605466) (lf 2105473) (lf 2105473))) (node (node (lf 128105521160359) (lf 8043708250025619996712) (lf 128105521160359) (lf 128105521160359)) (node (lf 7047159881) (lf 1098966829294845966) (lf 7047159881) (lf 7047159881)) (node (lf 134155989721252) (lf 6124985642184786214924) (lf 134155989721252) (lf 134155989721252)) (node (lf 3473761) (lf 9076689888258703278118) (lf 3473761) (lf 3473761)))) (node (node (node (lf 113261375897743) (lf 9150485859658302554128) (lf 113261375897743) (lf 113261375897743)) (node (lf 29140480991253) (lf 9372080996614564446262) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 1157555957258895398) (lf 16174948553) (lf 16174948553)) (node (lf 65978550091828) (lf 9076545759876487626766) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 117658348617874) (lf 8043555121041219354652) (lf 117658348617874) (lf 117658348617874)) (node (lf 12416622745) (lf 8855401038958056620110) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 801717702841434120) (lf 8120901717) (lf 8120901717)) (node (lf 69277555056698) (lf 9076545763175022510100) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 270365) (lf 9297978755151535980574) (lf 270365) (lf 270365)) (node (lf 17114325151) (lf 141299189956616) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 891810587452260360) (lf 6376087631) (lf 6376087631)) (node (lf 3457297) (lf 9002956948562189631514) (lf 3457297) (lf 3457297))) (node (node (lf 11068316686594672459788) (lf 8043699245025388494892) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6040436811) (lf 1157533965818052628) (lf 6040436811) (lf 6040436811)) (node (lf 132506789159081) (lf 9002749775282748817420) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391869) (lf 9224443984833743274022) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 2751602697) (lf 1080971123556745246) (lf 9224317901636362715206) (lf 2751602697)) (node (lf 16040583343) (lf 8855364992568851546158) (lf 16040583343) (lf 16040583343)) (node (lf 990906280989769868) (lf 801729254693158938) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69276749652046) (lf 9224281840953506480140) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 1466515) (lf 8855148807692109463576) (lf 1466515) (lf 1466515)) (node (lf 134702859460757) (lf 9150566947541339553850) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241820755) (lf 1157536168196784198) (lf 6241820755) (lf 6241820755)) (node (lf 9298276040562678857908) (lf 9002920913168100835342) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 102814874558611) (lf 9150422815860589019164) (lf 102814874558611) (lf 102814874558611)) (node (lf 16845889723) (lf 9372081013107238862932) (lf 16845889723) (lf 16845889723)) (node (lf 67626341195803) (lf 1107963581577674760) (lf 67626341195803) (lf 67626341195803)) (node (lf 8389566525) (lf 9002920916466635718676) (lf 8389566525) (lf 8389566525))) (node (node (lf 125905692565637) (lf 9298086841542593069086) (lf 125905692565637) (lf 125905692565637)) (node (lf 1450145) (lf 801729253753634828) (lf 1450145) (lf 1450145)) (node (lf 778321) (lf 1126010965704917000) (lf 778321) (lf 778321)) (node (lf 3457321) (lf 7453376408669798318116) (lf 3457321) (lf 3457321)))) (node (node (node (lf 41784394874893) (lf 6198790635077291409424) (lf 41784394874893) (lf 41784394874893)) (node (lf 11879686313) (lf 9298086853637220974644) (lf 11879686313) (lf 11879686313)) (node (lf 122609439695047) (lf 1125984577425514522) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856913489) (lf 9224038647673139658766) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626131) (lf 9298059816646293913624) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639155) (lf 8855419050058031251528) (lf 12416639155) (lf 12416639155)) (node (lf 1098997070630109332) (lf 1107996569813041226) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 135805995245751) (lf 6051225691885624573972) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 85837127663781805736280076) (lf 9371927859933582409756) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 9298276037806919712880) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356763) (lf 801725399422943240) (lf 138003676356763) (lf 138003676356763)) (node (lf 69826975227967) (lf 7453223280784909303834) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 22542605918217) (lf 8043618178033072422952) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839118407) (lf 1157522970298957838) (lf 5839118407) (lf 5839118407)) (node (lf 2105561) (lf 5682236762817187397644) (lf 2105561) (lf 2105561)) (node (lf 3547567) (lf 9224416962136467374116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2080514063) (lf 7379454313390888255504) (lf 2080514063) (lf 2080514063)) (node (lf 133602945163411) (lf 7896134305132256542774) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583965263) (lf 1157522971909570598) (lf 7583965263) (lf 7583965263)) (node (lf 16577880243) (lf 8560027918612425900046) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230220957885309060) (lf 7600770212876601507868) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825655833) (lf 8855401037858544992332) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 1126030759531855982) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238745) (lf 8560027921910960783380) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 52231030431771) (lf 9297942726354516951070) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228243487) (lf 78067540279304) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 1098968476816801800) (lf 6241820701) (lf 6241820701)) (node (lf 1056881) (lf 8781541976481743814682) (lf 1056881) (lf 1056881))) (node (node (lf 8560118009301034123428) (lf 9371909852132142661672) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906183) (lf 1157560353694859278) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129453998121) (lf 7748299120674179547148) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457393) (lf 8781559997477323096102) (lf 3457393) (lf 3457393)))) (node (node (node (lf 26939175854089) (lf 9371864802941729341456) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325524299813) (lf 8043699252721969889338) (lf 64325524299813) (lf 64325524299813)) (node (lf 50033618231379) (lf 1157560355305472038) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576181) (lf 7748434229762512535566) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10330573028833030774804) (lf 8043564128240474112028) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16711622809) (lf 8855419053356566134862) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 1044912086343319560) (lf 8120901657) (lf 8120901657)) (node (lf 139105067032763) (lf 7748434233061047418900) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1319069) (lf 7600896314765679738910) (lf 1319069) (lf 1319069)) (node (lf 1056831) (lf 141300800765960) (lf 1056831) (lf 1056831)) (node (lf 8523604055) (lf 1071954575231434760) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 9224470999834437779482) (lf 3408153) (lf 3408153))) (node (node (lf 11611185293) (lf 8855392013067104190508) (lf 11611185293) (lf 11611185293)) (node (lf 119860459299010) (lf 1157540562887917588) (lf 119860459299010) (lf 119860459299010)) (node (lf 1080992018976014504) (lf 7748380185467472363532) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3539325) (lf 9002902918560800620594) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p36847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24463b080bb116202f452d802b223221a205dd1230175208e050800681771d8453185b90b861d843b18a770ece29c405e8a5b0c0a297421180310eca29d42ed8823073a0e5c30389ef0092013c0288869122244b417482eb05ca26ec4588a2d031e001c05d809f054544ce3b387650ba217ea05ec7610ece29c43b18a77017a4482898c4e101f144be04d91298012001a4bcc04f000d030604e8006817b1d843b28a750ece29c43b18a771046170c2df85b90c0e44a44f7911910d2108c1f58031009e01442ec8911225a298c05e89790cd219b426180c1145902f63b0876514ea208c2df83a3073a13fc45880bd021525e63b1876114ee0cfc2b0876714e2119c11a817b0eca29d43ab83a312f144b63b1876114ee0cfc2b0876714e2119c11a817b0eca29d43ab83a30cd613dc4bcc6d90fd21fac3b4876b0f161dd43ea813f010616a4086815d00ba43c44bc512b8eea1dac3c08100a2531d843b28a75104616fc1d1839d05d60b944588a2d224f042c892c0c720e1447e018804910d205ec88f51238ec2208c2df83a3073a042c06480bd817a001a890c60514b9447e2338086a23b149c65b511b8ff21fda88cc5c307460e840248092a22f19ac27b855d0db21f1e25687c70fd144563b287670bf9444e32b85ce8f0f1dc43c3511180a2442a887c153221b028c003510b8b720e8c1cb8157012e0552884c32304c5441e1cb838f20a20caa87ec66121f944163318327014609aa881ccb30852338282bc5d50cb2415a880c40b07e943fe2e185bf07d543f63b187610e12151482850fb89c243d287cc0a5000d43de140818ca1b308fc0c790d8a1eb0e9c1e550f388e20f8a878c38f0b6205c208fc11f000d43be2d4874310021f42876c34b02fe02fc0908152a1cb05fc2b490e4a1d7436c2a550e98ba6069a873c6550b9d43962c585c6a1c7142425e46518ece11dc32850e18ece19425f6cbed17d60e9286fc7b50709437631c8622a1b7124424986610a9d43660dd81dca18f431c1c250d7831e078a86ac6530d89434e1d38006a1a3197c13450cf8b9a001a866c7710fb9432e3b587eaa19316a43c587f90fa51f660bf857300a205523e3c7f90f8d1dbe3b787d90b51431e3d9880190062002862cfbd0a463ed2861c5f90dd11e9e3f687a6a183196c2e750bf831e0d2415250bd869208fc1d250bb8ae21cba85cc29503a2069a85bc6630b9d42d61d484008f5f200c3d750b3864a07ba1e2c3a707891d1e3ac8746a1631d6c2b0838502821ed4857c7f90f1542b63af8647070a1f7c3f087b8a15707fc02950a98baa173a853c099000d429640187ca8f87200c3e150a3854206a2850c5b90b62029c051854c9387170c1d183a10092023a4e0c7670eca270c4de85db1381413e32e904ea10f10941fb5051a0a2419e3b18761210d414682887670eca1d8c3b090670cb61c2482786310d8614542628221090e427e00b8bcea0cf41440d587670ec61d841ce838f05b2419c2e4862f0c621c2411085b1071e0e8c0b890510b72428484f854aa143170c2d885410142114c27080fca0cf41443b3876120ce18ba84dc42b07ed419e83390510ece1d8c3b0909b0e1a0c04318822120be005c5ef509ba0a2426c224909f8882418284ec6550d29426e2dc85b1212e152a84cc00d000d29b63b387650bbe178453650978756425633085cea1231d9c3b0862ea0cf41443b387610c62088400b8bbea0a31d8c3b090510e1a1c242e485cd0caa196c330866320ce325464b8c8f094612142418c21098a13241ff8c8708060ebc1e683c8a0cf16e42df84b9072e0c041d1909120be416c608809504a241741368c5920ce00340aa909383fe06a2848cce5056a423e1298c949843322c2918c20a11b094c64b508b8c0e27ba835c0fb01fa025408550518ec61d8428a905120d642342e4870b064a1724647908b0ba217546488c4703821d943b1818b090a09b424c8698a11b41ac2dc85b120a2152c1d485150b9e1954331908b991e41d464a508988060ed2843c663064a1c2a060c0c1000d421609a811681a7034c8385083898a121a840c4c9090d41fe0069070a0fb19b4128506f8ce21212835d05120de195432d870720d6004c5c150798ece1d943b08a7514da185c530506b8b7216c42a5851520d633940d5838f07520e840f78227090e13142648cab08860f2a835d079035609241c7839d05b241aa83dc4a3076941ae28a87650ec6093c8358484a0f3145415a907799ca41d62518484a0e30254003506fa0a214543b287630ec21c2c1808253055e0ad43628ccd0eca1d8c128848504da126434c84a319c9414628a81ab0ec61d841ce838f075619842a0870b06020c9482782d920de414483890738036327a838c3f720be33742148caea0df322c836c51520a941ae337867114e541a60578c0ea0cf003406e50658b7e16e400684c2a0c704d405b5061802e006c5e3505f856a094a82ec27904a1416e13d8250a0b31a9c58650578eca1d8c1488696a0ab10241fa50538eca1d8426f86c2a0a316fc1d1839d0142138424980f9000e0324085504f8eca1d84826c4e30d85412e0de81b0a093027c0035047826a00fa822cc351976148c664504389c2125a820c6090c162cd281fc7670ec2086c318503d88520fda81dc3a1073a06cc0ef50398b8616fc81bc3c307c1) (ReplayFast.packedGroup 6 0x242c334809f0eca2d0417584ff02f21d5c1d0839d071e45bc3b4877f0f6a1fa408086d90daa176435081e105b2279c05d81c922ad45be3b187610ece2d0c1cb916b1076001c04e85b9074602540a98943067e158405c88cb121619a4050817900621d5c2d8878b0fee04fc39081110dd6153459b40d181a2032a485c7630ec21d9c5a18765168216fc2dc83a3073a0e5c04a809f0142027415384bd02a6294458c890b0cda303a8b6c39d072e0a9404c82aca2d71d843b380b911961d8c5a18765168216fc2dc83a1073a0e5c005800903ba2b9c87f85fd0ba2274e26182ad0f5b2c644e98a5081cb1d9c3b0863081c705e4081808701c31e043f68774817345ac3b387610ec62d0c3b28b410eae038405c80e501c6027c04e89b312862cac05d86c909e21a9c170835b187a325c087907d15521b5488387f305761dc43d6516ba2ca1d9c3b091699076001a8b3c8030f5545962df83a3073a002408540b98b720e8c1cb80b9013a054a8b1c177022215ec864d0c9027d45863f8915f8fb61e1286cc5df21b145763b38761044a18c28adcca5197210a46685159812e001a8abc35b0709455616b86c4a2a70cfc0a0513f8136124a4e5c7670ec2272c2ed913e93971d9c3b089cb1589435e1d0839d21ad45468a787d08eef1e043f687d48edb1db43bb514f90061e4a8a6c4e10925452e1858252a28b13142414aed8eca1d8457651338baa1a5a578c7650ec20e741c782d90ca62bb627486c2877b0ef41d940c78196031c89987c10b7e170c1f18af08f831f041ec8aeca26716fc2e183e322652bc63b387630ec22b2c3028ac4818f1d9c3b283a7018e17442fd83cd228903463b387630ec203445788b42a28b032c8a282a1228645261d08397228f08140688b46a28b1d943b1912d0d31450e0049070a25b12641d940c7874e032c89680952286031c00351438eca1d8c34c91418192001a89fc5e113cd44f62ea81a6a27742640f1512d874e0e841ce912d20fe078a896c5c30b7e0fac3b287630ec22b9c3028b4515962334415c9ed0bb620aa891c4091981272e2ee89caa1b300b45c250698eca1d8c3b08b450d4e2cc25a3c7630ec21d9c5a183a1072e0814578c609141503463b3876101a12bb61e98ca495cf1d9c3b286030ec22d0446589e7158a1784415c02f17090346302860b1411032e3b0882b0196001c04a80d095671d9c3b289fb8b8616fc461c3e30bf5034657388c30ba21d9c3b285fd019603443b0876715da1d8c579860713f620ac0038ae7118617441cb83a1226e1d942e185b907460e74559865901461a5c0a9825700aa02440ee821921b12ace57388c30ba2034453ac397073a0a8c8904a3b872e0e3c0d9809d065607ba461c8c30ec2032c415904893a719b4834493185ae1b22461c7650ec22bc43b18af301a20e741cb82a5147619b462b8c9504ee303c065882b20e121fe2e885fc819703443b0876315e61d9c57683a1072e29d44988ae70bb203443b2876115e21d8c579876715da1d5c2df83a3073a00c400480cb168e042c30388c313f613fc17580430db221fc3f9823508ce021c3bdc7710ef524c63b0876315e61d9c576913722461d943b08af107460e742df91370012042c4618ae7225a274c3b18af30ece2bb40158ab30be2181c4fd804b126244ec51d91210cda02ac607513b872e03443b0882b073a0a8c15691398cb2173a89bc3a101a21d843b18af30ece2bb41cb8a74a25b03443b0876315e61d9c57683a1072e44b453ac20514e944b63b0876315e61d9c57685bf07460e74004810b118600a4891c87f008629d2573c0d10eca1d84578876715da0e841cb8ae7040a44b44e985dd224643fc0218ab3170a00b443f51238ec2448c4158006a26b06fc6395123813e02543b2876115e21d9c576912d13a6177464880d118a60e741cb8c070546448a896c0d122570e841ce81e2a24709dc51d51218eca1d8c2df85b90d2e1a6432b84baa23f029c0034b7b8182054a068cb7b01a1422e31c8c0a96f71d943b08af10ece2bb42ed8ab30bb243fa573c7610ece2bb43b18a7515e52b762e183a30742024a542c70b14b70ca482840d181a2174c3b287670bfa1d8452d8a3b0ec62bcc3b38aed031e29d630389fa94e3174c3b3876503a617f252dc76501a2174c3b38a5b0bf60f3413687630eca1a64531c499075d297615a80ba94b71d943b08af10ec62bcc33680d10ba61d9c2fe81d3145b2e240098c7a81a31d943b08af10ec62bcc3b38aed0c0e27ec06885d5033a334c3368a3a81a31d843b18af30eca2bc40688cd30cda1c543358cd9145a1984331865b198e324466a824f0d4e120a516c7630ec21c2c180832504a23242068c7630eca0344340869481a31d8c3b280d10d321a0624c83b481a3195c66387610542301c34084a515b9032e3b2876115e21d8c579839d072e19a4336866b14762b7415680a901a2032c49888c302ee158419f814109fe0bac08189ef8f161fe43bf47df8eda1f7a488ca850de22b9a3e0cb7b07a22e1234fc7e10f811a6634f85c90d31242e05780ad121522c6005800690d30e841ce81e081771d9c3b1876114ee29c484587610ece29c43b18a770176448205ec0a9098502ee3b0876514ea02ec45882eb02f202f452d84fb0ece29c448889bb009221a411a912b223d26ee2e185b90845)) (q (ReplayFast.packedGroup 6 0x242c3b5494380fe1d8c3b08605128d242e59e81131555232e1d083970baa0812443c7630ec2195438547e98b7216c42a686570fd207b241dc3a70b9d1fd65d38c31026a301a3f4c3a70f6b42a4159479b874e110c2004793874e028432b90428ee31dc43cd478b8226043c4d6477f8c7201fa159c3a1072e081205ccc7319aa0ad4648407f856603442dc80b9072e0e8c3b0876700fe250c0ab910b10760e843b9d09904091dae614840d17351da624484ba80ff01fc159c0b9137501fe03f80b907420e5c8a380ca83930274195408f813a153203fc7670ec201fc3b482b31632170c3c585bf03921dac04783ea8ed71d843b383a3073a16fc054810b119602ac52885c3074202e40498887158a2b9c3b5818f006628220e4c7610ece170c1d083a30172024c4438763168615840bb85b903910ace3b087670b860e841d180b90126221c3c58763168615840bb85b9056607260e4915285671d9c3b085bf07460e7405480ad05651dae3b087670b860e841d180b90126221c3b18b43067e15840bb85bf073a05045ae80a900560ace08588ca811f29c43b087670b860e841d180b90126221c03f87690f161d8c5a1833f0ac216fc2dc83e3011e072601a8423226d023e0bb85bf0b720e8c1ce81410152042c25d84c30142138482b8af101f101fe3b0876702ee02e43b28b410eae170c2df85b907460e843bf87e900fe232c27f82eb020203fc05480ad01262c64443802b158a0fac26186690bb21b6203fc7610ece01fc528883b224a16fc1d1839d021501fe3da87950efe1d8c3b0876716860cfc0bb80b90eca2d043ab85c307460e8417281c911960acc2ce84f1165603a407589b301760d6c1c2816500ba023c443807f0ece1d841be807b02ca03a44d9407f8ec21d9c3b28b41056613c4595859d0efe072446582e50f6a1e543b18b43067e05dc05c875701d203ac4d980bb06b60e140b2807f16b90ace3b087650ece2d041728763168619b43ab87e90db21dfc0e488cb0b7e0e8c1ce810b0bb21d843b28767168220ec1d0839d012a43fc89d89ca83930b940bb84ff015603fa05cc7630ec21d9c5a18765168200c405c88cb02f213fc17581c914a2242c3b587610ece0acc4d980b9119605e441d85b907460e5c4f38153021a047c513800715521fd409083570ee62cdc3c9857b02c1289e3b187610ece2d0c3b28b410392294433683390ed620ec3ab811f000e2aa40908b370ab21bc4390487f82f2158405591528fc330c43678c3c83ef1d943b082cf0cbe1b120e4c1c9013e1d843b3876b22d107260e487670eca0e741cb81f7144e29c443f82a48f3f1f843cf50d581e243d2513c1f721fe02e457341f783ee279e3b587610ece20ec83841f78ed61d843b382b3039202e42e185b907460e841ce8397054606140c78a0903ee06ec07a809d02a6014c10c80908f471d943b090d48453195c34a41f78ec61d843b38b43067a0acc4d981c90eca2d0405c88cb05d605e401887570366289c1af8229070a1ed43b487a303ed274e07880068fd71fb43c0476b8ec21d9c05c88cb07420e741cb800b0012274c8ab81e30ba2448415187610eca1d9c5a080b91196002c00489d30cd20bac27f875707420e748ab81e30bb21b643f5876b0f6e1f9c3b987ab0ba2448415989b3039206ac124916f01760d6c15b49d38ec61d843b38b430eca2d042df85b9073a0e5c4e942b38ece1d8441d82b3013e001c00487610ece20ec159809f000e002c05c88cb0ec62d0c3b28b410b7e16e41ce839713a6279c159865920ae19a43b087650ece2d0405c88cb05d613fc3b187570b7e16e41d0839d0002455c0f185d90ba21b6434a8ab30fd612ec3b587b7226245be0e487610eca1d9c5a080b911960bac0bc876316861d5c12a81b31552289c19a8355070a08ac1148887008628228abc0b90ece1d94573887f21fd279e159865920ae02e43b2876307420e744f38696856702e43b387610ec62d0c41d876516820e841ce8397056603b4003800b00120a8c528866d0fee44844f3c5d121fe078c57347f798ae303c13b8c948f5b00248ac42b38ec21d9c05c88cb10761d9405d82b30d421b14329865d0f5a002400380970fed1eb63b187610ece2d0c3b28b410b7e16e41ce8397054e12f43d642b381761d843b28767168202e446582eb09fe05e40188763168620ec2dc83a3073a0e5c4f38007001600241518a510566054c485c9430ac202ac8a989ef01fd0ace3b187610ece2d0c1cb883b13ce001c004839d00160a8c528833912161d945a080b911960bac27f81790eae170c1d183a102ce0244443915701fe2fd45d88b690f020acc03f876b22d71edc1c251578ece1d8441d89e7000e0e5c004839d00160a8c52880b9119602ac4a1804b009a03424f3c7610eca1d9c5a089e70d4e03bc59549e7813a1fda485cc970ece1d841ce8397001600241518c59182209dc52847f7839206ac3b087650ece2d0405c88cb05d613fc3b18b430eae16e41d18397071e025448581530cd2250c36a8561067e1f9c3f487730ed21eac3fb82bb0e420d4c375832b155107263b3876110761d945a0916b000e027c04e81c9136603b407780bb16561b243538c3d18fe325c828910719d60c2c55441c98ec61d843b38b43072e45ac41d8007013a16e41d1809502a6250c19f80b91196) (q (ReplayFast.packedGroup 6 0xe5c60782b7163e19bc52b809f054d0ade01785bf0b72028425e4139843207ba073cb1f015a251a026c7630ec20e8c2e183a1119600bc0738bd90ef2208c09c809b009a1fa424c877901ce00bc5ec88230ec61d840648b65119a00ac1d9404d805e039c5ec8779104604e404d804d0ec61d843b28b45107a0e741cb8b1f0cde295c1528665229904e6073802f17b21d8c3b085bf0b722cac5e740e78ef21d8c3b0883d0eca0e8c2e185b107420e3c048888b16ba04e415b817101d2039c53b86c920d22e2c03c87ad17590ade3bc804d16ba0e8c04a87610ec6170c1d08091111620f42dc838f136e018c0328a2b161e0adc113844108322bcc8948b46856f1d8c3b089b7105601342e183a107462b2c048888b00ca2c3c1e1877916ba0e7409c809501fa018c515802f107a0e5c16681b3054a445452b85c922821de45ae83a3012a1d843b185c307420244445802f0eca2d1441e8b1f227e19bc59b807922522eaa09cc779073a0e843b08763119a170c1d180911116132c59b802913da07740d5802f072e16e42df84b9127e0a94124916d00f21d945a284ff05d62d74054817b0b620e3c16680ff14ee03d43be878102e2200c3f6810d0f561e3415b837906a604e4555811b128d132e3b187610eca2d1446684ff05d61de40268acb16ba02a403f85c307420e8c048888b08ce08d40bd85d9076e1d5c2d8838f08fa026c27090fb01fe2cc407b877d0f0a05c440187db0f961f8c26586470aea185459e854308ad24fe3b0876314ae23343bc8acb16ba02a42ec8765168a1d5c58f866f127d2d7601787630ec20e8c2df85b9073a0e5c156810b1046130c52b88cd181e02bc58f4acb8ec61d843b28b4500fe2b2c2ee89ed0ef244aa565c7790ec61d841d0839d18a62e140f18acb226a27b2565c77915960e841ce82cd03c606e2565c02f19a6314c3b18761073a0e5c1528c9104f2295a415c82b009a1d8c3b0883d0792138459b482b8ec61d84565804d005e20f41d185c30b7e16e41d08091111601e441583c909c212e458f8a091756128c5d247798ec61d8441e907f0ef12d065ec8bd10d9e2f7a59bc02f17121d8c3b085bf0b722e0c595c4b909462c7a578c0310ec61d8441e85c30b722bc42118947006a2bca58cc2e903991de63b187610746170c1d08779119702444454779805e1d8c3b08765168a20f42df85b9073a0e5c465800b0ef2303c2618b1f094619bc5ff8b2b14ad279e32e90528ef31d8c3b0882b15960e8c1ce85bf0216233401785b916321de2415c7610ec60e8c1ce85bf02162334017802b171220ac5b448cb8ec21d8c1d1839d0b7e042c466802f0b720e5c0ab8a0b0ef3251c0568778809b00bc3b18761107a0e8c2e185bf0b720e841ce83970122222c02688cb13ce042c0ab88cd128e282c05680ab163e295c25e8b2ba23e0a9a4f3c9e711970134465800d0b861d8c3b085b908462d1c57948cb809a1d843b185c307420e8c048888b0b720e5c0ab88cb128d282e5cb8b6900f22ec2026c7630ec220f48a187630ec201344a385c307420e8c048888b11971d843b183a3073a16fc08588cd005e170c2dc83e309862b2c58f802b015a2da2026c7630ec220f45958007009a012c4658a0a9657025400087610ec60e8c41e85b9072e2dea58cc02f0ec61d8441e83a30b7e16e41ce83970152042c0a988cd000e029405190e3054e2c7c0578a5695e3442c00348cb8ec21d8c579860900fd20ae01787630ec216fc2dc84ab0ef1208e01787630ec21d945a285bf0b720e741cb82ad0986295c3378b1e8fd31d8c58c477989862c7a0cac7db0ef1031e11a8467010500be01785d90fd2031c33487630ec21d945a287570746170c2df85b907420e741cb810b119a065449f912107c60acc88a88230002002c15181dd0cb20b3434a80f909c212ea411c7610ec6233441e83a30b7e16e41cb80c102a6251c0568b1f104612ea0cac765005e1fa43b385fa805f1d843b1882b14ae031c3b28b45107a01fc1d185c30b7e0e841ce810b07d6233456585db11962e1401789ed03c602840ca800695cf063c15148cb8ec61d842df85b909762b9c58f482b8fd209b406391208fd31d8c3b0883d0baa174457887e91056208a3f4c8cb0fd120ae3b187610eca2d1403f83a1073a43fc8b28acb119a078c4154b198ec220f40034af18ba2031c3b187610eca2d1403f85c30b7e16e425d8b1f15ce176c1f58aca95cf301c2528cc6958b450c4dd40c79412031a554c097065529463298a278ba2173a504c00913cf1d8c3b0883d20e126ce2ea90a29287086403b40c79376031a159c2b30fd11dce27080f68ed7025c84c42b38ed60e9c1d083970566025c3b9493f82f20bac27f80ff22c21b62491c7fd0f231f6c3c848ed8ca6173a159c8cb0ed60e9c15980c10f6b066c890479b82ce089a3b5c3a7072e0e3c3b5879b065619643da87e9937603423cdc9bb0caa0e9c3da80d08ed716e41cb83a302aa0e9c3b18761110e1fa43b5879b0f16310c4a18947127e1bc4491478b8f1624fc491811511d91e6e2e185b9074643c43cd841a92870e9c44387e90ed607bc0f6807f0ec2170c2dc83a307420e5c1c7841f040a42d43cd844121e2089c538890b0f171e2c4c681111545242e61a863918611dae2dc83970746055403f87630ec2032c1ff89430c0a) (ReplayFast.packedGroup 6 0xe7416c85bf0b6213ac1d09184904f06ac8288826906700141d489db0b7216c41d0838f20ce152441383230f3704c43cd81ee904f16e42d883a90a921d844138ca7195e32cc3999043106d209e2dc85b1075215242e184510b7e13ac5129043104e20b41dc8832967716fc2d884eb13b606ac1d0839d071e45f459d82d9230607bc8c2cb25044d460e0d589db20a22b2259dc5cf13b61d943b085b90b62419c32c8b3b22fa16fc2d884eb0356276c1d0838f014607bc113918182ce04a407b80c3000d055e0518156a2fb45f48bfc1ab13b6441c1948ac980362b228bec5cf13b61d943b085b90b62419c19186591677153400d8ca7195e32946598c25194232ac39986cf0a4a2cea8bdc3a922e945e600c8bb8a2ef1d8c3b08329228e1c328bac5cf156f174c55b51738eca1d8c2dc85b120a2441c2a6801b1966321c6128cab194245c61858525153e41f4550516f8a2a121a8a6d04f18be31bc60e8c730eca170c2df85b90b620e5c1c7832b19061534185852515ea2a7c2ed83e114f12ade3b387650b8616fc1d0839d03ba2ada892d14d17bd416632f8b0785a21b1255bc3e30c05276e81f87610ece18c411089db002e44924d0c191000d220e4d08063110529863b2876114c2416405d4a618d461aa45304ab58746170c1d0809094fb18e4653487794f6272c3b2876310ee29f42ee86ef1391264636786ae90ef26440328876938b1d9c4e28ab70bc2177455a4ab78ece1d9458385df156d45a62a18400a2c3170c2dc915783fe108a8a8c7630ec2288e2a087088193001c06480f694431d943b08a230d4628828a6c01718fd45261d185b1071e02740b851478a8e414257dc66d0fed2a1e3b387650ec61d845438af715fa2be457d89d50bba1bbc66c4a5f94be2bf2874d0e919b945062e185bf07c144d650e913519c127163b38765138944ee02e838f0742089c2d885c308b216fc2758ac914ce10c450e51378a8e1c2253ec76514fa270288accb3222a33aa895d12b18fd27f63b3876315ee2bec30389fca23f329466a84c9198d278e3b289e2a1c7447c8718ca693c727844e3c9e30bb6271a89ac7630ec216e42d88afd15f62a6c377854d06462a1a898c3a30b7e0e7408580f6a257319c2648c6ea24b0064633511f885e10c464f511d8e2a32aa88ac4c9199d443e2d885c300ba11646708ca7197643a42158a9aa1d3329c2648cc8a1c710ac65d50a399ba329c8408cc8a0e7059c834c0f7166e01ba829c0430409410e821911d1859410e292852118512ec65958be495eb1d9c3b1807f166a1bbc54e4acb8e2a1be254dc7630ec22bec57e86ed15e92a663b18761159629dc54d86ed15312e9e2918af4972f1ccc37d4b858c0a032a5bdc3cd037a180a5b4c52707ed2b2e3b1876115962a4a5aec30104a52d1e8a58c24966f459456e40c3a2ca0e8c2dc839701852cc6292848693c31d9c3b28abf166617844f04a7d8bba29f2533c38f073a0b643b18ce118ee33746498cc9056a132405d8a67164f1bb42434af382161dac0ee4ac9871e0e7416c8ca7196632bc6338a5d190d2a9630c8b06943b1d9c3b08af31439297e52f86a515f129963b38765164e1a945324a8b89761a5253dc9cb0ece1d944f586ef13822a942f08a7a93d71d9c3b287631515272e3b2876100fe272c4f585df15912cae1c7839d05b22f545dc8bdf177e29763998a5c964b02740b380fc93bf1d943b0807f165e17744ef4b23813a055e0b381308187030c0ab4b1f8d4a094a587c2af04a5276e8308bb893b3006c63b49c593b2276c2ed89c493d71d943b089cb13d5287e3998624942f1d9c3b28a21143e176c50b4af395fa186457b4af182ce01da05cc39d071e0b6405c80ba95972c8c3778b24951b1aa437d4a8b967e27942f08ac294ef1bcc378802e94af28ac58286ef160528ae3b1876115122a343768a8a944b006c6414a09803632ca4fad07318d527b61e883b0927f27c43778a04919b30d42938ce09197005c635483d80ca019c4ac461b80fe186c512482b8a4e0fd2411cae515c6181c4fb47e981961d9c3b18acf0f97185c4fa860715a519f60bb80ad05ce040a1f3c67d0d1e173a067c0cf069e1e021f2c3e50b7a0f9a3d5c4710aca171a323c75f0c8d1e163b182f90d0e1b923c0c17f02ad037e32f80a7092d036606f800101b11de62d4915102c91dde0bb8333022604f215bc00d21d1039e13c82811df5034632b83ab013612dc24a404d85d613fc2d4877701fd00be01787630ec21d945a283a30b8616fc2dc83a1072e0adc049888b02f6034446682eb09fe01343f6878101fe02a4261815701cd03462e185bf0ec21d8c1d083a3056e024c445802f0eca2d1441e85b9073a042c892809514ae001c06180c9128e2c7c3378bab006a108c579404d8ec21d8c2e183a107460adc049888b00fe119c11a817b009a01742dc8775010a031c01489ed08462bcc068914903222bc215bca090ec61d843bc883d0f0a251c15b80068f0b00bc1ce83970ec21d8c2df85b909862c7c3b28b450f0a19bc52b82a707461de441e910e8f0b1d843b183a3073a16fc08588cd005e16e42618b1f0ef220f41cb8c0f015a2dec4a34779801600245ae44cb8cb61c2a15bc02f0ec61d8441e85bf0b720e741cb84c3163e0adc0588a5720920a9a15bc02f0ec61d843b28b45073a)))) (q (q (ReplayFast.packedGroup 6 0x33ac66c911511062be450e8af70bba06cc4ea4a218b86276c2d884510ec61d841d185b90742086455e807700e641cc076854b150e1c240f585cd14412a1e2e185b108a233148818ba681a7209c43b8a5f20ce034c43b906719d6426c4138a5f0b86276c2d884510b7e13ac8788a7b222a44d45d3888303660c8c5434ba78b6216e42a585bf09d633146679115174e310a878c5bf0b6213ac2e189db08a208648598cc5222a440c89a509b904e21dc52f89db0ec61d846708cbb14c20eac33085cf0e121454874909b17a943a61d0839d043207ac0db90a38326078a530c9db20ae170c4ed85b108a241cc82290a294bf170c4ed85b108a21d8c3b085bf073a0e3c63b8c7f18d6320c214906705b2220c275866113871c24466c51507ed220e53087650ec2297a43bc9db0b8616c41d08397071e1bac44183ab10ee23344e190e921ae0cac0f781ed043211641fe80a122c227064e08006a1d321dc4e18883075630d61d0839d0cca029c2e782cd161b001c0dc819903c52ae63b2876100fe2c342ed8ab89387209c639877f18fd233643b88830756209c4ed85c30b6211444e18c35119a2bf610c8abd00ee03b457e4c35986a209c43b85c313b616c422889c30dd60e5c1c7832b20e6233653d88cd219f00645e848cda1d21d943b085c30b7e233261ac827110621dc2e189db0b6211444e186eb01a7199405380d294f7438c2148bca93871d943b085c30b7e31cc63f8c6b0e6610a4466c07f161a176c1f08ab890ef220c1d586eb104e276c2e185b107420e5c1c78c77219e233486b832b03de07b410c845908020ff443b848d091e173c003819f1383013c1024877904e276c63b888319a2433c46686eb072e0e3c86b832b03de08640f683ab0b62170c22c83fd13860e8c0b88bd5192630d418580a101fa06cc8a089c114f627142ef8876a1af0eac4ed85c30b620e841ce80a522d2116410c81eb036e2a8e003819103c523364ed8c9319ba1bac3b287610b7216c41cb838f1976435c2a7832b186a23341858aa3163e2a7a86bc9db0b8616c4228907320ad433e4ed882718ee415c590c2cd1579034e0698b2e95fb0e8c2e183a1043201cc0f38a21800e277e021809281a7029c33283ab074616fc2dc85b1073a0e3c191854f092a0b3455e826702e2034c08580f491072c844ef89db0b8616c486b8afd223e220c0f7821908b2450454d87330992272c5e781b308622982441c9df1642435c57e911f219e0ea42df85b109d61bac4ed85c3072e0e3c1959069013a11642008ab52282049407e8a9b0ec21ccc26489cb179e06cc218888314412bf64ef8b2121ae433c2df85b109d6276c2e190f103de086422c90e90ec201fc57e84310c722f42878c3a90b7e16c427586eb13b6170c1cb838f06020cac83484590802145437d90e98e662a6a834c219157a06dc51d816720d2001a86bc82718fe1ccc05c50cf9642277c2df85b109d61bac41389db0b8616e41cb838f08a215246528a99223e28ac195907315361dfe399877e953700645ef4a998b86276c2d884510dd60e5c1c78a9b1532438c214832b179641ce10c8af0994b16e42d886eb0a9216fc275912b18d610a454d4b2193be16fc2d884eb0dd6209c4ed8c77199243a45908ca503de086482bc01917a932961d489db0b8616c41cb838f0656121c04e8515000e42d422c821920e52c866648cbb1577148424349df8b7e16c427583a3073a2aec4ef8a8507522c84166809f01f2449c1334b2f859a09aa590cabb13be2a141d485b10dd6276c2e18b2103de07b410c84590802428416681b921ae098a590c9db0b8616e42d8832304ba153485a8459157b08640dd4a858b7e16c427586eb074616e42a482cd013e06ec07e80f9043243c4191812f04d6030c86749df8b7e16c4275882707420e746398c7f22561ccc54289df0d9e077c82b8c7a957716fc2d884eb13b61d9c3b185c319a243a41f083d1157a2aec30283b0952f0ea42e74a858dd61d943b187610b7216c45968b2f0dde1bb454b8b2114af0c8c2a648278ec61d8441385c914ae006c5428cb294fb45dc8284a57904e17243b287610036295c36286c3055e131453e8c87209e3284583c25314ee121a53ec765104e17243b0801b160e295e4ed86eb106528264ed89d8904f209c52b83a914fa173c32d8a0894fb209c52b83a90b9e194c8be89db00363294655918907fa100c53e87150c1946264ed8ca7084a461c0f7820714fa188a8c3cc870602441c128905d04f64616625876b17ed2cde0038071166e460e07a86bf01ed295e52b8827003632cc828917f8652132a3cdc3a1071e02743cd44cb8ec61d842654a578036327c413904f1942148465289db0b7216c4375854914ae29f457a4a578036327c413904f194214844ed8ca50b7216c437585490ece0c0453e8acb106a23b46554a2b8b7216c437585490b86276c228883121c610a46458bcb164616e42d886eb0a921d848218c2915ea0c2c30b8aa2906328ac53b8a56905f1d8c3b0882d105e1bb4418517d904e41663b2876120b12b2638a8cd294af1d8c3b08a56817301fc31c80b8904f276c0d5882721fa0eac2e7866515912cee64982b519b920ce6538caf194a32cc53e873300fd209e4ed81ab0b8616fc59d83e11066209c8be85bf0b860f840d5883322fe07ba8bec1ab071e) (ReplayFast.packedGroup 6 0x2c1410c861a82af030c3b387650ec2055c24782d70d8a17244fd45cd972600445f2448f944a123c1d489db0b8616c42e6845907fa030c3b387650b7e45ec2e490f30bf5173624783a902ae030c3b38765074616fc1d0839d0b9a02740b391750b92460c57985fc904f0e8c2e183a103d6277c03745cd82ae416424780c3075229443b287630b7216c41cb838f0a9a0cac00d8c6f18be31ec8b88c1c891f28944ed838f0742123c11385b90b6215242e1845102ae416406187670eca0e741cb89d903de29ec195882f013a17340f585c90bfa26840ee448f944a055c82c85c313b616c422880c30ece1d942df8397071e2764515832b091e17342e588c28b9b45d4061448f82ce02742e68b3682af276c2e185bf0b7216c4275815708b2209c4e0848f075221a61fe84010a9a170c2dc809d000e108c027916503da049407b448f9886276c4348a7b0b7216c42a485c308b216fc2758397071e2a64418882f091e0c04195809d000e2204157908d0b8616e4399802f00fe181420c80ca91032ad444180f9199a2f7c8b2852117162eb403c88809383030c4138a710b62170c4ed815708b216e41d0839713aa0ea41fe84010a9a428419189c103d927562d885c313b611642df84eb10d22a1453d8ceb059a220a434c5b90b6215242df84eb19ba443c5ea482793b6055c4138bb110d244ea413c15713b60e3c1d082270b62170c22c85b9104e0ea42008a5703dd209e0ab89db071e0e8411385b10b8611642df84eb104e338488a8a7b1439209e4138a0882af16fc2d884eb02ae0ea44198931957a0b345864869803644aa419c0c30ece1d944198ab70bf520ce2e185bf07c5055e4ed85c30b620e5c1c7845102ae2af409c82cd20e60caa0abc5b90b6215242e189db08a216fc275815714ce28941c7839d05b2329441984291982297464548338b7e16c42758831164a441a0abc5b90b6215244ed8a09104e2a1c1918156904f16c42e189db08a2006c652448f9982132465b40c38eca1d8c3b080c313aa20cc8338661190e1c2c180848f161e1b12247c9db0186275441987610ec61984384854120ce321c2e185b108a21c2c18083ab0b9e209c6338caf16822f1c12988cd055e123c50b483393b6030c65989d50756209c63387650ec2170c2d8893108b22f1c41981f70cba321c36282af10d245a45a3486990d2327a498c9d5104e030c63388330cba24c24eac8270186319c3b2876115fa275432d915493ab2bf40618a23178e16c42e189db08b232844ea8c87074616fc1c78caf09d623341d484010a2a151c6128171090a045c1808887094632aa08bc25304a2045c15780b101fa02545fb48cd8ec61d8464f90e311060abc1298301119a1c3257ec0c314462f1c2d885c313b6116465089d5190e1d943b085b9196620cc57e83a9080214542a68487090a131436186c90ca60abc655824f094e09e48c24afd993e438c57cc52107ed20ce06189db1065288e41380c318ce2af415789d5190e2d7409c49d58186276c4138c6720ce07dc41940d3996632843b085b90b62327c2a490e30a422c12061c7650ec2034c061865d209924c61d58af890d3438c1298a7707ed030e06988270eca1d8c3b080c30cb61c2436286c30a2a131416b848718dd030e06987650ec2030c43489d51262131416b86c50376173486785b10b86276c22c8a230802145400c8487179d2a8e00c8bbe9447081c4ed8a7b21b924c643480d30eca1d8449849d593b6030c82b48698186209c8bc40c381a621dc43483a901a64164413914d1906317c6378167013a001c4ea84c513ae460c061916f0255275e3b287610d8a0abc58349d5813a1d943b086c9230227161578b5c90d3034c434887785ae2af2434c5b90b6215242e189db08a2209c3b3876518ee31cc6418c6f18d614842148aff1602177443489d681a71d8c3b080d3138a21dc3308a2290ef27144ea80d310ee209c1cb838f1906435c19581ef0432310a4e2cafd219e276c06983a91546100428a8afd20ae271455cc431179e42045ef49c593b62a8c57e8ab920ae16c42df84eb1536170c2df83e913892bf606983a9154610042df85b109d6275443b882716ca2ae457e90e90e0e173a5b2cb0d19052a8e06983a913aa16fc2d884eb0b86276c22c8ab9161a08640f78b650e0e0ffc55e81eb036e0e841ce8aa301da44640374b6593b6034c2d885c308b22ae410c83a903d606dc1d0839d2146173a586c21903de0e5c1c7906906552ae641389fd802a2dca4eac0d3075221dc4139067190630d4413887720ce320c4ed8ce10b8616c4590845917ca10c44ea40d390ee209c4ed85c30b62114452f80d313fa2d04552c01500322d9250bc3a1073a2c324e2c8830ece1d944e28ab90366287450b86a31549310e00c8be496830eac1cb838f20e62bf4195866115f343a42e749fda136209c43b8a5f0b86276c2d884510ec61d842df84eb144229ec4ea89fd0652221c38681ef0a2a2be444183f719812be62df85b109d6170c0d98af9223e0fa44e24af98eca2be400c8b4093fb21dc4ed882714be426c5108a7b13fa33346608c3d174f148c1fb49fd90ee170c4ed85b108a2209c52f909b01a6288453d89d50ec21d8c2dc854b0e1a0c042df84eb11060abc4fe84c915ef094c64749fd943a07944fe49d58b7e16c427587670eca)) (q (ReplayFast.packedGroup 6 0xe125e3c7990f612ee600b8e589763004c6aa4b739f0a00546a84b659aca09e46b84b4788120fca5a0c5050dc92cee28a83f4966f06f40d24b2f855e06f40dc4b0d87b23502583c18102fa03da582c16700dd2c0e204907a96031024190c52307e90c6618c83208e971954388870f0e961c8c1d24afd84f6093a579c47501210c8619083a495730a6c0d44ab7839e06da559cdcb002233fa551c46d15452a964e083c69547091c8704a9b88122a6625283b4951b071c0c44a87837a0622542c83707ee276626289d894f7148c84383c694cf06f40db4a65844a06da530c3c714bf0f341d84a5d889e0f1a515c3510e5d289613b824e9447129c2414a21879a287621283c6942f12942414a09859a06ea4fec663013e2cba4fdc4a30905277e3b7880a93b70f341e349d9884a43d24eac4090769270621283f29367198c19389a1814609a2498c6552151233604b8143025d230e1d380c0910710341f9488188120ec2434c26d031920de2918486906708ec04840c9812a0322026c179009920c62ad9162905f0eac86d482782ee42c23fcc00d22611fb63ad91168cfb13e433e47b58baa1ed23eec17722a51f6e17a90bc8faf1d9486146d98eba1b6236bc75d0dad04fe0bb813e827b05dc09e413b82ee04ea0a0c17702811d0e3ac87428e8b1d643a247418eb21d02040c17b01011b563ae86d4810f05ec043408382f6020a081c179020503fe0bc80fe820305e408047218eb61c823e6c7db0f991e663ed87988f931fb43e447cf8ff21f3a2d4c7dd0b511f563eb85a88fa71f542d447d18fa616a23ddc7d10b510e163dd83848f731ee41c2416182ea05820b1c17502c502160bd808482cb05d40b240cf8096033a06fc3ab01bd200e00689b2818f05ec06347778ab61dda3ecc3ab227d1efe00590aa8f7b1d8c85d47b785ea42fa3d9c00d2171024e0c18092811b060c0464091830602420a9c17f02a505460bf815082ab05fc0aa43fd87520ff2327c7670c9d19363b3864c8c971d9c32544938756124a248c3ab09210f261d383c8878f0e9c1e344958756125224bc3ab092d042e0c0810a87f70ea41fd43ff87520ffa397c7630e5d1ba63b286e88eab1d843aa46e78eca1b9a372c7650dc905c60be81708ea71d843a947518ec21d423a7c7610e9d1d363b0874c8e5b1d8c396472b8ec61caa394c7630e511c9e3b187268f4b15a4876479d869e1f623cdc3cd0bc5072e0e583850f6e186e3f6879c89970e142d490cd0f79123e3d9838488b70e143df87bc88ab004c6ac43cb874e113c1e5443184a62a3424340d388b616bc22a40c381a6413c06144018ec6338462a8cdb18161c5425582811489030e06987630ec2100433087090a2a15040619055193d030e20080c301a60eac33085cf0ba61d843b187090a82170c4ed85b108a243f43758a5f01422a941d083970432001c0f5905300e5100606189db0862329c6598caf0e6600bc2008ab288632a9441980d3075602840038abd043224c407988268803174488e43a3967631da0abc8030f49045e3998cc481a7030c3b287630ec216e42d880d3022e196c26587090d8a0ca42a582d722f5045e06990670186276c1d185c30b7e16c41c784eb02ae10c46508c870c360ea43cd8459080214542a38c2502e2121408b83011062123a3cdc0d302ae10c48338c87157a271409c461b81a6055c21889db195e419c64385bf0b6213ac37585c308a228844668bc68863276c2e185b108620ea430d882f08b2100428a8ab901a620bc061815720ce1e6c1578aa316ba20c63b387650ec61d8438581ef0b9206cc2fe479b905e16c42e189db08b216fc275879a905f034c83380c302ae2af409c82af060220bc28a908d21022bda417c7630ec21c242e48ab28c37276c00a8b868863030c0ab85bf0b6213ac06986eb13b61d9c3b287630ec2170c2dc8451144210c453d861b0a960ca438581ef0b9217f40d9879b91062a6a30dc9db02ae034c3759067144210c453d85c30b62114406185bf09d61d9c3b287630ec20e8c1c7870d0e120c0419485c902e217f424782af0366287457b84c92119123e1d185bf073a41aa218ca6102af16fc2d884eb01a6419c4ed85c3073a0e3c16c8157194e321c6578c67056a414405d917708a2220c83c86170d4629920abc0d320ce0e3c1ce82d90b7e16c427589db0b86055c1d4848f08b210048a38c7718fe2ee42188882891f034c833838f073a0b642df85b109d62c9482889fc82af034c375801b14bd034e06189db0ece1d8c2e185b1073a0e5c0ab8ca71966034c82c8c87091e29c4625879b0c3611641d48a5119560a9413c8715005e293c30b8a3e8c37055c3cd8bc71942034c82c8c871966276c65380c30eca1d8c2e185b90b62114464f85490a42186c871883116022c0c180907d14a232aa3cdc48f10ee034a247c15718ce41840ab89db1942034c82c8c67091e0ea40618a511956461c8b9879b013a14548419180891f034c82c8157196632844ed85c30b7216c42288c9f0a9214844ed8ca71966123c30dc7670ec220bc41b86171069123e4ed8ca718ce321c0618a511956461c418879b15ea309430b830b0df5034e4ed85c30b7e16e42d884eb1066034c1d4893108b221a2069c83302ae32cc4ed8ca7195e1ccc65087610b8616e42d88451193e15240698521178e) (q (ReplayFast.packedGroup 6 0x46c65b866113ce122434a92051981046e3b287630902479424c909d197903163b387650ec6170c2dc85b10dd62e9403f833b0dda1c54062841915c6152434083f5045232f2062c33b174a01fc37686eb0ece1d940628b330b7216c42a487650ece20e42e787670eca122c1d68b14818b0cec3058715174a01fc37686eb0ece16e42d88397071e0314086854f106a2bd4501832b03ca03942e7865f0cb2448c3998cda818b2e9419d871500fe1d943b180c50e6a448c204811b242e32f208dc5d9174a0cec305807f018a1cd489182e10e2a1d943b185bf0b72102464f8cbd031a0e9c4f38653189a1a543b584ba818b0cec170877109f6118c38c87570fa20314857811a8ee310245a742e1881230a208dc5b90dd616c41e68ba500fe0cec37687190e36046c2a487150bb21d943b18409193e32f432b869524160f2208dc7671272104c09f40c586761c6427d875708c61eec8a7876f0bc2182c38a8ba500fe1bb41e680c506762e9403f86ed0ece0b8408d8123134e0d8c0b042e186762e9403f86ed0dde1bac3b38af522461a8c54a920b075a2a42062c7f10dd616e42d886a10daa0bac17082e5018a413c2a440c58ece0e741cb89e315ea280c4638a691492031412a8ae686772e9403f86eb0ece1d943b187570b7216c459f84fb0f82152459a8a770af2410c553810d0c1a183c23185570676250408d877113610cee0bb833b007243223b8c17506c61dc239bc7670ec616e437585b10a922cd42ab9043021a01fc2bc8765167e1d5c89187370d4a1a8c5378b2901d603cc46489b102f21dc60b087710b51488659a8a77154d487601b88848f830f3485885d90f81485e13686530d2d2e9690b83cd0bb6487431c87150c0a030c910922319ba0f1c21283f10dda2e941e4522393824242910c0c3074e4884072903f0442173c329921aa443030c1d388ed19b5487e39986aaa43b485c2ed87650ec6170c2dc92190c121064577521b98f6005c5ec52198812184a90bc3d916fd485663d905119cd484e1e687650ec627ac2ef85db13d14846140818aa41f0624626520d874e44a28bfc0c313ce16e42d8854922fe152a905c5b90b6212242a4520989460eca903c2cd037148163678cbca4070fdc65e91e3196d047e00080c3074e16e41cb838f023e0cac04c81528fc31f8461c5201889200645e751ff8d9e1aaa8a8c66122a12c760178671163909361da84a318a2093464751fd89c2125a8fdc7650ec61d841da818d094619bc33891cd168947e687a848d216947de3b38761088218ba8fac1f1031147ce2e185b90b620e8485a854d02ce024c03851f18e662f7e5ef8011171547be5ea8011170d47b65d487331759173622185cca3d716fc2dc8489097147a624c90e2a3cf06f40e081b718dd43c687883b2a3cb128c24051e389460ecc8788480a3c3029c24b51dfa2361f428eec7df0f1d0106094804100dd093613c824c99070ca40f74b939906004c5c951db998e128c66951d9a3ae332c2528c0ea3af128c2558bfea3ab13a487a51d389d20f228e8c3c90d7e138433351cf98ae32545128c0ea39316fc8e451cd999a1ccc66751cb864607ba8e4c3eb078d305660a87331821471e66c873319a9327e65c83d1193d221e669888719b147163168754a3870bcc373438382f61f543e9876d0fd602141c18102a383158c2a751bfa36e01b41fe51bd80da46da8ddc66301320a3c13451b9847a19328dbc37302e146d617d810aa36718e430851b18d4a17928d7c6610a8a029424a51ad9faa46ae00a8d70a3531b3c2f251a7879a17fa8d2c07700e208ec04951a3879a0f228d0c5070215467e7a380151a7946767e0919b802a35928ccc01b2261465e390911b21bd465631c85e30d46187a8c9c4092175464615781b8a31f074c0dc518d802a346a8c5c0131b1946262e985ce966f07c459b50aba1562d1a8c3c4ab076943e61d590f8a30b004c6c74cff802633fa8c1c349046e0e928c0d11f1b4530b600d901a974b13143554ba3974a2e8c1d24c2b985a30ac1d2517d8d9e17a28bdc0131aed06c615a81b0a2f30ad412746758d9e19d28bbc5bb0b8a05fc0c1841900a945d627580f6a2e737148b8c01119f1458e2518ef48487090c3265155802a35ba8a9c3d31a1545361e98d10a283004c6bd513f80263622215c42b07e544ee1e98d46a26b447c6a0513180263502895c46d078d449e0e981b6a18f431c3a2511f87b2220288ec29104cd2a162918a84852f076c14b913ca233126488bc5150909443e0088d66a2073bd404b8f50a1fb12ac4ea50f3890643c61e684c5079143b6053826aa1b7138487d83c908d6436a874c0191a19329e00a8ca6a1c7138424950db879241a41ef8538a1af1c4438483470e5d433e17986e4a19b10ec861c3dd078d42fe0538268a17b006c7d050bb87ea14543408494a173028424950b189c20f22855c42521f5428e2049060a137026c25a8494a11b0f3455250799f9e41ce00a8d6a8a7314b429c85c6a0d71c3c39783870ea941a63308496a0c32d1c2128a60a0b3022402950579c5641360088d249967075c657c2c3037132ae136824e994f004472c4ca588520fca239c4730c99322e236864c990f09b434c4c678c72179a10ac215189707540db4c438caa289a61ac1bf0311309600a8cf497ef10a41e04be58f32) (ReplayFast.packedGroup 6 0x324c58781ba90c71d9c3b2876319b633442518715162e2c6c2ee89dc824707c4309411f823e47dc061411f845220d42dc85b1018607b4536811f0806104c1fe83ff1752110c2a68ab50246016208fc11f0452030c2e185b907422b24004800d1752108c62a8b87012607d41fe8863088601e45ea411f94da08a40f685cb072e0e3c003811f152a2b2404c8aa8959309341148a9918152a56201841300b62ea2536c22903d617243b187610e12451c63b821923dd274e4e98cdc93af00244a0c5cb20e11cd62ef8188849b20d41148cc923ee32843b08767240218ba114c8350e6a08a40f88941049a1c543058a6d152109364a0822903e21cd437588350b921d943b0802f239a1b141578a9519962b2431c8609198e174c06181ed13ae0c041264ac98e6a08a4553c1f1154d2a563b287610b921cd43758835128200bc8e686c50d8608a40f886690ba2175454886390c1a100c0f583fd207640e44f54941845207c439a89410c722a54553c60d154b100c0f683ff0602145437c4a95928208a40f8860b14db030c1d881eb079a081c1e38a57884a437250ec63900fe1bb453749418e6a08a42e487650ec225042e88a1d0c0e1c5403f87330dda29b46724a1d8e6a00bc39985b9128217442df8835097208a43b3876313a633942518b170c120ed24ebc5c90ec21d94361822903e21cd437588350b7216c40fb89d703da295c85a49d78ba61d9c3b283a1073a0f0c0ee8602928308a40f8873503da2504017873319aa17243b087650d86131418089d719220c8c37c8525186125062e487650ec2181c03f87330dda29b466a42298e6a287452489410e6a20d450e807f0c7200bc38a8a911492032c2e487610eca08a436184c50b96170c2dc85d10846285c607800913ae429c64a4a91998e17446654a1d906a1cd450e8a91198e18e4308860f08061c5466585d518a20ff421286230312081c8f34a91906a1cd450e86eb0b7e16e42d883a1073a0e5c1c785d10ba612e46658c510e2a184c201841307fe2e8c87b818d0a9a2ffc1368a778012050c04b80dc943b08a450e873514de1bb43094a6f8b921d843b28a6da1061b0a50ec5c90ec21d9411486c3098a100c8b783fe84531cd441a8a1d08060ffc3758a1d1492473439985b90b6214542a6822920ed29a631c860e8453172c3b287630b7e16e42ea8c59082606345d6826d04521a62524c07f0c0a00ba50ec7670eca1e6c399802f0e2a25042e885d318ae06245bd83b0928301fc31c87650ec625042ea8c53031a0ed44f1c26d09321a624a0c07f005e18e4564479ba366335430985d10e2a339239ac7610ec6172439a8709106a0ffc3cd89e322c22504675479b8e6a030c3b087630b921c2462d8aed0f3525063b087630b921cd438480c30eca1b1415790b5088618541d0838f03d607b4113830103ee094c64c479b8e6a0ffc20190b5084a20d43b087630b921c24667879b03e207ac10390dd19b20ed42e884a319cd1e6e8d98cd90ba247ec6734735906a17244e987350f3625040518ceb13c6316c19181ed04d207c443449e3999e1d9c3b285bf0b7217542e984b919ce336425186390d9e2c523cdc735106a16e42d890670a991cd64e98515106a17243b187610b7216c44f1854d0e16451c18080c30f3628745248735191d29262e98253055e29242438485098a128c90a81b90be20f22524cccb20ba314250eca1d04a609441578a49199a31bc6638ccb037218e40de91a894931d9c3b28763090e1214524863900fe1aa4672906f0cde2cfa524ccd319aa41bc354802e943b325c6478c91192a121c31c86cf098a468c2f1479b8ba2287464b8c8f1922121c31c84c500fe0f24351879a943b1d943b1825304a20abc1368699093212146668c6f198e06e431c81bd236201fa4f1c9d30a2a20d44a08ccf19d6121c24284c5222a0f2487a83cd084a46542518cd90ba2339a4e9c5c915da030a4a0c5c90ec61d8489b48c98a860ffa463c6ed131920d641a90fb018520d641a84e1018520d62e185bf106a1744061883987d60f2241ac0a10b96172424b800707f2150c24985bf0b7216c41d08397098603248328009237e08140f547c188460ffa3b8ccdd13ce33223b5c71f09951a9626283c08677132424141ad818603161e680c5035a0b845528cc4835b06b484884251076195419d83cd0ec61d8481f86a506521c3428a92028e6b478c64a46a5a0a230746378a7b18d51a060ff800b034906b61d383cd073a0e3c0d685cf20ce195432d8c9319b633743408c7707460b648288a6d190606c610381b08d03170c2d883c9078e131422b8991055e2af20d6c1ad0676046c1e68a1d0ece1d9431c85b90b6243742f28207037a320c0db90510a9630746378523166506b61d3811b079a32ec31c8a1d079213142e7865b198243742f286af040e06f40d681b718d50cee1d3909482371a0406183a7023614542ed807f067603143408b9286771d8c3b085cf0e1a419c32a865b06020ca419d905118fd1a0606183cd078e0f241d385d907420e7424581b70376078c4e9819103d5122e2e185b1207e086422b433b8d9e1a9484742298f5a12ea08dc11b018a0b8406183a704510b862048cc4845310242e786550cb632f4367912282370fd42e185b90832031466285db079a17643b387650ec62b8c64f83c9098a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ce2918484838b32440fb91c6822f047c3b3876504520b8431c81f3022e180c2048cb8822f07cc20483cd05c207cc3048229022e18e40e280c3067a047c2e487650ec6313465c85d1197a44b41d9818d21ee128c3378bfb196e2c2c1e187d883e708a41708639023e1d9c3b281f31972297c30141f38452045c01782e10c3218e431e81c501860cf408f85c90eca1d8c3b087570b8616c41ed870915a6286c4e88aef08ae0f0c03682e90d862b844cb86a309e215fc0ba836318b21b5c3f387f31002116c3a181f30f350f6e08b802f04520b8430c81c5023e1d9c3b287630b8616c430183db161627a45148ac708ae01ac86c888887b71d9c3b28603022e047c3b185c30b720f6c20c8ab087b708a4170863916a2045c01786190c76071406183b7023e1d5c27d83db0d3e277466c83f10e72145c3ea43db8ec6170c2dc85b107b610645698a1b13a2115c035802d10f90b8608b81c50186047c2e487670eca1d8c3b085c30b722c2417086c30786180c4f58cb90812106457542e18b86047c3b18767022e0714584802f01860cf411485b90fd2106457591230e660b842048a5a8fd31d9c3b1870915d61d8c3b28767167e00bc08f85d72246180c35183c316511c2608f85e18b8616e420c4117838a030c19e8229023e17243b387650b8616e420c81170bc2175c301870900fe1fa44e18ae9139a2b3c1e18adf0d4631645c581bf149e31fa4e1c11f22461ccc4e182e08fd31d9c3b287610d860f0c2048ace8e130f342e1811f0b7210642e487650ec61d842df86050196186438486c313ce0f0c25c8a190fd22b4456681e50cd61c2c5318ce68e13181c30285c3023e16e420c80cb13c21c2467389cf18b51c262e487630ec2281a2f0c1170b86047c2dc8419045217442f086390c0a032c38489dd238d1c2611485e10c72174430285c3023e16e420c80cb0cd2030c2e487650ec61d8436189e722fe13145488709164e33622f0c5e1022e07144e145e180fe174408b85c3023e16e420c81c5018608a43b3876513a6471c2f089e1823e1ccc376912307e1274e03f85d10b86047c2dc84190ece16c44f3854913a6336420486ed15c5274e2dc811f0b62279c2a485c90ec21d94361807f0b8610643b389d30dda178617085e093a71d9c4e98afe822f030c08f8229022e279c5368cb7198a1c5465e85d1143a32e24e9c3c313c1045e114811f1982274c2e88cb90c7201fc08b8a5b8ba21d843b185c90e1608a408f8cb9038a437410381b714b631aa4e9c11f067a31343b3876513a529b63b087630b921c2428a811f0eca1b0c4f384c5090e32da531c7330dda33944f38a6f1995270e3b087630b92270a527c48b036d281e384851507e127fe2e58006838b07142e184252392030a0e2c1c50ece1d9430189e5879a22024edd0cb0fa520d6305818c838b08a421280c3067a047c2e585c90ece1d943b187610b8616e42d8839d072e2d3c6268835005e185c2c18b3f13ca0f1c1e6841915d6104c5d081c51972174465e8b7f037e31ac0dc912d162e19bc25184ab149e32dc5fd82a522da1eb412a84950e16153a0e2c7670ec6170c08f85b908322bac20784110eca2cfc17485d9038a175c89686690ec61d943b38b3f005e1d5c58b869909ee09b43b785a90fe21b5439f818d03e6116a41ac229023e170c2dc8419106a185c5c24835823e0cf462687670eca20d44e9ccbd0bae180c1e683b10c16273e0c68671076520d608f85c30b72106421287670eca174465c88350c1617864e68ae90bc20ec241ac11f067a313406187650ec6063413686990932276c1d9433d823e174c2ea8229067a32e431c883510c732e465e87670eca1d8c2e185bf0b722cfc4f586cf07c233044f38cb70972128c58b4835823e170c2dc84190baa32f42e98cb90c7220d42098ba10b921d9c3b287630ec2182c38a8cc50e12218c08f85d31972175465e85c90ece1d943b086cf0cda19ac66086c323d629040ce89fe906b1d9c3b285df15d2273433585e1075d0cf62e1811f0b7210642e985d5045217243b387650ec61d8419e8cd30812032c4e989cf19aa1ccc66c870913ba2bac57488350d4647ac56f49dd8ec21d8c2e487090a2a185c1f849d3823e174c8ad83f2939f17243b087650d8613142e985d513ce331c8ed8482867b102419e486383fe281a19ec63900fe170c08f85b90832174c2ea85c90ece1d943b087570bbe2ba44e682e90bc22ab44318b5314c62b5c27b855d067a339436a86c30fe240e45678583084e1dba19ec2e90e661cfc8d9833d045a465a431c7670eca2ba433583ae906b1d9c3b28ae90cd62b5a2efc7670eca1d8c57589d10bba2bba126c14300b508a64e9822919a2047c65d87670eca1d8c2e185b90832102412685d519b61b3c57789cf15d2181c2ef89f9075e06743388a38849b047c65d84090b8616e420c822919a21d9c3b2876318aa175c4ea83b10932484c34c826d031a062c30385e115d108a63b387650c060f3408f88811975047e06191f7045229b412687670eca047c2e8860319b60f34904411f906a030c8fb822918aa047c0f88cd1151a2e1a41aca6d018647dc11489dd19c2093441a85bf0b7217542e984b910c529b606191f70452047c0c98c55037a47d24eec0c323ee047c11485c90ec61d84384870b228e419c18081e518ee) (ReplayFast.packedGroup 6 0x2bec51a40e58452030c08b87670eca170c2df83a1072e145c0728205032217f41f5892b078d039628b80cb01860e9c207811709161c240fa85cf03da0ca438380e505c21e6c60c852318a10b863b3876505c11e6e08b80c3074e173c32a906703da0ca4883865b081e1e6c2918c1d14e21f82384c0cb0eca27e4384879b81860e9c08b90670b9e07b4647865b06022c7c66647098eca27e4065840f01860e9c08b90670b9e07b432d830106521c1c072852318422c7c61e448b87420e741cb838f1746030c1d3840f022e173c0f683290e0e122c5cd45178812103a245c52301c908a628b88232216170c2dc841f01860e9c20781170ec61d842d8839d072e028404e809f012a152c82885cf0e1a195418082a7081208a4245870918bd122e2e185b1207e122c3cd845701da2b7403747098eca31ec5f8894504f628e2114c11701860e9c2e78655073a027c1cb8095054e1d8c3b085b9013a16c4050854b0e1a414487a9091098a03c4077822903ca06ec6378a1717e108a62dc85b10a96032c3b180e5208a1f2c38482289047030c1d3840f022e1d8c3b085c30b7216c41d083971046028404e809f012a152c82881530b9e1c3432a830112a243d407880ef138625144a181bb03ca271e048805292a3027c04a80a1013a25444e1cbf5191e32546108995894e12124a8c5b9012a028404e85b10a96103c4a28b0f0f3525162df85b9097a1d8c6378c7b183a2fc429184a720fa2c4a411c945022e030c1d385cf0caa1e8c83387630ec216fc2dc85b1073a0e5c04e80950a96054c25e82a70e1a0c04411895117fe323c82d8cca92a30e741cb82a7081e1d942918c2117d230e4253827b1485208e3b28b111276292c3388822928b030c1d3840f022e1d943b185bf0b7216c41ce839720ce1e8c2e78655013a02542a58153097a0a9c59c89451636294c0588be90a462ffa496c58706c643ba495c42507e6103a062c07f0186045c3b387650bf62abc0628cd8904702c46074229845230e23d1c11721291e6e24581ba8ee324ac4c9810f14fd1c263b387630f962654088892c8d3f23444a88113129d18be13c8a4c8c1709ec2538a448bd30ca40f6425b822e1d943b185bf0b720e741cb82ad0546195412d8a8a8a9f19b451a43278ac2050212dc7630ec21514193870c835b14842ef40cb9492032a072c7670ec603944fb8a050c0a280a072c1f10ece1d8c820869e80ff01fc20781170ece1d944f285fa80ff030c03f89e704b6045c0d6840f0eca1d8c2a780e50bd23392072c54f00fe096c3bf860b01860e9c08b903f01ca08842e786572435182e2a7807f04b6045c0d6840f0eca1d8c66d85e98cae1a5424c8409075d153e38a802f018601fc4f3825b0c16153c31c8733224618322a7c0c300fe096c08b81ad08fa1bac2dc85b10ee21b3c2f486750ce606f413684990c5e324c05386650a9e09a2317c26d022e09ec13c8c0b18aa00340d3460b822e06b406189e7074e1d9c3b0839d071e40fc07282210b9e18bc33282d9224a00bc3b287630d9e29cc56386a907862cb212dc0c300fe279c66a860b19a61c54017873304b5182e061807f074e103608b911280ff01fc663840f0a42270a12dccd1207e039463982210f3501fe206807f04b5177e41183f0881b045c0d6840d0b721bac2d88549081e170c1d0839d0016182c384841903c61bb420485de84b7096c3d1840f1387218c061499788120fc23d1c40f0ece1d844cb8cc884b7030c461904280ff045c0d687670ec6096c31c807f0dda43fc561425b822e06b420685b90dd616c42a480c3074e1d9c3b1860b138618e4003807f15ea2cd48e683010e2a332c3d182af04b62bda4e1c0c3090e1314465d0ff0791103620688ca932f421c31748cba0aa103a206c5c30b72107c20787670ec60e841ce8397071e14846638ba3081a032c3768aeb0c720fcc66484252121218e1fb8823884a1cde84190f48c171d9c3b283a1073a43fc0058ac1157e078c2ee89c6881f103c62688cb1976208c65c8117035a0ec46338413037a1a045d0440f904632e408b81ad0eca1d8c4318cbd081e0ec41d9860b0932321c0c6440f90c632f42e185b90832232c65d8823197218e408b81ad0ece1d8c575840f07661d8c3b28767167e170c2dc841915d6045c24c84f70d2a195c32986550e6e3312431c8cb1976208c65c8639022e06b433483b318ce178c33581bd10c5208e4118a71189a045c3b387650bf60f342fe81bd0ec606240c583b1076609b4304860b09321a6459f866f1979232e81f882291132d740f7482398d6004c5bf47e989d20b620cbcaa1021e24f208fc0a30261045e08f81970ece1d8408b862f0fd22f2c227915d13e91fa608b811f032e40fc465454f8646153c24a479b802e2f42384c3a1073a43fc0f189ca85c30b84574469f8ece1d8c4114517a1a6030a0cbc4090ec21d9c08b89c10c5d045e08b85bf032e17c42e183ea867b0b3407a42e9836603d20cbc117037a047c174819703e2064c9074197823e170c2dc8419023e0ba465d8117037a0cf45d08197189a0f6e0fa8188832f047c2ea85d3032e32f465c84130c7208a219ec0c3022e047c2e185b107420e740f583c708ae122c035805700160772174c0c3078e10945a342e18eca1d8c577860713f108a63b387650ec62bac574866d146d)) (q (ReplayFast.packedGroup 6 0x2ec06180b90742045c3b38765073a17f40ee80e5081a0e3c0628227165607ac00b916118fe1ccc06540c5818601fc060c443018902e605d808f08fa153c0e48667018200bc072807f0eca1d8c05c91c70c72071437786ed04a2278c24240bb811e11f42a781c90cce0e74017838f05b2030407280c3081a1d943b18cdd074631dc05d905f0dde29cc35182288393153c32980e503921c540fb41c9839207de0178a2c839300bc07280c3081a01fc1d0838f039207c4309840307fe0ff428a84431596089c18081ee839300bc061840d00fe03941d0838f03da07ac18082271596110c28a90b4818300bc0608c5e838b2a9c307417983e22a92060c01316ed023e03f80c30a9e0ea42dc85b1011e110c85a83fd23f21534060816723e60114038408f805e030c206807f07520e841cb838f044e07ac0f7832b013a023c4648127809e001a047c02f213e31ba017c07f0a9e0ea401781ef037606dc12e808f1476001a047c07f0a9e00bc0f7838f072e030c0dd825d06560abc0f581b7081a16fc2dc83a1073a013c0c888c9040a00248b281c5054e12f48ec84010cce1a841ce8397054e03940bc91ce805f030c206807f0a9e0ea41d083970432023c00381270cca196432f802f039207b41028191240d0726061840d043201fc2a783a9011e001c09386650cb2197c01785c30b7216c4191854d0f8100be07287630b7e16e41ce83970012002c25c91d9055a10040e48715005e29143998c15050231620e4cbd900222e22093c0c300fe153c1d4808f000e103407287670ec616fc2dc839d072e049c35086530cba0724004800b22ca12e415391d9080205e466587f709161c220bcc7670eca1d8c3ab8715005e291458b8b1b118a1cec31c863d05ca05e427f86d70fe6116c13f8275188d072609380c300fe0ea40478007022e1d9c3b287610b8616fc2dc842307fa072436483c9036617f41f541c98a9e194c1ce81c903ee045c3b3876507421afc1e181b90bf6078a0fbc54f0cba194c07287670ec6170c2df85b914e2003483283eb084647641e484c503ee1c545008b170c122b6a0fbcccb142e303a0e4c54f0b8616fc1d08397040a29c40c883eb23a206e2093c0c300fe153c1d4808f043216fc2dc8397071e049c0f6832b0392199c2a184e11192124426187ad13750726061807f0752023c0038219022e07240fb800914e907de20682b323de47c407241c984b6030c03f83a9011e001c20685c30b7e16e4538800b0566108c1f583ff079214542628487239a3322093c07f0a9e0ea400383a1072e013c1ff81271192199c0e28205001a1ed20e2c0090389049e2a785b90b620e841cb838f02e2153424687f901ee4594102408f8a9e0e5c1c7808f04c20722047c5cd08fa16e42d8840f011e1734093809508fa153c333807f03da07dc10c914901861034072876307420e5c1ff860b22220714096820514e2242c292879b832e26aa207c00100fe0ea482441f7813e173423e85b90b62023c1cb838f0392153c03f83ff0b9a049c04a847d0cce08648a480c3081a03943b383a1072e07b4888812d038a08141598a710dde1bb48f68a9d1236242c3fa81352115071608b81ff14e9049e2e6854f03ee194c0e2809501ca1c5423e8001073a0e5c153840f0fee049c20187088eff07d40c6470988fa47641da41278b7e16e425e80e500fe16c406583ff0dde153409391d9145d103e061840d19b6045c38481a8838b153c32981f70b9a071404e840e8e1307fc384841317551c2608b8a710352334c0f891b2881f325423e80e50ec616e42d88397071e0cac61c854d0a4a0c2c55041c583ee173423e807f0b7216c41cb838f038a025c195854d03da0ffc0f8840e8c171d9c3b19220838b00bc2a7865303ee173423e80010432030c20687670ec616fc2dc839d072e0a9c25e860b19262fd438484a705022c5c623863914e20712305c5bf0b7211f425e80c3081a1d8c3bf860b18151dfe08b87670ec6170c1d0839d072e0e3c384827b04f22fb453881a9180e07fc31c809114162212384c5bf0b7211f425e876323b229122e6c2192292030c2a785cd03ee194c32e8ccb013a039438a8c8f00fe1d8c2dc85b107420e741cb838f065630ac2a681ed06160ffc565898b0f3a178608889208b9b153c0728763073a0e5c1c785cd199a195c332809b014a0a9c6728c9718220cac61e871504f60c2c51945cd881a17340508cc88b9b039408b87670eca1dfc3998a490142046c663404f8b8616e402784228a9f01fc1d481170b9d145e5098a150dda2842207c4030c2510368fb807e85c3179c59b861084b701fc1d4840c84531d943b1848313c6093a072c0c300fe039420185cd07f9039608b87670eca039466c811b94be17ea072c0c30bb2039427088ca81cb01fc06191f719c2333c8d981f103d6081c86e8425018b42d487a8515210501fe2f08517018a0ec4072807f022e1d9c3b283cd023617ec66c40c581ca145c52f80c481cb030c1d385e10f4608a420781170eca1d8c2df85b90b620394004800b0976096c2a5851705c242742df85b9097647646658c390a462b52170c5bf0b7212ec3b28763073a0e5c33491d7055a2b6c2a78ad884b708a407285bf0b72002425d800b081e045c12d89b32242476420482e0891729043028a4485c31d943b18adb15b2) (q (ReplayFast.packedGroup 6 0x258e32c826691fb05fc0be88db115e0e6c0c1839500de23f4031833d177a252e1518277120522be1cd818302fa05fc1cf818116da00a407a88af11b623c40ee81b300de252c47e48af830205f45b680f500520e6c0c1839f015622bc4dc896303ba06cc0378a0d1297018c5da48af830205f407a839b02fe0e541cf82a3067a09540ee8129137a252c0878c16804722bc000818302fa060407a8a6314be2d640088023172a217c536c1b300dd298e457801d16b122be0c1817d0302210444c8a5f14da298c45788a90366229400f8b5894e30d8c4604a6d800205f40c08a6c94df02b41d94a63830605f453147698b8216ec3b44a5f94be2e72536c2af01e9298e103806300de2e5252fc01316b1296e12a82a294af0bd417681b894ab12ac5274a53816a00941d94a4f87b20eca526c16716460274525c1290ad21e0233dc5fd0bfe143c17c867b0dca197c1534a49846a119c32340e185d613fc08080e1010928ee031835f02c928e617782390366078251bc2eb0da928ce00b910e945f029c3328a3304d60da40b884dd145d28ce33280a706de03cc0b88a2f8b1e125a516c525090928a628485010791287626c90f49437172412c81a8943316ac2db84568ca3194489590e0942b0f1c87a850307d5284e22483fc94170b4c0dd4a078b161162502c1b906da0bb40174a0383fe07b2500c7290e5e16ac2b387550e2127e62b3872c93ef11bc04949f585e206e24f5c1ed03de07f40fc89e9842e023a4f3c1d305e606e24f2c1e5224d22160ff88848b7311b42dc81eb03f24382442c1eb03da096c44249e38772121a4f0c5ab084527762c687050ea1274e1ba836b03dd27461b6836503dd273e1ba87c0939b1c344e5c7110caa1cba4e1c34703d926ee2cb83710ea126ce1fe90b501cb0f1c87a858901c9254620583b0928b16548db4885801607fc34087f7110a06a2495c7150cf1242e8ef872091eb1484242488586822212465c329025d2316194870e910f07b40f58367110b08e404748618ae61e02411c1a905ea06923fcc3d907611fde0ff800b0d020bd40d447f5844a06ea210c4e901f1107621085b708391f8636286cb0a0a1ba23edc5970ea51f5e1e983b08f970bf42f781e28f83165c8e247b585f603d23d5c5f903c51e8e1e883b28f3b08643a5c74b02711e660f7834303d51d9e1078247036d1d9610d81ea81cb140c0724763885e0fda3b0c31703d91d5e0f7874b836e07ac1b2873785de1a8a384c1ef0d4607aa35fc59901a6115c23580f307911aa610d86a706d207ac0dd81b705861a8a353c21b03dd1a8e11f8343011d19fe177808e8cdf12ac1d9464f83a6180219ec17d03020cf2305c17d02fe0c8c09445cd830605f42e3c21900dd170e33284928b7f005400d8d688b7311b4315823d0c9d16c610d81ba8b4f14042a7c591017114e63188635154606da25ec54107fd12863318268893b0904829448b85220992207c093047607aa206c5050dcd10062d085a50b4e1bbc1ac9196874b0284271865d09250e8e17e87d685cb0b9433686d48743164c1b886c10ea10e760f781eb068609041024397803a00ea01cc51305fe042a01bc037006a00e4430403791ea00dc423438f8a06144407c4319a1c20ace39682ab98861cba154c00901a909fe4f780fe80fb1e643b7807d02c509d628986e884e319fc2e7425b83d60d9c0f642298aca15ac24a41f780b6015412080908393075c16281b8805f00bc8c141c5805e436a093c02f0e95046e0178538822f00bc18c40e5805e1eaa061c02f21c902ee01787da817300bc2e3408f805e0e9203fc2ab07220aa2027c4c9078100be03f802f22a229f40278c6f01722f3c0088b82809f00bc08b807f0752173c32d804f14fa31fc05c8bde809f023c017811700fe0ea42e786550186103437587670eca013c66d921501761c1c0f681ef03e2081c07288870bfa29c40de818918ad039603f91b30806295c1fe40bb805e045c03f83a90b9e1954061840d19b642d41ff8425080602ec66980cba36607c40f580c5840e437205dc1170ece1d9408d40b9822e01fc1d4802f0b9e0314061404f822e01fc1d4802f0b9e29f4061804f0172317c05d80c58272110c38390b48177013c05c8bbf00222dda05cc0c3081a01fc0178a7d01720c0405d8c77027247ba05dc0b9060202ec250849d0ec600bc3b0870d0a2a030c206807f03de081c0f6808f022e0ea42e787650eae16c41d0838f090e031426284c702e2089c87a80cb084a0cbc138906f0cde188c31289b50c7618f41ac81750995032e0178655009e1d943b0824f055e1aa435381b90f6e295205dc763005e1d8405c8301222e1c3205cc02f022e01fc1d485cf0caa45442df85b901721c1c1ff80bb097a032c3b2876104a61aa43538b1d04a1032e03f802f22a2045c1d485cf0caa476424140bb80fe0ea456240b981720944061840d00fe0ea413c827b18aa41fc60540b98ec600bc3b0870d0a2a030c39b8763005e1d84386851503de081c21282530c4a1aa4243408f805e01fc3b187610a8e0ca4386404f80fe00bc1d48117216d00be2a7807f075216e42d883a1071e030c206802f011e1994027822703d607bc8e582610a9a049c1ff404f8a9e023c332807f01860ea42dc85b1088642d41fe90a10a9a001c191804f03d9023e017808f0392) (ReplayFast.packedGroup 6 0xbac27f89db0dad0aee30a818302fa05cc0bf8181130a21bc550891b116a2a7c3ad856105d613fc36b87ef0fe21f7c5248a9d0c4e2a242c284610edd02062dd83950dd61cb40c1817d02e605fc2e2839f03021e2c3ac879b117a26144378aa1123622d42c3856105761d1c1178235046208ac49f8a9d137e145c12190e10bea17dc3158a9f14f22a2427f802b08ca01943ea83830eda04d4040474782fe246c2dd83950dd61cb45508561067e05f44c2858706c6060445a818310de1d640b985c5073e1ee422d880d0fe61d1c35088bf153a43842ec88f1153e17cc53c846509fa132a478c5bb072a1bac3968aa1030222d427f87150db122fe0b9845b0fca060445a818310de17041cd84671492132c2ec84ff0dce2a7a3dcc17d130a161c1b18181116a060c43787590b820e6c0b982e705be0bac17189bf14b22a7c5188619153a119c3dc86e711321a8435d8a8f0e8e2a4c27689de8f7317642fc864714f21f8c27e876e8c3317141cf85f521c10aee2dd83950dd61cb40be817f0f161e6c45e891b154215844c2858706c6060445a818310de1d642d981730b8a0e7c30a864d153a186423386170a2e2a2415d845108ae01743bc84f309fa2a4c1e18a78810b02143b687b8857716ec1ca86eb0e5a1e6c45e85c5073e18543268a9d0c2e060c43782350e6605f44c2817f12362a8419f8363030222d43ac8173071a22fc4788227035623f44df81b314b20b7c2479167057523f611a802905ce18e40e548f18c2a17141cf864d153a20941c082190c7223c400d8c7114a231f2478cca314a232b245fc5bb072a1bac396879b117a2a242e28aa10b6622fc22c82190e2a31e400d8ca891830b7c5f28164917f0e7c1c68443044e1c540be818119c613a416b80fa8f3705f40bf86f30dde1e6a45ec17d02fe1bb42f0c5e1131522ee04f8266917319842a090b50f821c4245bca29017122ce11b82049157451487a48a989461294771431381460c4c134483988d620e2453c219036d13de27b866b0da92296621875091330be434686e8912309040494879844207ba235c3c908d643d2234c3ff08d242d233fc323001a0a3c13182690b92472c0f681a7046e0db40fe867e872f126406e40b3872e02ca43ac4a5076521ce19181ec90d70ea48b44853843a084404748478d2a0be434e4841814609a4176826a8fd309dc3eec18d04a207c418081ec8e6f0d940d487372279169e23486610452198483485a709291f2625884d30921058e1ab830f178e058a3cac207143d1e3e1cd817d071a060407a87e901ed1e36148913c8ee70c041284769843618ca305c64d0c05168e2528484895b128c6064071830605f40384381830605f4221807086f3028c30541618e2a12ac1408678828309dc128413b82fa0604050877281631b6c34b40598e2a184a011c4a51799007e0c1817f0302007c423884114de060c0be801f10a60604420817f108e008c0048001071a2d9c58380590ed221cc2af84f901ea02c40a0837902c22f9c2c38129027621e21bcc18302fa214c0bf8847071a043c435813b10f2161c008816484ff1fac8b541418f2a1e5c85787eb02820e0407f413b8d822772058c37906f609fc0a04059830605f4429817f108e04ac43a811117cd007e0118009003e2d9c00e8023001200040be817f0302224444c8059022222ec058855f0046002400f8059030205f444c817f1122044408788b3027622ec00588ab095a1bfc45288bf0ffa1e443ee44ad8046002c004801f030205fc448817d1132016408888bb021a043c459813b115622a41ca85b30b76153423e872d117e1f743c6878f0f921db425685a303ca229c117805f010522a60c0817d1132060c03788a900c62eba455c39b072a16ec0c0866909460ab45fe88ab0a8219c439588be827741545fc4059830205fc44880230012007c000817d17ce04ac058855f00b102c60c0817d11721da407b405982fa05fc00080230012007c5f3812b00b21514005839b072a16ec0c080b10cd20ab439588ab0ce222fa058c01f030205fc448813b0f1e1db43c687c90f12453c02c847d02fa2264256859d0b4602c40b1837d010502c60be818100be226202cc00102fe05f40118009003e2f9c094812b0302226444885c10b66060c2dd8bfd097622e42af84a302761e443fe88a50a9202c40318065115222dc0f283f900b1229637586ff117e0ba619f8720816305f40bf80010046002400f8be70256151c0948181113216cc0c1838d175e01c4037844901621d4c538401f80460ba400f40b1830205f444c838d0f121e3c8a7876d02c6031c2c388bd118218ac38287da803f06040be889902fe22440008183016204a4459810f16d6007c009805f114a306c5d98a6d01e902c6000800b001206040be889902fe2244058812b117604445b5818302fa004c02f8c1b0b8e2eca058c18102fe22441cd817d072a03dc07a8769117202c452d88aa85d329bc17448af8ba21b6c30042e98002008c005800905d200a445788fd11e217040be817f0b76060407b833d16e2252c12a8903015e249c25d84e100362de24a5c17d030203dc0bf88db0b66060c2dd812912262dac08a892900be006c5b08b7900e21384221854a91fb0e6c0bf839512962dd2478c17d030203d2174c39b02fa05fc1cf818114de23c40ee82e911f9)))) (q (q (ReplayFast.packedGroup 6 0xe34314451f83660e6c1ca85bb073e1cb4397822f0a3d18a63aa87530b07196c387430d8b8a0e7c314864c841b055c08782b9030605f442b808102e605fc1ca85c50b760e7c106822b046a25644d3864d0e2e18543158629131e26643c589cd08ca160c39687450f36277a106c157021e0ae40c1817d10ae0ccc2fa80810b8205cc22d916b070a1ffc3f581950b02263c1068969061a26a41d186690d0e1e6c247c72113550c360ab810f02fa08344b485f50306215c0b982b9066645ac3f58385032a16044c78717134e123c3d7845b0ffe0e542dd830d0e5e1a4c3a089a2841b05cc0ab810f05720ccc8b587eb0bea02ac10681028e8302b400e8102861b055c199810f010205f40bf879b13561c8433686070cd225a434f87b704920c3238bc5c5073e17dc8704581805611942aec1030a3304d404342b982fa1d7c3ae89a70c3226a2106c15702fa043c2fa8183003a215a0abc5f50736060c0be817302fe0e542dd839f030223944258357041a24f4397866902ae1a1c342890901b224d419782e3015e13e45a5827f11e6186449c823522d61fac3d38103050600ac0c287ab125109fe014823104fe040a0abc5bb072a05fc106893d0e5a1cbc32a817d11ca0d5c40a85f50b8a0e7c49d82b921c224e428c8157065e2424105c6910b9d055e0bf8183109608d427f82eb0eba19a40be88e50b6605cc1c6845b091e1fcc0ab86d9146e176c2ee86a1125223cc3aa85810416018c03288ff0f8224ca105c61502fa05fc472881502e62304105890f0aba23fa2c0c17f02fa23942e085c50b0a16044999037126d15761cd839f0366147e49881de8a3305fc106893d0b760e5427bc9cb0e590dfe32a8710857305fc2dd83950e5a1cbc32a88150e2208be2d9838d14a22292106c17d02fe23941ab8183109617d42e28713066a0ae449d82eb09fe0dfc38684f70bb20834117822b046a23dc47f89390c52090a106c7130e1a13fc175875b02fe060c425817d11ca16cc0b9838d08b6123c3f987c50fca055c36b86a10eaa18543dc90ad1272189c314893311fe161403284330036083227bc71305d613fc1bf870d0eb605fc0c1884b0b6605cc2e2839f071a438449c823508ce116c1c287f3032a457c27b86d7215a1a8430a875489ef1c4c386817f073e171487089390bb624a43ff87f30306212c23384ff05d61d6c0be88e5010205cc302877109ee1c842d4866b0cda0574063906301fd13de27f85c10b6617142dd838d0e3a28dc350875508320f861f0844121690dfe3ad817f0306212c0be88e5010216cc0b985c5073e0e341bf87510f16161c27b85d921c224e411a8639218d13de0be817f11ca161c3ad8183109605cc27b8939046a119c22d84cb0fe61c7436c44f782fa05fc47285870eb6060c42581730b8a0e7c32686150e8a201c405880d2196116c36c822b0e3a23fc3b7862b08c224ca1bfc75b02fe060c425808102fa05cc2e286a106fe176436b87e70fe6200422d822f045608d447b88ff1272090c31486150e821e2a1bfc6a101021d6c0bf8183109617040be81730b8a16ec1cf90e119ae24e431c82350bba181c22d88f311ee20343f987410daa13dc172878b0cd224d448487b70972197c053826b0d82037a15cc3350eb61c4c0be817f11ca0d5c0c1884b0bea02042e0839b02e617141cf82b90e1a1e2c1bf90e10dce1ba466b89390d4219a431c82350e822014406911b08b61c84171855d12121a3449a437f810205fc0c1884b171e00ac01489290bf223ca15dc029171d0ae638985c10b660e6c1c682b90ea21b9432a870e857305f40c082ba810316cc0be838d03021bac040875105720aee35c86b701f50ae604085bb072a1bac396817d02fe0ae415d811502261bc447542bb8dd616cc1c687510d421d4c0c1817f0faa0aec28c837f022221142338461123a189c48a4519860a13fc17585bb072a1bac39685e10eb6147c28c818302e605fc2e2839f07061dbc2ec87f121c21b5438b84cb0e320444422823512391c660c1817d10a208d44c342bb8b760e54375872d0bc20c142d9838d0ea61d44350871905751f560be817f1312044448f45e182fa05fc2f04719830605fc1bf811106be211447d84670c5224721bfc18302fa21442338461130e189c4bf430582fa05fc0c0888f0222225a15dc37b06fe147c28c817309fe1dbc3f882ba85731bac2d9838d01021d4435085bb072a1cb40c1817d02e617141cf8181057243843f78305130a21bc55088b5153e2a743ad833f05d613fc11a87190ef61e1c22d815b0613031c09a80fe860b060c0be8173060a0c242fa810f135226ac42b87d5134d1fbe0c1817302fe060448d893d1276212c4498939060a0c243eac75b05d613fc11a845b0e331fcc15dc7150da90ae637585b3071a02043a886a10ea616ec1ca872d02fa05fc2ec82bb06160c141848719057224ec08789a8857317d4350818302e605fc3ae82eb09fe1b5c3f387ef0fe6459c3ef845b0faa0e0c44e810f0b0a16044258933126e0ae4115862d0d8223e244ec615030605f442b8a490456269c31489588fab18540c1817d0f72043c42b8a4908c2269c31389988f7318540c1817f1096292423089390c4e24ca38cc5bb072a1bac396817d02fe1e6c38c893c8f37043c2b089aa8beb05f40bf8181113a043c44943838eba) (q (ReplayFast.packedGroup 6 0x18c2dd839509ee038c0c1817f009a044442280ad123a119c11a817d00c61e2c3ac80850af60c1404081730bc21c342ac8cdf0c72335c09b87d505d613fc265876f0e3e1fc436c4137830605fc4228b8f005600a448985f911dd038e0c1817f009a044442280ad123a119c11a817d00c61e2c3ac80850af60c1404085c1073605cc1ca85bb0c2a1d14404880b0fbe191c2ec80ff0e5a17842ac876f09fe1f5407186e881ff0e542dd89cc81c719a4402911b101605cc0bf85590e421dbc19c84f912021a3448b40ad82fa05fc031878b0eb202140c1804d02222114409857b060a02042e2839f0c9a438430a85d9018e1d142f0870d100e202c4068559219602b43ea8619057623ba056c18302fe21140b982eb09fe1b643b7871f08c2116c48a822b0c5623ea031c085030605fc0268111108a204c2bd80810b820e6c0be81730b8a0e7c056891d0c9a43841868627018e23ec48a807501c61784115806308c22f8c3ad874918862f743728bd70faa1b44369876a815b05fc0268111102605f40c080ad026e03fc3ea4137830605fc088884511f6119c3af857b060a05cc27f80e30f76453c51d40ad810a013408885b3071a02b43aa87530d42196c09b87d501c6013418284ff05d6060c0bf8111108a119c3af857b02e60e542dd876f0fe21b5433481578e5e1c3a09bc17f0222204c0be818101ff147c10680fa815b060c0bf8111108a119c3af88130af60c140b986150c5a245403280e3015a1f54106891909e61de2056c4ff0159038e0bf8813072a16ec2ac85551242245c070c3e70e5d02b60c1817f108a119c11a875f0b8205cc2e2876f0f761f8c3e18647086617642ed83b707d2244a042c18302fe0134088884510260c140be837d06c6056c1af835b0f1623ec486830d0a3e24743ea8467003a0382026c17d02fe02144c2804d153a02b41b1835f0f160c3450840ad82fe021448d817d130a20942e2839f009a2a7432690e1018e065c19f85610c2a060445a80ad153e13fc17580e3030621bc040817301fe1e2c2c38745101620343b7845b08c208ac544862b142103fe2e2839f0c9a060c437817d130a05cc186862714222a24115858508c2132a063c3950b760aca026c181010a22d40568a9f09fe0bac071882502fe246c0c1886f02fa26140b983950b7608d4233804d032e1cb4397865501fe031c19b820b146103fe4128181116a060c437817d130a05fc1b1815b06be0d6c3c580e1142229641178029147226fa063c0c708ce08d42658385026e457c07f40c7846a031a026c23509fe0bac19f804d018f057c0ae8385032a457c184404d867e1584233823509fe0bac26585a902b61dec0638135009902b60718085104a060445a817f1236060c437817d130a02042e0839b02e60e542dd82b9015a0b9c16f82e3137e296451886190a3e2a743c584670b0e055c39786e50746065c3508a790ac213f44964157830222d40bf891b02fa26140b986690d1a1a1c54781970abe13e448540e3810a20940be8985010205fc1ca85c50b760e7c3af875b16aa2a740cb82ab21c102b6042837b0572038c0c088b502fe246c0c1886f02fa261404085c1073605cc1ca85bb073e0e1486f916b032a457c13f911b0c3629e405689bf005219f454781570e5e1ba40cb85d90be6073454e818508ce181c04389f100620812056c08506f60ae4071808101590dee412817d130a05fc1b1835b0f16147c52c42b982fe021448d817d130a0e542dd8337067e28c435c8196815b060445a817f1236060c437817d130a17040b9838521be457c88d827f14f20e8c0ab8a8f09f202b407f427fa2be065427e858082af19a434281970ac21c82071c18310de08c411a89bf0c322a72042c081030605f40b9817f0bea055c0878333103a215c042859d0b4a168427c84f309fa13fc4d189a5131e26a4071820d0f1609fc15c845b046208d44a68717134d0ae62e0817d05ce0b8c4a689690d1a0e8a13fc5c1073605f440687ff0e861a8437286690d0a123a106c5c10b660e6c1c686b70dce229437240e382fa20740bf835306b225cc28f878a810b05f40ab810f0306215c40e83330bea02041cd817302fe0e54106894d005208c417382b90f1602144d3875f08ce09fc1a989730a3e26a42ee837b01c6021c05480ab0eea25a4865861b0db22c64334818505590dee1738231005205f40bf8395073e00c401981350d3e040c1028783030a1e7c58c427f85ce08c4014838504fe065428c4085830605f442b81730b8a0e7c3268627061a266403a895908c220f41aa8b4901090ae62fa82e7030605f40878857046200a419981730b8a0e7c3ac835904fe116c1c28135101a0654043859f08ce1d144d386150c9908360be8157021e060c42b881d0bea02040b9817f072a16ec15c820d06f60b7c17582e312e626a44b48619134e119c28f878b0d261a8435d89a50afe1d0c405876f0f361ae6343872e8d2705f40bf810f103a147c3c5818310ae119c19985c1073605cc3c286e7219e1e6c4d5870d0bb219a467487210ff61ff43ef876f0e7a292228fc5c10b660e6c1c686b90dce2294867420d82ae043c0be881d010205fc106835506a60d644ac89730f1606cc18689a70a3e26ac314862d0d261d762d9839b071a1d4416c86630e1d1a4e3a48605216a0fd466146298b66) (ReplayFast.packedGroup 6 0x210c01488e70ebe08d4233802b010a1854043878b01fe0d64396874511d6201440488010ab20cd488d87df0f761c8432384ff0cd2176437488e8810f021430a802b02fe01340318115030605f408988430052239c233875f102205cc1ca85bb015a021c52487e30ede15642aa88eb01c22382043c04d00c6045408980ad010a00ac0bf818302fa210c01488e708ce08d43af8181111a02042e0839b02e60e542dd839f0bb2021c35087490e5a23ac2ac83350c0e1f443e9876f0d3e446c86587210cd21ba447482eb0bba0b941c288cf11aa0d4c0c787b711ae0b3c0ef40878bb202b40bf818302fa210c23382350ebe060444685c107361b9c47482eb010e05fc0c1817d1086060400e888c810f05fc0c1817d1086060444681730b8a16ec08087830fd61db43e980870aae00c421188dc810b00ac0bf804d00c604540c1817d0226210c01488e708ce08d43af88110302223404085c107360e542dd80850e5e23ac2ac8335017a1e2c386835919be18e466b810309e613f427f88e311b623a437285ed0d66173a081c17d030205fc44685c102e61eec265880105be0bac3a188d711d21a8486740bd8b760e543978628815b05fc0be88110302223427984ff11c608344744085805605fc0268063022a060c0be8113108600a44738467046a1d7c4088181111a02040b98669010a23ac2ac83350e421ff43b784f909e613fc47088e311d21a3410688d50f160b8c200408582fe0134031811502fa044c40883950b761cb432a820b0b760e54396802b02fe0134031811502fa044c01488e7139a05fc0be88d50b760e5439686550306210c2338811030222342d98173071a1d5435085cf07ce1a0c47080d911d2155405783830c723022015c04d00c604540bf817d022620440c0888d0b660e542dd838d0aea15e4471878b00561d543a986c10d7a235c2e7870f0e5e1a3c34888e111aa036413280af04962fca015c17f009a018c089811502fa20441ca85bb00560cd419788eb11aa1cbc041c69104e100ae031804d022a044c0be817f0af21e2c2bb88df0c5a234c1aa861503022234408857511c6083447482eb0306210c01488e708ce08d40408173215a176c46d83c302ba0e8465881bb00363202014c04d00c6044c08a817d02fe17141cf864d005215e42bb878b0c4e237a014c04d00c604540898085010605f40bf88110b8a0e7c32690e1018e23ac19a85590eb6060c4218181111a02042e0839b02e61dbc2d487fd0f421e1c39086690052236c01580ad11d21b945c787490e1902b6334817d030205fc44685c10b760bac3358103017a2382014c669010a05f40bf88110b8a0e7c87080c711d617640c18843030222341cd8395015a1c5c47488cf05d619b4014823116322354081818501520ab2042c17d030205fc44684fd09fe236c05688e88107018c0be804d022a044c0bf88110b8a0e7c32690e1018e23ac19a875b0c2a060c4218181111a02040b9859f08c2119446f88db01c618ac056878b11a623a41ac822b05d6431a031c04d0102060c0be817302fe0e542e285bb073e0c14031881911b221440ad80850faa0bac041859f08ce11844c3897f0c9a038c31583190c2a1e2c4aa85e106c208ac19f90c68107013418280850faa13fc175815b02fa05fc03188d90ab6060c428808102e617141cf80830f1615e43b785a910161dec3c381110c9a18543a2837d0b0206544bd80290e2e2522088c04d060a02143ea84ff02e605f40bf806311b2156c0ad80830f1615e40cb408382b6013418280850faa13fc0be817f00c623642ad817302ae16a43bd818310a207344bf827f061a255411580670222020a13fc17d00c6056c0268305010a1f5427f817f11b2156c0b98157032f16a41758183032e21420e6c15b009a0c1404287d509fe05f40bf806311b2156c0b981570b520bac0c1885101c6065e38c801d032b1e1c3bd855c82af013404287d502fa05fc03188d90ab60c142ba851d0aee260c4bf815702bf18b40f7415d8e9217042d983950b7613ac33080a10e1e038424a415789fe05f40bf88d9103216cc1ca85bb071a1d543a986a10d7a1c3c2e7872f0d2219a43478961146e260405587c6826f29440ab40e38b8a0e7c313864c810b056c0be8063103201340bf80e3026e02142ba8579130608343c5415b82fa018c40c817f072a17142dd839f0ebe1d643ad89870f16262c870822f0e5d04de0be806302fe236440c804d060a02042e0839b09f213cc27e8981130625ec106878b015a1c6408881370dce1ba444c86bb0d0a25844b885e1067202ac171835d104d04de0be8819041a060c42883950b7617e44a48029139a2e3a088c17d030621440bf88d90b8a16ec0188035084625f2056c5c5073e02b2071c17d030621442e2839f08ce11944c3897b015b17cc8704085809a05f40bf806311b2156c0c18851060a05cc2e2839f0ede1f442d487fd215e1dec3c38085130e438430c85f3129225ec11882e70b010216026817d02fe018c46c855b030621441828081072a17142dd8235010a19a439785e10c0a181c4be869f015a258443f8031084502b60be817f11b20cfc0c1885107360e540568031064e021c0548029055a063c4a440ad8b8a16ec211408582fa060c428817f11b20e542dd82e913161cbc342868713022584171874080c7))) (q (ReplayFast.packedGroup 6 0xe7c32b86591856307c29080af00ea05f40bf812d0052013404080bd0dde048c0f640bd8c2a05f40bf812d0052060c437905f0e8e306c115821b0a2d02be014817d02fe04b460f8c3b00ea0e6c1c681ef0436306c16c82b514d501d60be817f025a00a40268c27010216cc1cd83950b8a16ec1cf838d0c9a30cc0578755139a1cb462080bd186e195c03a40bd82fa05fc096802918761ccc026808100562d342e0839b030619a438a80590dca251c5a18b3d11162aac1988033168a18ec3688830815f0e7c1cd8395071a196c32e8c4100eb30ac031c52107e901360be817f025a00a41ca85bb216a07bc0f6842507fe081c0f88403009a018c3978c37015e02f432d8074817b05f40bf812d005230cc2d983950b760e3461d8755143e273462040af82fa05fc096802901571c3c03ac0591881018e61981ef040e10941d480630b9e174486e8c2e80c719543298c41143e30ea026c1ef216a05f40bf812d0052110410d8c230036306a015c02902fa05fc096806300ea00ac02683a90156057c85a40ab8b760e543978c330c7208bc617404d82fa05fc096802901020134043c1f103d902062048c26809b00ac01ac7130c2500ae03a80350b660e34043804d00560ccc03a8731006a018c0be817f025a00a45a685c1073605cc0c086150e9230ec38785c90cc6198432a86e5186e020461786cf0c8a190c4d488a10ab61ab48ff835305be15d427984ca810330dc1998637030605f40c085d90bfa02bc04089a9114225b442d855b015629248ee813c815f307c1cd839504da0a940e980ada2f2306a040c18302fa060404089ab10ba228c4b78a4901561f8c3c88776810317040be85bb0cda19ac25c8966805701d401a80630c6e05f40bf812d005217041cd80810e9230ec056898b0e1e181c2e486630caa253c3728c37131219b4367802b12c102b60568035010201d43a4817d1032018c014817f025a17041cd80c7185e1b9c4c485db12f617042e283e0815b05f40bf812d0052309c204897d010717142dd8418810305f440c8075006a018c0bf812d005216cc1c68c330eaa18e4617865b072a16ec09b407581fe00d6014817d02fe04b42d9838d188200d403a875301021bc437789ac8103231c4c2407582fa05fc0968029188200d403186050b8a16ec0338081130a25f44aa86ed00ea2632040c17d0b8a16ec37886ef132625644d680758c5a42d420c4067840e07ba01ac17d02fe04b40148c410b760e543968063009a2d342d9839b073e0e344d5898b0ab61bcc19989b70ea61d44033803506aa0d4c183895f12ee307c31686c101be42d46158521184d00d60be818310ba08d40b983850f2204fc01980350c25019e0c0817d1146208416f82eb12ee147c4da4063805205f40bf812d03060e542e285bb073e018c3968c4100ce193403a89ab1316217437989b7061a189c057808112bd01d61cf85c502fa16ec1ca80630e5a00a40bf812d1882019c87085b3071a1c5461b8083130a206437680751319020e2d9817d071a1bc4377881d135a01d6528875080cf261c4d386f11361018e0be817f025a00a403180ff00ea0c344cd862d00cd01d607f806302fa01d44ab80e312b501d607f8063009a00a40be817f025a0e542dd818100ea02b4057889f103e26c4041872e815f05f42e2839f21c2189c40d80c7133d02b63a4817d02fe04b45a685c10736060c0b9839503021c4c2b0833f0e1e198c32a86e5186e02b4313897f113621544ce835504560bac3368385010a2592056c33f0ac20e6c0c1817d02e60e540c0889f130e21644d7835504560bac336838512d602163c880ac80eb03fc031802902fa05fc096806798661cc430f4063809a00a40be817f025a0e542dd8063139a10940c1817d0b8a0e7c04290e1061a01d45d980af10ba019c4af40af830605f41ca85bb0e5e02bc033880f018d02be40b8c42810301d404040858b760e540be89b10e5e207c0c0889f02fe020e04183e712d603640558be680c716cc1c687130e1a021c389870d084a1bac014817d02fe04b42e0839b03061d2461d870f0cc6195460f86e500c62ecc03a830d044a306c3ae82b512e9018e0be817f025a00a461b804d169a060c042806310a2261c033830d12a902160c1817d10ae269c186883c80c70cfc2b0839b02fa05cc1ca81810aee018c0428461017a0c3444a895d09fe19b43e880af12a502f619f8561073605f40b983950302227c4d784ff0cda1f444b580afa15e02b615380a9027902160c1817d109a0c3442c4063867e0e6c0c1817d072a0d54033885b0cda213c15380a90eee1e243d7830e809b00a40be817f025a060c2e2839f11b223944088843009a239c32690e1018e23ac3788c410e1a0c343138084809b05f40bf88e511b204b401485b3071a013403188eb0de2310438680878b061d52031c17d02fe04b4014804d186618e46178811072a16ec396872f045e2732026c17f02fa00a4096804d00c623aa042c8d300ea237c040c0671765018e2dd83950e5e05fc0be88110302223404183e711aa238406c80af17cd013631b817d02fe239446c812d005217041cd87130de2181c62088d10e1a1d243878c3b0b92198c32a86e5186e23a433686cf11aa00ae61787b70bf900a62e0839b030605f40b9817f072a16ec0c08081009a018c08a8113111a) (q (ReplayFast.packedGroup 6 0x10cc27b427d84fa0d6e1ad801b06690c26053826684fb13dc18484fd0aaa157c1da840307660ffc1fe83cd0a5614dc21a827d17ae157213ec5550abe0df41da840307fa10d41ff85370a56145425e85d70bb20ed41d984630b920d7c2088279050209f42798acb0e2a0c0437a867302461d64399873909f61b5c5dd89da89e72f8c7448e3f0172029c25884f286fb2f4c1be42e98b920ba42a090b508d2165c22c455f8abe15b600d8e928abf0ed420183ff0a2a12f41af827900363a5c73d8acb0602048a2aac5551ce9157605c84cf079115561da840307fe12f428a8e7906be2b2c13c8301024639a227ec4f71caa2ed427e837d876a100c1ff83fd0a5614dc21a80b9099e0df227ec01b1cb113de27e85550ab613dc20f89d51d3e116e4ea835f1d1609e473e80ab0676116a2adc0131a19155628b82e30aa73aa41c2855185020d7a28fc3df09ae0f2228ec237044d146625c850d01a9145e1718e5c89fb0d6c1718e6e88cb158c2b583fe866f1c5418586f886130c242e48465066e0cf41f0849909f3028487143e187c2128c26cc0131a2d0cde19b84990b9239d473584a3095639bc716800901361f6406e84d9099e053405c90cd0bad0c261848465066a10cc878848309ef275474c433593aa3a2a184c46506120cd422090b507fa039419bc49917ae12ac19b44f3899e124a19ac5cb1d26128c2558e8d225e38c2184c465066a13cc18484c5067a120622090f4867b004c689430989e60c24240833d1d25120624785c9076a100c1ff83fd0a5614dc2208bc3017202842698d13092606fc25892111c610c2618483b50806120428a83fe89e72edc1558e6a8983002406d44bf8142172c8948d08891f10dc20a83fc8917134c249446787a245f2232c01b081d1186192812288b72754750440f802a343a19ac5c91cc60d6472c840f094639742708334886713841be441fa28a0df2207c1031cb22ed415544018a8212f42d390b487d3158c05c43e79cea0f860098d1c8747275474f438593ae38d21c1c9d705c90df68d183b286f70c8c4d04361898216d425f435f876a20d433c435d89320e921aac52108120d521adc9d51cd90d6600d8e5486af006c73a435587e2278c1d843538a42415219ec44121120ff219cc92b1d2d0cde0c0817f01b22eba19ac49909561f647154331a25e38b2197c3d307650c9e10087608633105c05c430f8a9a00a2186c30b04a10c265e682ab1d190c1671a84ab1d510ba62a084bd082e435a173d11721690b9625184a51c750b8e24282df876a145415dc40307fd0ae62558281076a100c05b90f7026607c402d42b383f6084c0f542ab888226ca14ec8b903dd09fe2ea8736824f00a40934275814619fa138c217036d0996448840e849b1d5c0dd4235841e2ada118c56105d108be33291e084570064519420d8002286a105c0950f91077e004824c839b02848fe41978f3a1fd20cac09f067905ce0be86a882c7174c327415f8cb2122a0aec21b0c69047e191811e8157027c055408186d602020adc2ff04e9055e05385c2826f14448da412d8cca43b2091c665217d033e2b780ce822b100c1fe411383d628e41334111837206ec0e881cf13d1040e4ea8e5a81ff0d44071c56d0e5903862ea829d0345037e16680df14ae22ea06fc2cd013e22ec13583410559031e1888852817b154c2d58550815f0b5c0dd40ab8cbe0b4413340878cb21a6a040c7050b1a1d4a03ec17d0302000407b40758e1e1c3432d87c080cb19742718496809b112485a40358e661ac2015c5c50b760ea420c4029810e00ac0be817f025a00a4026808100ca310401a870e80cb05f40bf812d005201d40268081184e0e6c1ca839f071a01941d588290a4230aa032c17d02fe04b4014804d0102019460b8613005605f40bf812d00521c548548c3680cb00ac0be817f025a00a40268081072a16ec032802902fa05fc096802b00fa1c3c6208075009a0204055861312221bb43778a7e815705f40bf812d00520134040802b00fa184431b870f0b660e343a980ab0ea102b62e886db0bf502ae0c481bd010630bc0e08c1b010b086c0db40838ba21b6c2fe407d82fa05fc0968029009a020401a4075809a020a032c72f015630da015c17d02fe04b4014804d0102309c1cd8183072a17142dd839f071a00ac32d86530cbe19743968c41186e307c61587150a422b9420f87bf182e0a94317402b80ea05f40bf812d005201346138081005617041cd83950b8a16ec61d80af0dd6273432a86630cc21bf461b86e5183e021420f80ad00fa0194572855b125d01f661b871d00f902b62bd83f4810b060c0bf87bf182e07bc13c821b015901f661b871f183e0e341ca839b073e30ac2e0818302fe16ec042807d17321efc60b82a504f212e42518a34810b0e6c0c1817f072a2124436887b06ae19b41878865010a1ec203ec07d1502017c0b1407d983e30dc5a681730da201f482f86a7183501f61ab807c80cb30dc0408b4d030605cc0bf85c50b7601945cc841f150624bc577887d06ae0ccc368807d80fa1ec41874065983e30dc1cd818302fe0e543df8c17054a07bc43c82790c5a2ecc51f806510cd02be0be817f025a00a462080af186e05f40bf812d00520134040808700b102be2d9838d0ea200a40be817f025a31042dd83950e5a30ec0268c270736) (ReplayFast.packedGroup 6 0x128c20880951a49022625182e680af054c17c82b90ba2028400a83fd003635ac04a805700d602242c1c1b703760b0c0f142b985f2027c15c44ff8616416a033c30100cd0ae627f80150b060ae404d8da5097b09e43ee42b98572369469a80a5097a09dc6a5830d1b710ae600082b90c0f028469745839af6360404d85831a5113fe1ff8515002a357c6ac8d53014a12f469d83371ac50be617c81530ba20ffc27f80150be60f441d984a5012a0ff422480571a6601ac63381bd038206dc69345f3812a0b8c2528d3089ff145400a8095090a129469242f987fe145483a82e3094a0b7e00a81f7812a34d20a9c04702a602847464153808e024404a8e30824313fc1d84091894a0b7c2d14047812a0cd4023840302a617444f682f8808f00041ff83fd00ae11bc04881f70726048402345a985ae06e217cc0a11d49054e20185d113da0be41da4057800216a402b8055069e054a2f6c30b20b9179e18584308bbb09ec05a45a980020ffc090805486b32a341ac83b08b4f0f4c33745a5864a07b22c1c0010571156e3de870e89ff1cd4308445b8ba2088415990e10c650f8625184a51e250e8e25282e687070f440c489ed06b318242f342f9894a38da0a9c15300a20be2023c153008e0be62b483fe8207014c02b857302a5037e0fd81ec8187030c06f810285d3162c8e040df8b52037c000858306b1040e0618103066906fe2ad8e54820717240df85a523d2040a06bc14301ad08f618c80b9086a0ff2081c26d020606fc13682e90b4e09b42eb82f9031a062c1d986cd03e206f41e6860303d608f422d42e989fe398a0dfc26d05d20e0c2ee818b037e17b2174c2e904da040e1d1835f02050ba617483e10bb917b668b84a31a390be60c58677037e3472174c5d705d20be400485830b9644a41e490f508d6026405f83df054a07dc1cd85da85f301fc2eb85f3055a0e6417a82f908b50ba630385cb05d244a430382e90bda175a303ce5d07060b8a2dbc5b70ad607da22dc3b508b6100c22083fc88b70ed41d98403079a116c1fe45f58b920c6c135836d03dd17ce188834903d917b61ab85c900fe0ab41cc82f505f20bb413583250646178421a83c30882182a2f0d0b507fa16242b2854c8bbb39d42518e6e8bb710fc18c45c380a62bcc02d445b9916180a19ac0c308b60cd22cbc17f0306014a2c1c34b0692160c2cb45a98b9644a406f459787260d2c1a489c68af70ff42c5854c88b7275c06f435b8b6e11621acc09914ae0a9206fc5c901be01fa1abc349068207b219cc45b042e15ea19ac0c306b60cd42d285cb067244a42cb43398b4a0d5c255801b0b9644a4716433581860d6c2d283591d260cd45e1826d08020ce21acc0c304da0d6400d85a786be39d22d2c0a7013601fa27fc3b50cf2100c38a84bd1ccd0d6e1ad84ff0b4a006c73745a589460d5a2d0c2d122090df61b6802e86b70d6c171837d1cdd0ba6000826d031a0ed40f8840307fe1e9402d40c385d2030a2cfc51107d5167600a8d1685d3275c17444ff9d26128c74642e98bae17240b284ff05d2165e74984ab1c61161e2de841903ed16161ba86c48b07016c23a80528b0312fc10d82b3037607bc219c365011d0c6620a8318860b10fc50e42e9802a34242558d1c82cb0b9418240c38866059406181650866172405084cf05d1114e1b28452899f1724267456d868a054a2a9c20714ce062a2a7c5b7143228522a0c6ff0a81133e2678a29092515061a3872a89ff15fc174c0a109c20ba20b2c9d702c903ae08280eb037206ec11c81e289f70f4c44044f98812329213ed0b508d2153a0b2c43302ca09f2261c2c30f6a06e2229c367037508a62d585ad098505962e4816509f208a42a980a10926125c174850d0b5a03e407b82d302e2150c2a042e98926160424b42298b060ba20b2c4d30bae176427c84e304520ba42a98cb30dca05940dc8363837a062a0b2c5530ada114c07980eb05a61d540b284c3091215ac2c241659486259c4568a4705d613fc2c3836302ca1e5c865835f0db1114e2d585af0b2616442618a47147a185c30e8a412372283a174ce631c56395c13d86790e2a275473382e91cb508a627c85830b62154c2e482af0142137427d822908a612242c2c3ff0a8327541af8e9e88a716dc24a852b0a5a114c1d0815c89f7154c2e484c3092a150427d89d5144a38ca2c1ce631c56395c13d824f055e16c22b6c35f1d6d15062a0848f0ada02e45228bd70e2a2f8a061c00909c2026c2e487d921ea11ac24b84b51452162c06180b9030203522a9c5531c7609dc74245818ac6130a2bfc4cf07be0f222bdc327011e083c625457786ea1d4a2b6c5670e4d12fe10d879888b707bc0f581b70376075c4e886a2886709f422d84bf083e3aa42198e7f0abf09e41af455d97923a742aac21b049910ce2e484328aa709e41408e2e8a2f09e4279445b897e154c22d82e30745116e25f82e308b513f61e983d11a3113ee4ea8e7c89f3172406f44f389e6062a27bc403222e0ffa279c1bd2322093a25fc5cb2286397428b8e5b153638aa219c2cd1175104616f8994866317b4363427d866209f21c2c01b06790e0e73184a31cb90cc61c183310932172427c4331866215b42558013097d0e0e1c283831d510e1625184ab07090df600d8e8c8663172c73a84a309560cc4737427d84fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104c09a89048ee3011c3b882b90f2e006472d47978e86011c22d80191c66026c74c43358e860cd43b884ab06be011c1d983d31aad0d7e13d835e8ee3011c3b8801b1f0d1dc63a1804708b61e5c0238778866b19a41db82b900320cd23a1c7430baa011c3b8801b1fc11dc62ea87708f37025476d47978136006c7ed4791803238ca3c4c0a120551dc602382b900323a7a3a1c0470e8617643b885d1012a1fa478f4783965e1a123a1c7430f06011c3c3c7e90f0b02847d64783812a011c3bdc0a11e311d0e3a184a50f46011c3f487708eeb0f4c6cb47438e86025402387751db51de600d8eec8eeb011c00c83831c66070415c8eec8e87011c35bc0951e35030e06185d30baa027435b84090e862c0c8c389ed1d96026c7b946b78d6e030c2e9809d008e37a435e8f688d6f030c04e86b708121dd43eb8b030ef643f43bc477b813635123bcc5d313da3b2a3bac0c3013a17543a1c0191ca20ae400d8f508d6f174c2ea80471eda3da450183010d6e3d9c04d905b1d8d1c863b98a0281871dd4061809d0e421d0c22d90fd0eef02843ab474384f2011c22d87428e431ddc39b87208eef011c6f486bd0e4d1dd604e86dd8032006c36e47719f6217447d747439ece026c1af8ec68e573b2c2e88ece8187011c04e80c30e42006400d872b0e6f10244f6472b9c920ae47a440c3813a011c33480190036030c15c8f4913aa02842518f4a8e43011c39380190036028404a873715361c82393cf6d0ba23da2023c0a1008d154604f8f96808f15443a2872b0aa2011c1e8801b00320254337873486c33e2415c8e5c808f1d0c3958551008e174c2098095230e3c92023c2490e5619a43938551008e02747a0809502a23b741b0807f026a12ac13d89068e57154400d80190e56154439380190baa397415c801b1f111dbe3b78fbb0ba640d23b7c5d50ba23eda3b6cf410baa3dda348c0950d211dae04e8f4a8ebb027c80585d1200d1c9e05087268e8b006400d809f1f8a0ae473f47278e8a1d7439381350e3d1d7604a85510032006c39a4757812a027476447278aa2006400d809d0e4d1d2e75282b91fcd1d1e05080951bbd1d160508743808e15443a0c0191b920ae400d8dfe8e6f3dcc2e88f768e6b38d415c8eee8e573aa415c8fea8e4f392c15c8f4a8e4338a415c8ec08e3f104c0fa803e8e3b006400d871e8da3006400d87208aa3025423e85508d67129425186468aa31acc36885d30ba21c7400c801b013e129439085511f060ae472b47219d0a0ae47e446d18d661c7425287a30da11c7e04f809d1e8a0ae472246d18032006c04f86d11d011c7600c801b013e38bc15c8ee88e2f027c6ec46d9813e3c02368c2b91f8d1ace04a87170da2174435985d311520d840238019013a054400d82490ba2174c03f86d70db21b7413d8135120d05460a883450e330d3c0f647178da2174435985d31152011c6fb84111ba9156e2ea85c90a8e17a419483ff03fa156a379c525066d1b7679d82b91c811b5e76a82b91c551b4604a86d10d7a1b4436b85d50dba1bc620983b48d63006435846dd894a128c79846d99cc60ae47c746d78d661b4435e80190036397c15c8f8a8da3025435986d107a2011c36b85d510ea375236bc6b30da20f4402383b3094a128c6f146d1808e1b4471384a3012a10446f046d584361b4e0f58193036d1b462ea85d11be91b0604e8ec08d67025435946bd882627b2359c6b30ba21fa400c801b097a3bd415c8e3a8d73006c35846b789461e8a359c01b0032011c35987e913da1adc15c84131bad1ade2098dbc8d670244358cef1057238da354c2790efd1a9e10d80ae8d27086c25f81eb036e08fc1024691813e3bfa0a9c09f200d02fe0f081a0808f028404a804680af02fc02b8226817f07fc000823b04721efc05f81a080af00040ff8597046a170c05f814b03420744047404780ae07fc000809d082e280c2b6805b0806011c0a986930d211a7e3df823b03fe00042e14691812a174c81a83d1140607fc000856d00b6100c1d84057812a1a4402381531f760edc02b4691812a011c0c28153076e1a4402bc01900ae100c349c3b50fae12ac6974691830a054c1db801900ae100c3eb8da48d1f12e406c435f89560d7a346c4ab0aa11a1e2a390b4808f0284023468584ee062a023c0470572054c00d90728d07172436e86c2808f17541db80468cff0284803467d856617442ea821b0b0519ce00d8ef0882f000420b83ff0ad2016a336c0770b1e1532335c44910f2088485a87050c690be624782f8808f006402345818b02086c0dd82ef036d054e04881528c8f025404f8f0482a7191c0a980890baa0b7a323c0950032054c32383d1241210942ea8e3b08923cd486e8c67040e06f40db864f80363bd2323c1530baa174c32284a3090a14541ff84030fae34c2322c0951e61054e1db801902a5190e04a8ed68c5f025476f4629813a3b0a313c095013a3afa30ec0951dc5186e04a809d1d9d186604a809d1d9517ce04a809d1d99054e02b85f302a5185e04a8f008c1702547744609812a3c0a2f9c5d108060ec41e983d10be50ae62e682190e962af20a9c15300ae100c04f82b88abf025479a42b9802a0ae422d83b5094a07da22dc4a30abd0ae683d8d8082a7015c20181530ba20ae41d842f98892116a15cc3d307a2356a0a9c0151abe) (ReplayFast.packedGroup 6 0x1e1c05740c5812a34b203fc35f018a1f1c03f810d0002039420b86070baa174c3df80570c8a128c4a086f11bc1181e3e380011282181c25e90568c0f00044a087c7021a18bc3f18607101a16043a385d103ef00440fb474798063004602879d1e6626cc1268425040e0b8c3ee849f093609cc13786250c461cf439f863b0c7a132a303cef50ba23bc220bc001082e00444a0860681cb03143e3807f021a176407286690bae1efc02b810f0f7e1dbc3a3880f0197104c06540e586be031403f80010eda03942ea87bf0abe250477a8c0d0f6903962ec800101ca25043cb876917de0aaa3cbc00112821f1c71c80111a651dc620981f5024103962ec85d70f8e00043ab89411c561fac0724757883e1f9c3ee840304da1d5c1fe476d8bb20d7c062807f0ece1db436a87688edb1d9c3b6876f814200043b7476d80021ed44a080a117f91d5e21287bc8b030b5c274876d23a50d7e1af8757018a1f1c03f84bd002e00042c085d3128238da3b7c9411e4d1d5e062807f06be1d5a317c62f0ba218723abc7c70002250400b87e286bf03143e3807f06be1d5c2ea841f002e025417247578f8e00043ab82ab1282005c5d747578bb2175c3e385810382005c2f286d3812a38e22c0c001002e2504715435f80fe005c20b405780ae0d7a20bc0a1012a2002062c07f0d7203140c28757021f128c20f40c580fe1ae43cd84bd0d62174408786b70326160406287c30c72107c3f38499075a1f742f1826d0f71064e04a8eec821f1ae400085d10d6e07043e180c5002e250471980ef889e08841e580ef00ed031600089411e3901fe08680a9100a064c3e380c5095609ec831807f0ba60d7c08786d3101e081c212841721ba2aca20bc10d01521f1c3df835f095609ec8318dcd002234021afc1ff1406105c0f5410f81421f143b88dfe80ff12ac13d90630cd202a4086824900fe175c1af80a10f2e147c3b7880d12ce02dc08782508edf31146f7830d07f23e4a062c193100a03140c280a110221f143b748118baa1efc05087c710221b4c4078207084a437475b80111b65204e0fe876090231f147f540c58f8a0312405c0111ab90316402819301421fa4405876f189e26cc155824d084a03147dc480d8f8e05f44d9824d087e46da3c3c2d709d2474c21f91b70edb06e409b80fa832720143b684ab04f6418c3c38afd04a20abc18081ed1406064c0dc8dfc8edb1e1c0c2876c8f0f1f143c348058142203440887c7100a12ac13d9063002e1f143b88dc8900b20342ea80a1002e1f14402476d8f8a1db2406c0a1002e204404887e91019204600980a10d3f1f146ca456d8412437220bc4170ada1a7a407c5d308e343d41e383fd0a0611c41f5480d9f5a1f1c72e480b9f1217547f548099442319a403ce2f0f8e3bf2065c425019519f61ab8a57054512a60238eeb0cfa3c4221ec44d087a02e21ebc3d709520eca3bcc2770ef1201681587c71d51200678c87c71c691ffe09980b689cb13943fec44b21e91fee2a383fe8fe73a4431c8e8e875f131428a83c907fe0f3420183ae8fe30aac76647ef97ce174c76582ab13663b3421284f68bcb179417143f98bb614ec298823c81cb2fac86e842501ca0fe23f5cbeb040e08241268ed48fcf46cc3e181870fb91f9678985d11e1d1f8e71d85d11c6d176e85a85db07fd13de27b80ca8fbf0f6463347d5855e32aa3e9c0971ca11f2622082ab0b8a285202bc1ff04b6015c0f547c788860e044d947bf88820aac1fe85bb0b8a05fc0c187bf08451f1625290f310e91ede15c80470f4219f47d287b7090a145423447c398ce179487947b9830e1ee22c0c0010b0245dc34947c1837a319a072c0e507f91ede21284590196162c15d45e5893218e463385e503160eb4366826d0f6e18323dec4990c7243740658207075a07ac2f181f10f731b3430787b78e261a623dac9b30f6309343d7c42501891da62c08441073e19443b447ab87b21e9e0e38c668f4b104c0fa91b28f433e8c2e88fa68f3f17447e8467d808e1604349867d19510fe685a83ff084a100c06543718d8e0dc43ed40e587f203923cec0471e1e300c1558f2e8f2f119451484ba8f2313543414551814215423c4c0950c511d1605090028e3b025477e40c3813a3d5a023c0470812030c38e832101421d12348c0a10d211c76061871c808f027c0618047003239f4061804700360ae47e14785814202747a04783863e07ba3bdc09d1e7d1de63c1824e8ecf028404a8eee8d830254360464b8ece192a2c0c5810d251db63c285d50f111d5e35885d50f351d2e04e80a10ed91d0e050809d1ee51cd6050809d1ecd1b5e1dd83b08d7302543bd46b1812a3c7a339c52307ee0efe1df8836866b025419a464f812a028476e4361821a02943ab4335813a3b1a0a8c4a303e5030e061801902a20cd42e9801b081227b454d80a10e950cd60a880c300322a6c00d80a10fd20d820a8c0c3081200640a885d3012a27b435c4151812a030c0a8801900361b5c050845b0e69054620489ed012a054433985d10c9d05460d582b90e6e1ac42e880191c75030e3a180c3008e0cd4255827b02a2418c00c8dc70572006c6fe41518e860cd40a8877194060c0482d4335808e0cd404a8778866b011c15c80950f2105463a18669018604341248047066a10743b880a904f601fc0a8835f1be6)) (q (ReplayFast.packedGroup 6 0x30e04f80c28cff08340308b010cfd1bce04a8f228cff015c3e2867f0c9e001404a8f230a4a0c2c82f8f21090a128c47686b08cff1f1402b864f000a000404a90c102423c82327c09f0e390b6e816844f1d410a0e7b680971e3d0836106825f04ae0a0c313425787da025412b4283841a0824030825f076e0ebc2ef85250de60c2c516830d22962cc421886fb0df2126c16d87390e360a0c26687cd0f51177e04a8ee6875f015c00285cf0caa18742518483075e12121cec5e121e9097e10680610f3610242ef85230c4d08363e2806180c2083412f80a10c9e1a440d5839c84bf097c030c20d0142018438b805700021c8433f87c7002239bc5e682f88e4336843e380111d491c5e3e386479cba0dae0088d5884bf027c050820d0356097c8a080a900ae0daa12fc7c704bd083638b80a100c2015c000820d2146191a38bc0a10026428c6ca40ff8d3603fc34b46d987ba193236ac08f10a60c740f3467f97020be46b54647a04e32d417c8fda8c8b074c042462f898a00d217cd12703a6069c50281a485c309ec495425994ae00ba12bcbeb1db60aac770406184ae0184348425780c2028412c82f900ae095c0de85d905c21f2431785e5812a3c9a170c05704ae06f417085e50b62086c15788888bcb460481442e18c72319c17083d91b290be634882f9073b025402b8eef06d72a5c3e385e485f302548518f1885c3015c000840905c109861b5875484b3018432740b78ae2108a030c2f90bb21f241ce82f900c2028405b878484af00040d381a5037206dc0c38a5704ae0db413040b780ae096432280b684b32a5c00081a7030e09643234645837a18ba1cec2f900c202843b587c7002e0e72314c88503fe165a1cec09d1c950c3e22782250c650be603082f884c33234017420d8142054e8518fac81cb054c0724061873a17643e4805701420e740308645021a2a5c3148647041a098433185bb0b660c3a323cc8d0f6a4022322c0a1073a01843e38645013e3f12322c017013e39fa030c061073a028402b80010f8e18a40c381bd0c5e190e6d180111d4d18be63383cd07b20f1c5c087b081cb03948ea46299f72313c3da4061873a02840548057152e1f1c12f85e51fd231b47378885136637fc2128413026a00ec03090dc8bcb015c000801702422f3475588850ca637240b286f084bf3e2400b8e5c841b097c10681fd02210b8684682e08b03027c801439d81420e72254c581015e054c8ea8599236d03c607885b0873b015c8518fad196a221470d8413026a00ec1d880211b290be68518734830f069c3ea81b881131c4c0444121a0be0ad4180824f03de09b4103904b034d0226136869c80ff0c2c5cb4057808e015c03f8339012a18a478580890fca045625182e2811302242ec85d70cd2011c03f809500ae18a478581150c2a12a400b8e3105f21124110839d00e5045631780890bb2175c023807f012a015c3148f0b1db20ce404f8efb1e2217943ee826d030e1ef40908425022918be023807f012a015c3148f0b05c60ce2314c07f008e025402b8339013a2c0476246179c6213de0088d2a8113011c03f809500ae0ce404e8ec50baa3c4c0a88f0b0ba63c3c1f08089084a13dc78886d508923bac00b8e30867302540508f0c80ff0274023805700fe0ce40488a9b1eb10ce604e80a11eb501fe04f804700fe015c0508ffb094a07cc1718ff880ff01fc3f483388aa33e842e990168673011c02b861704f602842a884a520c60ce42e987211c210ce60508551094a011c02b861704f60c348318c491f4637c47d5862919660ce2314c04700ae3e140238bb08c2f1e842ea85d32041181e13d8fa680ff01fc3f480a1008e015c2ec8551094a0e8c21284f70c0e175c30b827b061a418c3908e191c2619ac36a8dc5002e37ea30bc057008e408c36a84491faa005c749460780ae011c33485d50f6e3e947c284491771154602380571f42175480d84ab04f6418c3908e0e80ff1fa403f441783821a121afc0171d1501fe050804700ae01fc2ea835f21fa2a6c80d435f8baa015c023900f2022129413d90630e42383203fcfa115363e7a02bc07f00ae0d7c1ebc09f0f110d7e04f807f00ae1a441af86170ba2191c359815105c61c721afc07f00ae1a44000894117e62c044038efd05563c0c00b87b50c150cce0088d7882a747542c0806d015d02d600b8fc280af1f14050809f00ae01fc05a875d09560a045298d7a8197028404f9140816b01fc050809f191a02d40a989b2816b028403f809f0665015e03f8001016a015c4a0809f0c51015e03f80b50d2208242ea86470ba600040868941013e1b645f98151100e3bf402e82ab00ae26cc78180cb0e2d082604f8642816b1f1404f80a100fe154405a82090667428c801420980fe203c0a9c425191a1f1c2208e7f201243741038209049a3f1205ac5510ba619fc053815280ff02d403f835f0c4e02740008941066612f43954333816a01fc199835f0bb2175c05a807f0c4e00044a0809d17ce1ddc3ab87f086bf01fc05a87770002250404e85d51d9e128c3f789d506690cce8518334816b1fa43e280b485d7172427486c6827f0dd431687da816b01fc3c285d30e8602d43a540b7813a02847ba40b584f612ac82d80b7016a0f5c1da8a4f0cee19e4199856105d6104c08089ef027d01fe851807e81cb) (q (ReplayFast.packedGroup 6 0x2af435b41878c8a190418585250c76015c218863f030d1a463298a968c8b006c1f0464187c2149483a85250036168c322463f8ca6094424243e18c76043404f80610d22190431f852500c2015c002830b012a3bac82f8f1511da0f8424246918c76027c030863f00c218ec292805706160254788862720ea121478a8f130932194c04442518932022604482508cff06f40da408981121be2320c5b1097e086c32081ee8c9f04e410c879903d60cac0f88a8704e119061b2832a8c7f025477d463d812a3c4a31dc4a51459186e32f8a96877b0ef424146098a4a40522f9c7330de9179e7328a1f1ccd17960098d1088f311e41f54581812a2fca2afc0171a2d132e0088da2895b06f48d344a9813a3dba1bbc3770ea911c631f86410e761ce426544419cce00446b143d7802234e21d7c6190f66023a1cec4a3149d0e560088e4886c3429426643358a4241d20fbc0111ae903c604a809d095101a604f900480c3028404f806900c203c43e38e7f032700446bd406980d2029c03090a308fa1d12034d0a300c201a43e2858082f70abc317406180c21fa403440f18f8a01a603480f108fa1a42078c0690d2205ec58080f100d2015c304864f05c6005c35980050b9e1f1c32c871a81e301a4348806902f62c0432780571076043407883af0326182c17186b30caa0e7438e843f0a4a1d1c399874d172e16ec0bf817d060215343c5419380d22c0432780571076194c35982e282f701a41eb40e5888643d2034c06921461ae43e380e50ece005c05080951c690396034806121461ae402b80050b9e039405082490d4203c41b087770bca13cc13c817b0dd60c2c3998747172e0e341ca817f02fa14543a7832b0f1505ee04a8f2d0caa3ca2078c44101e243d2072c0e50243028404a8f2a80d30cd4086812108fa018402b8005160201a415a845b2296173c23886d30caa0e74221801702eb025471f4069866a2c04086812108fa018402b80050326116c31385cf08e20b8c0fb8655073a0a0c21284430d6a018431384f3049a09cc13782070c4618943af863b0c7a1cf439f80c502ea05ec0348be083ef015c03083351602064c090845b0c4e00142e784710f8e0b8c23e809503ee0592238c6b10caa1bca0c9c3351602048402b80050b9e064c2f38655095a157c3618470895b0aac22088ab012a12b22f3c10d08fa0e7422085f30a4a179a2f9c0951e6d064e33f8192866b17cc85183350f8e1c5a2f9c5f30d821b0c30d45f380ae00142e7865502421a8403086c121460cd436f85f305c613cc24c826d04e609bc39a8747030205fc06c809d17cd1d1e4d9824d0e8710943ca47358d421b7c2f982831366093421282070c4a188c3ac873d0e7e18ec31e80c5013a30fa36fc2ab08820e342d9875102b90a0e04a8c1282430484580828304120a0c36f8095002234da36fc7c704ad048614181208cf70f7c36f85fa8507018402b80050b9e194c1418b010cf6116c35886d38f8e005c35bc0951c7519ee1418057000a173c32d80610cf609e4361830d0d6b025477c467b85062c0402b80050b9e194c358865301ca191604a8ef48507015c00285cf0ca6196c03086450cf6116c14187c7002e1ad233dc0610e42116c35b464580ae00142e786530cb619ec3908645022a015c00285cf0ca61b4a322c6450d860a0a390c52110c519ee35b86c30cf51b4e07291028d87145c03046b79e72025c7bf46b58fa638ea1b8c3710d8519ee7a980971df1191677680971e9102b636d80ad0c02091c64540e5813a0254072461d997e221470e460b813e02547834609813e182a1d7c09f0c11097e0aa80d884af025471e4209812a3c820c3c0951ded048604e80951da1031624f849b0995018603087c500c20314090818704ae015c54b820904be18741d785df0c4f149403f461d812a3b9212fc057000a430432985df0c3a149483a418780c21f14313812180c21f1403080c502421f1c0c3825f012a38b40088d2688e30254779425f813e1f1402b80010f7e2a5c23882f9224e074c2e285c1237206e40d385fd04be0a8435a90ce8c3307f455c4471821a015c54b8471086a191410384250f8e1efc30c867b012a34c233dc7c70022025471b4619a1ba1862322c24d03de07ac3cc838d0b760cac8ab870707fd186630c80110da5186604a8d32830f1f140c386c084bf0be40e983950cf6069a0c3c7c500ae00040c382f9224e074c1cf85c5072a069c10d864d152e025433d41878e560f5c3e48619030e17ca062c12100c2097c06287210d6e2a6c02b80010e6a186417c81d30c8a17142d985cd0372115c86a47358e560f5c0c3809d012a17cc5f385548e57027404a8d228e430184090825f018a1adc54d86c08d6f0184090825f1602031639087c50002015c32780c50cfe061c35b82f9012a2fe233fc0950cfd08361068d988e43015c0c984a50de237f463488848cff2fe42aa8f1c841b2df42aa418780ae00041ec87c1030d06b6329867e82430184106812103591c7604f80951e111c6e04a8e2e8243027c0904717812a005c04e8e288243015c54b87c50f8e025402b80010e2e104c00b83b51c5e0b9409086531c791c5e00b8baf110a36f233fc6db0d350fee243851507f506b610680610cfe1f1419a8409013a025438b81ad1da51c5e04a809d000a275425189311d9d) (ReplayFast.packedGroup 6 0x2d843ab801c806705f40c0801d013e03dc09d81830b8a16ec038806f0786007c1c0878103ca106c019438d803a027c869429d803a027c0c1817f00aa00ac003403780320edc01b8581006e0edc00e8195030605f41c6801b176e31f4038806f08a21124212820718ea287c64083250539160600e809f0b8100de00e809f0edd007601b8b75003a0054642401d806e2dd43ac80370b9a00dc00e8b9f0b66060c0be85bb0b8e01bc228813b0f1e000404e85970a961e1200ec037191216cc0c1817f0b7606043ae809d0142160460f8c8d0a9604d4291884b112600745ba475d806e060c0be875d177a171c3c784508ebb00dc3b38c1f0eba1daa3b3c7670b6616ec086878b0a951d9e01b8c8902fa06043bd8c1f01ee13143b3813b106e32323b3c17d006e1ddc62e81830b8e1d9a228c5b3030605f42e2807100de08842284777806e06ac3bb4797832a1e560098bb68ecf1d9c5de47778f1e1dda3c5c0370ebb04ec3b3475987021d722e6cbbd00222dd201bc5cd0eb204ec01b878b00222de23c5c18302fa171c5e140378eb20284124839b02fa0e340c0878b01ed00ce0c1817f006e2494438803313e51dee0be817f025517363ac80a104920e6c0be838d030203dc07a84e305b217343bd478b81ea138c16c478986022b2a3c2c1e500511d663c280690eb117062e085b302fa06048ba47858eb205f40c080f501ee13144e2916f00511d660c18b810f0a05f42e387588f0f0e9c87347859702004c6364781800216cc0be817f0b7600a4094854a8edf05f40c0876e8ef7006400a8b608eef006c642476f85a203d23b6c0030b9d1d5e0ca87568ed716cc0be817f0b7604ac09483290a911da60088bae8ecf0064642475d80222ef23acc01117991d5e008801716e11d3e17e874d847e07823a5c65922391d1e0e881b88d730a442ea808686d3199405383690d711036373840d0a16124a3a2c1b9047206ea259c72913f212cc39645078a0e1434249473d83a60ada39dce6d1ce610a473542ad86da0d9c1c48387055a0a8c32c826a86df0dbc07c46098e723d64304900e8e731cd480f85271eb51cd629185211ec914a63e887cf0a511cae05084908e3b1c240db46b183fe079a2d2c65905221ac22b7c34b0f0112ce259867e88670bb4219437d85da16941be90b285830b0414382668447088c505415581aa036c2b7815481df03bc003421f8cb209a2109c21f04251c6e38d8f431e82148479f471ba18a149c2928fac8e3322dc22c47178636085c0f746f5882637f2379c665014e125213ec46504f911b6236862b23711b7e14885d503451b0605384e305a203f205ec6c101791b4e38c81288d871b0c8b18eee8d8712ac2528fea8d8315342b283fc8d730dbc13546b783fa07b2184c66506111ad632f826a8d670c8c0f346b184fe09a233fc6570929140626b810b01e909f6280827c8ca30bb417986968bf70f7489585fa8c9f174489c4645854244f2320c4690ae6108a31fc44905cd010600080408c330ea485b41758ba605d2058c5d10161176e0068618847b08f429e85da8bbf050c094423d8bb614cc11e45b98b7218c2109c213011d0c3e1878a65048f091c3284539874214e2254c0131b0d10c6695800d1aa90eb618081f10c7e094a121c47704850be62e982f8830f0ea4621417580060be2061c3a9000d02c632980b080d3030c0348175030e10c42528a9b07590f8626483a2875b0cec25443a38852120c5fb83ad07e5061e030806907c2061a16fc42507450a0e2648a16841300446a041758122030e03480610506061a034c2df0bbe030c0308057041212940f98641067605d40344641813e3fe2314ce7b0c3b00446bb45df841212942ef82df0de207cc061806100ae001400090c10c3a0cec3148e0c8bbf177c10484a50c820b7c00a81f31aad19063f482088bbf08242ef85230b45177e16f820900c21fa47cf42df812208262ef820905be2c040618057000a0cec2518640832f17340cb4641a1ce1ac2104c05701860b7c58080052182082231fc2af0cfe062209cc5cd043204e445381eb063e075c35142df8186015c00290e7022a0b7c2ef463d812a3b622efc0610186015c002863d0c7e05442ef463f812a3c2a31ec0c300c2015c00281150bbf439c31e44318186095e02b8175800a4302061c1750186018412b8015013a353a12bc09d1ec9030e0ba85df04ae129421888f50185182e25283bc8bbf10c42ef8257094a05d402b809d06a61dec61388850de237a22efc7e904ad10c6048825687c32a6c048809d1eb1095e12b817505070054395425780c205d40c3c09d012a3b120bac3e104ae061c086809f0ce600640ba82190272193c3cc832b06d20a0c4a1806f00620996237826482eb3a8c048817487c310c40c3805707c23e4c64086b5094a1bc44428e068507015c14180911f6a330c4428e1e8507177c1418885012a3792218c257030e027c218818700361fa435a443180363f2a1f0c01b04af061c030805704ae3eac65880951e2e129437888851c31095e0c3806104ae025478b4257813e01843f49000830f061c1f0852500ae00142d1848516621acc26488ed0c15061e31d8431030e0f8402b8256886318ec2929075030e18fc1f042578a4a0c2c218848504a612640448019055e194c55e82568c7f0c2c1298019055e)))) (q (q (ReplayFast.packedGroup 6 0x17e61d3865f0b9d0b5629784b5092100968e991d509d20b5c05785a901fa17e41b986c90c5a0092162c2d5058a023a403c289051a023a402c3cd18cd200631c860c8fe3197424b46d788161b5c1f947ef8146197c1918798809308840f5804900e51f6e4ff81a88ae30e44100878480a7050c0294025a3aa13a401287db0d910e5e0f6870d0ae228aa067c3ab019e001a099c03f076a04cc1cb4281838e0a023bed0a50ef91fae229808e8fcf006c6a8451380d2368217fc51305fe1b9a3f2cf8f1ae2071c7f8474f834a068c00682a688ab11547c4468b8dfe27e226ec0a10cca0b34345411b817216b42d7811b0cc21372237c71308dd0c16274865d060a0e9226ec4dd0142125a322c2a1100619143a7869a8fc71d2c8e186b88d17099c09683418682114c3a2868a8553050c154468b94ae023a244c6570dfe1222240c0a1063111be434869c88971724363868b04cd0fa621c83fc860b28a441c846b21f6028417481cd09020394182852b07d100e607c80390d8d10ee225843a80d711bc03547d9852602aa3eac29312c51f4e1d483a71b0d1f4629390548f9f0e9c84c474783a20b140da42bd857a1d1a3e6c285005d1f262c791b68f53198c3d44263857e0a1c13147c382b2131407e47bf8002137e26f87bd892e1ede24990f508d6162c2b18a29017110061a084008db307e44e9808e8c03143c37243c38c021b642fe437184720e641c5824c815b1b6c2e8865306e20f0c05641758ba605d42e747b584f645e23d8c06121a51ea6192879984d21e6413544d18cba1254249852b09a202e2245c4b109151e862cc886a8f3b04c4095834510c101ae03588328f3710bc441479985da07bc0f689d1005d0a9617682d9070e0a92164c09f05920c6c131423f801a176c0d381a9047e023a322c00d0c891e562e587948f2f0914046479583da07ac0d4882304721ad21f5c3c901ee041c1f5478f85ae02bc8db80fc8f171e2c1e8913a8f172c347ae40cfa35e15142f48329019e04ba3c2c1ed03d60c7418a86c08f030ca443c477b88260ec23bbc2c3011d1dbe2a388ca8de70f44379476b93da0ec4379c3d91b1113062e485430982125a0bec5c909c605f41d246c1841e023a29cc21b0a7216c2260c5c90a8609f424a417f8b9205fc24b425f8982097a117c22f04fa1bca2c0c09f0b0228bc36040bb84c602ec0f64769814609a4420802e8ecf198c882837d06f51d76177808e8eb316f428283c908b11d5e2c584568e530cac1b381ea8e3b1ca41a889c28e33004c6c947098a0602e2376c347011d14661d580050006146406e401d803a1d2a374c3430dab0c7c04746d38cae12dc3ec45798b2203f2024c475009115663ad85590af21bb448544db8cba136c24b46b586820d9c04746a586da0962351c1f903ba0682343c6871906151c19480748d1308d404785ef863a0a722e6c16f02ce01b40f787990655110e23484e10556110c21f849108ca0fa22e2c5c51ac9171e0b380f48b8b35c413c8d508913122434e45c187a235da21dc43b01710dbe1b781708b7722a47dd84ab1db904f6491813c850316ec13b8281201916ee79882791e0116ce082808e8b4b059c09442a787260e64153450d8b1643d201bc0f701fa143401b459782ce03da2c0c6c109c604ec092822e808f011c2e742e9a1f6073427081810a3e162c174846b0a5e02e2267c2d709d2133a2bbc32304d5155618a86d2899f43d41e481bb0372133c41c85f9004a04fc36444cf8b5a143c01286c90c5a15da228c4511b020a04694445184f209dc69a42e989260ba424b425d801a097221ec39105ea0552219c5c9039a13840bf441b8d4a124a00ec01d0b49096600e825884270074109427d803a09f21bec01d06f9100600e843287f3007438e43e9803a1c6211ec01d047905d600e8174875f00741d742f9803a0be21cfc01d0aa90e6e00e86d4871b00744424381803a10f21bcc01d07f10c6600e840085fb007418c42ab803a0aaa088c01d0221031e00e80c684eb007413a429d803a27aa13fc01d10a5097600e827e849b007438441dd803a221a0e2c01d0d45065600e89b283070074126402f803a00ba0c0c01d0389046e00e811a822f007408b40bb803a02ea05cc01d0171023e00e808e82ff007487a858b08d6124c26783e882fb0b5c0dc86c70bde0bf4344850b0dd104ee16886b480930124448407d82da4692038c167164a015607b803785e2042a019c665096e0a4c34e402b86022e5a014c00d0185009632d86c68047198c192826a803f0c94096401d803a008c00d8017003e0de45b58b6116f201c4221813b084a2df45d38b80804700740ca8b71003f007c00e819503060604012802700420054009883f18c605f40c0801d013e03d409d83a7032a0de42d9839b0b760e7c0ee81e10ba642dc2a6802904ba173a00fc01d013e060c0bf801f0046002402a802b2251008e03e8011003a065403e8037053a008c00e809f074e00ca14ec01d0f2e01f200fc07d003a06541c08795053a0e9c00f801d013e00ce01980068703004403e429d80fa00dc00e81950045007e03e8037003a065400f80238026318a00fc18102fa007404f80f700620e9c003801f078601c409d807d0ed20ecc008802280fb00dc1c0829d00fa00242628b7916ce04ec50b8b80870300dc5bc838d0066) (ReplayFast.packedGroup 6 0x1f5c6a343318cbe0b4427491d3066217e21aec35d13a91c9e36e8f3c8cdb13a441c444b89d20b4422585f88c3f19b424c89d480472174011460584ee45e21bec6630b9e1c9c02b837c87e31ccc21485f30c3e18141f8488988164182443c4c91575221643f817f081214247a387d71a7921fe0bf90a3233121f632b886490f7102c1da48719a9633c434691291a4521be0098d0a90db3cf420487d71a7521a61d984990e55219e32b919290c313844304865881642ea42ec85d000a42da42ec66306fb0c941be82688f6f015c8c9478f89c2073405087b6886710cc84b47699c86004469e47278046015c85b4509a14605fa164c3a7188503e607a894501f105fe28482c902fe01a420f84a50f9e3b1a272c4a50de10e5604a80dc861f06f41ed42c99e7e05fc164830f1eda128c3938f59065e350a187c865061e3d641ca83831ed10c3e0bf806910ba219c3b48f6b061e1394274878e8ed33da442e82d70ed1219e012885c8b0b0b1404785850375219642e81bd0b510e561ca81bd1a860f4c1d98499031609b40d64727821e05fa1cac5a910b90b2679f82c91eda1c9c0de83948e4f05fc42e845b240e3d5a164cf6f05920e561ed8de90a1205fc03483a722521f1476342c99a8606f433481c70e4e0b247b5839510b90b261648f710caa005441d8f5890c706dc0dc8207055e287c4ec8034872b29941ca42c982fe217416484c509923d640db874321e90b2642e91910069056e0ad85f8847f0a3c164823e82fb19741d5817d0b9d1ef633285d505221d2c091868b0d2d0a8e1a682a3035914267ac80151a8505fe6a1817f002a3d620bfc17f1ece1ef41e488390b6a16b428480a1105d217642e8f4890c3195c05087b70f251ef62708f6685d3029c33284e10f7905fe7b3817f1eae1994174417f82fe3cfc7b385d309c20ba428f818121ea197432b8f71084a3dbc42e8f4903a6463c89390cf040e17f450f862b1ed505fe7b384e102fd21760098d4282ff3d9c0bf83051edd05fe7b3885d1a8609e40098f4902fe43d4212883b0cc23dc42a98f6b07960e522a9c553143d21767b38f6d0cae0ba242dc5d50719137e32e84de90b3174441d4857893214543954855836e46e4041434186823902429c42f168d0d060088d3a84cf0d041334851864a04ea05bc3ff08d202da395c4e10e551c2600c8d0e8b131624384484f8852220a426c5910171212e7b187f1802a35321b7c36f01ed125632e849504fa1fc2281c4e101420152268cd6b1b4207046ac444789d203f221bc65d09a214dc24a40e3868e038a044c5150111091621c844682af1424281815681270ff41ff843708a1015602a80fc808b091423a80450125212633280a70f31124678b87151e2508a624b84910cae08a20e2c66503890bbe00580c2838b1e641778311063607140ee47178e2e023a130d0d704c241aa422c3fd08c20ffa421c4ab0cf11cbe2718b3b0fe11b0664185550d810e2e235838b079117de0088d06848f17dc12344518a6e1cba140c28108a120fe261808e907b00446a8438b87be02e2102c36d06ca0e2c1c3820503cd073e0e781d1011d20d60de88a68cdb21a40d645618526087a0bbc1770ac2242a026ca13009a11242b28af10cd920ce04f87a89063029c18c4829802e373a286c20f0622023a285c50b02ad139e273850c82ff015c0bf415b85a2056a413c01b104b004c67c44218022373a175c01b1c29056e02b842102b60baa410c2ff0d310bce02b85c9092a1744134868b05e5207e2648b3087430e844dd90f4903b172c8ac46ed89460ef235dc0570b9217d431642f3814e199424983090d320bcc35d840c86cf0d9c376481b840207b240cc35111651b3e17b802e85df0bbc17a8308816704d405945519b1215440098fce8aa31b3c80c85511f421bcc02b8881201e205c7468a650332030a40bc0111b111b3e7d085510de6175480d863918ce06f42f186cf0b52407240acd8900223a32408c5d52225203e18d82c1011d1ab636786ac8fcf00543f34447888e02e2406c0111cad20267c980131ac51efe3e38e69002235923ddc2fb13e91da60dd81b9040e06f440490dc8eb3065421290dd040e060a3a9c9d30ea51ca639481ec8e5f14ac05c46978d2e1a7428591c28a03140407e423b8c9217f2081c2370476040a36cc2d701f9159e2b3872e88870284221450f8a1e1d62363c1fd0db11a8e1cc86a28b830f642e04071813a01c203ec5af00f904f619f813c85d3028417443af801a0eba303c5d10c0d0b5604b82d48553025c154402581e20092029c00900a51ade05191088917026c2454263813e098a2bbc0a30aed165e04e8596808f0014023425d85420972160c09905811a5618886b68cf7174433d41ad8ba206b20c0c0a103011a2e1a3868a8b3719743df44c1814a1302219c0a1086515062b385408277027c09d43778b360dda1d7c235075d0d3636d86530ba21a541a681ac8b271b1c2c986c48c0f075c37085fc8afb07d461a445d8476096c11340e788ba3ffc0738f948773006c6c542318afa0ee209ec2310ac204f222ec45d04ee09e4789445d8c0e3b621dcc4ef077211741b0c3610f751b2e2098dcc84c3164c130458d8e1e163438544618b1614c421a80b88103029c168813b09c6020433286ca803f007c1be84608c5b0c8c8e5876903d9)) (q (ReplayFast.packedGroup 6 0x39c28480131b2d0f7628484a8867b2a1409340e78036039a0c0c0611e19039e0c080e7067a06bc0308338867b060406580e6830301a4073c01b067a06041ee80cf01ce004c44d40e78aae0cf40c080e707ba17a41948c8303e213bc0098787113309e40c647879b1e16264448d028aaf006c2848899067a0f74284801308b6366a19ec18101ce02a42c4801b0caa2164334833d0026155a19ec5e903e20434375801324320cf409e871e8b13142400d878688c70ddc38543dd803605940c080e70bd2320c3b3917b241a22cc2f48c83065215541a7806d025e0f1c87a853507b905b63f4888a81cf16240c085e919060594194850908c605b4073489d803644fa073c76701cd11be0098d9488c717a40f880cf0caa216423140e78036039c0c5446388c6174432a840913aa184c24c846e88c70434375801b08c5020e45782430105118e8078f0b193a326c2314589803606042f48c8302ca0ca43b3917b02db0e9c003800f009605b409781290a6a01b41c583c707bb0f742c44893803612a229fc1670bbd05b629f816d02551c9e8a18d008303006c39381810e4e224c1d38c430f52004c6bd889b913a3692393c89b113e1ea439380131aee22746c747278f5219841d58a5100260eac6bb88650e4e33e244fc893227d227613c818a9137224c28488998952004c0c08d94912f004c6ce48939126142444acb01024d224e00d85090f0e12a4087888f8026366a3c3c5d10f0e12a2446c0131a59222e0098d2a910f14243d4886e90e3006c7fc486f802635e20b2c50910e2049c04e81648fe3145481e4557819e362219ecd2b19f20ca464184ef0bd1062e0c5824e835f09dc34281af049d059600b81650a1221c409385e903e21fc40e0818882cb21bc00b850910e2049c0b280cf09b105962848871024e006c23e833d110e155c1d38c4302ca2752443c329190617a42048a9909de38c219ec33d074e004c6218d1d19da1b3e251887a831706bc0c545578012230a294c00921f1118e252846289df002446685df09de14541b984850d9e126406b4463876a0ecc2418463090913be53b91191199118e2ba855709de118c29448718036004c00b88710866344a244c0d10da60fc42b08293091114b6330852c910b084c3c1c783011d159e2b3870a8f870abc3e1487187ee005c2848b0110d107a610981e890df1424436c01710d3004c68a44a1864a128240cc01b17611dbe3fd876f00a217a2098c09d0261179600b85e48d0f005c43741318a8e0ca464185e9026220640b48686809311240248a1290bb39641558e608a13006c42e87c70a122ec242ec5091097004c3ebc0171a191e9e04d83188a13006c284450d88263722284c7a70f8e14343eb8509075201a43d48013002e44a468c8d11082e34223f8c0131a3114363eb850d0f4d117622e81ea8faf1e9c3e385090752004c00b8ced022a34743b88c431a311e9e3f888330fae45ec3d387348faf1b7433587f10fae462a41ac00901851fc628481150752310c8c247eb89461bc23ebc0131b161e9467c47b7802e344a3d3c3a90382004c34291431a551cd60098d8a8e4f364415a824f225209dc69546dd802e0cf2318c43f0a7642d22fcc0131b41143628f83788a131204223d13f08571f1c1fbc01709b10d1e11081ea8067029c01980d10ac20d1c4fc43ef87aa1e9a10ac0151a15082665982cd013e05f60dd81b9042e143405d40f1815e0b5c07891d5088e16648de4127824e05f444282090d4e21dc10a43a18b520b5c05780f904721eec0f1434d802a0064685421582fe0ef442e413989320d32093c17d04120e840bf812702723e041aa817e8273221c4474127910a05fc3f88267099200541f08019067627ec24384990a2a08540938e4d032e3de2093cd3f0272393c0938e50842b0f444f683ef009d049e32a85d1042a13cc136869b0d3a1b8439187eb024d0ef621483a3077a11fc1fb43a18dba08260be817f0a12082439a9054841322140bf8209226a3d72104c1390411091e2178af884471294527417d910a088c0be82471ee60e847ad83d10032392c0cb88a70f823dd21d0c223099e2212123c025111905f6111817d1109088e0bf8223048e3dcc85187371eb5099e04f8663059a099c4fe4247844605fc21582471ef60e8439b8f62874305fc44280851efa214c15c8e52848f05fc2158223110a1f5c12384dd074217e405087371eaa464c32b87b68bf31cdc7b243a18bf23d72123c2230142221415c8726810b14e404285b104360f2412383a10c611f5e855886c8f6f20d41b18f608aa709e42a9472789c242c4434846b02e602141f5813701ed14b6296909a885719840bf87b7212d0fc614984b705e50d8e13c83630109088e284888d0a12222c3938885109605fc44984dd044610243eb83b108560fc40cb915287e305fc05089d509320eac6a4842907e2220c28a867f10e1088e4ea84991966028444a821b010a088c12648959eaa20d47af86570cfe124c28a84c5172e13cc125803491273d9420487d71a9d20d67aa8f5f1ec209e42a9842f031620d4723488f802a353a434c4e121f642c42358757079a21a2446cf5b002a3512445c509110a05fc09c8409041200643eb8d0a84130824723485d8032393a393cf410e4e42ac0bf444b8756289a0adc15b013e112a2fcc4090e6e) (q (ReplayFast.packedGroup 6 0x4c7c2452f8ad21522105c20b1cb50d2e4068d52825339640088d54819b0eac897404187564124053866506460dec0b38841164604a4066852f0ade0d2c13f804087130e2429f44158a4e40f21f4c41507d116460528543092908a6052854310d6232423484590b561e842c8812b0846050c114453f87320afc29f426384c613822cfc3ff216a11a44f084588b1f32cc50583f884c70ae43f3404b87524124191887302ce472c094855500962934131827e8a9b19640b24397996603921bfc37f072d14766ab80131f0d042e2d6810a86b7162c1ad854c824b05a409281ef0a3a07b2271d0b50bc202f42d6858f00a904c63b7813080cb138c05780650f921b6213ec27d092d033609180cd0251165e24c85150cfd15163e181188a7f201c4b140398cba0b5c27180388a07132401a44e1802a43a226fc3a90f5912c62188006850f1994053850709620a1c12f4493896210da1f5c81916e500ce1f580328103029c33284e30102125a21acb2302ce139c21a448d874e450a245c3a722520e7c699446384ee11362528a5288771f1469944358a9215a4094413d806e048201fc13d007d10ce15a8034879709fc0f742f18652320c2f488b30aaa1c8c23142e9894a3b9216dc52122010a96657808e81cb023c042c217141501c62178b68806f0ba4270808501ca01c4855803702fd01c627080850b2e43d41e4846b089a144403880b8806f0b6c85582f1086a0b6c01b851f21f610cc04283a7091500de05084df21560b6c1788433006e0e9c1e58897060a0a921e5c0850142137c27083cb215610cc7ee8d691fc63f7c7f283d906160ecc42b8b9685b742ac21d886f0142137c8558037086612347d9902f0bda0b6a246d05f00260c2c6cf443ba156123421d8fc2891b00dc855843308763f947c385ed1fc10a9615a82a520bd122e2e683050a0500de21980a109c2021432b87930da6124c27391c102ce00da178c4e1010a43d424582f90a3e449c006806d0a050b562cb8b2505e2081416c407185aa01c2245c0a109c2021487a83c9107211342da8a290a22165c417443b8572021221ac86f1f85105e7ee8a4f1ad10b1e15e82c709150fc60a4812e871f002c84942a586160a921c5cd75105634f2182c09b213102d6205882a810b02141d380a1082e001a042d0ab0a8a02141828ea0810b42ac2a286a1086602144348e6c810b02d41f8808485b70c1481942a5a0622bf4791411b823643d208ec435218503262a1822e816b0ba485580c90556047473e848d0169047606482ab2156167c152848d09c20f24430811d079a3a7c3378e32854b42ac06482ab0b3e1854093848d0a7e39b4751830b014243ec26f905f05b5082e0088d56823b13843fe80a509be21841e490fb05aa10ec1c5838f1452144410581b1054a047406c459f81920aac2a2d0ab091a005c0088d68891b0e7c064c545082e000427083a7019112260c187430329105e00084e108d642c487d843f082e150c244845081931e3c23590fb091a115c3958599019208a2246c48d21ea11ac3ab459b84ee0c322bfc6010bf9158605080c28aaf0c3c43145458142434a29fce6d0196396a296c38d00ae001a287c1a70e9a06a21b7c59f06dd0ade14a82b689db1c5490c448b846a023c14583110245047e1918275023e1a5452544898a220dba23cc0091bf1021687d84e108d620e404285ad08ad113e83680d087e3174c1f84443801600721f8c1d30afe463c0db82f9001a166c65990fb10c2140c37286bf0c5617f219fc0a70f7905de19f8176836311ac0d8403387e200ca21ec311101d040e1c98102885b0bec21e4417888643ea06bc09701ad101e2d6850e880b0e4c35143eb814e12220e2c0a703890f761d588108703025c2ef436180061e5219ec0570be90b0604c87d483ef02642b041cd8cbe0b02065c185019506c604a83ea82db175432241658aee18b41b691ca823711ac22b85ad107103be41e8e5481cf07dc73c4043874e03bc2278a5d044218cc03981eb08ee010c44840cf814a033a065c0e702da032c00d80130bf210cc6c540cb80360d8433083ab0362032c0b28509067a14b4245811b0b5e004c6c381cd09c20e042a290eb078a12641e683b2867b06c419e850911190d860b6850908de06c600d81b10866004c0d883ab06c2450c3b88cf886c3004c19e8d2a83630cf4065816d0036004c6c48d2f241a04864448cfc819705b419e81c10196095c090905f060206c40f7433d882e032e00d816d01960cf43d4843322f50cf60b687a9228105b6034801b110e0f742ab81650a12039c0e0801302da0cf41d3920d08f21dc45ad8b570e4e06240f885e903da049c180852306422e9c41b905f090a1014203842d09da0d8219ec77119f22c0409383290a7d05b61ee8557038214240b6818903e217a419e416d82da221a2abc01b01ce155c3c3920d19fe0f7420581650a12227a3c3c0e70e69155e44381af01ce228a1eec01b110e14242ab81c10f0e0f74906888d094a293c45047878a121e1c2ab816501ce142400983dd08f21e946cc48a3802634c2450c6851a59221e00d88a11146221c00987a919ee483454d8d28914714240b280131146102c44f48a38f5235e223cc2210796113c52e84d708f201ca450c7a922f5227e19083f5024e145444dc32916451e1e0098cfa8aaf) (ReplayFast.packedGroup 6 0x38ac8948dc107e2396c1fc839f080e195426782f0880f00dc72e86cf1cc50fe672d8037112a39721f8c0371cba04c43188183236e06c40878e6286d70e7c1d3836b209a44a40088d5719e61e6c6ae43bf8a4644021b5c037026218c40c183bf236e0dac00881b1021e357a1e9c0a900fe0f4c1cf8e6087bf01fc77043d3873e02a403f880a859700446d642239d4a437475340318596088c01883bf8306083c10b81310c6246dc061800f064e20fa111c03105960efc11190a31c65088e11182c921460f1628b8e9e844700dc8518d151d32088c74d43bf859600c427982770022428c696437f8fd238c21bcc77909ed0cc60088d8a859700c43f4861680630cc401882cb0a2e0e9c89483790c62060c09891b7036210846814379a146371c0088cfa859720541bc83a905950de68b983791b0e0df60088e8a86f3225406ac3270012320c2f48143042e083c12c85b301a90d2e00887631b190c7e159821b072e160a106c51f072e2114230831706fd00c61988031063e08343188183026246dc1a585170362060c1078217032a0aac75b84c3011e0c5c3b0835100ea11843d2851f1d610d2e28b8011069606c60c38183041e085c0ca84c30362023c26b83170e46118403a434b8306083c10b8195055636cc261808f062e1d841a8807508c21e9428f8dac841b083468a85171d3e0b241a08e9a841b145c0088d9b0592365c3d2820c869300446ca431f863e3a3474581151d26061c6898e8f06830f643bd431f85d202bc1a08173043607bc18f84c307f10d0616c81870022041e6c687a51b1502be08a88168063428c19880af07da00c41a081271906086c08385171d261954178434186822c047464341881600441908d88815f0fb40578e8d081616a40de8321024e47d42f440af87da02bc0938c830436041e00880dd8f363632057c65b021a041c860876d015e0b5c2d48217041e03e417d808f03c60c5c3b0835106920d3c38780b101b9041e086865b07da00c435380af05ae16a40698217041e03e417d8107011e078c3cb87cb062e17ac2f88593083a11ec05c87250e1e1454880433185be00dc18c8e8b063200dc174c0111b0d0b7e330919285b300446c742cba25245ca156c7f101a103b603f8fa4808b03b4022428d8cae112a140c611037a0f342e886370bfd045e29a811707e1097e2da825e84d73e94135807e844b0624140818c81db08943fa844901da01da135c0a90c79099e1e9877a808b0114061421d8e82383a0ebc2631f41037606e85630a3101f62c5807c827f145c69a4137877e2da2092c57f0bfd01162248225008a284a077c3d10ee901160398045036d0156275805480ff098c077803700fe3e140778109806e206203fc0ef0c2a137403f40ef81de115430a8109074e01fc1be80ef0c2a01fc5908e5d1f7a04947d6842f01762da47a041258c2a01fc0848b2101760872077c61500fe0494077802f109503be09b861500fe049413380ee826f185403f8125005f198c192802e824b04940d5861503ae04fa092c61500fe027c30a826b024a075c08483ed024e185403f80ef14f6282416681b9026e03e210ec195087e0872135c1d70416075c092810900fe027c271843f01de087604f8183059a03e48db87bb0a01075e09281090f8e049c38d8a85078900be04f81ef03da09a4135821d05da00ba092c07f03ae06ac1468323014621cc09281ee851b01fc19180a302121f1c21a41538646028c32f90d10aee21041658152847b139c29741d780fe0c8c11e8f931daa0d4c7c387ef03de3e4410381d6847b01fc05dc32301460b3450481b9042e02ea0ebc2df143d056e198815a82a70a34403827f03f61aca092c237044e274415686b682130fac131807f164204a203fc26300fe00dc2b44039814200e203fc56f214604242b7807f024a075c11e81531aae3b6c1118fae847b060c0ca8207084a08f486e8fb6847b43743e28ede83af082c08e8183032a085c10785cd06f20c9c1ef8407011e46e40eb413f827e1f5a092c51d0a1203ba084c56f00fe0ae4092810905721f1c28e412582a614247c441098212004c16c410995363b52036c06d0f3901fe131807f006e355429f826300fe00dc6aa82b9194d03c601b822880ff0ba41a582e90ade0424092871b088208f409380f1002201fc28840f1824e01fc078412585d2191c174856f021211041a0856d0c7604922b6c183032a081c2128a1f0ada03c60788e648adb0044288c0f11ac10d06084834105d30ba42b781090f8e1c6c0a98353078b168c76d42e985722022092ced5002e38aa084c1252146042216cca9b1a4908f62d5813f8022004c72a41258212098c76c8a9b1f4104262b781091db61f147d64109827e115409f87c70bbe08f428f83c50212356c2128d510ada3432084c13f0f8e177c11e85ad0ea60e9c28f84d7078a1094288810923a615c41e685bb0765042604e82e907fe049407b80fd0212274416c42e9880625e40f58207143e0ba41da45119dce088c7df43c589ae027485a83c5024a144407b45df801e0b122b8c7910d210b1604e80c2827f19f42e68195030604fc1078217057208f42b885b5080e28a4047846d0e5a1a6416286671076175c1ef81d783ae180a162c2c509aa1b222e6c00f0f6116ae3eb8d508adf098c2b4cd55194e098c6aa82b90a7f))))) (q (q (q (ReplayFast.packedGroup 6 0x3a5206ec39f1d2242d408d8495084a3a4c2a98e94818b3a5c71882770b36093c72382af0b6203c2057c03100be01ec0578e8b1d2e0d4c74640af8062017c03d8e8d0fd238c474b812b1c8e045c6e280af012e0ea45e08bc5022a3a4c06e8e950e66041c1808303060e07bc0f6820703e2287c310818d0312109422f823304de092c1738035098e0312083c615020e094c28a82af216a11a422c85990af104ae7468e970a4a0c2c0958dc5015e041e5cb81071d2904ae004836b0185041e1d480dd20ba3a4a06eca510ee23a3a057c6931d21029629c86d280f701ec1d5805f014a0de4897801119f20e7c06e407b8062017c03d80a5020e02bc25f831e815f00c402f807b014a205c02f80ae820f1a4c057881681d3086c3b283ad03dd02be290834a814b029402f82e8814b017c07480a5020e02ba08dc65704fa19fa083c7e9051a0ea489781071a5502be02f80af01d1045e1d480692251041e1068f0e815f02bc11284f6815f024440b40a58062017c074807b015e045c08380a501363d840b08ec4820f0ea40838f6102c244bc76241178616417416c40af80be02ba083c2291192150c0b9876500a204aa01ec1f5082600f2074c05f22e2041c02f80e9022e004428b8d8e822f0a3440b410780be041c074869300220ea408b8a510ba236346c887330b1e081c31086370235045e23e80af802202bc6c7410780be00c403d40e980be004467c8693020d01ee0088d9280bf01ec02f803101d23a2473e80370e4239fa074ce8905563a0c24484cf1d0d01ee09c80e900f6017c08b40e981d201ec02f8011055635fc24480251b0503a60748139806e017c0c940e980be01ec0748117822e00441cf8d7e822f091c19940e980220aac6be87591afd01ee018805f0022361202fc03100be01ec07490a30ab903a6074813f0c2a045c0a285d10292072432986db015a17ec1e38855079a07541d981390b09052608b87c500c20e9c8518ea11c66218c89481bd07b6371a0a2c5170f8a01841d383c51c760b6c8948dce827f428c7514117806e428c74c40e9a14634541068e9a80f701ec01b82ab1d4e045c68d80e90ba201843e28e39106a37340ca818308da0c3c6e685ff023b0f343bd40e985560834757407b80f600dc0748ead0912009475540e9827e122401280610f8a38f441a8dd10a2e3aec0ca843f0306083c10b811d08da181c33d808f01720d5c0a7846501b21dec1e683c9098a03a459885551ca504fe28b87c5032a060c0308e3f1d7a20d42e88dd308da046e20981f5076212b40c4407b806e060c0ca8207084a01ec86e8ea480f706542128183040e01ec24484cf1d662f6c0d8407b832a10940c1820721ba3ad202fc05f00f6046a097c30b0a4a2cc42a2825280f700c402f807b002204bc851813f004a367209fc3a7006e01846ca87c51a5a44a42ab8cfa825f428c6cf407b80be00dc03d90a3069101ee02f807b023700440a2407b802201843e283a72146365c69691290f4a33ea02fc03700620aac08d805f0996004401b8da9091200946d3405f823600c403d8011032a10fc0c1820f042e145c030811d055636cc02f864d0c0e19ec04780b902920c54097405f85561f14030848b1a0204fc02f8d48827f00446da407b80c201ec2448259027e009441a80111a0904fe3e28011074e04fc5288d3684b312240ca843f0306083c10b80610a2e047400880251b6e09ac00884891a9a017e292830b082607d401e805f023101ee030807b04b220d42fb426b88da181c33d8785011e02e40f2834f025f14cc09742598f8a0f5a03dc011004a36ec0c18207032a10940088b91171a083c2ec8397065a00440d5841303ea13cc137803d07b6189403d873f0395089604a8834823700c408d41b189e6107c1378273093e126c31186250ebe11c208dc1b10022046a0d8c011036108360e383d906b106c615581b10876018410688351a0108363b88daa836306542128183040e43746d88489099e36ba0a2c39f2146366208dc2ab006e36843ac8da2822f145c75b40eb80223692035c5470ff619040974031806218a40358031006e03ac0348e7e81d700dc00880691af501ae0188629006201ac07581171d020b247428e7d006e2c0c73f41179a22447c73e40eb80d600dc075900310a60e7c80440eb873e133c07582c900d6046c0938c830bd20ca410b820f1966147c1cb86c10dca045c1a8837702d602e438585c90bf5046e0088d7902a23602075c0370326133c075865500d60e9c13581270bd20e7c0f8811b05e2051489482c3037206f40c4807f1f3503ae035826b024e03ac7cc8d53073a3e720a2cc83041e085c36081e301e606e2075c39f0236320c10b85e904b2083c1d38145074e001c01b84d701d505160f89129044903ae00788b3028a03ac1c881170d1d01e62eb85ce80d7060c0ca806b0362133c03c41b186723a02035c06b099e06540c18079939e060c107820d032901ae0988631030646dc1078217032a0aac01b81b11f2e401c80484c3011e0c9c0358d7b03c6382c0e3807907b2201442f41b187a604c43188183236e060c10782170186130c0d8808f064e003a1e9c10f0022360219cc2ab030606543d78e8284d72a14199403180620ce4030839f04d50ce601880610fba09dc034833886d701a47464031806204a41d383d306d6) (ReplayFast.packedGroup 6 0x38620e1c03703864662116c1f903b21b7a0eec285011d070e00f801b038608cc1168037047e083c11780130362363c02481dc848f02d46c9422d834e08b20e1c06b034e00dc334823307ca091c6ed8d2b1e2e3c3c1ec81c3016a3c2c424822f038a150424889c8848f069c01b822d048e12a4424822f060214548424247834e08b411fc0370816004c4158d928467174c1d586650b9d08b601b882483bb020419f41d580161aec19186950fee15dc358823906da023a0d3c3ab014e22c20b7c4a50ffd01ae0a7806a82cf322c23983fc817f344400a8e7a812f0eac32e918880ef003414a81d480d700340358099128208ca035c07703fe025c03581ab017e01dc0ff85db0d021fdc0ee407780ee036e02b824680ef02542ed823f00d6025c0b78076812f025c00690d3012e00344ff8167001a025c11f825904ca06ac11681a70a1e0bec06d849907660ed43798409204d08b62ed8295045909960068097018508fe0b383f6846700341478113046502fe2e980be830f084c0c3416780d21f3c0b3423983f2069411c81e682cf01a40068167051e08fc089c38f03fe17242e98113034108fe006894100d2059c119c27502de08fa0b3c00d0466059a05fc0bf0e5108ce03489fe82cf0e34034816702de176c0d8806b00ef1ca40fc807682df003414a842d034d01de13f808f02de01da0b3c1b1001a059c40e81ff001a050c82c85db0fee0e6a0b3c00d103a06c403582330bb6003403e816700ee08b40f2882284b3176c0a2822c846700341194247801a27fa116c27f030d01de03b826500dd061e0f7818703d5080e1558d1a817f00341c98391053602fa0a3c01b1c1102fe10180be80fb2c8c0b5814700fa1522035c06b0f4e08b4035809b05bd08b6035820f8036083a035c247045a01ac8a0422d845a091e19291ba845b05b4116423380d2030a116c00d00d2030c034806b001a27fc0068069071a21c41168803054207c400d8e09081604ca116c87100362c0c7ff41e39ff2006473e41e1802e3442035c06b02db0e9c83f406b82da006c035900f03c606140f08e0f0aa20e320f0d01708161daa035c16d003600340f19017030a06ac2a88d89071a070c3ef806b03c240620b6c01b03c608b40b681ff0bd22c04898416d83561cd41198655100605b40f8849908122c043788613090a379c3898515118908ce88f8cf9160210243f583f5002e3d8428a889b1d2508b600d8095001a004c0618d8683c300340f04029812a00a20f0c1e10ec206840f582950425078604a800d03f207f44428295020a069c2ad815480d702541b881e1085a0ca403542298ace1c420f1c5d30bb605140f1880303f21ba41e581b083c7174c12481b10bb605140f1827f0f0505a60b48380841f00dc254420b806e06c20f1c1f903b21d3a0edc2ab0361075608280da8397006c38c41c98b2a43d20dfc0171a2906c600b83848327005c0098d20830f07e418e808e82fb0e441434177827e13420b9c75b02ed05ae04e85a480970274025411f801614b2051c0a3023d058632f843c81db098c076414f87560c1206bc00901ad052609f8f8880630614018414583b60ada09fc2b9004904e604b84ee826f02843974107845e212428a878881d303a401281be81d3005c012883c81ab111485a40bb8a421bea02fc1f71f4d009601280bb004a027c1668a0903721d1407c87bb00be078a057c5af0845029628a802a80cb1674746405f859a32cc0be4025806213840124047884a106a018c02500ca011c01880a500be00940578015019e34845af8b63035603a468d82ad1a1209dc0a08685049e06341838303045a0b7439b81ca815f02bc00a8d171a4214848408d1f01aa1a9c68d40d59a42148481e40af802a345c0348c830436346c21488830fd233b406a8d08808f0294023805f006200940578106825312dc71940af8cae130454b4047808e00c409f8024808f011c01880a5004a02bc08383a914a2005468c85a907a21f02057c03100be00940578097020e167400a8615076e348468f850321020abc28a90b508d211640b58578815f1fa403d40478062029402f80250caa041c0238130814b009400a8019097a347202fc05f004a019601880151a21017e012834d015e009402f86eb028a00640328129002a346c05281388253005468b81371a29019600c830b00ca04a20a2c05f061602bc012839f003205148c680658136417400a8d1d01a2019428a8b971a3d0516012918d07520c2c012905d002a345c68e80690c4e347c52883a080bf009406e803100be02bc0128145020e00541d5912f013619844328cec828b04a409fc39f231904e61b18d1c8257005468e4129820e40f4291859c820f005468a40a5851a029202fc0af004a00c406e839f231a005402f8115044a347467681870f4a346206ec019018b005469040af806200943bc807b802a342202fc0150902345a018c019004b017c094839f214601ec02f8031041602bc008885d032a10940c182070bce43740128e5e815f35740ca84250306081c86e8a1f1ab600946b0407b8062110402fc05f0c52017c03d80af01ba0314745809b075644bc6e2851710fa3a4a06ec05f00f60dfa062c0af00be00c403d8e97018a026c083854301b9041e02f807b006202bc062809b1d2e391c185839f1d22037428a8b9700ca)) (q (ReplayFast.packedGroup 6 0x148455d88f50812127c1d88231132d08e623f83a281b3275424c83a509f23f3a027c185027e03640278fc30472092c7e58d65006e3f14581820d1f920b247e3424b806e3f142908a9b22021ec423c8ee88473061409f80d9233908962df8fcc81b3013c06c90a3030a04fc01b8fdb1ad2118c776848d02e737f46b480371fb61bd422d820d03ea0f6c3bd8fe105023f7206cc185027e03647eb8185027e0a9a08bc0150e1103ae3f48eec81b3061409f804f01b20a1407587e91dd503ae27c80151ad103660c2813f009e03640758fd31fbe3fa436b80cd1c0503ae0c2813f022e3f347e7809b01d603346fd40eb881603ac25e8fd4822f061409f8117002a03346b54117830a04fc08b884f1849045e09f85be81b3061409f8285030a04fc02780d91f9a27542048b0108b6126c24c81270fba09b453b8dfb2202220c0fa80630e3e146c21381730c25036600a83e11ad102de00c8e68809f061409f804f23361efc7e0404f816e061409f804f1ade1f1c12c40b7809e02dc0c2813f1ae600443e38e76816f061409f803704ca061409f87e9016e349c3e380111c5902de3ee8279030a04fc05b80d19ae21f1c11c40b7830a04fc136848d0f8e02dc0688cf50f4a104c0fa83db0ef60a046b640d1898a0f241e6877b0022370a05bc48d0f8e120c24384990a2a0ffc23480b708461a642b986cd01b2487c17f82c901cd013e0c2813f050a061409f82b1030a04fc02787dd04ee0b2a027c185027e013c0c2813f097a1f7408b8fcf1faa1e9c36980d11fb2131428a803504962e5a08bc7dd04de12f41128185027e00546b587a7015235d467a8d710d7a1bc420981f50da6184c26287ed243d013e027845b1faa045c6fd87a5082607d41ed877b05023f42027d0810676145424c8015216a1f74212826d04e609e402784f500d220d405b90810a2a42d4212804f07fe100c2648287079e1a6467a8b6f0d9a07d430985590d550b2e77580151a4d0ade0088d7085633f5c153c0151ae50a5e115828b881e39aa143c11523590a168aa8fd284ff3f6413ec0151ae909a601b82659ad600443e38e6e84b30044739423f822a08ee6b88239802239d2116c01719d907a6251863e827b00145d841098a420962035c109000b001442d806b03d204f411682338f8e09f2116c06b04d607a600981e9006e04f400b822d0f8e13941fb422d8f8e33b20f4c005104e0f74272889c8337066c07f41478baa1a4209ec13d00d622340f4800b0f62051a0f4c147027a22240358264828f09fc09ec00510b6051c01b813d002633ec2728d94827b07a40098147153604f20a3c14703d3216c002419d856a18ba0a3c893028e006c412840b076a004c2528d88828f006c412840b000a0284075c3b50b2e0fd2011c6550baa173c00182970046204c44240e183fa0382011c1f906e20692002c00500d606ac0a381e90556008c00581ff04b607ac3e380ea804706740a381e9004601ac13286f1002e1f1c17241e983d208b40a341e980d6008c0ce81e91e3e1fac6ee41e980262c0c69a419d80d6051c01b8023047d051e011827e81d7089c1538404804703ac0118101833a0e32075c023020200dc0a387c7105213940758ea882bf0b2c75841478046051c2538410828f008c080803708550406002802302be04042e9801b028e139470a4147828e129c1d48e0904f608cc8608238820307a408081478826461a080c2eb02be129c002814700363844527810084731ed470b422985f6068a0afc15f045230b2036c543119201b4435415f82be12ac11c415f8046006c0af800522f508e600d86f11c1d057e13d848109561bc411940d58a6e0352011c02302be0e32116c3a7023d008e116888f004608b4255823900261fac67d42398de2386a116d0fd0046004c6d28d03041f129443d4101894e09ec4ca8a2315fa19dc2ba82b5056213c42ee84cd0efa0402011c023041d08a601b81e980364612011c0370036004c01141a78b920e320cec05705dd057e2e580571161008e87e8d8e800b069c1928695000a1754148821f02be42cc000836d04721d743c64005834e198c34a8325045208b400280230eaa28042c6402390a2069a002c6630d2a0c94002805704d20a140ce81e8800b198c2e78005004508b61ba90b283b3174c0ec823b0c9218042ff41dd874e44320d3c1dd0cb2175454b81dd034e027c11682910baa19643a5821f06360c4404786510dc2038c35c41a783ba0a440d38069043e0c440558291043e1d2c2ea86590515069e0d3846f03ba0a4432c81a70baa0e3c1bd8013050d0a2e34b80e30e5a16d43f141dd834e01ac0ee828b07ee024413e40a38d2a028c43991cb03f20dcc04787cd057e1ada145c1dd00d6069c3e3889d0f8e024413541dd83ba01ac081828b002e004c43682ad99da0b6c690428b83ba069c1fb41dd80d6040c0d381dd0516004c1568b0119f61fac6cd42ad82fe0ab42058cf083bb01ac081806b06461a545264103801607fc34a838d00ae1aec19e81eb0226040c0ee42ad82fe018c6a7428b80263654143ccfd1b5202d46a2427f80d609aa13ec01700263422135c01b111509960098cee8387002c0e142598a4a05fa11fc0131a5d070e04f801c834f00dc33281a7038608fc19180a310820da404781f90d6609fc0d8423f85160c4a119c6790e2a) (q (ReplayFast.packedGroup 6 0x36206ec2df1cde01a422180c481a7031416f8e6f01a6149472180dd0f8a38b206ec2df1cde01a406e812b05260c8c10f40dd85be043c73740d3855639cc16f8e6f172e168c2f983011c5a07dc38a812a8177196416f8e6f0db6056c06e8e6d015604ec168829106021b1439880bb1cf21d242d0870501a61cec093864f0a4620b206ec5d10cb22a5a062c2df1cde03140488e2c818b343c14382df1cde01a41d482ab213200c40744089821a031400282df00f60b64139407b85b201ec091808909f23ae2044c07b0246029c08680c5011204ac06e8527066d037605382d91d121054741407b821a029c03d812b0112031203dc07b018b009410a407b85b2031406e80a700f638bc8a6866e80f70c2c82d807a818b463409482d9018904a6006800505be029c094814105f23a020a0c7150c7220040bc860e82531c54334800d000a0b7c185914b061a2b2c37b82af04da1454398873d025207c40d481a10b9206f40e887e1057d04a615d80588247043405382d91cfa3a8c74e830b024604ac82e905b0e2a03a47198005001a0c3416f826d0562068439e81f114d23a6a091c0a71cfa022401280e905be417c750814102520e92053c581014e082c16f40a7814e00dc01282bd058e074c2e981250246058c0ab847707c5048e5a0850b0dc9029e12882df004a0b1c09580a702460c2414784fd002a0ecc2558d088247094416682de814f094416f82c70256199405382d9006e3a5c74782e5055e0b3c74a8991098a048c24b851515950b96163812b004a00dc184828f1a26295471842c7804a029c163874a84a300dc1c2421580360b7a044c0a1011200dc05f4089806e022410a8e4681130a3416c8657006e17541288e9706160b7424c80890cfd094600a82d91a42175418586571a3213f41288597076504ae1f3812b1d2600dc75482e502563a4c01b8ea9004a01a43e742e585ca107a096c4010345048e1808123025a09b415786750dde1ab2128c3d104a20eca16fc03705150b766898a4f1d1d0b6684b80570632015c33082d9002a464c68a42d98cc200dc8c98e8a857f005468f8d1d08ce3462158c02503a63a6c0de8c6707aa3452153c005019603a2115c1d1045501fe074804900fd0a8e10c81ea84530e3409f40f581ea03f48d082f704510a1e00a8e6a850b00541be409d813a171a118caf113ee2c12071c42301c502a6139823101510a0611a8695057a1c5a139c13f04361d9425f815d03de274c36382bd0655095e00280cb005e03a20aec13f0eca086c0f789e50b720572054c0a90eca086c0f789e504ae274c36387470ea103ee26982bf01f502b612480ac84df07ac06381ec84d3075c12cc1d1195d075e11a81d684af16e431a40758e061c0437e8074849707d46eb423f83ea37ea11cc0050a1101fe03f8f8c83af075c14e422b94ae068a0ebc3170da9065e13c8238816f02dc7e04139806e08aa054c1970049026e00c8d18807f006c85180cb000a1bac11f80ed081202a41f6809b024e033c1948c830bd23e840f88613027237c43f5803e8137032c0028b0103ae19840768b0103ae026c8c9423f800a032c0748043044221e4180840920be3ea43a489c10c6908e63b988788463111429e90b4826f00546b641318196072a07fc7371e990136110866b009903ae00c8ea480eb07bc85a870d13a601d206cc20d1ce102e604d8437092612d406c80b881c70ffc50383fc81b3114426d404f8af60ffa018c04f01b221dc01840d9815a013c06c8d6501c63f0c0758df9081600dc7e281f50ff23f1c30f8b031f9103ae05680e301b23f0c01b8fc5091a2a6c77440e3815a1efc06cd19d015b02b405880d91ade3f7c01b8fe9009e0e9c88f8fef14a22c0c7fa40ad8162013c0c280d901fe02b407189d501d5038e01b84990d8606b415186db0ba20bd41cc83c2815b02b41648061241a038c0988b0311123812098cfe10dea41ea056c48d01c604c42048137015a298209bc8891c0e0cd470241319bfa1aa47f080ad023a0f1a07fc0b101b2013c098825701fe038c09b84a51536105a09bcef10f56349a07fd20d01fe1e944448fdc826302c406c80e3026204dc1068d691536349a09bcfdd15363bc2098c0b101b2038c24680ff0f4a3f7416d8ff281ff37f4700911f19e9038e01b90a31fb5036602780b1074e036452880b104d21f1c11f40d9809e02c40c280d904ae18c409887c709d2474c235836e81b302c406c80e3022a3fc41068d7081c702c4027866d0ca62a5c2d684d50ea61a0a06cc0371fce08346b540b1850a013c05880d901c63f3432d80ff097a3f8436d85d10fba09b4118869a81ff03fc7e640e38752013c05880e304b229448608fd500ae045418c8fce81c70ea4027813701c508c624c832f1ad102c606c804f01623f347ec83a904963f445288fd5022a3f3c2c885ed1e8d04de52887dd002a2d9207fcfdd07de35a2058c0b101c700543ee8d6d04f206141e88c670fca09b431c83d10f460e0c2f184990f7102c6027818501621f7400a85c48163194c36d85d10fba09b407f80b1035a038c0f640d9850a013c11880d9081204dc7e7823904b33f44125c20d1acd08e620483ed030a2c0409385e903e2187c83d8fd481b310a44ea899704720362118c2311fee013c1ae83531fd108c602780d90d420ef46328c611fb2) (ReplayFast.packedGroup 6 0xaac026829681cf02545b940b181622dca04fc18502d100f60a18fed007a01dc04f8f9304fa064c7ec409f81ce027c01e86d700ed039e0738e06807b09f47ec80371fda00f42528ef90186003408040c38002030a080c09f1f25039e0c7827e813f3f6401b8fed013e3be4252803c813f3f6404f8fd9020200047ec80371fda048c0688293043e039c1918f52832700041d388b11c0e1ec4006820f1df100f67ec80370079048e7ec80371fda128c09140e7831e381c07383bf00ed039e06080e6831f00dc7f6841f000200dc7f684a5241a3be2058c249016101f6029807c81cf05d4073418b873207620afc15f014505f62da817c83030a7409f4175854e064a0afc1a703a904b609f82d482473f6401ec41f1fd900b601e802d07b5028613682930496063204ac0950f8e027e8518076812b03a404a800103fe0e9c84c8027002233d42728d26812b03a40138011083e129425180d11006349a033ca1f00ce2e5a034c689062a0a72030c18f03721a940db4001800201a404a80a100c2006c0c040618002001403480a1013e018485e409f8246027c050806922820002091c2770316000600080a100d2018483c4101855600c202bd0471bf500060308069014204fc00082f900ae04041148015043a1af4289410180c201a4050813f00020be480b86f300ae08a43bd821c81d716640e440c99a5e461c6d240bd8d9a1aba052c269017a0f7405e8037014a074414e83010502061400c80110ac210c46bb905b1b1d02f605281d1053a09cc012838d00ba011c0ca8183087e018422981e5036605c43e780f4815f108c02740a5850208d403d81fd04e20a9203dc0250e520d5c0d14065846a00940e9807b04e6059c032918f025a07b203dc17503a608d40eb807513ce05740b385fc80cb074c2fe89e513ce0a72023c59f06b60ff405e8565015d009605282b90ba60094240827300ca011c00c807b1c9901962e980a5004a1204139864b0baa1c7401b83e505020ae402b818500ca03ac064812b1a263a5c1ec87f30e2a2b0a064c03701921872075cf610f163d947af87150c722b0a064c037075200446c78d930616416c2584065806e0cc47474025814a0ae42e98065004a3a940088da0804b032403280a505020ae42e980eb004a3a3a075c0a500ca174c2ea82b90192057c2518011083e362a064c0a50572175408080a500ca1bb415c85d301d5019605282b90baa03241db812300320192091c6ed0203006409540c9819202942ea82b9025600446c782ab032a060c3d78db28193045405281850aa206540c187af014a0ae41558642814b001405280c9024604047e780050baa03442518a4f1acd040609180c9000a175406883d10766128c08086bd1bfd048e06480a5000a175406885d31fa21bb47f340c9814a00142e980c9026e3f42064c0c9014a00142ea80d1008e00a47758715108609ec09d404780ae17241e889ed0766100c24c804707f9032624080a5000a174c7ec8ff313da104c0808e06814b00143e38027006e17540688011021e048a00fc01f10623f640648fd301023f5c11780a51091007e03b801f00823f643e88f468293052401b8f8482f73ff47048ff90b8225420b9c5891b3505b61b081a482d7279c2fe4169827e04a20a1c03704fd037e77582771f81035e2059046813b0f3432c83c902f615da029c00902d20274029813f12820eba04ec16909be14a40a1800901ae0aa406f81fb0402023c1768299013a16dc2c384b881bf035c26f81df02d615ac20c405382d2050c004810501be0c5404781fb0566014c82c845c81bf04140b4881b01be023a0b4c31d02d105ae029847503bd0506047811383f609ba07dc67300ed034611d91ad074e03ec021803700623e3c83f80d100ee1b0c4ea40fb81a203ec7a88767064646ac7ea8037056e009c591823d02d503ee6b880fb1ae205040688077150a3faa04cc00b0132040a07dc037028103264248311063608bc0648665013e123c159804908a2023c517850701f5026604c828f0225034606891ac828300547ea413b820e3f0203bc141044a04ec03b841e82770894106813b1f0e3f0c2df8fcd02e616fc7e68069241901de03b84a31fc219642df88591f9901de20b84a31fc23f746b48a4f02da3e1c2ea806909321294776800d00ed08363e28eec82db3f741068d68827704ec7ed82151bfa05b42728eec842b04ec7ed8069001616fc8698fcc82f31dcc0f7416d82da08920a3c4ab05c105067ed813b806e0892094c03116e5048e0028d6a817739343ef8e4e804b00942ea812b00ae172c0038199033e02ec0dc89c503d9036601285d50256036408780250baa04ac2e984a3241213f416e40d9804a174c02b8d171d4a1fe4286840905de3a62069c6e502c503162a78a1508ae16b44268838817700dc0878e7e804f009c736840907e60ec421283cd07760f1c735402785be39bc03480c5004e034c6e180bb0256128c41a8e2d0d1a03a400580d881a70b7c73786f10fd612940958e2d052619641bd402785be39bc0698e79018a390c29285a320ea38b409580bb03ee0b046e1825d082603a41d883db004e343a06ec7e901d1036616f8e6f01a639e451682c51c85034e41980c480ef01dc150850e81770a2c06e80e9017639dc68780d31cf20b2406c40bb828e03a468780c50176)))) (q (q (ReplayFast.packedGroup 6 0x740168076807703ec010402f805e007e00f9073004100c600a8020805f034402e907a805b19cc09340258ece00841db8781013d008600e807721460084775801f1f9e007454d80768043007403b8409003a01dc0108f47003e0c847e74021803a01dc0298dfb004200347c28d67005a2542010c02500a637ec00e8077081600847c2823f01290086012801d00ee014c6fd840b0042200c0f88094804b0084136829905260a8414f8fc11f0a00c410981788043007403b801f1f9e034401086cf1bf50086068801f1f9e007403b80211e8e014c54d8eea8043054403b401f806e0a5c01b8025003a015c010802f0076010400f8030808300f403b8037047e13b422780d0807700bc01b802500ae007403b8eeb0062007c6fd823f0076035c7a3403b804a00dc7758dfb047e43dc06886570efe09b41bd80de805f00dc0128021007a007403b8f85005e3f0401d81031bf602d40208f468077009401b801d00ee1f4413a8f46805f009401b8f85029e00dc0128021007a007403b8eeb028e01b2010c01d00ee102402b8025006e0eac067802f1e8e3f040568f851ace41fc08f8eeb1bf604d401d80211101015e1a38879068600dc012807f00f600f400e80770812016423e814903e213b40688657031a09b402b80df096e359c34e87f90f3d015e32b8025006e00cc0b2801f1dd6015c7a3407f875600dc012805908fa05241a381f1005e3f040cb818901a2310c7e881c71acd01661a381f1004a00dc00e807703fe10246fd8059007a033c7a39047029e3baa02cc01d00ee0164036c0af01a1009600a806d004a02946a84025804a0a3400c802700fe21e41a38343003a01dc04b818b028a061c442840907150296012828d0032009c1a381f1003a01dc0c2818d04da171433281650156049c3e8803c80ff01fc14680d1002a349c255805d076901fe00a806d803a01dc39b8d6c80bb0074204807680530a441bd4025803a01dc0129155005201740938415007a00bc08b405d803201040134029806e04a4012c3ab003a01dc00a811f0dae33d200ec05d00da00741c684c100490076036801d00520174240803d00fe0294059802707d200c411786651092145422883010d160c6c56580d1095e42e42828699100e0a2408940b3803a00a409c805c814b0074014805d006e02da03fc0b3003a00a403f406d803a00a402e80370176467c00e802900ba120401e80a501a202cc01b88c9080601640f881eb00da0a5a052c0bb003a00a402e8037014a150c8cf40bb81660074014805d018602ec06883dd001d02ee059801d00520174240803d006e0b2c27f80bb002a04ea05dc01d00520174240803d020e3592059c05d016600dc00e8029016f012414b40b3803a00a402e8481007a02cc1178849006614541808acb01a102ce059805d006e007401483a9016e02b483f8b72816f37e47e082671ac9024e06a82fd012502ce066805d803a00a402e4001800203d2057c00110cd02ae00084a080db000403640a9800204ba052c0010235028e00080f88143000443240998002140204ac0010265023600087da811300043cc407b800212ca03ac00102a901a6000840c80cb00048c940078002001a02ed07304ca3f3a014c02900ba05740548075152d0176014813f046a059c02e8065008e01a202ec07b027e00a41148235012a017415c848102ce023407883dd0e3a04ac0448dc50fe63a5c38a860f243a1832044c0891b7e099c685405d827e017407880a4812b01ec0148229012a405c6d082671c41025603d802904520874209876a80f704fc01b839f0f8e06540c1807b084a081c0528065044500a604a813e803b00a400e409580f6009202ac19103fa09c4047404783a205aa014c02900f604fa014c001027e08d41d48029000e0a8c10c819103fa09c43bb81b4805304fc012805503de00a40ae82730e062a5a014c47d027e009411480a50052011c2cf81d70a621c1c37f85150f66038c2de90750976211c0954055800211f409f8025045200a41d4821b042e011c2cf83af0a62430429d87c901c616f402a4029800204fc1cf87c7032a060c3e782ef084a081c014810d014a019404a8e371b96346425284130165025686e8d1b1c72373436584a5016501ee12c80688053060c10b87c7027e0e7c11a828104b2075c047806903fa0294032807b1a1606f405d401d8002025401483230f5200f400e80c10ed200041808525166228b483a86f9098a126408c80d10e26056432c885902b603f407b82551041007600080290f5200f4048809506220c6c1918301003a039c23e82e30932128c068919f0a4a1be438980010cb20e2404780991dd60a4c3ec869d0d32174437382ff04bd026600083890cb21ea41d48019004e4124108826f093a07ec03980a108721a7434c80ab015e17442da86e6812b0074073812308fa025401882ab009a02da04ac0010f32196408a80d08053040400ec143012a0074014815f1e8d00a60008095003a050c0148eeb094a1ea4516803c803b00040a187a9007a026400e85d30c3600546b9881f014634f200ec1370002050c1e88875002a0ecc25180d1003a05a60068d268287048c8ce8095830a0252091c00102460ea484c8143002a182c69341438002048c0c280950752426477584a505de1bc46fd41238492040623e80e70062) (q (ReplayFast.packedGroup 6 0x139467a40378ba613241d48045231e41fc15782831a5234cc30c80351a7100ce00a8d6b041235ea018cd67041235da017c01b002a00bc11c804d005a35dc6c98d8d0e6600c421280670c4a149410391cb1a8100c685a83fd0a2a100c5cb907b060207dc6c7402f802a3622006c015006200bc01b800d1ace00cc6b5400d802a00c4017800d07d600dc44e8015009a070411c80331aee364c6c6804b031235040f88525005607b201bcd91003635ca019c9ed07a2132420183c1084a0fea016c0150059003600283a91ace35cc6b29049002a00146b5800d0506349a018c3b9000100be0d58000805b013400f4027868a1ca2011cd1303d2363a00ac001003600b40008037111600bc01184bd006e009c00080130cae005405080370756450c67c402d805e1fa4011c02d0cca008a016c001006e45ea011c0650029007609e8000802b000400d8015006e224c0004015805a0054019801d00590056016802f002a007600f80490045005601b8015003a001c018801119f100c6424831b062219940b282b3012605f4047401d806e009a00ac001002a2124180822f0a2a000411c8037003a004c6c68d93172e364200ec84902c2007405c402f80d60002016c037005a001c6c3402d805e00040028037176200b4000801f04720eac8a180370002001c6c6803719f2364c1d580310f4a1b4c0ce8028805b007c066802c806333e43548d8e805f01241058000805b000401b8d770afa3822013d1850001008e01280a6803f000c000801f0f8e005c00080370122136200fc01f0032462c000401f8006006400f8001002602446c4401f800600640118001005a08bc42485150602020400f8027172e421470b40278472072a00fc027003e008a016c027003200b48988000805b012c01140299b1629446c8402783620002012c0170001008e01280230bca0002012c0230006000400280dc804700640008003000a008c3e380ec80471f1c3f48021800e35da00fc3e90752000433281c5045e2124228801f02ae0e640b3802300422a5c257828905e5008e37186028043001403c401f86220c6c0a0401d8b7a08bc295808b0422091403940198036000200ac017014d00460fa84130de206343388612800f004c0004003800200141ef80cb0006004c00382331a5e34e43908d2c800f09ac00040038002004c00d80371a5500060008025003e00a411a8007002206a40fe8003022100460008029004a007c030816c80070b0c169808e800300a4013801f004a0074005802d002200bc00088a7034609b40dc82af000600e40114003806e093c0bd8019017d000600f803b0302007c00181b304320094018802f007600a401383150002028c08591b680070094001801f03a600bc0088037005a002c013801d03ce0c040dd82af04a605ec368801500421b5c67b4031805e00ec00f8025046a023c10b81e706ca0442017c03b003e009411a80548007004432b8025003e00ec0eb8003005208d4146818111da01a40cd81eb06ce1ad48994011802200b600f8025046a0af434a808f042e0c6c138819103cd0046008802f003e0e7c012800b003a00b40188a9b1b1213e46d140319b0e182c6ca402d8d3e1f140904011803e0ae40084023803e0e7c01480250046007c1cf802c802300bc00f8025005208d400e80110062096402082af05a600f4047826d03fa068c0d9824c8083009400f8259004e044404c838703fa03ac3c28170807b11341278e7e8063004400a8e8d15360a12017c01f073e0094014802f03a6008c2d4802c805f009c00e8025001600f40178185006201046ed84fb19dd010636b840b0ff210c201ecf1b1bba0d04696402f881200940058027111237843fc8cee805b009400f81d3005208d40178125005a1932011c023045500c678780151a6100be00f8025046a074c0708396805b16f423b80d28053007c15c80250b96001c0cc81b900520e7c2e9801d018a11ac079803104e200bc157819f03da0c0400585d5004e09641298785066600dc06285af0a9e152c016846a8053007c0128269003e00942e58007033209c401781b9055e067c0f6830100160ae42e9801d00761e14129817b03c60054014403b803e0964012402d806e172404c82d7005900c601b801f05720362017c01f004a08d415e8695011d00a620480291a82091c67c402993da026a013c025001a007c11a802703fe0ae42e1814b00520a540724029804a07fc00f81a104b6073a013c01f004a009c01483af0f6617ba014c0db0049009e0128027001a00a40fe808c805b09840168a8511122c0c6f6402d9112389471180711bd500a6012800d004e00a400f823501c900a61c8810500e9009e00f8025046a0a5414d808f010a007a012c13f003d008e2e9804713ce090c0b140219af2169c77e401f80420064013802d004600a400f801d00ee00c47c18025005d00c600e807700420064013802d0046007c1db80b10f0200be1aa803c805b00b400f8021003a01dc00a83bd1add00b60108117005e17541c6802304420d1c0fc8230804700ec0118f4f003a01dc27c8020804700ec017802d006200f4010801d00ee008c07f403b803e007401d4031803e00a40188d3d01523592014c02f0042007403b8659008200a40e18291015600f400a8cf5016a34f2020c02f0cb20594016c01f0042) (ReplayFast.packedGroup 5 0x6b40774035864221fa019c015024e36a44158d94804f006c02980230002032c0128403004e07c444c8189037a070420481bf1b36365c01780831b39009e013805a8063008c00080cb004a001401883b4804f009c0f64031824e00a40f98a2d1b3d00a600a84091b29009600a80010196007c0298009004a00a41ca849908ca0ed4201804e80530004065826d06ae06340f88728804b0054029814b029a1ca4028804e803700540008023004a368c00d8015000233f401484471b2900a6851884f0015009601480190016009408e83c8805f00546cf905f06020c2c01740258032002c0008017004a032c01184c5006236646cf843309d23672018c001098a032c0608d1b1a4210cc2748d1e805300940008cfb003a0004060822c804b000400e8001019622243908d068047008c00090a30039008e011800110da076c00040238002010c00e40218032002a00ec01b0015004e339800b802a00a400e800b00020014009802100a6049a010c01d000e361c54d8d2a80270004009801d1602361a00ec3a9001600748a1802c803b1b74000400b806200cc012801d006a008401b800103561fbc2a68873239607c411b8013031a002c13686b713a2089c00b8022806f000400280e900963e5201ac01d004a0004002803501d23e547cf8323081621e483d805f01d900d600080cb0026361c000840b00c6072a00ec015004a000401a801d0196182488085a31ff23c2c009907506be002c3ec9010806b009400080070f6e002c6bb865f01120c040008239005a07340b08d931a8209bc0638525048204640ac806e804b0094018c0150053001c6c4402580021b74018801d004a00cc35087dd000e09e46c387d31b1e012401487a51b1900ce4128000806300c4000852122022092018c00102620072012c001000a00c401f80251be20b6c7d54025800200c401f80170066009474b82db1b8900ce81282db1c2d009600a8001006200fc012905f0c0a0c0443c800300663864880807d0e7100ce0008031004a09240028abb06161314096887e806300540128001000a404c7cf82b501964054512905f1e16005c180830b1d1600be03e817e804b000400282390492001c0128d13009236446c68d93056a417c01a830b098a04b46a0400d800a354c0658d848017002c006889300362a6c695805316023502006c00b1126006c67c800d0816018c6c9400d800a20cc0658d528017002c006801b1b21003600a8da7075200346c8907f0c1634da006c13f1ae5002e006802f006200cc005813f05063594264813f13f603442e884830932349c1608293055e02f4043400b806200dc061800b02d2))) (q (ReplayFast.packedGroup 4 0x54c01480c88037005400080030abd005e00a80010006004c00c800b0646095c6d4802d10f2368c01483b1013a0322009c015000600040028257002e345c016800d805200ca001c00100060034009801b10da1c840ba401b8646000400280e9035621cc15581ef03e2007c11b818d00a6089c13682050d6d004e006815b001a000400182570026005c6908d1f145a149425284a31a1204ac24681f7055a0c0468a8b970405004e3438000801b00040d880038002000c3e3801c8007000400e8001000a000c12b80430f62003c0098d991b3e00340938109145a128c6cd815b03ee00ac6ce400d8002001400187b1001a003a009c001000a000c3d8800f1602049c006c32303ee043c0b940038042010c24687c50005002600a80070002008c00d800d1af600946bc8a9b05b6000c67b800900a634fc3d88012804b00040f080150032002c0608d7a803700540008005000e006c131800b1ab200946ab803f06a6358a012c001000a1f1c074401b8002008c00d8025001206bc00140258046000400d8025000a009c001860504ee1a140c681f1005e100c014816f00b500be00a81bd076a0ec425283cd0192369c4578176804f008c000801b0196009400280530062126401383b10066128c01a81bf1b3e05fc6cd87b1005e0c340058d9d04da) (q (ReplayFast.packedGroup 1 0x1412b800d0f8e2272005c0150016000400280031ab20c8c02981f719fa00446d2400b802a000c000800500260064005801b005a077400b800f1b4e) (ReplayFast.packedGroup 0 0x700120054000800307ee0054001800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36847 : (runProg 6 (evenMask 217) (s36847,get4 s36847 0) p36847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 60] [15] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 60] [63] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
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
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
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
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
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
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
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
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h3 h9 h34 h50 h51 h53 h54 h57 h68 h69 h75 h85 h98 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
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
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s36847 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3880,Z7704,(R u65 Z21 65)⟩,⟨(R u85 Z1129 85),Z5492,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6209,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R Z2678 u115 115),Z6965,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z375,Z4878,Z375,Z375⟩,⟨Z1327,Z5722,Z1327,Z1327⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6446,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2982,Z7122,Z2982,Z2982⟩⟩,⟨⟨(R Z590 u11 11),Z5116,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1466,Z5829,Z1466,Z1466⟩,⟨(R u112 Z2269 112),(R Z6727 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3143,Z7242,Z3143,Z3143⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5261,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1632 32),(R Z6002 u68 68),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2408 48),(R Z6836 u68 68),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3434,Z7488,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z4248,Z7784,(R u3 Z148 3)⟩,⟨(R u85 Z1190 85),Z5563,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R Z1975 u98 98) u118 118),Z6308,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7016,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4934,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1353,Z5745,Z1353,Z1353⟩,⟨Z2142,Z6576,Z2142,Z2142⟩,⟨Z2999,Z7150,Z2999,Z2999⟩⟩,⟨⟨Z651,Z5146,Z651,Z651⟩,⟨Z1508,Z5854,Z1508,Z1508⟩,⟨Z2312,(R Z6747 u68 68),Z2312,Z2312⟩,⟨Z3181,Z7270,Z3181,Z3181⟩⟩,⟨⟨(R Z930 u81 81),Z5291,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1656 96),Z6072,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),(R Z6863 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3514,Z7532,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z284,Z4741,Z284,Z284⟩,⟨(R u96 Z1241 96),Z5634,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2015,Z6346,Z2015,Z2015⟩,⟨Z2847,Z7068,Z2847,Z2847⟩⟩,⟨⟨Z495,Z5020,Z495,Z495⟩,⟨Z1390,Z5780,Z1390,Z1390⟩,⟨(R Z2187 u98 98),Z6624,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3044,Z7189,Z3044,Z3044⟩⟩,⟨⟨Z697,Z5188,Z697,Z697⟩,⟨(R u96 Z1546 96),Z5870,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2338,(R Z6784 u68 68),Z2338,Z2338⟩,⟨Z3233,Z7404,Z3233,Z3233⟩⟩,⟨⟨Z993,Z5369,Z993,Z993⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6133,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2483 112),Z6887,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3656,Z7579,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z4803,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1299,Z5684,Z1299,Z1299⟩,⟨(R u48 Z2039 48),Z6413,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2936 113),Z7091,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u75 Z539 75),Z5066,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u32 Z1420 32),Z5805,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2230 75),Z6700,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3093,Z7211,Z3093,Z3093⟩⟩,⟨⟨(R Z747 u11 11),Z5236,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1581 32),(R Z5958 u68 68),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),(R Z6804 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7458,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1040 u68 68),Z5408,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1865 u98 98),Z6165,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2648,Z6911,Z2648,Z2648⟩,⟨Z3830,Z7609,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3884,Z7714,(R u65 Z66 65)⟩,⟨Z1167,Z5505,Z1167,Z1167⟩,⟨(R u54 (R u34 Z1930 34) 54),Z6218,(R u54 (R u34 Z1930 34) 54),(R u54 (R u34 Z1930 34) 54)⟩,⟨(R u54 Z2750 54),Z6983,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z382,Z4901,Z382,Z382⟩,⟨Z1337,Z5727,Z1337,Z1337⟩,⟨Z2110,Z6502,Z2110,Z2110⟩,⟨Z2986,Z7127,Z2986,Z2986⟩⟩,⟨⟨(R u75 Z601 75),Z5122,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨Z1482,Z5833,Z1482,Z1482⟩,⟨(R u112 Z2279 112),(R Z6731 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3152 u117 117),Z7247,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5265,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1644 96),(R Z6020 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),(R Z6849 u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3451,Z7494,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z158,Z4604,Z7799,Z158⟩,⟨(R u32 Z1203 32),Z5584,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1989,Z6320,Z1989,Z1989⟩,⟨Z2822,Z7038,Z2822,Z2822⟩⟩,⟨⟨Z459,Z4969,Z459,Z459⟩,⟨Z1357,Z5749,Z1357,Z1357⟩,⟨(R u34 Z2151 34),Z6590,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z3018,Z7155,Z3018,Z3018⟩⟩,⟨⟨(R Z665 u69 69),Z5152,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1512 85),Z5858,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2319,(R Z6753 u68 68),Z2319,Z2319⟩,⟨(R Z3206 u118 118),Z7275,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z934 u81 81),Z5304,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6088,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2471 48),(R Z6868 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3569,Z7537,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z289,Z4759,Z289,Z289⟩,⟨Z1254,Z5643,Z1254,Z1254⟩,⟨Z2019,Z6366,Z2019,Z2019⟩,⟨Z2873,Z7074,Z2873,Z2873⟩⟩,⟨⟨Z500,Z5052,Z500,Z500⟩,⟨(R u75 Z1398 75),Z5787,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2203,Z6640,Z2203,Z2203⟩,⟨(R Z3050 u115 115),Z7195,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z707,Z5197,Z707,Z707⟩,⟨(R u96 Z1556 96),Z5883,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2342,(R Z6789 u68 68),Z2342,Z2342⟩,⟨Z3248,Z7415,Z3248,Z3248⟩⟩,⟨⟨Z1008,Z5380,Z1008,Z1008⟩,⟨(R (R Z1815 u67 67) u115 115),Z6138,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2508 113),Z6894,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3710,Z7585,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u135 135),Z4848,(R (R Z324 u5 5) u135 135),(R (R Z324 u5 5) u135 135)⟩,⟨(R Z1305 u81 81),Z5698,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u112 Z2058 112),Z6418,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2946,Z7096,Z2946,Z2946⟩⟩,⟨⟨(R u75 Z545 75),Z5070,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1431 32),Z5811,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2235 75),Z6710,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3104,Z7216,Z3104,Z3104⟩⟩,⟨⟨(R u75 Z762 75),Z5242,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1601 96),(R Z5964 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),(R Z6810 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3331,Z7462,Z3331,Z3331⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5415,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1869 u68 68),Z6176,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6938,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3859,Z7614,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4124,Z7773,(R u3 (R u1 Z89 1) 3)⟩,⟨(R u85 Z1177 85),Z5537,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u54 (R u34 Z1941 34) 54),Z6228,(R u54 (R u34 Z1941 34) 54),(R u54 (R u34 Z1941 34) 54)⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z7003,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R Z404 u68 68),Z4911,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1342,Z5734,Z1342,Z1342⟩,⟨Z2131,Z6512,Z2131,Z2131⟩,⟨Z2990,Z7141,Z2990,Z2990⟩⟩,⟨⟨Z622,Z5137,Z622,Z622⟩,⟨(R u85 Z1497 85),Z5844,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2286 112),(R Z6737 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3157 u117 117),Z7261,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z921,Z5274,Z921,Z921⟩,⟨(R u96 Z1648 96),(R Z6027 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),(R Z6854 u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3456,Z7499,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z247,Z4648,Z7816,Z247⟩,⟨(R u32 Z1218 32),Z5603,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1996,Z6328,Z1996,Z1996⟩,⟨(R (R Z2835 u115 115) u117 117),Z7044,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z478,Z5001,Z478,Z478⟩,⟨Z1362,Z5759,Z1362,Z1362⟩,⟨Z2166,Z6598,Z2166,Z2166⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7160,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z670 u69 69),Z5164,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1521 32),Z5862,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2329,(R Z6758 u68 68),Z2329,Z2329⟩,⟨Z3211,Z7280,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5308,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162),Z6104,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2475 112),(R Z6873 u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3595,Z7543,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z293,Z4773,Z293,Z293⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5649,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2024,Z6376,Z2024,Z2024⟩,⟨(R Z2892 u118 118),Z7079,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z504,Z5058,Z504,Z504⟩,⟨(R u75 Z1402 75),Z5793,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2218,Z6660,Z2218,Z2218⟩,⟨Z3055,Z7200,Z3055,Z3055⟩⟩,⟨⟨Z718,Z5217,Z718,Z718⟩,⟨(R u96 Z1560 96),Z5930,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2346,(R Z6793 u68 68),Z2346,Z2346⟩,⟨Z3260,Z7420,Z3260,Z3260⟩⟩,⟨⟨Z1017,Z5388,Z1017,Z1017⟩,⟨(R u34 Z1821 34),Z6148,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2550 113),Z6899,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3758,Z7599,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4859,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1311,Z5704,Z1311,Z1311⟩,⟨(R u112 Z2067 112),Z6426,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2965,Z7101,Z2965,Z2965⟩⟩,⟨⟨(R u75 Z554 75),Z5078,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u96 Z1445 96),Z5815,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),(R Z6716 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3115,Z7221,Z3115,Z3115⟩⟩,⟨⟨Z774,Z5247,Z774,Z774⟩,⟨(R u96 Z1605 96),(R Z5978 u68 68),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),(R Z6815 u68 68),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3339,Z7467,Z3339,Z3339⟩⟩,⟨⟨Z1095,Z5459,Z1095,Z1095⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6184,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2670,Z6950,Z2670,Z2670⟩,⟨Z3863,Z7620,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4212,Z7778,(R u3 (R u1 Z101 1) 3)⟩,⟨(R u85 Z1186 85),Z5551,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z1971 u98 98) u118 118),Z6296,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2796,Z7008,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z440 65),Z4927,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,Z5741,Z1349,Z1349⟩,⟨Z2136,Z6532,Z2136,Z2136⟩,⟨Z2995,Z7145,Z2995,Z2995⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5142,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1502,Z5849,Z1502,Z1502⟩,⟨Z2305,(R Z6742 u68 68),Z2305,Z2305⟩,⟨(R u54 Z3166 54),Z7265,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z925,Z5287,Z925,Z925⟩,⟨(R u96 Z1652 96),Z6042,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),(R Z6859 u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3465,Z7516,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z267,Z4712,Z267,Z267⟩,⟨(R u96 Z1232 96),Z5622,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2007,Z6340,Z2007,Z2007⟩,⟨(R u54 Z2841 54),Z7049,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z486,Z5014,Z486,Z486⟩,⟨(R Z1383 u11 11),Z5767,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R Z2183 u98 98),Z6608,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3032,Z7169,Z3032,Z3032⟩⟩,⟨⟨Z692,Z5183,Z692,Z692⟩,⟨(R u32 Z1532 32),Z5866,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2333,(R Z6763 u68 68),Z2333,Z2333⟩,⟨Z3225,Z7291,Z3225,Z3225⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5342,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1770,Z6120,Z1770,Z1770⟩,⟨(R u112 Z2479 112),(R Z6882 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3617,Z7548,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4780,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1290,Z5658,Z1290,Z1290⟩,⟨Z2028,Z6396,Z2028,Z2028⟩,⟨(R u113 Z2928 113),Z7086,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z508,Z5062,Z508,Z508⟩,⟨Z1408,Z5799,Z1408,Z1408⟩,⟨Z2226,Z6672,Z2226,Z2226⟩,⟨Z3078,Z7206,Z3078,Z3078⟩⟩,⟨⟨Z724,Z5230,Z724,Z724⟩,⟨(R u32 Z1576 32),(R Z5954 u68 68),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),(R Z6799 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7453,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1028,Z5393,Z1028,Z1028⟩,⟨(R u34 Z1834 34),Z6160,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2628,Z6906,Z2628,Z2628⟩,⟨Z3762,Z7604,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z354,Z4867,Z354,Z354⟩,⟨Z1316,Z5712,Z1316,Z1316⟩,⟨(R u112 Z2074 112),Z6438,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7106,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z5103,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u96 Z1452 96),Z5825,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),(R Z6722 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7226,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5257,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1627 32),(R Z5994 u68 68),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2404 48),(R Z6831 u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,Z7475,Z3397,Z3397⟩⟩,⟨⟨(R u85 Z1122 85),Z5478,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1899,Z6202,Z1899,Z1899⟩,⟨Z2674,Z6960,Z2674,Z2674⟩,⟨Z3875,Z7697,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3881,Z7705,(R u65 Z23 65)⟩,⟨Z1138,Z5499,Z1138,Z1138⟩,⟨Z1924,Z6210,Z1924,Z1924⟩,⟨(R Z2679 u115 115),Z6967,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z377,Z4882,Z377,Z377⟩,⟨Z1333,Z5723,Z1333,Z1333⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6448,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2983,Z7124,Z2983,Z2983⟩⟩,⟨⟨Z591,Z5117,Z591,Z591⟩,⟨Z1473,Z5830,Z1473,Z1473⟩,⟨(R u112 Z2273 112),(R Z6728 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3144,Z7244,Z3144,Z3144⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5262,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1636 32),(R Z6004 u68 68),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2409 48),(R Z6837 u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3436,Z7490,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u3 Z149 3),Z4512,Z7791,(R u3 Z149 3)⟩,⟨Z1192,Z5565,Z1192,Z1192⟩,⟨(R (R Z1976 u98 98) u118 118),Z6314,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7018,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u65 Z449 65),Z4935,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1354,Z5746,Z1354,Z1354⟩,⟨(R u34 Z2144 34),Z6578,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3005,Z7151,Z3005,Z3005⟩⟩,⟨⟨Z654,Z5147,Z654,Z654⟩,⟨(R u85 Z1509 85),Z5855,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2313,(R Z6749 u68 68),Z2313,Z2313⟩,⟨Z3191,Z7271,Z3191,Z3191⟩⟩,⟨⟨(R Z931 u81 81),Z5293,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1657 96),Z6074,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2465 48),(R Z6865 u68 68),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3528,Z7533,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z285,Z4751,Z285,Z285⟩,⟨(R u96 Z1242 96),Z5635,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2016,Z6348,Z2016,Z2016⟩,⟨(R u54 Z2852 54),Z7069,(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨Z496,Z5028,Z496,Z496⟩,⟨(R u75 Z1394 75),Z5784,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2188 u98 98),Z6626,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z3046 u115 115),Z7191,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z702,Z5189,Z702,Z702⟩,⟨(R u96 Z1547 96),Z5871,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2339,(R Z6785 u68 68),Z2339,Z2339⟩,⟨Z3234,Z7410,Z3234,Z3234⟩⟩,⟨⟨Z999,Z5370,Z999,Z999⟩,⟨Z1796,Z6134,Z1796,Z1796⟩,⟨(R u112 Z2484 112),Z6888,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3680,Z7580,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z308,Z4804,Z308,Z308⟩,⟨(R Z1301 u81 81),Z5692,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2041 48),Z6414,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2937 113),Z7092,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u75 Z541 75),Z5067,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u32 Z1425 32),Z5807,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2231 75),Z6702,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3098,Z7212,Z3098,Z3098⟩⟩,⟨⟨Z748,Z5237,Z748,Z748⟩,⟨(R u32 Z1582 32),(R Z5959 u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),(R Z6805 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7459,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z1041 u68 68),Z5409,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z1866 u68 68) u98 98),Z6166,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6914,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3831,Z7610,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3885,Z7715,(R u65 Z67 65)⟩,⟨(R Z1172 u21 21),Z5508,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u34 Z1931 34),Z6220,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u54 Z2754 54),Z6985,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z389,Z4903,Z389,Z389⟩,⟨Z1338,Z5730,Z1338,Z1338⟩,⟨Z2115,Z6504,Z2115,Z2115⟩,⟨Z2987,Z7137,Z2987,Z2987⟩⟩,⟨⟨(R Z617 u68 68),Z5126,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1485,Z5835,Z1485,Z1485⟩,⟨(R u112 Z2280 112),(R Z6733 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3153 u117 117),Z7257,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5266,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1645 96),(R Z6024 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),(R Z6850 u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3452,Z7495,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z159,Z4620,Z7800,Z159⟩,⟨(R u32 Z1209 32),Z5586,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1990,Z6322,Z1990,Z1990⟩,⟨Z2823,Z7039,Z2823,Z2823⟩⟩,⟨⟨Z471,Z4981,Z471,Z471⟩,⟨Z1358,Z5752,Z1358,Z1358⟩,⟨(R u34 Z2156 34),Z6592,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7156,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z666 u69 69),Z5160,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1515,Z5859,Z1515,Z1515⟩,⟨Z2326,(R Z6755 u68 68),Z2326,Z2326⟩,⟨Z3207,Z7276,Z3207,Z3207⟩⟩,⟨⟨Z936,Z5305,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6092,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2472 112),(R Z6870 u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3572,Z7538,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z290,Z4763,Z290,Z290⟩,⟨Z1255,Z5644,Z1255,Z1255⟩,⟨Z2020,Z6368,Z2020,Z2020⟩,⟨(R Z2888 u118 118),Z7075,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z501,Z5053,Z501,Z501⟩,⟨Z1399,Z5788,Z1399,Z1399⟩,⟨(R Z2211 u11 11),Z6644,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R Z3051 u115 115),Z7196,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z714,Z5198,Z714,Z714⟩,⟨(R u96 Z1557 96),Z5887,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2343,(R Z6790 u68 68),Z2343,Z2343⟩,⟨Z3252,Z7416,Z3252,Z3252⟩⟩,⟨⟨Z1014,Z5381,Z1014,Z1014⟩,⟨(R (R Z1817 u67 67) u115 115),Z6140,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 Z2509 113),Z6895,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3716,Z7587,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z336,Z4849,Z336,Z336⟩,⟨(R Z1306 u81 81),Z5701,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u112 Z2061 112),Z6420,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2958,Z7098,Z2958,Z2958⟩⟩,⟨⟨(R u75 Z548 75),Z5071,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1432 32),Z5812,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2236,Z6712,Z2236,Z2236⟩,⟨Z3105,Z7218,Z3105,Z3105⟩⟩,⟨⟨(R u75 Z763 75),Z5243,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1602 96),(R Z5970 u68 68),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),(R Z6811 u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3333,Z7464,Z3333,Z3333⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5416,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1870 u68 68) u98 98),Z6178,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2667,Z6939,Z2667,Z2667⟩,⟨Z3860,Z7615,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4148,Z7774,(R u3 (R u1 Z91 1) 3)⟩,⟨(R u85 Z1178 85),Z5540,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u54 (R u34 Z1943 34) 54),Z6230,(R u54 (R u34 Z1943 34) 54),(R u54 (R u34 Z1943 34) 54)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z7005,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R Z405 u68 68),Z4916,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1343,Z5738,Z1343,Z1343⟩,⟨Z2133,Z6520,Z2133,Z2133⟩,⟨Z2991,Z7142,Z2991,Z2991⟩⟩,⟨⟨Z628,Z5138,Z628,Z628⟩,⟨Z1498,Z5845,Z1498,Z1498⟩,⟨(R u112 Z2287 112),(R Z6739 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3158,Z7262,Z3158,Z3158⟩⟩,⟨⟨Z922,Z5280,Z922,Z922⟩,⟨(R u96 Z1649 96),(R Z6028 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),(R Z6855 u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3460,Z7500,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z261,Z4676,Z7817,Z261⟩,⟨(R u32 Z1219 32),Z5606,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2002,Z6334,Z2002,Z2002⟩,⟨(R (R Z2836 u115 115) u117 117),Z7045,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5002,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1373,Z5760,Z1373,Z1373⟩,⟨Z2168,Z6600,Z2168,Z2168⟩,⟨Z3028,Z7161,Z3028,Z3028⟩⟩,⟨⟨Z671,Z5167,Z671,Z671⟩,⟨(R u32 Z1522 32),Z5863,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2330,(R Z6760 u68 68),Z2330,Z2330⟩,⟨Z3222,Z7281,Z3222,Z3222⟩⟩,⟨⟨Z967,Z5309,Z967,Z967⟩,⟨(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162),Z6110,(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2476 112),(R Z6878 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3614,Z7544,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4774,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5650,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2025,Z6380,Z2025,Z2025⟩,⟨(R u113 Z2921 113),Z7080,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z505,Z5059,Z505,Z505⟩,⟨(R u75 Z1403 75),Z5794,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u75 Z2219 75),Z6664,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3056,Z7201,Z3056,Z3056⟩⟩,⟨⟨Z720,Z5222,Z720,Z720⟩,⟨(R u32 Z1573 32),Z5942,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2347,(R Z6795 u68 68),Z2347,Z2347⟩,⟨Z3261,Z7422,Z3261,Z3261⟩⟩,⟨⟨Z1019,Z5389,Z1019,Z1019⟩,⟨(R u34 Z1822 34),Z6154,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2552 113),Z6900,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3759,Z7601,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4861,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1312,Z5705,Z1312,Z1312⟩,⟨(R u112 Z2070 112),Z6428,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7103,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u75 Z557 75),Z5083,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1446 96),Z5816,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2249 48),(R Z6717 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3121,Z7223,Z3121,Z3121⟩⟩,⟨⟨Z777,Z5253,Z777,Z777⟩,⟨(R u96 Z1606 96),(R Z5980 u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),(R Z6816 u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3341,Z7468,Z3341,Z3341⟩⟩,⟨⟨(R u54 Z1113 54),Z5464,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6190,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2671,Z6951,Z2671,Z2671⟩,⟨Z3864,Z7622,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4224,Z7779,(R u3 (R u1 Z104 1) 3)⟩,⟨(R u85 Z1187 85),Z5557,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z1972 u98 98),Z6298,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2797,Z7009,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z441 65),Z4929,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,Z5742,Z1350,Z1350⟩,⟨(R u34 Z2138 34),Z6569,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2996,Z7146,Z2996,Z2996⟩⟩,⟨⟨Z647,Z5143,Z647,Z647⟩,⟨(R u85 Z1503 85),Z5850,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2306,(R Z6744 u68 68),Z2306,Z2306⟩,⟨(R u54 Z3167 54),Z7266,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z926,Z5288,Z926,Z926⟩,⟨(R u96 Z1653 96),Z6044,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),(R Z6860 u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3467,Z7518,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4720,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1235 96),Z5624,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2009,Z6342,Z2009,Z2009⟩,⟨(R u54 Z2843 54),Z7050,(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨Z488,Z5016,Z488,Z488⟩,⟨(R Z1385 u11 11),Z5775,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R Z2184 u98 98),Z6616,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3035,Z7170,Z3035,Z3035⟩⟩,⟨⟨Z693,Z5184,Z693,Z693⟩,⟨(R u32 Z1533 32),Z5867,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2335,(R Z6779 u68 68),Z2335,Z2335⟩,⟨Z3226,Z7398,Z3226,Z3226⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5362,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u3 Z1772 3),Z6125,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2480 112),(R Z6883 u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3618,Z7549,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4781,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1292,Z5671,Z1292,Z1292⟩,⟨Z2029,Z6400,Z2029,Z2029⟩,⟨(R u113 Z2930 113),Z7087,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z509,Z5063,Z509,Z509⟩,⟨(R u32 Z1414 32),Z5800,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2227,Z6692,Z2227,Z2227⟩,⟨Z3080,Z7207,Z3080,Z3080⟩⟩,⟨⟨Z738,Z5231,Z738,Z738⟩,⟨(R u32 Z1578 32),(R Z5955 u68 68),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),(R Z6800 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7454,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1030,Z5394,Z1030,Z1030⟩,⟨Z1843,Z6161,Z1843,Z1843⟩,⟨Z2645,Z6908,Z2645,Z2645⟩,⟨Z3763,Z7605,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z356,Z4873,Z356,Z356⟩,⟨Z1317,Z5713,Z1317,Z1317⟩,⟨Z2079,Z6440,Z2079,Z2079⟩,⟨Z2976,Z7119,Z2976,Z2976⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5104,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1456 96),Z5826,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2259 48),(R Z6723 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7239,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5258,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1628 32),(R Z5996 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2405 48),(R Z6832 u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3399,Z7477,Z3399,Z3399⟩⟩,⟨⟨(R u85 Z1124 85),Z5480,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1919 u69 69),Z6204,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2675 u115 115),Z6962,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3877,Z7698,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3882,Z7710,(R u65 Z32 65)⟩,⟨(R Z1147 u118 118),Z5501,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u34 Z1925 34),Z6211,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u54 Z2748 54),Z6968,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z378,Z4899,Z378,Z378⟩,⟨Z1335,Z5724,Z1335,Z1335⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6498,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2984,Z7125,Z2984,Z2984⟩⟩,⟨⟨(R u75 Z594 75),Z5118,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨Z1476,Z5831,Z1476,Z1476⟩,⟨(R u112 Z2274 112),(R Z6729 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3147,Z7245,Z3147,Z3147⟩⟩,⟨⟨Z883,Z5263,Z883,Z883⟩,⟨(R u32 Z1642 32),(R Z6008 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),(R Z6838 u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3437,Z7492,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z4536,Z7796,(R u3 Z150 3)⟩,⟨Z1193,Z5580,Z1193,Z1193⟩,⟨Z1977,Z6316,Z1977,Z1977⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7021,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u65 Z450 65),Z4942,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,Z5747,Z1355,Z1355⟩,⟨(R u34 Z2145 34),Z6580,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3006,Z7152,Z3006,Z3006⟩⟩,⟨⟨Z660,Z5148,Z660,Z660⟩,⟨(R u85 Z1510 85),Z5856,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2314,(R Z6750 u68 68),Z2314,Z2314⟩,⟨Z3194,Z7272,Z3194,Z3194⟩⟩,⟨⟨(R Z932 u81 81),Z5298,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1658 96),Z6076,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2466 48),(R Z6866 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3536,Z7535,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z286,Z4757,Z286,Z286⟩,⟨(R u96 Z1244 96),Z5636,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2017,Z6350,Z2017,Z2017⟩,⟨(R u54 Z2853 54),Z7071,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z497,Z5040,Z497,Z497⟩,⟨Z1395,Z5785,Z1395,Z1395⟩,⟨Z2189,Z6628,Z2189,Z2189⟩,⟨(R Z3047 u115 115),Z7193,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z703,Z5190,Z703,Z703⟩,⟨(R u96 Z1548 96),Z5872,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2340,(R Z6786 u68 68),Z2340,Z2340⟩,⟨Z3235,Z7412,Z3235,Z3235⟩⟩,⟨⟨Z1002,Z5374,Z1002,Z1002⟩,⟨(R Z1812 u115 115),Z6135,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2485 112),Z6892,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3688,Z7581,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z309,Z4829,Z309,Z309⟩,⟨(R Z1302 u81 81),Z5694,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2048 48),Z6415,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2939 113),Z7093,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u75 Z542 75),Z5068,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u32 Z1426 32),Z5809,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2232,Z6704,Z2232,Z2232⟩,⟨Z3101,Z7213,Z3101,Z3101⟩⟩,⟨⟨(R Z749 u11 11),Z5239,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1599 96),(R Z5960 u68 68),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),(R Z6807 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7460,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u85 Z1070 85),Z5413,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1867 u68 68) u98 98),Z6168,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6916,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3832,Z7611,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3886,Z7720,(R u65 Z69 65)⟩,⟨Z1173,Z5511,Z1173,Z1173⟩,⟨(R u54 Z1934 54),Z6222,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z7001,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R Z400 u68 68),Z4904,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1340,Z5731,Z1340,Z1340⟩,⟨Z2121,Z6506,Z2121,Z2121⟩,⟨Z2988,Z7138,Z2988,Z2988⟩⟩,⟨⟨Z618,Z5127,Z618,Z618⟩,⟨(R Z1488 u21 21),Z5836,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2281 112),(R Z6734 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3155 u117 117),Z7258,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5267,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1646 96),(R Z6025 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),(R Z6852 u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3454,Z7497,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z160,Z4632,Z7813,Z160⟩,⟨(R u32 Z1212 32),Z5597,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1991,Z6324,Z1991,Z1991⟩,⟨Z2833,Z7040,Z2833,Z2833⟩⟩,⟨⟨Z472,Z4984,Z472,Z472⟩,⟨Z1359,Z5757,Z1359,Z1359⟩,⟨Z2159,Z6594,Z2159,Z2159⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7157,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z668 u69 69),Z5161,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1519,Z5860,Z1519,Z1519⟩,⟨Z2327,(R Z6756 u68 68),Z2327,Z2327⟩,⟨(R Z3208 u118 118),Z7277,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z941,Z5306,Z941,Z941⟩,⟨(R u34 Z1723 34),Z6096,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2473 112),(R Z6871 u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3579,Z7539,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z291,Z4770,Z291,Z291⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5645,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2021,Z6372,Z2021,Z2021⟩,⟨(R Z2890 u118 118),Z7076,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z502,Z5056,Z502,Z502⟩,⟨(R u75 Z1400 75),Z5789,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R Z2214 u11 11),Z6648,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3052,Z7198,Z3052,Z3052⟩⟩,⟨⟨Z715,Z5203,Z715,Z715⟩,⟨(R u96 Z1558 96),Z5895,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2344,(R Z6791 u68 68),Z2344,Z2344⟩,⟨Z3258,Z7417,Z3258,Z3258⟩⟩,⟨⟨Z1015,Z5386,Z1015,Z1015⟩,⟨Z1818,Z6142,Z1818,Z1818⟩,⟨(R u113 Z2518 113),Z6897,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3722,Z7597,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z346,Z4850,Z346,Z346⟩,⟨Z1307,Z5702,Z1307,Z1307⟩,⟨(R u112 Z2064 112),Z6422,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2959,Z7099,Z2959,Z2959⟩⟩,⟨⟨(R u75 Z550 75),Z5072,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u96 Z1440 96),Z5813,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),(R Z6713 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3108,Z7219,Z3108,Z3108⟩⟩,⟨⟨Z765,Z5244,Z765,Z765⟩,⟨(R u96 Z1603 96),(R Z5974 u68 68),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),(R Z6812 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3335,Z7465,Z3335,Z3335⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5417,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1871,Z6180,Z1871,Z1871⟩,⟨Z2668,Z6943,Z2668,Z2668⟩,⟨Z3861,Z7617,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4172,Z7775,(R u3 (R u1 Z92 1) 3)⟩,⟨Z1181,Z5541,Z1181,Z1181⟩,⟨Z1954,Z6232,Z1954,Z1954⟩,⟨Z2787,Z7006,Z2787,Z2787⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4923,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1347,Z5739,Z1347,Z1347⟩,⟨Z2134,Z6524,Z2134,Z2134⟩,⟨Z2993,Z7143,Z2993,Z2993⟩⟩,⟨⟨Z634,Z5140,Z634,Z634⟩,⟨(R u85 Z1500 85),Z5847,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2295,(R Z6740 u68 68),Z2295,Z2295⟩,⟨(R u54 Z3163 54),Z7263,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z923,Z5281,Z923,Z923⟩,⟨(R u96 Z1650 96),Z6030,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),(R Z6856 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3462,Z7513,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z262,Z4696,Z7820,Z262⟩,⟨(R u32 Z1221 32),Z5618,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2004,Z6336,Z2004,Z2004⟩,⟨(R (R Z2839 u115 115) u117 117),Z7046,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5007,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1375,Z5764,Z1375,Z1375⟩,⟨Z2169,Z6602,Z2169,Z2169⟩,⟨Z3029,Z7162,Z3029,Z3029⟩⟩,⟨⟨Z676,Z5173,Z676,Z676⟩,⟨(R u32 Z1523 32),Z5864,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2331,(R Z6761 u68 68),Z2331,Z2331⟩,⟨Z3223,Z7287,Z3223,Z3223⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5310,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162),Z6114,(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2477 112),(R Z6880 u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3615,Z7545,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4776,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1281,Z5651,Z1281,Z1281⟩,⟨Z2026,Z6388,Z2026,Z2026⟩,⟨(R u113 Z2924 113),Z7082,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z506,Z5060,Z506,Z506⟩,⟨Z1404,Z5797,Z1404,Z1404⟩,⟨Z2223,Z6668,Z2223,Z2223⟩,⟨Z3075,Z7202,Z3075,Z3075⟩⟩,⟨⟨Z721,Z5224,Z721,Z721⟩,⟨(R u32 Z1574 32),Z5951,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),(R Z6797 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3262,Z7435,Z3262,Z3262⟩⟩,⟨⟨Z1022,Z5391,Z1022,Z1022⟩,⟨Z1828,Z6156,Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z6903,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3760,Z7602,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4863,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1314,Z5706,Z1314,Z1314⟩,⟨(R u112 Z2071 112),Z6434,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7104,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z5092,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u96 Z1450 96),Z5823,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2253 48),(R Z6718 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7224,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5254,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1607 96),(R Z5986 u68 68),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),(R Z6817 u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,Z7470,Z3394,Z3394⟩⟩,⟨⟨(R u54 Z1114 54),Z5473,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6192,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2672,Z6953,Z2672,Z2672⟩,⟨Z3873,Z7627,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z4236,Z7780,(R u3 Z146 3)⟩,⟨(R u85 Z1188 85),Z5560,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z1973 u98 98) u118 118),Z6300,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2807,Z7014,Z2807,Z2807⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4932,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨Z1351,Z5743,Z1351,Z1351⟩,⟨Z2139,Z6571,Z2139,Z2139⟩,⟨Z2997,Z7148,Z2997,Z2997⟩⟩,⟨⟨Z648,Z5144,Z648,Z648⟩,⟨(R u85 Z1506 85),Z5851,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2308,(R Z6745 u68 68),Z2308,Z2308⟩,⟨(R u54 Z3175 54),Z7268,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z927,Z5289,Z927,Z927⟩,⟨(R u96 Z1654 96),Z6050,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2457 48),(R Z6861 u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3510,Z7519,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4732,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1236 96),Z5625,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2010,Z6344,Z2010,Z2010⟩,⟨(R u54 Z2844 54),Z7051,(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨Z489,Z5017,Z489,Z489⟩,⟨Z1388,Z5777,Z1388,Z1388⟩,⟨Z2185,Z6620,Z2185,Z2185⟩,⟨Z3037,Z7171,Z3037,Z3037⟩⟩,⟨⟨Z694,Z5185,Z694,Z694⟩,⟨(R u32 Z1534 32),Z5868,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2336,(R Z6780 u68 68),Z2336,Z2336⟩,⟨Z3228,Z7402,Z3228,Z3228⟩⟩,⟨⟨Z989,Z5363,Z989,Z989⟩,⟨(R u3 Z1774 3),Z6126,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2481 112),Z6884,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3619,Z7551,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z300,Z4782,Z300,Z300⟩,⟨Z1293,Z5679,Z1293,Z1293⟩,⟨(R u48 Z2035 48),Z6406,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2933 113),Z7088,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z510,Z5064,Z510,Z510⟩,⟨(R u32 Z1418 32),Z5801,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u75 Z2228 75),Z6696,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3081,Z7208,Z3081,Z3081⟩⟩,⟨⟨Z739,Z5232,Z739,Z739⟩,⟨(R u32 Z1579 32),(R Z5956 u68 68),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),(R Z6802 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7455,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1036 u68 68),Z5401,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1850,Z6162,Z1850,Z1850⟩,⟨Z2646,Z6909,Z2646,Z2646⟩,⟨Z3764,Z7606,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z357,Z4874,Z357,Z357⟩,⟨Z1322,Z5714,Z1322,Z1322⟩,⟨Z2083,Z6442,Z2083,Z2083⟩,⟨Z2978,Z7120,Z2978,Z2978⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z5105,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u96 Z1457 96),Z5827,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2260 48),(R Z6724 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3132,Z7240,Z3132,Z3132⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5259,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1629 32),(R Z5998 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2406 48),(R Z6833 u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3432,Z7484,Z3432,Z3432⟩⟩,⟨⟨(R u85 Z1126 85),Z5482,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6206,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R Z2676 u115 115),Z6963,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3878,Z7699,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3883,Z7712,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z1148,Z5503,Z1148,Z1148⟩,⟨(R u34 Z1929 34),Z6212,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u54 Z2749 54),Z6970,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z379,Z4900,Z379,Z379⟩,⟨Z1336,Z5726,Z1336,Z1336⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6500,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2985,Z7126,Z2985,Z2985⟩⟩,⟨⟨(R u75 Z595 75),Z5120,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨Z1479,Z5832,Z1479,Z1479⟩,⟨(R u112 Z2275 112),(R Z6730 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3150,Z7246,Z3150,Z3150⟩⟩,⟨⟨Z894,Z5264,Z894,Z894⟩,⟨(R u96 Z1643 96),(R Z6016 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),(R Z6848 u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3439,Z7493,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z4572,Z7797,(R u3 Z151 3)⟩,⟨Z1199,Z5583,Z1199,Z1199⟩,⟨Z1980,Z6318,Z1980,Z1980⟩,⟨Z2821,Z7024,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z452 65),Z4956,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,Z5748,Z1356,Z1356⟩,⟨Z2146,Z6588,Z2146,Z2146⟩,⟨Z3009,Z7154,Z3009,Z3009⟩⟩,⟨⟨Z663,Z5150,Z663,Z663⟩,⟨Z1511,Z5857,Z1511,Z1511⟩,⟨Z2315,(R Z6751 u68 68),Z2315,Z2315⟩,⟨(R Z3205 u118 118),Z7274,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R Z933 u81 81),Z5303,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6080,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2467 48),(R Z6867 u68 68),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3566,Z7536,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z288,Z4758,Z288,Z288⟩,⟨(R u96 Z1245 96),Z5637,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2018,Z6360,Z2018,Z2018⟩,⟨Z2865,Z7073,Z2865,Z2865⟩⟩,⟨⟨Z499,Z5047,Z499,Z499⟩,⟨Z1397,Z5786,Z1397,Z1397⟩,⟨Z2201,Z6632,Z2201,Z2201⟩,⟨(R Z3049 u115 115),Z7194,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z704,Z5192,Z704,Z704⟩,⟨(R u96 Z1549 96),(R Z5874 u68 68),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2341,(R Z6787 u68 68),Z2341,Z2341⟩,⟨Z3236,Z7414,Z3236,Z3236⟩⟩,⟨⟨Z1005,Z5377,Z1005,Z1005⟩,⟨(R (R Z1814 u67 67) u115 115),Z6136,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2487 112),Z6893,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3708,Z7582,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z310,Z4836,Z310,Z310⟩,⟨(R Z1304 u81 81),Z5696,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u48 Z2050 48),Z6416,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2942,Z7094,Z2942,Z2942⟩⟩,⟨⟨(R u75 Z544 75),Z5069,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1430 32),Z5810,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2233 75),Z6708,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3103,Z7214,Z3103,Z3103⟩⟩,⟨⟨(R u75 Z761 75),Z5240,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1600 96),(R Z5962 u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),(R Z6809 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7461,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5414,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z1868 u68 68) u98 98),Z6174,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6937,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3858,Z7612,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3984,Z7769,(R (R Z87 u68 68) u98 98)⟩,⟨(R u85 Z1175 85),Z5514,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u54 (R u34 Z1936 34) 54),Z6224,(R u54 (R u34 Z1936 34) 54),(R u54 (R u34 Z1936 34) 54)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z7002,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z403,Z4910,Z403,Z403⟩,⟨Z1341,Z5733,Z1341,Z1341⟩,⟨Z2122,Z6508,Z2122,Z2122⟩,⟨Z2989,Z7139,Z2989,Z2989⟩⟩,⟨⟨Z621,Z5133,Z621,Z621⟩,⟨(R Z1490 u21 21),Z5837,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2285 112),(R Z6735 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3156 u117 117),Z7259,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z920,Z5272,Z920,Z920⟩,⟨(R u96 Z1647 96),(R Z6026 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),(R Z6853 u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3455,Z7498,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z161,Z4644,Z7815,Z161⟩,⟨(R u32 Z1215 32),Z5601,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1993,Z6326,Z1993,Z1993⟩,⟨(R (R Z2834 u115 115) u117 117),Z7042,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z475,Z4992,Z475,Z475⟩,⟨Z1360,Z5758,Z1360,Z1360⟩,⟨Z2165,Z6596,Z2165,Z2165⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7159,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z669 u69 69),Z5163,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1520 32),Z5861,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2328,(R Z6757 u68 68),Z2328,Z2328⟩,⟨(R Z3210 u118 118),Z7279,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u3 Z944 3),Z5307,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),Z6102,(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2474 112),(R Z6872 u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3589,Z7540,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z292,Z4771,Z292,Z292⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5648,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2022,Z6374,Z2022,Z2022⟩,⟨Z2891,Z7078,Z2891,Z2891⟩⟩,⟨⟨Z503,Z5057,Z503,Z503⟩,⟨Z1401,Z5792,Z1401,Z1401⟩,⟨Z2217,Z6652,Z2217,Z2217⟩,⟨Z3054,Z7199,Z3054,Z3054⟩⟩,⟨⟨Z716,Z5211,Z716,Z716⟩,⟨(R u96 Z1559 96),Z5922,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2345,(R Z6792 u68 68),Z2345,Z2345⟩,⟨Z3259,Z7419,Z3259,Z3259⟩⟩,⟨⟨Z1016,Z5387,Z1016,Z1016⟩,⟨(R u34 Z1819 34),Z6144,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z6898,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,⟨Z3735,Z7598,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4854,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1309,Z5703,Z1309,Z1309⟩,⟨(R u112 Z2065 112),Z6424,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2962,Z7100,Z2962,Z2962⟩⟩,⟨⟨(R u75 Z551 75),Z5077,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u96 Z1444 96),Z5814,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2247 48),(R Z6714 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3109,Z7220,Z3109,Z3109⟩⟩,⟨⟨(R u75 Z767 75),Z5245,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1604 96),(R Z5977 u68 68),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),(R Z6814 u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3337,Z7466,Z3337,Z3337⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5453,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1873,Z6182,Z1873,Z1873⟩,⟨Z2669,Z6946,Z2669,Z2669⟩,⟨Z3862,Z7619,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4200,Z7776,(R u3 (R u1 Z100 1) 3)⟩,⟨(R u85 Z1185 85),Z5543,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1959,Z6294,Z1959,Z1959⟩,⟨Z2795,Z7007,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z437 65),Z4926,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1348,Z5740,Z1348,Z1348⟩,⟨Z2135,Z6528,Z2135,Z2135⟩,⟨Z2994,Z7144,Z2994,Z2994⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5141,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u85 Z1501 85),Z5848,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2303,(R Z6741 u68 68),Z2303,Z2303⟩,⟨Z3165,Z7264,Z3165,Z3165⟩⟩,⟨⟨Z924,Z5283,Z924,Z924⟩,⟨(R u96 Z1651 96),Z6036,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),(R Z6857 u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3463,Z7515,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z263,Z4708,Z263,Z263⟩,⟨(R u96 Z1229 96),Z5621,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2006,Z6338,Z2006,Z2006⟩,⟨Z2840,Z7047,Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5013,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R Z1381 u11 11),Z5765,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2172,Z6604,Z2172,Z2172⟩,⟨Z3031,Z7167,Z3031,Z3031⟩⟩,⟨⟨Z678,Z5178,Z678,Z678⟩,⟨(R u32 Z1531 32),Z5865,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2332,(R Z6762 u68 68),Z2332,Z2332⟩,⟨Z3224,Z7289,Z3224,Z3224⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5312,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1765,Z6118,Z1765,Z1765⟩,⟨(R u112 Z2478 112),(R Z6881 u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3616,Z7546,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4779,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1283,Z5652,Z1283,Z1283⟩,⟨Z2027,Z6392,Z2027,Z2027⟩,⟨(R u113 Z2927 113),Z7084,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z507,Z5061,Z507,Z507⟩,⟨(R u75 Z1406 75),Z5798,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2224 75),Z6670,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3077,Z7204,Z3077,Z3077⟩⟩,⟨⟨Z723,Z5227,Z723,Z723⟩,⟨(R u32 Z1575 32),(R Z5953 u68 68),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),(R Z6798 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,Z7436,Z3264,Z3264⟩⟩,⟨⟨Z1024,Z5392,Z1024,Z1024⟩,⟨(R u34 Z1832 34),Z6158,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R (R Z2574 u98 98) u118 118),Z6904,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3761,Z7603,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4865,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1315,Z5707,Z1315,Z1315⟩,⟨(R u112 Z2073 112),Z6436,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7105,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z5097,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u96 Z1451 96),Z5824,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),(R Z6720 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7225,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5256,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1608 96),(R Z5988 u68 68),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),(R Z6830 u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3395,Z7471,Z3395,Z3395⟩⟩,⟨⟨(R Z1116 u21 21),Z5476,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6200,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2673,Z6956,Z2673,Z2673⟩,⟨Z3874,Z7629,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z4240,Z7781,(R u3 Z147 3)⟩,⟨(R u85 Z1189 85),Z5562,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z1974 u118 118),Z6306,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7015,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4933,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1352,Z5744,Z1352,Z1352⟩,⟨(R u34 Z2141 34),Z6572,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2998,Z7149,Z2998,Z2998⟩⟩,⟨⟨Z650,Z5145,Z650,Z650⟩,⟨(R u85 Z1507 85),Z5852,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2311,(R Z6746 u68 68),Z2311,Z2311⟩,⟨(R u54 Z3176 54),Z7269,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z928,Z5290,Z928,Z928⟩,⟨(R u96 Z1655 96),Z6058,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2458 48),(R Z6862 u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3512,Z7531,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4735,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1238 96),Z5630,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2014,Z6345,Z2014,Z2014⟩,⟨Z2846,Z7052,Z2846,Z2846⟩⟩,⟨⟨Z491,Z5019,Z491,Z491⟩,⟨(R u75 Z1389 75),Z5779,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R Z2186 u98 98),Z6622,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3041,Z7188,Z3041,Z3041⟩⟩,⟨⟨Z695,Z5186,Z695,Z695⟩,⟨(R u32 Z1535 32),Z5869,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2337,(R Z6782 u68 68),Z2337,Z2337⟩,⟨Z3229,Z7403,Z3229,Z3229⟩⟩,⟨⟨Z992,Z5368,Z992,Z992⟩,⟨(R u3 Z1783 3),Z6128,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2482 112),Z6886,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3620,Z7556,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4789,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1296,Z5681,Z1296,Z1296⟩,⟨(R u48 Z2038 48),Z6408,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2934 113),Z7089,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z511,Z5065,Z511,Z511⟩,⟨(R u32 Z1419 32),Z5803,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2229,Z6698,Z2229,Z2229⟩,⟨Z3092,Z7209,Z3092,Z3092⟩⟩,⟨⟨Z740,Z5233,Z740,Z740⟩,⟨(R u32 Z1580 32),(R Z5957 u68 68),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),(R Z6803 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7457,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1037,Z5407,Z1037,Z1037⟩,⟨Z1852,Z6164,Z1852,Z1852⟩,⟨Z2647,Z6910,Z2647,Z2647⟩,⟨Z3829,Z7608,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z359,Z4875,Z359,Z359⟩,⟨Z1325,Z5720,Z1325,Z1325⟩,⟨Z2084,Z6444,Z2084,Z2084⟩,⟨Z2979,Z7121,Z2979,Z2979⟩⟩,⟨⟨(R Z588 u11 11),Z5110,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1458 96),Z5828,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),(R Z6725 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3141,Z7241,Z3141,Z3141⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5260,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1631 32),(R Z6000 u68 68),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2407 48),(R Z6835 u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3433,Z7487,Z3433,Z3433⟩⟩,⟨⟨(R u85 Z1127 85),Z5490,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6208,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R Z2677 u115 115),Z6964,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3879,Z7702,Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36847 ok36847)
