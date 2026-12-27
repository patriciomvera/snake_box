import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s10530 : Store4 := (node (node (node (node (node (lf 90117) (lf 14027448465) (lf 1228822) (lf 90117)) (node (lf 47830836371463) (lf 14966972575) (lf 47830836371463) (lf 47830836371463)) (node (lf 1466419) (lf 9298289549712696230074) (lf 1466419) (lf 1466419)) (node (lf 1548465) (lf 3252619) (lf 1548465) (lf 1548465))) (node (node (lf 110512261177481) (lf 134704738771141) (lf 1654858) (lf 110512261177481)) (node (lf 1315079681447624741) (lf 1099008066820014244) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 16443154597) (lf 3350935) (lf 16443154597) (lf 16443154597)) (node (lf 1753294) (lf 90169080578056) (lf 1753294) (lf 1753294))) (node (node (lf 1155085) (lf 16711885015) (lf 107763145932836) (lf 1155085)) (node (lf 11879653513) (lf 647215) (lf 11879653513) (lf 11879653513)) (node (lf 12416524441) (lf 3326251) (lf 12416524441) (lf 12416524441)) (node (lf 1053955576194228362) (lf 9224434961141814099976) (lf 1053955576194228362) (lf 1053955576194228362))) (node (node (lf 114908697043081) (lf 8389369947) (lf 129755526299716) (lf 114908697043081)) (node (lf 130303739076749) (lf 9298276040562678857908) (lf 130303739076749) (lf 130303739076749)) (node (lf 16980091061) (lf 3244363) (lf 16980091061) (lf 16980091061)) (node (lf 130306155323533) (lf 134149814779916) (lf 130306155323533) (lf 130306155323533)))) (node (node (node (lf 1196170) (lf 14027399313) (lf 97866601611286) (lf 1196170)) (node (lf 12416393353) (lf 1810641) (lf 12416393353) (lf 12416393353)) (node (lf 1089973376620331187) (lf 1139548161054572732) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1459212463857270853) (lf 3277179) (lf 1459212463857270853) (lf 1459212463857270853))) (node (node (lf 109962438246537) (lf 16443482325) (lf 1720402) (lf 109962438246537)) (node (lf 99517413531813) (lf 1941613) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515703) (lf 3211543) (lf 1515703) (lf 1515703)) (node (lf 13490495625) (lf 129751499767816) (lf 13490495625) (lf 13490495625))) (node (node (lf 112711552966797) (lf 16711885001) (lf 107764085456946) (lf 112711552966797)) (node (lf 163830319906826) (lf 16846332147) (lf 163830319906826) (lf 163830319906826)) (node (lf 8254873651) (lf 3309875) (lf 8254873651) (lf 8254873651)) (node (lf 59928551710789) (lf 8707502790911056789516) (lf 59928551710789) (lf 59928551710789))) (node (node (lf 1728659) (lf 14832853149) (lf 137455329034356) (lf 1728659)) (node (lf 11879702671) (lf 139654621708470) (lf 11879702671) (lf 11879702671)) (node (lf 12819325111) (lf 3162451) (lf 12819325111) (lf 12819325111)) (node (lf 8707854109071898083468) (lf 90169483231246) (lf 8707854109071898083468) (lf 8707854109071898083468)))) (node (node (node (lf 2483134469) (lf 185823505596499) (lf 129753378816036) (lf 2483134469)) (node (lf 14832607389) (lf 1990891) (lf 14832607389) (lf 14832607389)) (node (lf 1482805) (lf 3162371) (lf 1482805) (lf 1482805)) (node (lf 117111747322053) (lf 3383707) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 5033271307) (lf 14564384979) (lf 1933420) (lf 5033271307)) (node (lf 125356406571173) (lf 9298240007368016167084) (lf 125356406571173) (lf 125356406571173)) (node (lf 1499287) (lf 3178789) (lf 1499287) (lf 1499287)) (node (lf 1486230763086635018) (lf 7231925392399170682888) (lf 1486230763086635018) (lf 1486230763086635018))) (node (node (lf 918828892453707914) (lf 67626072694859) (lf 8707773027779420438578) (lf 918828892453707914)) (node (lf 3020201997) (lf 1990835) (lf 3020201997) (lf 3020201997)) (node (lf 137451571470514) (lf 3375425) (lf 137451571470514) (lf 137451571470514)) (node (lf 114912724082885) (lf 1146892) (lf 114912724082885) (lf 114912724082885))) (node (node (lf 14295670941) (lf 16980353229) (lf 14295670941) (lf 14295670941)) (node (lf 11879702697) (lf 16712114393) (lf 11879702697) (lf 11879702697)) (node (lf 12819292319) (lf 3342675) (lf 12819292319) (lf 12819292319)) (node (lf 14027448463) (lf 7748434229762512535566) (lf 14027448463) (lf 14027448463)))) (node (node (node (lf 1543577607) (lf 1744981) (lf 1458226) (lf 1543577607)) (node (lf 122056462221454) (lf 15906676901) (lf 122056462221454) (lf 122056462221454)) (node (lf 12148170917) (lf 3260675) (lf 12148170917) (lf 12148170917)) (node (lf 125358554316997) (lf 76974940848136) (lf 125358554316997) (lf 125358554316997))) (node (node (lf 9597722763) (lf 14967038103) (lf 137454792163436) (lf 9597722763)) (node (lf 1384489) (lf 9298240007367613317292) (lf 1384489) (lf 1384489)) (node (lf 16711622839) (lf 3162411) (lf 16711622839) (lf 16711622839)) (node (lf 113813212455051) (lf 8707745983091911983112) (lf 113813212455051) (lf 113813212455051))) (node (node (lf 927828394321764490) (lf 138003676356811) (lf 137450899849266) (lf 927828394321764490)) (node (lf 97318390243469) (lf 139104664461525) (lf 97318390243469) (lf 97318390243469)) (node (lf 12685107381) (lf 3260741) (lf 12685107381) (lf 12685107381)) (node (lf 112713566560397) (lf 97865930522636) (lf 112713566560397) (lf 112713566560397))) (node (node (lf 116560313417874) (lf 14967070927) (lf 116560313417874) (lf 116560313417874)) (node (lf 11879686289) (lf 1702429936633724986) (lf 11879686289) (lf 11879686289)) (node (lf 1441185969646010416) (lf 3244397) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 999913480378728590) (lf 134149948997646) (lf 999913480378728590) (lf 999913480378728590))))) (node (node (node (node (lf 90119) (lf 14027432137) (lf 134150485868566) (lf 90119)) (node (lf 10256777044239291965446) (lf 1827037) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 168228903354419) (lf 9372076526007534436538) (lf 168228903354419) (lf 168228903354419)) (node (lf 1515697) (lf 3187075) (lf 1515697) (lf 1515697))) (node (node (lf 110512261243017) (lf 14564368581) (lf 129755928952906) (lf 110512261243017)) (node (lf 1315075283132653572) (lf 16846266603) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 9002857885867424759972) (lf 3211529) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1646665) (lf 111059801817096) (lf 1646665) (lf 1646665))) (node (node (lf 81000834017453136196747268) (lf 14564368585) (lf 129753378816036) (lf 81000834017453136196747268)) (node (lf 12416524425) (lf 7584194609) (lf 12416524425) (lf 12416524425)) (node (lf 16711622825) (lf 3162419) (lf 16711622825) (lf 16711622825)) (node (lf 1053962173263995018) (lf 6051171644292049518604) (lf 1053962173263995018) (lf 1053962173263995018))) (node (node (lf 936845489248256136) (lf 8389369885) (lf 137452107808836) (lf 936845489248256136)) (node (lf 1062952877965025420) (lf 16711868599) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12684992669) (lf 3260747) (lf 12684992669) (lf 12684992669)) (node (lf 130306960629957) (lf 137448349712396) (lf 130306960629957) (lf 130306960629957)))) (node (node (node (lf 872488965) (lf 1728595) (lf 137449020801046) (lf 872488965)) (node (lf 972878684850667656) (lf 122060556402896) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1089971177462849682) (lf 17114816703) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1459208065542299652) (lf 3391869) (lf 1459208065542299652) (lf 1459208065542299652))) (node (node (lf 1138699) (lf 16443416773) (lf 129756465823826) (lf 1138699)) (node (lf 98967590600869) (lf 1639371844329504812) (lf 98967590600869) (lf 98967590600869)) (node (lf 1499315) (lf 3490077) (lf 1499315) (lf 1499315)) (node (lf 14564270217) (lf 134149546344456) (lf 14564270217) (lf 14564270217))) (node (node (lf 774704907479523466) (lf 14564270233) (lf 8707746006181656166450) (lf 774704907479523466)) (node (lf 163831125213194) (lf 16443662547) (lf 163831125213194) (lf 163831125213194)) (node (lf 11585104751533025091634) (lf 3326259) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 42336231399437) (lf 82472767504396) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 12147957907) (lf 14832804045) (lf 12147957907) (lf 12147957907)) (node (lf 12819226767) (lf 136355683942582) (lf 12819226767) (lf 12819226767)) (node (lf 12819325103) (lf 3227987) (lf 12819325103) (lf 12819325103)) (node (lf 1695823) (lf 97866064740366) (lf 1695823) (lf 1695823)))) (node (node (node (lf 4630618117) (lf 1089990970954121427) (lf 134151425392676) (lf 4630618117)) (node (lf 121508719730829) (lf 16242262244) (lf 121508719730829) (lf 121508719730829)) (node (lf 64325255864371) (lf 3195139) (lf 64325255864371) (lf 64325255864371)) (node (lf 116561924391109) (lf 8043618172535514284062) (lf 116561924391109) (lf 116561924391109))) (node (node (lf 122891) (lf 1777879) (lf 1998964) (lf 122891)) (node (lf 1425576) (lf 8855504637150434525356) (lf 1425576) (lf 1425576)) (node (lf 12416639157) (lf 3227941) (lf 12416639157) (lf 12416639157)) (node (lf 1486237360156401674) (lf 7453286321284087955464) (lf 1486237360156401674) (lf 1486237360156401674))) (node (node (lf 918828892453732493) (lf 138003542139091) (lf 115460666966066) (lf 918828892453732493)) (node (lf 7315234853) (lf 2007157) (lf 7315234853) (lf 7315234853)) (node (lf 137451705688242) (lf 3178821) (lf 137451705688242) (lf 137451705688242)) (node (lf 114912724082829) (lf 134149814779916) (lf 114912724082829) (lf 114912724082829))) (node (node (lf 98966516727954) (lf 14832738461) (lf 98966516727954) (lf 98966516727954)) (node (lf 11879702673) (lf 136905573990584) (lf 11879702673) (lf 11879702673)) (node (lf 17114325175) (lf 3318163) (lf 17114325175) (lf 17114325175)) (node (lf 14966972619) (lf 97866064740366) (lf 14966972619) (lf 14966972619)))) (node (node (node (lf 1543626759) (lf 64327135158341) (lf 129754318340146) (lf 1543626759)) (node (lf 122058542669974) (lf 16443547845) (lf 122058542669974) (lf 122058542669974)) (node (lf 12416622757) (lf 3293443) (lf 12416622757) (lf 12416622757)) (node (lf 14430101705) (lf 6567680476157833232392) (lf 14430101705) (lf 14430101705))) (node (node (lf 13624254603) (lf 1761431) (lf 137455329034356) (lf 13624254603)) (node (lf 11879653541) (lf 7583948847) (lf 11879653541) (lf 11879653541)) (node (lf 12416622761) (lf 3244331) (lf 12416622761) (lf 12416622761)) (node (lf 129207314800843) (lf 8707809033486695284744) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 927837190414786698) (lf 1126021967399051474) (lf 9003074055346641010738) (lf 927837190414786698)) (node (lf 130304007577765) (lf 139104664330421) (lf 130304007577765) (lf 130304007577765)) (node (lf 12685107373) (lf 3293509) (lf 12685107373) (lf 12685107373)) (node (lf 121509793849485) (lf 107761535320076) (lf 121509793849485) (lf 121509793849485))) (node (node (lf 116560313417880) (lf 14967038159) (lf 116560313417880) (lf 116560313417880)) (node (lf 16174686381) (lf 140204713140443) (lf 16174686381) (lf 16174686381)) (node (lf 1564861) (lf 3342701) (lf 1564861) (lf 1564861)) (node (lf 14027448525) (lf 137448483930126) (lf 14027448525) (lf 14027448525))))) (node (node (node (node (lf 141837671120900) (lf 14027432081) (lf 137449020801046) (lf 141837671120900)) (node (lf 963870386017198226) (lf 1827025) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 168229171789875) (lf 2072701) (lf 168229171789875) (lf 168229171789875)) (node (lf 104466222612656) (lf 3219847) (lf 104466222612656) (lf 104466222612656))) (node (node (lf 92369178460297) (lf 134705007206597) (lf 134153975529546) (lf 92369178460297)) (node (lf 1315079681179164676) (lf 15906726091) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1499191) (lf 3293453) (lf 1499191) (lf 1499191)) (node (lf 14027399365) (lf 115457848393736) (lf 14027399365) (lf 14027399365))) (node (node (lf 95118293049483) (lf 16711885013) (lf 7453367409167124955186) (lf 95118293049483)) (node (lf 828759099802157192) (lf 16174940336) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 16711622809) (lf 3227955) (lf 16711622809) (lf 16711622809)) (node (lf 1053962173398212746) (lf 7231763265011608305676) (lf 1053962173398212746) (lf 1053962173398212746))) (node (node (lf 1237139) (lf 14832853205) (lf 137452510462026) (lf 1237139)) (node (lf 1433647) (lf 17114521783) (lf 1433647) (lf 1433647)) (node (lf 16980091053) (lf 3293515) (lf 16980091053) (lf 16980091053)) (node (lf 121509793800333) (lf 6567716508253387145230) (lf 121509793800333) (lf 121509793800333)))) (node (node (node (lf 2483101701) (lf 185823237144659) (lf 111061680865316) (lf 2483101701)) (node (lf 156136825651229) (lf 1925349) (lf 156136825651229) (lf 156136825651229)) (node (lf 1089973376486105234) (lf 17114587327) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1459212463588810756) (lf 3416479) (lf 1459212463588810756) (lf 1459212463588810756))) (node (node (lf 1006739467) (lf 9003002018649834406084) (lf 134154512400466) (lf 1006739467)) (node (lf 125355869667493) (lf 1639378441399271468) (lf 125355869667493) (lf 125355869667493)) (node (lf 12819292311) (lf 3359007) (lf 12819292311) (lf 12819292311)) (node (lf 972891882211803272) (lf 137448081276936) (lf 972891882211803272) (lf 972891882211803272))) (node (node (lf 918820095555379338) (lf 16711884953) (lf 7748542335944778924082) (lf 918820095555379338)) (node (lf 163831125229578) (lf 2056435) (lf 163831125229578) (lf 163831125229578)) (node (lf 104466222637234) (lf 3391803) (lf 104466222637234) (lf 104466222637234)) (node (lf 59928551710733) (lf 90169349013516) (lf 59928551710733) (lf 59928551710733))) (node (node (lf 14295441555) (lf 16980353237) (lf 14295441555) (lf 14295441555)) (node (lf 104465417232526) (lf 139654621479094) (lf 104465417232526) (lf 104465417232526)) (node (lf 17114325179) (lf 3277139) (lf 17114325179) (lf 17114325179)) (node (lf 5302214671) (lf 1163278) (lf 5302214671) (lf 5302214671)))) (node (node (node (lf 4630814725) (lf 1089988771796639890) (lf 137449960325156) (lf 4630814725)) (node (lf 120958896808076) (lf 16443613413) (lf 120958896808076) (lf 120958896808076)) (node (lf 64324987412517) (lf 3227907) (lf 64324987412517) (lf 64324987412517)) (node (lf 125358017413317) (lf 76974940848136) (lf 125358017413317) (lf 125358017413317))) (node (node (lf 5033287691) (lf 1761491) (lf 2048122) (lf 5033287691)) (node (lf 1491112) (lf 9298240007368015970476) (lf 1491112) (lf 1491112)) (node (lf 12416639145) (lf 3309861) (lf 12416639145) (lf 12416639145)) (node (lf 1486237360290619402) (lf 7748434226463977652232) (lf 1486237360290619402) (lf 1486237360290619402))) (node (node (lf 81605370723237347941498886) (lf 138003542139083) (lf 129754318340146) (lf 81605370723237347941498886)) (node (lf 7315234829) (lf 1675407238955171892) (lf 7315234829) (lf 7315234829)) (node (lf 8389107765) (lf 3195205) (lf 8389107765) (lf 8389107765)) (node (lf 121509793849541) (lf 7231925394598193938444) (lf 121509793849541) (lf 121509793849541))) (node (node (lf 116558702772370) (lf 6376087583) (lf 116558702772370) (lf 116558702772370)) (node (lf 16174686383) (lf 2056315) (lf 16174686383) (lf 16174686383)) (node (lf 12819226783) (lf 3514795) (lf 12819226783) (lf 12819226783)) (node (lf 13893197967) (lf 107761669537806) (lf 13893197967) (lf 13893197967)))) (node (node (node (lf 79791760605864921497911300) (lf 121510330785989) (lf 137450899849266) (lf 79791760605864921497911300)) (node (lf 122058542669966) (lf 16443547813) (lf 122058542669966) (lf 122058542669966)) (node (lf 134702591025317) (lf 3318163) (lf 134702591025317) (lf 134702591025317)) (node (lf 1687752) (lf 6567716504954852261896) (lf 1687752) (lf 1687752))) (node (node (lf 13624270987) (lf 14564384981) (lf 7231925407792333471780) (lf 13624270987)) (node (lf 12416524453) (lf 1040463) (lf 12416524453) (lf 12416524453)) (node (lf 12416622745) (lf 3260715) (lf 12416622745) (lf 12416622745)) (node (lf 1053962173398221003) (lf 137448081276936) (lf 1053962173398221003) (lf 1053962173398221003))) (node (node (lf 9346855575561) (lf 1126020867820241098) (lf 7748542345840383574084) (lf 9346855575561)) (node (lf 103915460010125) (lf 9298276040563618382004) (lf 103915460010125) (lf 103915460010125)) (node (lf 16980091067) (lf 3342661) (lf 16980091067) (lf 16980091067)) (node (lf 130305886871693) (lf 115458116829196) (lf 130305886871693) (lf 130305886871693))) (node (node (lf 1237015) (lf 14967038111) (lf 1237015) (lf 1237015)) (node (lf 11879653521) (lf 140204578791611) (lf 11879653521) (lf 11879653521)) (node (lf 1564857) (lf 3285391) (lf 1564857) (lf 1564857)) (node (lf 14027448521) (lf 97866601611286) (lf 14027448521) (lf 14027448521))))) (node (node (node (node (lf 1204363) (lf 16174948553) (lf 7748434234160559046678) (lf 1204363)) (node (lf 963870386419851410) (lf 1810649) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 168229171806259) (lf 14020088513050675216444) (lf 168229171806259) (lf 168229171806259)) (node (lf 1613893) (lf 3244411) (lf 1613893) (lf 1613893))) (node (node (lf 109961364504713) (lf 14832804037) (lf 137452510462026) (lf 109961364504713)) (node (lf 1315079681447600132) (lf 16846250187) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12416639155) (lf 3244303) (lf 12416639155) (lf 12416639155)) (node (lf 14564270277) (lf 1114120) (lf 14564270277) (lf 14564270277))) (node (node (lf 112710479093899) (lf 14564368537) (lf 7748515314347014651954) (lf 112710479093899)) (node (lf 163831125229612) (lf 2007283) (lf 163831125229612) (lf 163831125229612)) (node (lf 1531963) (lf 3277107) (lf 1531963) (lf 1531963)) (node (lf 1679437) (lf 78074720927756) (lf 1679437) (lf 1679437))) (node (node (lf 1466515) (lf 14832853197) (lf 129756465823826) (lf 1466515)) (node (lf 385039) (lf 139654621708502) (lf 385039) (lf 385039)) (node (lf 4228341791) (lf 3342667) (lf 4228341791) (lf 4228341791)) (node (lf 130306960629901) (lf 7231799294908138962958) (lf 130306960629901) (lf 130306960629901)))) (node (node (node (lf 4630585349) (lf 185823505580115) (lf 1343524) (lf 4630585349)) (node (lf 14832345229) (lf 1990885) (lf 14832345229) (lf 14832345229)) (node (lf 1089973376620322962) (lf 140204511576254) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1459212463857246212) (lf 3506557) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 106507) (lf 1761367) (lf 137453047332946) (lf 106507)) (node (lf 125356406538405) (lf 9298240007368016167116) (lf 125356406538405) (lf 125356406538405)) (node (lf 1564855) (lf 3408159) (lf 1564855) (lf 1564855)) (node (lf 1663051) (lf 6567779555349635563528) (lf 1663051) (lf 1663051))) (node (node (lf 918828891648401546) (lf 1794139) (lf 111062620389426) (lf 918828891648401546)) (node (lf 1417261) (lf 1990867) (lf 1417261) (lf 1417261)) (node (lf 137451705696443) (lf 3350935) (lf 137451705696443) (lf 137451705696443)) (node (lf 59928551661581) (lf 97865930522636) (lf 59928551661581) (lf 59928551661581))) (node (node (lf 12147990675) (lf 14832803997) (lf 12147990675) (lf 12147990675)) (node (lf 11879702701) (lf 139654218825910) (lf 11879702701) (lf 11879702701)) (node (lf 12819292335) (lf 3293523) (lf 12819292335) (lf 12819292335)) (node (lf 14027448523) (lf 8707601871202370748430) (lf 14027448523) (lf 14027448523)))) (node (node (node (lf 1006706695) (lf 1089990970954113170) (lf 115460666966066) (lf 1006706695)) (node (lf 1288081174635470862) (lf 15906676933) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12416622771) (lf 3252619) (lf 12416622771) (lf 12416622771)) (node (lf 125358554284229) (lf 6567671468958578475016) (lf 125358554284229) (lf 125358554284229))) (node (node (lf 614411) (lf 1827031) (lf 134156257230956) (lf 614411)) (node (lf 1491118) (lf 9298226494919463764140) (lf 1491118) (lf 1491118)) (node (lf 12416639129) (lf 3326245) (lf 12416639129) (lf 12416639129)) (node (lf 120410416455883) (lf 97865662087176) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 113811198697611) (lf 138003676356819) (lf 134152364916786) (lf 113811198697611)) (node (lf 59926403915789) (lf 139104664576213) (lf 59926403915789) (lf 59926403915789)) (node (lf 8389107741) (lf 3227973) (lf 8389107741) (lf 8389107741)) (node (lf 130305886871749) (lf 7748434228663000907788) (lf 130305886871749) (lf 130305886871749))) (node (node (lf 116560313385106) (lf 14967070935) (lf 116560313385106) (lf 116560313385106)) (node (lf 11879686313) (lf 68727731871803) (lf 11879686313) (lf 11879686313)) (node (lf 17114325167) (lf 3178861) (lf 17114325167) (lf 17114325167)) (node (lf 14966972559) (lf 111060204470286) (lf 14966972559) (lf 14966972559)))) (node (node (node (lf 110511187435657) (lf 134704470319301) (lf 1605700) (lf 110511187435657)) (node (lf 1351717) (lf 15369543845) (lf 1351717) (lf 1351717)) (node (lf 12685058213) (lf 3326211) (lf 12685058213) (lf 12685058213)) (node (lf 1753288) (lf 7231799291609604079624) (lf 1753288) (lf 1753288))) (node (node (lf 111060205011083) (lf 14564384969) (lf 97867541135396) (lf 111060205011083)) (node (lf 11342749833) (lf 1040431) (lf 11342749833) (lf 11342749833)) (node (lf 16711622837) (lf 3309867) (lf 16711622837) (lf 16711622837)) (node (lf 981897982156300426) (lf 9003074032256896827400) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 79724190736521) (lf 1126021967331868874) (lf 115461874925636) (lf 79724190736521)) (node (lf 130304812884133) (lf 9150688575524852891828) (lf 130304812884133) (lf 130304812884133)) (node (lf 12685058221) (lf 3162443) (lf 12685058221) (lf 12685058221)) (node (lf 114912724033677) (lf 129751768203276) (lf 114912724033677) (lf 114912724033677))) (node (node (lf 30238650327047) (lf 17114587343) (lf 30238650327047) (lf 30238650327047)) (node (lf 16174686377) (lf 9372081034555501134042) (lf 16174686377) (lf 16174686377)) (node (lf 1548473) (lf 3178869) (lf 1548473) (lf 1548473)) (node (lf 16174948559) (lf 115458787917846) (lf 16174948559) (lf 16174948559))))))
set_option maxRecDepth 524288 in
private def p10530 : Prog := (q (q (ReplayFast.packedGroup 6 0xd340e24507838e070a11fc03b0a0d055614f823e812f055404b4261834a09821c5c38b038112f600884bc826704d409944ef853613ba183c263060d12a614d822b032d121601d84a885070a6424241458492052a07cc14501f1097e14f819484bb097c141825c8a5f04c405b452d8476067a291c2cf046a085a28ac2a5007607740e1431d863a1452283c1d90a46070c2508194841b06740d081a3045e083225ec0d10145089627484bc84430884112828a870b034c1c280ca89d3067c0fe81a0890f121c05344c5858e147a25cc1c303f60712254c1d9037d12760d3819681130224012438580020e14082430782ae0c1a09dc13b0951121607080b08267060c0bf8133015e12740554475848608f40cf4269838607bc0f9807904d2096a06dc0df01b6061216dc0d901ba0612106c20d090a06320b0c16105b50b1601e81f5038108fe0cd8475032a09ac25c41ad840e141c1624179833a068411f81ac81eb03d40bc82070339125e1538496897f0a7c05744bd835a067a24ac4d9026614aa122c249048a12e223ac4bf04f612e411e828a87170a7c1b981c3032a090c13c826509790d360ce81a104fb09dc13e432f84a213a2103c2070589057e05f815e865b09ac145415f815a057c05743098476021217bc2e905de0904179427f84fe0c3a158c25104e909f611f84c484eb06d423a821084c3075424a424d80660c7a0ffc2b105660584138830882f307fc07a82c482cf09f404c41538392146a09cc13905e5052e0a182f2822708fc1258084812f059c13a826105ee025c197832d07160d340bc83070226052a09ec23b034103e612682f280f3014402680f900c501d603c8075027a022a0a8c15102f6054a295c0bf016914a606a8514870f03941c345278292123a292c0150315148e01d81d90381063e00a818e8a4302fc056435383160d4c19c42b9802a0ae228fc29505250df618e80cc85f30df417c451d85320a4a28dc0370361146605f80b28a2f0a9401d81dd0381145601780c88a2700bc0a483048a23058c071450f81da03c405a409d82ea0272266c0e50999143609280b48a170394092848e8a13057c077818489db0c74064418983120d5c19981b103d613b40d04347815e02b408880cf02060d1c064450783fe0672282c24f041d06260c481a3033e13b611784ec8a070834280c1a3045e067a27fc1fb03f10e1e1c380b689fb07240c744fb8032095e18a84eb0666095a27cc10708fa0c6223fc12508fd13de06584f5868e0412279c1a9033d1386270818e89e30cfc1ad83650316095e25d81b084a7094c12b828a89df087c0cc44ed841a0dac1b4833306a606c425d818889d713840c544e9836a11d410743e7802e0f9a273c1a50339139600684c889c7121c06444e186a6001226fc05f005113760e3821906e512d609084b489b702e405a44d9817e02aa26bc33f0191135600b831a823b047405e84ae840b081403144d3823e02c2268c0bb0165133e0f28198899b049405b44cb836a08bc0f581a08993006418d44c7824a0c5e05b80b501ca02e418b44bb834607ac0ce4317862e032223fc115071b040c1c2c47f014d0d7e1af836706620c84051838381920d0605c834087030044051437f859212ea1bcc1050196044406780b086e70a7c0cc434f84ce096a18fc34f063d0d2e1a7834a864b0dcc192434d871a0d321a8c38106f10c8e1c2832286230e0c1bf40058622001218fc31f00090c4e189800482b7056c253404982c60122182c107068e032a180c305060105e61a88178891f041c0668347891e0d1a1c4c03900be013a1c3c125020d0c6618c800480ab017402a437d86fa0e2216cc2f9070e084216bc2d705b20a4a262c20304ce0a2a16dc2db098709b418444c1852e065225fc23f04f612f60fe828a871f00ec0df437583520652195c38f06ea0caa25dc29b0525009e0d4802689730a7c0cb4391807a0022196c391065912de14b8198896b02fc25744b384a21202257c29d015d0d0607280b285c30a741a042b9831612bc05142b585720a3415a42dd85c20a3c16e44b1807600221c5c38d071512be19a835b86e60d6a240c14909010db6108800506da0df418c44ad84a2083a255c27f0515129613484a4895304cc05a44a781de038a252c2790515128613c84a1094709941338198894307f424ac1a70515014e24a8052893f0b3417342738292041a024c27300920252194c385065105c60b88175016d05a60b4816b016d127614c80e289370a8c1594499853e02c224bc2cd052512561218203032206b20a0c2a3052504de0a081370169124e0b4814c8923046c05e80ae848f01cc1238078891f0df419e4247848e022a246c2970525122e125808a88eb0ccc1b5432787020c9a1c3c36b07020e1a1bbc2d105250d861c18376868304840584315862a001219dc037036a11d4066432186420d0218ec33f0637001418e831a86670e041b043178676028c18b8332866f0c8419b448983b20662243c331067112161a9836888df001423780a686df0dcc1b7448386fa0db2240c211020e0dbc1b9834888ff0d0c198c383066111f61be834688f700141b08381062911e601b81b288ef00540514475867e0d961b9836488e70d7c1a9c38306a5016e01c805f00b511c6002846f86620e0c188446d80720022235c3810675) (q (ReplayFast.packedGroup 6 0x3f616482a30a3d03ae0458287012900f601e82c481c30c6c180409788d611f41bc408f825e03ac05b406184160182041c0e105c10186033806080c703f403140618096106201ac0350635016600a821b04e207a2027c00f0991000e001846680971384041800f002a004c000801f012e0a4c16382cd069e050402c808f00c2012c0c481ab03161454027824f082a083c1b881490551062e00f815f079906260c6839480c3007c14982c70282016404782cd00c2007c0af8435081a0fa40f6832e811f007c10d841302be0eaa02cc141003e0a4c163807d03a6079c0c5821b00c206ac03e83d1011e0162030c00707460e841ca818901c20a0c0e380608317079c1e983ab011e06ac02cc1f700b1020e1a780970106007c14982cd0096062c0e982c7031e06d40f4843302be09c420741b580660bfa0c7c003086206341f6802d07a1063600381dd04d1062e00f8293058e074c0c581e9063e006c1f6418b843610ca041c18d0106062a0c6c01f05260b34001818d043608340f58435065e020c211418d803e0a4c1638003010610da0c5c00304fd05e610d81e882a70944083c31f020d0506001801f0822057c1d44097812e0a94041c01f00f210d40a480830841041e1b683670995020e1288037010608bc0d081eb036a0cec1b182bf05f1031e10d818c814f00dc0a484f8812f000c218404f800e145c070804f0a2a077425280508107094410882d906d60ccc15e81b480f30b340a0400381b2000c270404b800e0812001c0030096034c00f8293058e0b3400a80790106025c0c78335067e029c23b8115017210ec059814901ca031a04bc01f05260b1c003821b058a019417f818b0805020e2138425022a0e12001c04b002a000c10681eb02a6012c1a781b7084207d41f6400380f2086c10c834f009606dc0698291002a007c0038421054e0fb40fa819d0342068c1178003038e06fc127821106d20cc423b80a70172044405a812505c6120416f8468800706dc06980150a4a0ae41aa835706ba0d6405c832908d60d4419b834b090602d415582ad014e078410881250586000c0838097010501e6035804b8096103a037c26f00f1012e27082dd030e0d3c00f815f0416001c1d3800f02f20fb401981b1019e035405880ad07a201bc05d804a82f3001c0fa82c5033a05e41538289050a080c12d81be85bb103c1a78421003e057c0e483a7006e003c27d4205840a06820afc15f0a3202fc29080b5015e03bc0b7813b03090b0609d850882e70bac1738173034100961538024803f007c1a742a986420d2c1c140c981a603220a9c15308e613f213fc037084509c619b834b0a1908a607380cc83ef07dc0f8828a83cf08dc0fb81a0803f13840f3801f0532103a0f3c067002a09c411481e9066e0d2c2868418811f001c02f808f03ce013200fc01f086109c600f829484b30a642184229803e086c14a41e181a60b520e9c00705890096012825904aa0b920d8c01b01e7039c276401f803e0366033841881130364285401f803e072404480d9843600dc0c44089803e142c035c0150392034c01b84f106be032416081b0803f007c2104025838a07840e1401f803e003c009822907a200941d3401f800e0a34162801f0436074c1f64025817e146405a816f004a03b4220805f01120b6a012c0bf01b203cc26c806b004908a624a801f8a0a007a0f4c37106ba06320e9c01b08c1063e003835b06de063c283820e836f034c0c5c015003600cc0028315066211ac16a417382e609fa00fc50b003e108206bc233033d007e154818705420a340038015058a0fb400d80d7038e073c0e183d1031600cc0cf8007051a07040f981ef0386005410581870636110c00f85368317093c0e940d7800e0a3416283ed002a035c127818b07a200b4275850106d9062e12780150416061c00381e90342067c27481f3036e068c0c5835906b6120c29b820f003f044410c8229044a1294026801f00f508a614382f1070e096c17d82dc83d3093c003828d058a0fb400a81d3845e00cc1b640d7800e0a3416283ed002a0aa40c381c30972074c1e881e901ae00b4114827108de001427581110662068c16e8381033e0b8c26d41d3851a001c0e281f303860b141f681d30466067c0d1803309d506ae11981aa858b0b140fa834c8a17103c282c29d0865140e01b842089c301a421444958552061c16982a0852b10cc14a84308927019c22944618066110a181c30305320a7c2304443851a001c270831f038e0dc428281c28883125426c811f03090e1e14782f105cd0e0e1c380cc8603034c19a833f05ab0e0c23b411b849e0c0416a40ab823602aa1fcc0b50a1602ca1a7c065080104d605980b7026a0312181c441052e110a0bac1310169016e079818480b3001c02f805b00b205d404d418d8a06063217fc21b07f10b9601d81d3051607bc0e04205838a070413b834e83c307cc0e9404b80960814028413f827e0bca0edc0d3062d01860378050809f0784030804e82bb0a3c14682e506060bfc0ae849282ef05dc17441d383a6076a29dc28f0a7506ae0d5819e8a7708c423a82148a7302dc07880c48a1b04542864537866a14d61a4850d814a02e428681028a67019c095810a84d7099413581c2890f099414543858292034c243838483b7076c1454507849e141a298c1c1069b) (ReplayFast.packedGroup 6 0x18e0c080f90129017e16681ca8063007c0c540278372064a001c00308bd0006210806b081e015c018809900c600042008069084200dc1d381a909e6067411781eb056210d2000c03700be01fc000820900d2009a000c297026a10bc21580010859009e1d28027075901a6034843480ff10141ff80278292009a035c40f00ae00c4035807f08420b340e5809b086200dc08083a7041206a4279829b033a08bc21981eb022a09d4127815d016a02dc05c80e50141026e01b800d0862034c20084e501030cd419f80a30682032203fc031025610a2035c03100c7026420c4027859e018c013823507f2052c0b9406982920034034405f8536018c10483a5001a10bc1ff816900d20e92018c41f027601ac207805700c2043c105825d084201fc01b805f006210d203fc061021e023c0f3809b086a00dc018c2510062054400a8401020e05241c9807f010212ca018c01500c210741fe8251006e041c00d810902b60d9c018406b881e1084035813b081e018408780fd0832016421940c1822a0034060413b807610a202bc13100ad029e0d5817280d30064053403b80d200ea053c037014e13341be406b80d610c2095c063046a0b3c013819f09d2068409c82530322081c0df4063846a018a084c3eb08da0f3a04ec29f01b607fc24c4057816e019409e823b0382002402b828101390316112825e813304ac1688099016a06d41048377018a05fc09d8143029e04220bbc129030a05dc05b4049845601241b9414f85d20bf40a74063837a13bc0138063034100ee167803a838b0344289413985ce04e417741c3852e126c0ab41c18476021a0dfc1fd0955066e15281648327087427981f303de066c0a2819283230b3c0fd85230426007c0c8818a837b087c165821280df01bc25841bb83be097a0d5c23704c5069e0ea81bc82d7004c0e7816a8313005c106416b86a614a2050c0d309c602820b3c0bb017a0612085c02f08e2042a0adc0d1005e0cdc19082d4823309ac121828a8143034c050410d803e0a3c28c811909b2056c086414d848a0b9a039c07700e611d410b4135803e04d2000c115000104d611a8202824f007c1c8411782d603b40a6410b841a0d0425e4099825603c400f828f022e042a037c01f000e0764244818901320e3c1ba8475034a07d40f9806f0515026600f823f0376049a033c06d003e001c0ce821104c20a2c25181be804f069c118819e803f009c00f829f081d009e0338027083101ee0068011072d01b60d380d680bf059c04c8281034100e60768134804f009c00f829b0865009e08a801f052e10c4000843500da140c0e2800d00220e9c1e881a9004e06ac02f819d09be023c01c406d803e0a34003825b00f607cc116814500d9009e00f81a909e6067413d80268183005c0e0406d8386064c0d38254804f13fc0fc8193040201b4013403983ee03040f2803882370a3c146811b041d076e0be80c4838b034c0e2400181a600041c241c588fe076a0e0c00506360cc429a401f803e107a03dc19d051a001c0d081c504fa0702024c04900f50836017820c836300cc0d84161849209020abc161093102360ab808c841306a411340c9806e03220e9c067021d063e14b81d280c7099c13840218412008403140f581ea02ca0b0c18f096e097c0b0804d056909be13780d101a60f22131c2330515023618382630119095613c825503de0a2a094c12f02520612137c3c301aa0fba0c5c18b033d058e0038163038506560f981ef028a0654132c2610331074600684d4837b0744145418d837a06340d0425b83de139a116c1d503a207cc13080d70515089e279825b033905e618f8178842f09bc1164215801e0e9a0d9c0b5015e02cc0b780ac82b304640d940018002052427b41278342139c113410f85a2049c0d9812b036a043c0ac80b6807708d410b8215034213a413c826508ea0a2a012c03b004909ce17d849e84e309e40fd828a831709ec0c5426d853e057a134c2a706fd08a6019822884b709ec0ca4197822a0044068838c832b06540cb81fb028908960ce819f03f60552091c2a705920a4a04ec1310a5e027404341138226089207cc1810306048a042c23b0262021407c82ea84070a3c1018216848b068427484aa848309040cf40ed82f6060407640ef894e03bc0bd80ec843b06a40ce4207843a081c0cd8192840f084c147819882c70a340cc404d81fe081a01cc0390712058c026415982b205ac0c2423d816602d425f818f02df05bc1604227891206342424211846e0682106c0d100220c72046c32b0119030e0a48438818303040618184840b04941394169885e052420b410b821e042c0b481590309080e0d0827909d2085429d848681f707cc145826d01f507b60eb84b681f70abc15b80fb040d0786088849883a7075c15282ae80ab015418a41cb8546123200ec1cb0039029600a80a4838f0b340e341cb86460c4a0e3c2a30a3906de01b847b0a3505b60a284cf093a0a2a0a2c223044e0a2a09fc245028a04fc25f414f82da053a0dac12b01e302d407880b683670b44299405b82de016a0c7c29f015903de07b851081d303a42684127824e045e08b810a812b01cc03b826f0129059615982af02ca130a0c6c265047a09dc14540318062072c0d9418b832e065411e832c831307640ca4055864e01520a0c121095d))) (q (q (ReplayFast.packedGroup 6 0x8411c812d00350086003823d0072008414f801d0012124413680450092011c0298032808f01c40238372808b126402280308003001c000404b817a02aa01bc03b000b00140394025800a0092019c00500e9008e0028022801300140044031800a091a016c0050721007e0028076803700140434011800a12c2007c17d0065001e2368005800a04d42704005800a00442104005806e007c0af83a709c2018420f84e101b200141e88037009a02ec05e820b000e00e400d800f00da03dc09f8435059a00cc025817705b607940498050800b00dc27080d900c20d3c00f802d000a01e40188462800b002c1a78019000a10c201bc4e10416000a018c039034a08f405d80bd09c2082c007803680231384105800300620042026c01f0365012e0d5814c801f000c1a7807d001d012605480b502de02ca007c26d001e12a4125808a806f01b407a8039038e04fc02581e3001a0a2c024830d006d012e01c813f038e007c0cc815702ca037c1488176809300340d58037025e0bb2008c01f000e096c01c8011094208b40aa81f302c60e2c1108291020a05ca019c2cd025e00ca021c08b0916035a01bc001047a02f4062804d027e069404e80db0522070c0f180a6805f0a6424880db006e02b2016c02f0016006401640398076031400140378532059c06d84d2806b00ec0838002803700dc06582510035001606a81cd006e001418a81b706c211ac15582bb0a5100ce18582f6804b009404a402d86320c540a48096804f047c06e80b0804b03ac12340238962022200ec2230939003603581e70019006e1b2836f08f2137425640158016006a008c25b00cd003e09080488007000c000c1d300010036036828a8003103c00783f3001e00ec229800f000200540088033003a003400b8024803b003c00a8039002300ec0088452802b003c000801d07b2005401980d1062e04c4031401d8076007422980330046005c044807b006600960a9844e8047022403d839701a20c5c098807f02150076224802700490046037844900c212c2000c00108b2003e0008011003a02641fb803b001e00bc016804b004500b6017802d078d003e01d800f002a012c07d802389620f1a007c0f50292008c07c8125060a0714007802d80de0fd2007c26f001e0f12011c02707e90076008800107f50046008800101ce0224019809901f20494293846480230004019803b003a00540258011029208a419c833d066211f410280b5062e02e425880d101a602941ef811502360f82008c01d005a00ec0258015030e004401180d10362102a016c01d030e0ef40468010803b00740a48229067a11f410280f9004e107a00ec01d004e118a00ec3bd08c6023403783e28037005c016801c802300ec23183e3009612c2007c2a5052e075c0f6818f05ae066a000c00f000210fa007c00107e6006c07e8001008600440d78089001e019403f8034802303f420d8033002202241d98445001e005c070401181a6048c00f8059004612c4008805c80b3034c019800f00ca01fc0794043807a006c07c80fd000204c422a80d3076e102400681b08037026400d403981120eda01ac03501021152012c07b076e043c1ec401b8076000401c844d059a125c00f8085080e010c223801500b203d401d83f10036039c0d8820d019e0f5c012851503ba05841198273056901661508496808700ec1f8803d00de03fc1da403980020fcc0008039008602241d9801700be016422240438002010c16680a3010a112400a84b107a2018e068805d8362102202cc015049a0dc41ae80c708ad010e151825b052e075c0f684c108ea028201cc033000200e404483b300b2114201cc4970542125c00f803d00de01b401c811301f2018c094401d80ba0072000c001008501660e880e701a6135a000c001003e125a021c3ed0182000409d840f05ea12c402c82d30246107c14a804307a1016625880330866016408683da81ff02341e840c1800200f4134806f081e00cc07f80c1086503fe01983ab021a0e5207cc0f9016d00c600f8007054e096c29881f30062046413240a18142063201ec0270111004600a801107a9000e07f81370256000c01e84930132012c22e413781fe04ac09ac061083d04ae07f800100d607d403340ff87220002013c25b03520674013812a81eb03d407f81ac825706a4018800880ab005c016805482370a94262405580160152089c08b026e04c429c817480cb0194296823b0262044a087c01702150436068810c811b039c0c4404381a200bc008815b0602073c1bd832500860ab2044c0890841010e0468042811302241368000821b00442638196811302240af8000811304ec086841f021e0724044410f84b20002086c09f0001008e29681750262008c18441098076114a083c29902bd04161248139020a0bca07dc02f01f500f6152803c820b05f4187408b826e022a07dc0d1062e049428940f981e202d40ed850e819303240af40f7834a06ea009c01301ed003e07c8015001e0eba07cc43d001a0ec2009c00f00260e5a07bc3b100160f52057c0af01ee02c201cc1810071032e1a4833f0292032c08280cf03c1020606980808093012417040c985320432051c01f00f102860fe80fa81370f9c1cf4099835e000203fc07f0736006c1ce407f802e00641f2406b83e2139a034c21b0235) (ReplayFast.packedGroup 4 0x95c21981c9010610c2002c03b0082000c0008005001602fc064815f0a3214ac01a8089024e0394076813300b600a40d1845502d61122005c03b008200140058003001200ac000815900ae004c1f9807f076e042418d8015067e04bc017801b0176050405980e50a52112c0bc845a801700ec001800101d2015c047801a800b015c01d81010082000c004802b013e001404484b502be14642958035005a045c07280ef024a1364247811102060d241a1834506de0c44235852901860c0c21b80690855001601d8003008200240158001001e00bc00d8183017603c40748043028202cc092800501ca123c2938111068e051c081834906860d14188846b0a52007400583b8803b00ec1b7801d07760f0403483be803b0024015804f0801006e01d8003005e006c0218185023e008414e8036802b02d405c80b701ca015425d8014801f00ec020817d025e02dc072817b00060024015802502220484007801d029210d200ec4f50199006e01d800302fe038c025400b80160c6c00c809a801b00ec001811d0242010c00f4001807a0004004801b007e00ec01c81a500060a7c00e823d011e079c006805702ce05140488032804302bc018401b8076000c01c81a5053e00740ca81a1046e05140d383728003000414f8027047a03dc0b3816d02e2)) (q (ReplayFast.packedGroup 1 0x2401583cb00320c7c0bc81e907c2086400640018006001400083da8007000420f803b085200ec00182150022001c004802b074e10841f6801702f2) (ReplayFast.packedGroup 0 0xa000401183d08003015c01d800500060f741cc8001042a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10530 : (runProg 5 (evenMask 217) (s10530,get4 s10530 0) p10530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h9 h13 h21 h50 h51 h55 h57 h66 h67 h74 h77 h83 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u55 (R u51 (R u49 Z2576 49) 51) 55)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u35 := (R u55 (R u51 (R u49 Z2587 49) 51) 55)
  have u16 := (R (R (R (R Z6325 u13 13) u52 52) u77 77) u116 116)
  have u80 := (R (R (R (R Z6326 u13 13) u52 52) u77 77) u116 116)
  have u64 := (R (R (R (R Z6327 u13 13) u52 52) u77 77) u116 116)
  have u128 := (R (R (R (R Z6328 u13 13) u52 52) u77 77) u116 116)
  have u99 := (R (R (R (R (R Z7455 u13 13) u35 35) u52 52) u77 77) u116 116)
  have u123 := (R (R (R (R (R Z7477 u13 13) u52 52) u59 59) u77 77) u116 116)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s10530 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u112 Z2065 112),(R (R (R (R Z7301 u13 13) u52 52) u77 77) u116 116),(R u1 Z4 1)⟩,⟨Z530,(R u112 Z2436 112),Z530,Z530⟩,⟨Z1254,Z3156,Z1254,Z1254⟩,⟨(R u96 Z1649 96),Z3854,(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩,⟨⟨Z186,Z2176,(R (R (R (R Z7462 u13 13) u52 52) u77 77) u116 116),Z186⟩,⟨(R (R Z905 u17 17) u50 50),(R Z2574 u116 116),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u74 Z1353 74),Z3328,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R Z6779 u13 13) u77 77),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩⟩,⟨⟨Z247,(R u112 Z2274 112),(R (R Z7525 u52 52) u116 116),Z247⟩,⟨(R u83 Z1021 83),(R u55 (R u51 Z2806 51) 55),(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R u96 Z1456 96),Z3525,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z1920 u97 97),Z6877,(R Z1920 u97 97),(R Z1920 u97 97)⟩⟩,⟨⟨Z392,(R u48 Z2351 48),(R (R Z7754 u52 52) u116 116),Z392⟩,⟨Z1140,Z2998,Z1140,Z1140⟩,⟨(R u96 Z1558 96),Z3665,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z1966,(R (R Z7024 u52 52) u116 116),Z1966,Z1966⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R u112 Z2074 112),(R (R Z7347 u52 52) u116 116),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u74 Z605 74),(R u112 Z2478 112),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1302 u81 81),(R Z3207 u128 128),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z3870,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R u74 Z2181 74),(R (R (R (R Z7468 u13 13) u52 52) u77 77) u116 116),(R (R Z190 u66 66) u67 67)⟩,⟨Z920,Z2734,Z920,Z920⟩,⟨(R u123 (R u83 Z1395 83) 123),Z3424,(R u123 (R u83 Z1395 83) 123),(R u123 (R u83 Z1395 83) 123)⟩,⟨(R u99 Z1848 99),(R (R Z6788 u13 13) u77 77),(R u99 Z1848 99),(R u99 Z1848 99)⟩⟩,⟨⟨Z293,(R u112 Z2285 112),(R (R Z7691 u52 52) u116 116),Z293⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R u113 Z2924 113),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u21 Z1484 21),Z3560,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z1930,Z6896,Z1930,Z1930⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R u112 Z2378 112),(R (R Z7841 u52 52) u116 116),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u83 Z1180 83),(R u123 (R Z3047 u115 115) 123),(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u96 Z1599 96),Z3697,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z1976,(R (R Z7068 u13 13) u77 77),Z1976,Z1976⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7406 u13 13) u77 77),(R u1 Z41 1)⟩,⟨(R u74 Z716 74),(R u113 Z2515 113),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1307,Z3317,Z1307,Z1307⟩,⟨Z1749,Z3881,Z1749,Z1749⟩⟩,⟨⟨(R u1 Z201 1),(R u99 Z2217 99),(R (R (R (R Z7474 u13 13) u52 52) u77 77) u116 116),(R u1 Z201 1)⟩,⟨(R (R Z934 u66 66) u81 81),Z2782,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u123 (R u83 Z1406 83) 123),Z3488,(R u123 (R u83 Z1406 83) 123),(R u123 (R u83 Z1406 83) 123)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6829,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩⟩,⟨⟨(R Z298 u66 66),Z2312,Z7707,(R Z298 u66 66)⟩,⟨(R u21 Z1101 21),(R u123 (R u113 Z2934 113) 123),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z1517 u77 77) u85 85),Z3614,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨Z1951,(R (R (R (R Z6940 u13 13) u52 52) u77 77) u116 116),Z1951,Z1951⟩⟩,⟨⟨(R u74 Z504 74),(R u112 Z2388 112),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1232 96),(R u123 Z3081 123),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u96 Z1604 96),Z3706,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u99 Z2010 99),Z7121,(R u99 Z2010 99),(R u99 Z2010 99)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2136,(R (R (R (R Z7438 u13 13) u52 52) u77 77) u116 116),(R u1 Z90 1)⟩,⟨(R (R Z772 u77 77) u80 80),(R u113 Z2555 113),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u74 Z1341 74),Z3323,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6725 u52 52) u116 116),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩⟩,⟨⟨(R u65 Z221 65),(R u99 Z2233 99),(R (R Z7482 u13 13) u77 77),(R u65 Z221 65)⟩,⟨Z989,Z2786,Z989,Z989⟩,⟨(R u96 Z1446 96),Z3517,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z1901,Z6843,Z1901,Z1901⟩⟩,⟨⟨(R Z348 u67 67),Z2335,(R (R Z7722 u52 52) u116 116),(R Z348 u67 67)⟩,⟨Z1133,Z2989,Z1133,Z1133⟩,⟨(R u96 Z1546 96),Z3637,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z1957,(R (R Z6986 u52 52) u116 116),Z1957,Z1957⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R u112 Z2429 112),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1241 96),(R (R Z3131 u53 53) u57 57),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z3813,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,⟨(R Z2027 u119 119),(R (R Z7160 u52 52) u116 116),(R Z2027 u119 119),(R Z2027 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u112 Z2067 112),(R (R Z7304 u13 13) u77 77),(R u1 Z8 1)⟩,⟨(R Z538 u9 9),(R u112 Z2472 112),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z3157,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1652 96),Z3866,(R u96 Z1652 96),(R u96 Z1652 96)⟩⟩,⟨⟨Z187,(R u74 Z2177 74),(R (R Z7463 u13 13) u77 77),Z187⟩,⟨(R (R Z906 u17 17) u50 50),(R u113 Z2712 113),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1355,Z3352,Z1355,Z1355⟩,⟨Z1818,(R (R Z6785 u13 13) u77 77),Z1818,Z1818⟩⟩,⟨⟨Z272,(R u112 Z2279 112),(R (R Z7552 u52 52) u116 116),Z272⟩,⟨(R u83 Z1023 83),(R u55 Z2844 55),(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R u96 Z1457 96),Z3553,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z1922 u97 97),Z6887,(R Z1922 u97 97),(R Z1922 u97 97)⟩⟩,⟨⟨(R Z404 u80 80),(R u48 Z2364 48),(R (R Z7758 u52 52) u116 116),(R Z404 u80 80)⟩,⟨(R Z1145 u85 85),(R u123 Z3035 123),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u96 Z1559 96),Z3666,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z1967,(R (R Z7026 u52 52) u116 116),Z1967,Z1967⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2083,(R (R Z7387 u52 52) u116 116),(R u1 Z36 1)⟩,⟨(R Z616 u80 80),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1304 u81 81),(R u123 Z3250 123),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z1735 u33 33) u50 50),Z3874,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩⟩,⟨⟨Z194,(R u74 Z2182 74),(R (R Z7469 u13 13) u77 77),Z194⟩,⟨(R (R Z930 u66 66) u81 81),(R (R Z2757 u50 50) u53 53),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u123 (R u83 Z1401 83) 123),Z3456,(R u123 (R u83 Z1401 83) 123),(R u123 (R u83 Z1401 83) 123)⟩,⟨(R u99 Z1853 99),(R (R Z6790 u13 13) u77 77),(R u99 Z1853 99),(R u99 Z1853 99)⟩⟩,⟨⟨(R Z294 u66 66),(R u112 Z2286 112),Z7692,(R Z294 u66 66)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R u113 Z2927 113),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R Z1489 u13 13),Z3561,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z1931,(R (R Z6926 u52 52) u116 116),Z1931,Z1931⟩⟩,⟨⟨(R u74 Z488 74),(R u112 Z2385 112),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u83 Z1191 83),(R u123 (R Z3049 u115 115) 123),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u96 Z1600 96),Z3701,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z1977,(R (R Z7071 u13 13) u77 77),Z1977,Z1977⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z2130 u97 97),(R (R Z7408 u13 13) u77 77),(R u1 Z42 1)⟩,⟨Z717,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z717,Z717⟩,⟨Z1311,Z3319,Z1311,Z1311⟩,⟨(R (R Z1760 u66 66) u97 97),Z5263,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩⟩,⟨⟨(R u21 (R u1 Z206 1) 21),(R u123 (R u99 Z2223 99) 123),(R (R (R (R Z7476 u13 13) u52 52) u77 77) u116 116),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z2783,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u96 Z1440 96),Z3491,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6831,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩⟩,⟨⟨(R Z299 u66 66),Z2327,(R (R Z7712 u52 52) u116 116),(R Z299 u66 66)⟩,⟨(R u21 Z1102 21),Z2946,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z1518 u77 77) u85 85),Z3632,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨Z1954,(R (R Z6943 u13 13) u77 77),Z1954,Z1954⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R u112 Z2389 112),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1235 96),(R (R Z3104 u116 116) u128 128),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u96 Z1605 96),Z3756,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u99 Z2014 99),(R (R Z7122 u52 52) u116 116),(R u99 Z2014 99),(R u99 Z2014 99)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2144,(R (R Z7439 u13 13) u77 77),(R u1 Z99 1)⟩,⟨(R (R Z773 u77 77) u80 80),(R u113 Z2556 113),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u74 Z1347 74),Z3325,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u99 Z1796 99),Z6737,(R u99 Z1796 99),(R u99 Z1796 99)⟩⟩,⟨⟨(R u65 Z227 65),(R u123 (R u99 Z2235 99) 123),(R (R Z7487 u13 13) u77 77),(R u65 Z227 65)⟩,⟨(R u83 Z1016 83),(R u55 Z2797 55),(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R u96 Z1450 96),Z3521,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z1911,Z6864,Z1911,Z1911⟩⟩,⟨⟨(R Z349 u67 67),(R Z2344 u77 77),Z7724,(R Z349 u67 67)⟩,⟨Z1134,Z2991,Z1134,Z1134⟩,⟨(R u96 Z1547 96),Z3639,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z1959,(R (R Z6995 u52 52) u116 116),Z1959,Z1959⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R u112 Z2432 112),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1242 96),Z3134,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u96 Z1643 96),Z3817,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2058 112),(R (R Z7162 u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u112 Z2071 112),(R (R Z7306 u13 13) u77 77),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z562 u67 67),(R u112 Z2474 112),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z3158,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3868,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z2179,(R (R Z7465 u13 13) u77 77),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z907 u17 17) u50 50),(R u113 Z2713 113),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1360,Z3378,Z1360,Z1360⟩,⟨(R u99 Z1845 99),(R (R Z6786 u13 13) u77 77),(R u99 Z1845 99),(R u99 Z1845 99)⟩⟩,⟨⟨Z281,(R u112 Z2280 112),Z7689,Z281⟩,⟨(R Z1041 u116 116),(R (R (R Z2891 u116 116) u119 119) u128 128),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u96 Z1458 96),Z3557,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z1923 u97 97),Z6891,(R Z1923 u97 97),(R Z1923 u97 97)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R u112 Z2375 112),(R (R Z7807 u52 52) u116 116),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1148,(R u123 Z3044 123),Z1148,Z1148⟩,⟨(R u96 Z1560 96),Z3668,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z1968,Z7057,Z1968,Z1968⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7403 u13 13) u77 77),(R u1 Z38 1)⟩,⟨(R (R (R Z694 u10 10) u13 13) u16 16),(R u113 Z2507 113),(R (R (R Z694 u10 10) u13 13) u16 16),(R (R (R Z694 u10 10) u13 13) u16 16)⟩,⟨(R Z1305 u81 81),(R u123 Z3256 123),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R (R Z1736 u33 33) u50 50),Z3875,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩⟩,⟨⟨(R u1 Z195 1),Z2183,(R (R Z7471 u13 13) u77 77),(R u1 Z195 1)⟩,⟨(R (R Z932 u66 66) u81 81),(R (R Z2759 u50 50) u53 53),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u83 Z1403 83),Z3460,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R Z1870 u116 116),(R (R Z6792 u13 13) u77 77),(R Z1870 u116 116),(R Z1870 u116 116)⟩⟩,⟨⟨(R Z295 u66 66),(R u112 Z2287 112),Z7705,(R Z295 u66 66)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R u123 (R u113 Z2930 113) 123),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R (R Z1513 u77 77) u85 85),Z3591,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z1934,(R (R Z6932 u13 13) u77 77),Z1934,Z1934⟩⟩,⟨⟨(R u74 Z489 74),(R u112 Z2386 112),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R Z1198 u85 85) u119 119),(R u123 (R Z3050 u115 115) 123),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u96 Z1602 96),Z3703,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u55 Z1993 55),(R (R (R (R Z7076 u13 13) u52 52) u77 77) u116 116),(R u55 Z1993 55),(R u55 Z1993 55)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2133 u97 97),(R (R Z7410 u13 13) u77 77),(R u1 Z45 1)⟩,⟨(R (R Z721 u77 77) u80 80),(R u113 Z2553 113),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1316,Z3321,Z1316,Z1316⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6716 u13 13) u77 77),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩⟩,⟨⟨(R u1 Z207 1),(R u123 (R u99 Z2229 99) 123),(R (R (R (R Z7478 u13 13) u52 52) u77 77) u116 116),(R u1 Z207 1)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z2784,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u96 Z1444 96),Z3495,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6832,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩⟩,⟨⟨Z323,Z2329,(R (R Z7718 u52 52) u116 116),Z323⟩,⟨(R u21 Z1105 21),(R (R Z2971 u50 50) u57 57),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u32 Z1532 32),Z3633,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z1955,Z6982,Z1955,Z1955⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R u48 Z2405 48),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1236 96),Z3105,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u96 Z1606 96),Z3763,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u99 Z2016 99),(R (R Z7131 u52 52) u116 116),(R u99 Z2016 99),(R u99 Z2016 99)⟩⟩⟩,⟨⟨⟨Z164,Z2167,(R (R Z7443 u13 13) u77 77),Z164⟩,⟨(R (R Z774 u77 77) u80 80),(R u113 Z2557 113),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1348,Z3326,Z1348,Z1348⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6768,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩⟩,⟨⟨(R u65 Z233 65),(R u112 Z2269 112),Z7512,(R u65 Z233 65)⟩,⟨(R u83 Z1017 83),(R u55 (R u51 Z2804 51) 55),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R u96 Z1451 96),Z3522,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z1918 u97 97),(R (R Z6873 u52 52) u116 116),(R Z1918 u97 97),(R Z1918 u97 97)⟩⟩,⟨⟨Z354,(R Z2346 u77 77),Z7741,Z354⟩,⟨Z1138,Z2995,Z1138,Z1138⟩,⟨(R u96 Z1549 96),Z3641,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z1960,(R (R Z7016 u52 52) u116 116),Z1960,Z1960⟩⟩,⟨⟨Z512,(R u112 Z2434 112),Z512,Z512⟩,⟨(R u96 Z1244 96),Z3146,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u96 Z1644 96),Z3823,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2061 112),(R (R Z7296 u13 13) u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u112 Z2073 112),Z7346,(R u65 Z28 65)⟩,⟨(R Z564 u67 67),(R u112 Z2477 112),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z3181 u64 64),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1712,Z3869,Z1712,Z1712⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u74 Z2180 74),(R (R Z7467 u13 13) u77 77),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z908 u17 17) u50 50),(R u113 Z2724 113),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u123 Z1390 123),Z3385,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R u99 Z1846 99),(R (R (R (R Z6787 u13 13) u52 52) u77 77) u116 116),(R u99 Z1846 99),(R u99 Z1846 99)⟩⟩,⟨⟨Z282,(R u112 Z2281 112),Z7690,Z282⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R u123 (R u113 Z2921 113) 123),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1466,Z3559,Z1466,Z1466⟩,⟨Z1924,(R (R Z6895 u52 52) u116 116),Z1924,Z1924⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R u112 Z2376 112),(R (R Z7818 u52 52) u116 116),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u55 (R u21 Z1164 21) 55),(R u123 (R Z3046 u115 115) 123),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u32 Z1575 32),Z3670,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z1970,Z7058,Z1970,Z1970⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R (R Z7405 u13 13) u52 52) u77 77) u116 116),(R u1 Z39 1)⟩,⟨(R u74 Z715 74),(R u113 Z2508 113),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1306 u81 81),(R (R Z3261 u119 119) u128 128),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R (R Z1737 u33 33) u50 50),Z3878,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩⟩,⟨⟨(R u21 (R u1 Z200 1) 21),Z2189,(R (R Z7473 u13 13) u77 77),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R Z933 u66 66) u81 81),Z2781,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u123 (R u83 Z1404 83) 123),Z3462,(R u123 (R u83 Z1404 83) 123),(R u123 (R u83 Z1404 83) 123)⟩,⟨Z1871,Z6795,Z1871,Z1871⟩⟩,⟨⟨(R Z296 u66 66),Z2295,(R (R Z7706 u52 52) u116 116),(R Z296 u66 66)⟩,⟨Z1095,(R u123 (R u113 Z2933 113) 123),Z1095,Z1095⟩,⟨(R (R Z1516 u77 77) u85 85),Z3613,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z1943,(R (R Z6935 u13 13) u77 77),Z1943,Z1943⟩⟩,⟨⟨(R u74 Z491 74),(R u112 Z2387 112),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1229 96),(R u123 (R Z3051 u115 115) 123),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u96 Z1603 96),Z3704,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u99 Z2004 99),Z7090,(R u99 Z2004 99),(R u99 Z2004 99)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z2135 u97 97),(R (R Z7437 u13 13) u77 77),(R u1 Z89 1)⟩,⟨(R (R Z748 u13 13) u16 16),(R u113 Z2554 113),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u74 Z1336 74),Z3322,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R Z1762 u66 66) u97 97),Z6720,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩⟩,⟨⟨(R u21 (R u1 Z213 1) 21),(R u123 (R u99 Z2232 99) 123),(R (R Z7480 u13 13) u77 77),(R u21 (R u1 Z213 1) 21)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z2785,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u96 Z1445 96),Z3496,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z1899,(R (R Z6833 u52 52) u116 116),Z1899,Z1899⟩⟩,⟨⟨Z342,Z2333,(R (R Z7720 u52 52) u116 116),Z342⟩,⟨Z1114,Z2978,Z1114,Z1114⟩,⟨(R u32 Z1535 32),Z3635,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z1956,Z6985,Z1956,Z1956⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R u112 Z2428 112),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1238 96),Z3115,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u96 Z1607 96),Z3810,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u99 Z2021 99),(R (R Z7146 u52 52) u116 116),(R u99 Z2021 99),(R u99 Z2021 99)⟩⟩⟩,⟨⟨⟨Z185,Z2170,(R (R (R (R Z7447 u13 13) u52 52) u77 77) u116 116),Z185⟩,⟨Z883,(R u113 Z2558 113),Z883,Z883⟩,⟨(R u74 Z1350 74),Z3327,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z6769,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R u112 Z2273 112),(R (R Z7516 u52 52) u116 116),(R (R Z244 u77 77) u85 85)⟩,⟨(R u83 Z1018 83),(R u55 (R u51 Z2805 51) 55),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u96 Z1452 96),Z3524,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z1919 u97 97),Z6875,(R Z1919 u97 97),(R Z1919 u97 97)⟩⟩,⟨⟨Z380,(R Z2347 u77 77),(R (R Z7748 u52 52) u116 116),Z380⟩,⟨Z1139,Z2996,Z1139,Z1139⟩,⟨(R u96 Z1556 96),Z3661,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z1963,(R (R Z7022 u52 52) u116 116),Z1963,Z1963⟩⟩,⟨⟨Z529,(R u112 Z2435 112),Z529,Z529⟩,⟨(R u96 Z1245 96),Z3152,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u96 Z1648 96),Z3842,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2064 112),(R (R Z7300 u13 13) u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10530 ok10530)
