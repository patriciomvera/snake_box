import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s40745 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3408145) (lf 1126029658342506604) (lf 1138823)) (node (lf 59927477723179) (lf 8855148803294062952464) (lf 1107993271613702182) (lf 59927477723179)) (node (lf 129207314768011) (lf 9297996778346138517550) (lf 129207314768011) (lf 129207314768011)) (node (lf 2105561) (lf 1157533965952270358) (lf 2105561) (lf 2105561))) (node (node (lf 7600842271574514024582) (lf 3473729) (lf 15570108466) (lf 7600842271574514024582)) (node (lf 31339772796967) (lf 7822257240352062128152) (lf 1126010965704917042) (lf 31339772796967)) (node (lf 14027399313) (lf 9298276005921082507318) (lf 14027399313) (lf 14027399313)) (node (lf 1135039063399416012) (lf 891806195512819754) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 50029859676187) (lf 3482023) (lf 891820487888912398) (lf 50029859676187)) (node (lf 4094124085) (lf 7896026204447548293148) (lf 4094124085) (lf 4094124085)) (node (lf 135804116164759) (lf 9372081009808703979598) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135043461982617780) (lf 945866983227408458) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1319071) (lf 963877533244899358) (lf 9224281846451064619030) (lf 1319071)) (node (lf 1515681) (lf 9297996769550045495326) (lf 1515681) (lf 1515681)) (node (lf 1810525) (lf 17248239642) (lf 1810525) (lf 1810525)) (node (lf 9372081034555501002938) (lf 747680010642702358) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 13356032135) (lf 3277083) (lf 84672461881366) (lf 13356032135)) (node (lf 11142112670088899674126) (lf 6198808653873847435288) (lf 8707809049979369701414) (lf 11142112670088899674126)) (node (lf 130306960629963) (lf 7527172400960118521908) (lf 130306960629963) (lf 130306960629963)) (node (lf 1621361844068098088) (lf 747686059164614682) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 3557007385) (lf 3293515) (lf 129755660517446) (lf 3557007385)) (node (lf 1107989974287311014) (lf 9298122867041077215256) (lf 1126015368717877330) (lf 1107989974287311014)) (node (lf 8929206034056162730178) (lf 9298113878533520130106) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139654084772014) (lf 108862456250418) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 102815008776331) (lf 3473785) (lf 6125012669280108625942) (lf 102815008776331)) (node (lf 12684992669) (lf 9371846795140289593372) (lf 12684992669) (lf 12684992669)) (node (lf 5973385289) (lf 9150666044325327929434) (lf 5973385289) (lf 5973385289)) (node (lf 140204310421687) (lf 1098993765584617505) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 96218610196615) (lf 963882483530252364) (lf 7305676349792728727578) (lf 96218610196615)) (node (lf 47834058006599) (lf 9372080983420424912926) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353237) (lf 17248632906) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672121417788) (lf 1125984578365767706) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10403045515) (lf 3424553) (lf 108861986488346) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 6346391613663047041048) (lf 1044942877098836010) (lf 7010555477762724118670)) (node (lf 12322848423588720623630) (lf 9298122882434240004148) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 8255266891) (lf 1157560354500165658) (lf 8255266891) (lf 8255266891))) (node (node (lf 1252047977422454807) (lf 3424597) (lf 134155988795496) (lf 1252047977422454807)) (node (lf 12416639129) (lf 7600770212876601507868) (lf 9224480033421971603530) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 9372080998813587701818) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175145137) (lf 111063829061706) (lf 16175145137) (lf 16175145137))) (node (node (lf 990895282853224602) (lf 3383707) (lf 9002758787979561713686) (lf 990895282853224602)) (node (lf 12819325087) (lf 9371927859933582409756) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 1319048) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445145505848) (lf 1157562559026380908) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 97318121824393) (lf 1144052856904466556) (lf 9224263834251578359834) (lf 97318121824393)) (node (lf 12101532535098593321030) (lf 9371900844932887904296) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 14967070927) (lf 17249026170) (lf 14967070927) (lf 14967070927)) (node (lf 14093889002893577273406) (lf 945849389363642410) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 113809185431687) (lf 3162419) (lf 135251071254566) (lf 113809185431687)) (node (lf 11879653521) (lf 9371720692151699734552) (lf 111063828348978) (lf 11879653521)) (node (lf 7583965263) (lf 9150503894947532996662) (lf 7583965263) (lf 7583965263)) (node (lf 68727060930605) (lf 1044926383820439590) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7895918115861830975622) (lf 3195235) (lf 882790198889627662) (lf 7895918115861830975622)) (node (lf 67623924949019) (lf 6862972507520915324956) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232641372183) (lf 8043735291414593568844) (lf 52232641372183) (lf 52232641372183)) (node (lf 1675405039931916340) (lf 909835987185123398) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 87421577519247) (lf 963877532842246168) (lf 1107967979624480790) (lf 87421577519247)) (node (lf 499745) (lf 7822230222052832739358) (lf 499745) (lf 499745)) (node (lf 121510733373595) (lf 141300801273930) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727731871803) (lf 15838806124) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1342130966160048171) (lf 6420169578360718196752) (lf 9076563787469136674854) (lf 1342130966160048171)) (node (lf 7969930299079227113608) (lf 7527172396562072010796) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 729169) (lf 1098966829294845966) (lf 729169) (lf 729169)) (node (lf 2105597) (lf 115461875368018) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1597579) (lf 3522833) (lf 91268994875406) (lf 1597579)) (node (lf 11879686315) (lf 9371756716550672252944) (lf 8560181054193896308774) (lf 11879686315)) (node (lf 8634058123378647646346) (lf 9371927869829187059758) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9445732885817342951584) (lf 1044923634303172630) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 10035389090458612408334) (lf 3211591) (lf 16778215474) (lf 10035389090458612408334)) (node (lf 30239992635415) (lf 9298059816646293913624) (lf 1126029657402867762) (lf 30239992635415)) (node (lf 1522266157846528083) (lf 8043681238323460374586) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135039063399170220) (lf 945849391041364010) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1270064576834289691) (lf 3277173) (lf 1098986070748332046) (lf 1270064576834289691)) (node (lf 4094074909) (lf 7379535384781250838556) (lf 4094074909) (lf 4094074909)) (node (lf 135804116066455) (lf 9372026969911710318676) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440148023) (lf 1157554860163170378) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12148121769) (lf 954870335063883822) (lf 9224480004834669281302) (lf 12148121769)) (node (lf 2105505) (lf 8043699237328807100446) (lf 2105505) (lf 2105505)) (node (lf 6241869853) (lf 11408850977) (lf 6241869853) (lf 6241869853)) (node (lf 2072701) (lf 891795198718820374) (lf 2072701) (lf 2072701)))) (node (node (node (lf 92919001325703) (lf 3490077) (lf 13154566166) (lf 92919001325703)) (node (lf 97318524477583) (lf 6715317487938654404632) (lf 9003074048749571244070) (lf 97318524477583)) (node (lf 990906280989769924) (lf 9298059832039456702516) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136905372803241) (lf 141297579343898) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5704687641) (lf 3490125) (lf 115462277578826) (lf 5704687641)) (node (lf 1107989974220062870) (lf 9298239960631389061144) (lf 1108015263859523692) (lf 1107989974220062870)) (node (lf 8929206034056095482002) (lf 9150548933142830039098) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1974385) (lf 115454224252961) (lf 1974385) (lf 1974385))) (node (node (lf 8043492070650799079562) (lf 3219847) (lf 8559982887014198624278) (lf 8043492070650799079562)) (node (lf 4228341815) (lf 9371864809538799108124) (lf 4228341815) (lf 4228341815)) (node (lf 5973286937) (lf 9372063002007264231514) (lf 5973286937) (lf 5973286937)) (node (lf 1144050661371822262) (lf 1126015363751493665) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 100067236446375) (lf 963886881576763476) (lf 909811792090644506) (lf 100067236446375)) (node (lf 179226167279687) (lf 8855256902879259574312) (lf 179226167279687) (lf 179226167279687)) (node (lf 16980353181) (lf 15570108449) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245757) (lf 891803994811842598) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13624369291) (lf 3195179) (lf 134150754304026) (lf 13624369291)) (node (lf 3288702993) (lf 7379409281792660979736) (lf 9224263843047671382058) (lf 3288702993)) (node (lf 14027448519) (lf 9372026952319524274228) (lf 14027448519) (lf 14027448519)) (node (lf 16846266603) (lf 91270270042150) (lf 16846266603) (lf 16846266603))) (node (node (lf 100615582834835) (lf 3539287) (lf 137454792163436) (lf 100615582834835)) (node (lf 16711622837) (lf 8855148809891132719132) (lf 16711622837) (lf 16711622837)) (node (lf 1098999269653364932) (lf 9371864833728054919240) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662547) (lf 141301338636370) (lf 16443662547) (lf 16443662547))) (node (node (lf 17044242358287) (lf 3506559) (lf 7305676347593705472022) (lf 17044242358287)) (node (lf 17114325175) (lf 9372080982320913285148) (lf 17114325175) (lf 17114325175)) (node (lf 52232909905947) (lf 88520753479702) (lf 52232909905947) (lf 52232909905947)) (node (lf 136905775456441) (lf 1157562559697469558) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 128104447402121) (lf 6420151563962208682000) (lf 9224317877447106904090) (lf 128104447402121)) (node (lf 128106595147973) (lf 9298239969427482083368) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114587351) (lf 747686058359308302) (lf 17114587351) (lf 17114587351)) (node (lf 17114816735) (lf 1107978975949275178) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 96217938911371) (lf 3309875) (lf 108863060230186) (lf 96217938911371)) (node (lf 168228903354419) (lf 7379508360984463310872) (lf 134153572876338) (lf 168228903354419)) (node (lf 5436448785) (lf 9150512902146787754038) (lf 5436448785) (lf 5436448785)) (node (lf 13429788193594314407980) (lf 1157554857747251238) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7896026205551422750854) (lf 3342691) (lf 882796795959492622) (lf 7896026205551422750854)) (node (lf 138001394393259) (lf 6862999529118679597084) (lf 138001394393259) (lf 138001394393259)) (node (lf 103367511432038939215151126) (lf 8855419052257054507084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641320629) (lf 1044943972181000225) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 122606218043535) (lf 878304192388087836) (lf 945863683954327574) (lf 122606218043535)) (node (lf 1056817) (lf 7822239229252087496734) (lf 1056817) (lf 1056817)) (node (lf 122610245066907) (lf 141303082975340) (lf 122610245066907) (lf 122610245066907)) (node (lf 67627146502203) (lf 675618018558132238) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 96218878664843) (lf 8043483056850111528976) (lf 909818389160411174) (lf 96218878664843)) (node (lf 50033081294923) (lf 9298122878036193493036) (lf 50033081294923) (lf 50033081294923)) (node (lf 663585) (lf 1125977980355747854) (lf 663585) (lf 663585)) (node (lf 3252619) (lf 945864782526431302) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 10134560903) (lf 3293463) (lf 108861181181966) (lf 10134560903)) (node (lf 130304812884139) (lf 8043618164838932889616) (lf 9224263840848648126502) (lf 130304812884139)) (node (lf 59929625469003) (lf 7379517383576880857140) (lf 59929625469003) (lf 59929625469003)) (node (lf 1990851) (lf 1098966829831716886) (lf 1990851) (lf 1990851))) (node (node (lf 936845490254913678) (lf 3342663) (lf 15570862184) (lf 936845490254913678)) (node (lf 93696104730989123407855638) (lf 8043699234030272217112) (lf 1044946177378549834) (lf 93696104730989123407855638)) (node (lf 120410953392339) (lf 9150503897146556252218) (lf 120410953392339) (lf 120410953392339)) (node (lf 17114734799) (lf 1157554858015686698) (lf 17114734799) (lf 17114734799))) (node (node (lf 120407194837147) (lf 3252619) (lf 8560199055398266290190) (lf 120407194837147)) (node (lf 8389107741) (lf 7896044218846057807900) (lf 8389107741) (lf 8389107741)) (node (lf 9076770979996205891734) (lf 9298140915524447191126) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1684412239320891446) (lf 1107996569813041226) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1474732) (lf 954870335600754742) (lf 7305658335394219212826) (lf 1474732)) (node (lf 1663171) (lf 8043744273325080887326) (lf 1663171) (lf 1663171)) (node (lf 8389369933) (lf 2105394) (lf 8389369933) (lf 8389369933)) (node (lf 68727732019293) (lf 765696608175472666) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 110511187435657) (lf 3490079) (lf 129752439291926) (lf 110511187435657)) (node (lf 11745452199) (lf 7600761203478323494936) (lf 107763548438570) (lf 11745452199)) (node (lf 1062970472298815684) (lf 8043699249423435006004) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 136355549880488) (lf 891797397272313882) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 696373) (lf 3457359) (lf 135253487173706) (lf 696373)) (node (lf 3825639465) (lf 6198817663272125448220) (lf 8707773038774536716358) (lf 3825639465)) (node (lf 7852433491) (lf 9150566947541339553850) (lf 7852433491) (lf 7852433491)) (node (lf 13577380161132188991536) (lf 141303619682354) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 8043618172539877081226) (lf 3375485) (lf 6272640665065582018582) (lf 8043618172539877081226)) (node (lf 4228309039) (lf 9298113862040845713436) (lf 4228309039) (lf 4228309039)) (node (lf 16711885015) (lf 9372081028500401651824) (lf 16711885015) (lf 16711885015)) (node (lf 2039929) (lf 1157560359734657128) (lf 2039929) (lf 2039929))) (node (node (lf 1384489) (lf 1135024766928781398) (lf 1107970178647736346) (lf 1384489)) (node (lf 118210990497927) (lf 9371783751342576058408) (lf 118210990497927) (lf 118210990497927)) (node (lf 6376087583) (lf 17248911468) (lf 6376087583) (lf 6376087583)) (node (lf 9445872513900345131196) (lf 1062940780652232742) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 25840603766799) (lf 3326251) (lf 11140481062) (lf 25840603766799)) (node (lf 7583703057) (lf 7895918115857467949080) (lf 9076707904856236048426) (lf 7583703057)) (node (lf 14966972619) (lf 7896044233139708969014) (lf 14966972619) (lf 14966972619)) (node (lf 1925323) (lf 891803990382395425) (lf 1925323) (lf 1925323))) (node (node (lf 118209782161559) (lf 3375457) (lf 6124994650483552600078) (lf 118209782161559)) (node (lf 1531963) (lf 6862945485923151052828) (lf 1531963) (lf 1531963)) (node (lf 48934106587159) (lf 9150548940839411433544) (lf 48934106587159) (lf 48934106587159)) (node (lf 1126035163149394130) (lf 134153572876321) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 52228882915343) (lf 878287699444989976) (lf 9076563778673043652630) (lf 52228882915343)) (node (lf 9371806279240076607646) (lf 7895981169550786134046) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 50033349713947) (lf 93469294002218) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302006923448) (lf 11141185574) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 15637881001) (lf 7600743184681767469072) (lf 9224480007033692536858) (lf 15637881001)) (node (lf 119310502125705) (lf 8855220876281263800364) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114587295) (lf 88520215904270) (lf 17114587295) (lf 17114587295)) (node (lf 17114587327) (lf 111059801817138) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 113810124955783) (lf 3424567) (lf 129753781469226) (lf 113810124955783)) (node (lf 64325255864371) (lf 8043591147639215128600) (lf 945864778902454322) (lf 64325255864371)) (node (lf 14027448525) (lf 9150548930943806783542) (lf 14027448525) (lf 14027448525)) (node (lf 132507057873101) (lf 1157560355305472038) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 119307280507017) (lf 3342697) (lf 9002758783581515202574) (lf 119307280507017)) (node (lf 138001528610971) (lf 7896017197248293535772) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804250415303) (lf 9298276018015710412876) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028053) (lf 1157554859894734918) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8191210140627843104918) (lf 981891931620196380) (lf 1107993270539960342) (lf 8191210140627843104918)) (node (lf 1564849) (lf 7379535385880762466334) (lf 1564849) (lf 1564849)) (node (lf 138003407855819) (lf 141303754063990) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204713140459) (lf 107761670094862) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 129205167055019) (lf 6641539514444890226704) (lf 1107976775717503014) (lf 129205167055019)) (node (lf 120410416455883) (lf 9371927868729675431980) (lf 120410416455883) (lf 120410416455883)) (node (lf 1827025) (lf 747686058896179222) (lf 1827025) (lf 1827025)) (node (lf 3416479) (lf 1107994369112064070) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 11208351879) (lf 3473689) (lf 129751902421006) (lf 11208351879)) (node (lf 1433647) (lf 9298239956233342550032) (lf 9002920926362240368678) (lf 1433647)) (node (lf 114912724082885) (lf 9150404814656219037748) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642281) (lf 1125982378402258966) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161207443) (lf 3539273) (lf 16778821754) (lf 14161207443)) (node (lf 135802505322663) (lf 8043735262827291246616) (lf 1126010970671366218) (lf 135802505322663)) (node (lf 120410819158163) (lf 8043708259921224646714) (lf 120410819158163) (lf 120410819158163)) (node (lf 17114685615) (lf 1157560355573907498) (lf 17114685615) (lf 17114685615))) (node (node (lf 120407060603019) (lf 3375481) (lf 9224281842053018107918) (lf 120407060603019)) (node (lf 16980091067) (lf 9297996768450533867548) (lf 16980091067) (lf 16980091067)) (node (lf 5973401685) (lf 9372026971011221946454) (lf 5973401685) (lf 5973401685)) (node (lf 140204444672215) (lf 1157562556744679498) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 161631296618535) (lf 963880284506996808) (lf 9002758790178584969242) (lf 161631296618535)) (node (lf 112163609419970) (lf 9371927861033094037534) (lf 112163609419970) (lf 112163609419970)) (node (lf 14832853197) (lf 13288128545) (lf 14832853197) (lf 14832853197)) (node (lf 68727329366077) (lf 945840593270620186) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 900803498022609030) (lf 3227943) (lf 91269800181786) (lf 900803498022609030)) (node (lf 105015105872015) (lf 9150287705672744402968) (lf 1125993373518676010) (lf 105015105872015)) (node (lf 52232104534087) (lf 7896161325630509187124) (lf 52232104534087) (lf 52232104534087)) (node (lf 1925227) (lf 1157540563290570778) (lf 1925227) (lf 1925227))) (node (node (lf 47830836387863) (lf 3227987) (lf 134154512400466) (lf 47830836387863)) (node (lf 8120639529) (lf 6715326497336932417564) (lf 9224434995226674561094) (lf 8120639529)) (node (lf 134705007206611) (lf 9298239979323086733370) (lf 134705007206611) (lf 134705007206611)) (node (lf 16175177961) (lf 108864805060641) (lf 16175177961) (lf 16175177961))) (node (node (lf 6241624093) (lf 3473789) (lf 7453232285785140805654) (lf 6241624093)) (node (lf 8523341871) (lf 9371909845535072895004) (lf 8523341871) (lf 8523341871)) (node (lf 14564368537) (lf 17248583713) (lf 14564368537) (lf 14564368537)) (node (lf 66528440295513) (lf 1157559260491448428) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11879653543) (lf 1117024662070427760) (lf 945863684222763034) (lf 11879653543)) (node (lf 927851487757353094) (lf 9371846801737359360040) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8523604047) (lf 17248977012) (lf 8523604047) (lf 8523604047)) (node (lf 2089087) (lf 93467615576106) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1216014783430770703) (lf 3522861) (lf 115459861659686) (lf 1216014783430770703)) (node (lf 16174686383) (lf 9297870665461944008728) (lf 9224434979833511772202) (lf 16174686383)) (node (lf 122609439662223) (lf 9371783759039157452854) (lf 122609439662223) (lf 122609439662223)) (node (lf 15772246187) (lf 909818394999078950) (lf 15772246187) (lf 15772246187))) (node (node (lf 118208171532423) (lf 3490145) (lf 9002686725987477143566) (lf 118208171532423)) (node (lf 34638576050203) (lf 8043555121041219354652) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232641470487) (lf 9372026963314640552008) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528305913909) (lf 141303754555510) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86441664234464075638292494) (lf 878304192119652376) (lf 909809593067388950) (lf 86441664234464075638292494)) (node (lf 516129) (lf 7600842271570151194654) (lf 516129) (lf 516129)) (node (lf 121510733439179) (lf 17248583816) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827377979483) (lf 13288669254) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1400875) (lf 9150269686876188377104) (lf 7453250308979743342630) (lf 1400875)) (node (lf 128107668906181) (lf 9371765739143089799212) (lf 128107668906181) (lf 128107668906181)) (node (lf 778273) (lf 945844441963970574) (lf 778273) (lf 778273)) (node (lf 1056893) (lf 135249057988658) (lf 1056893) (lf 1056893)))) (node (node (node (lf 7600770206283894702214) (lf 3350935) (lf 1605682) (lf 7600770206283894702214)) (node (lf 16443187381) (lf 7822239225953552613400) (lf 1107994367903711282) (lf 16443187381)) (node (lf 14027432137) (lf 9298140897932261146678) (lf 14027432137) (lf 14027432137)) (node (lf 139104396091597) (lf 93469293297706) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7969822190145161576584) (lf 3375473) (lf 891790796242960398) (lf 7969822190145161576584)) (node (lf 1126004373065261210) (lf 6863008536317934354460) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804653068499) (lf 9371909873022863589454) (lf 135804653068499) (lf 135804653068499)) (node (lf 1135043461982863572) (lf 1157560357452955718) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 270367) (lf 878304192522305566) (lf 8707754997987748134934) (lf 270367)) (node (lf 1548465) (lf 7896044219945569435678) (lf 1548465) (lf 1548465)) (node (lf 9224371956933029675210) (lf 17248141326) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578857147) (lf 1098956383531728910) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1053944578930204810) (lf 7600770206279531741200) (lf 945863685028069414) (lf 1053944578930204810)) (node (lf 120410282221707) (lf 9372080991117006307372) (lf 120410282221707) (lf 120410282221707)) (node (lf 1810641) (lf 1157518572789252118) (lf 1810641) (lf 1810641)) (node (lf 3547567) (lf 1098989368880562250) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1204359) (lf 3440913) (lf 1126035155900645494) (lf 1204359)) (node (lf 11068532865974057410602) (lf 9297870661063897497616) (lf 1126007670123216934) (lf 11068532865974057410602)) (node (lf 8634058124478226456770) (lf 9371783754641110941742) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1777825) (lf 909815645481811990) (lf 1777825) (lf 1777825))) (node (node (lf 1187857) (lf 3506497) (lf 15838576690) (lf 1187857)) (node (lf 65424767508531) (lf 8043618169236979400728) (lf 1044950569250865202) (lf 65424767508531)) (node (lf 16174948497) (lf 9372062982216054931510) (lf 16174948497) (lf 16174948497)) (node (lf 1135039063399415980) (lf 1157533967294447658) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 50031738724379) (lf 3506545) (lf 909834886398427150) (lf 50031738724379)) (node (lf 4094124077) (lf 8043600157037493141532) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068487) (lf 8043744303011894837332) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 1157540566511796298) (lf 2023543) (lf 2023543))) (node (node (lf 1319069) (lf 981891931754414110) (lf 8707809041183276679190) (lf 1319069)) (node (lf 2105529) (lf 9371783745845017919518) (lf 2105529) (lf 2105529)) (node (lf 6241869909) (lf 11140382753) (lf 6241869909) (lf 6241869909)) (node (lf 9372081034554964132026) (lf 765694409152217110) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 84122371432583) (lf 3293467) (lf 91269531746326) (lf 84122371432583)) (node (lf 11142112670088899641358) (lf 6346382606463792283672) (lf 9002956955159259398182) (lf 11142112670088899641358)) (node (lf 130306155323589) (lf 7822320306140008218676) (lf 130306155323589) (lf 130306155323589)) (node (lf 1621357445551554600) (lf 747682209196195866) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 5704491033) (lf 3342667) (lf 134153707094086) (lf 5704491033)) (node (lf 1107989974287310998) (lf 9371909843336049639448) (lf 1062977068562481256) (lf 1107989974287310998)) (node (lf 8043744303020015894674) (lf 9371900854828492554298) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 131957100495022) (lf 141300532297778) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 120407194820747) (lf 3506553) (lf 6272586621870053474326) (lf 120407194820747)) (node (lf 16980091053) (lf 7822338307344378200092) (lf 16980091053) (lf 16980091053)) (node (lf 8120901717) (lf 9298239996915272777818) (lf 8120901717) (lf 8120901717)) (node (lf 135805995245751) (lf 1098993768604794962) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100616656707719) (lf 1135019269370642508) (lf 9076563780872066908186) (lf 100616656707719)) (node (lf 1468220762757857351) (lf 7379517376979811090472) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832803997) (lf 14093533217) (lf 14832803997) (lf 14832803997)) (node (lf 114852675792886373586534460) (lf 765703205245239334) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11476787339) (lf 3457321) (lf 111061009776666) (lf 11476787339)) (node (lf 3288719401) (lf 6420178589958019465240) (lf 1098986072627380266) (lf 3288719401)) (node (lf 12322848423588720590862) (lf 9371909858729212428340) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 8255266859) (lf 1157562553523453978) (lf 8255266859) (lf 8255266859))) (node (node (lf 1252047979033067543) (lf 3359063) (lf 137454523727976) (lf 1252047979033067543)) (node (lf 16711622839) (lf 7822131141761518780444) (lf 16711622839) (lf 16711622839)) (node (lf 990910679573217476) (lf 8855355999663247949896) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9445818463007429755056) (lf 141300801765450) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 990895282853224602) (lf 3408255) (lf 9076545764274534137878) (lf 990895282853224602)) (node (lf 17114325179) (lf 9298239962830412316700) (lf 17114325179) (lf 17114325179)) (node (lf 51133398278219) (lf 2105480) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955257345633878072) (lf 1108019659557224564) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 128104984289447) (lf 5756068777307456864272) (lf 8560235090792355086362) (lf 128104984289447)) (node (lf 1477237858288402505) (lf 8855401018067335692328) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 17114587355) (lf 725162012908371982) (lf 17114587355) (lf 17114587355)) (node (lf 14093889002893308837950) (lf 1044928581165973546) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 96217938927759) (lf 3195187) (lf 137450094542886) (lf 96217938927759)) (node (lf 16174686377) (lf 7527055291976643887128) (lf 115461874925618) (lf 16174686377)) (node (lf 5436465169) (lf 9371864823832450269238) (lf 5436465169) (lf 5436465169)) (node (lf 62129722466349) (lf 1157552658723962918) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7896026205551489900690) (lf 3228003) (lf 8559982882616152113166) (lf 7896026205551489900690)) (node (lf 67623924883483) (lf 8043564128240474112028) (lf 67623924883483) (lf 67623924883483)) (node (lf 65427317907479) (lf 9298113888429124780108) (lf 65427317907479) (lf 65427317907479)) (node (lf 1675407238955171892) (lf 1157536168196784198) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 105014032031887) (lf 1144021517937393688) (lf 1125982378402398230) (lf 105014032031887)) (node (lf 466993) (lf 7896017198347805163550) (lf 466993) (lf 466993)) (node (lf 138003542139035) (lf 115459526557778) (lf 138003542139035) (lf 138003542139035)) (node (lf 69827243630683) (lf 16375677044) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1342130966965354539) (lf 6862891436130552741904) (lf 9224137740059081523238) (lf 1342130966965354539)) (node (lf 8560262142083443769480) (lf 9371864818334892130348) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1056857) (lf 1157559254183215118) (lf 1056857) (lf 1056857)) (node (lf 2105593) (lf 134153573040244) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1597587) (lf 3277077) (lf 93468018163726) (lf 1597587)) (node (lf 130304007577771) (lf 7896026197850478526480) (lf 8707755006783841157158) (lf 130304007577771)) (node (lf 8634058124478159274122) (lf 9298239972726016966702) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2900074) (lf 1157552657650221078) (lf 2900074) (lf 2900074))) (node (node (lf 1225023082331373585) (lf 3227975) (lf 13289160774) (lf 1225023082331373585)) (node (lf 65424633258023) (lf 9371846792941266337816) (lf 1044943978355294278) (lf 65424633258023)) (node (lf 185823237144659) (lf 7822338323837052616762) (lf 185823237144659) (lf 185823237144659)) (node (lf 17114734827) (lf 1157540564364312618) (lf 17114734827) (lf 17114734827))) (node (node (lf 87421711769747) (lf 3309941) (lf 1107993270003089422) (lf 87421711769747)) (node (lf 8389107765) (lf 7527109337371195686940) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061571270) (lf 9372062998708729348180) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 1098989367538040865) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12081004712) (lf 900827139937992756) (lf 6272640667264605274138) (lf 12081004712)) (node (lf 9445588753034933305504) (lf 8043708244528061857822) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241820749) (lf 11409825834) (lf 6241820749) (lf 6241820749)) (node (lf 68727732084845) (lf 909809597228335126) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 110511187370119) (lf 3522845) (lf 108861718052886) (lf 110511187370119)) (node (lf 11879702695) (lf 6862891440528599253016) (lf 9224434977634488516646) (lf 11879702695)) (node (lf 1062963875027697860) (lf 9371846808334429126708) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506789159081) (lf 141300398768154) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 434205) (lf 3539277) (lf 127556905664586) (lf 434205)) (node (lf 3825655861) (lf 9372026936926361485336) (lf 1126029662369038444) (lf 3825655861)) (node (lf 1744981) (lf 9298122885732774887482) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 141301337702450) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8043618172539944263826) (lf 3244411) (lf 9002704744784033169430) (lf 8043618172539944263826)) (node (lf 4228341807) (lf 8043708243428550230044) (lf 4228341807) (lf 4228341807)) (node (lf 8120901657) (lf 9372081016405773746266) (lf 8120901657) (lf 8120901657)) (node (lf 1117028513516011702) (lf 1157562557281550418) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 95668787273862) (lf 981901280086278228) (lf 945840589646479386) (lf 95668787273862)) (node (lf 179226167328839) (lf 9150404808059149271080) (lf 179226167328839) (lf 179226167328839)) (node (lf 6376087639) (lf 15570575464) (lf 6376087639) (lf 6376087639)) (node (lf 139105067180253) (lf 909818393321357350) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13624500363) (lf 3244331) (lf 135250265948186) (lf 13624500363)) (node (lf 7583703085) (lf 7526983234382605828120) (lf 8560199070791429079082) (lf 7583703085)) (node (lf 114912858267791) (lf 9372062981116543303732) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726091) (lf 141298384650278) (lf 15906726091) (lf 15906726091))) (node (node (lf 118207768879251) (lf 3391835) (lf 135256305746036) (lf 118207768879251)) (node (lf 12416524441) (lf 9150296715071022415900) (lf 12416524441) (lf 12416524441)) (node (lf 1098999269854716100) (lf 8855365006862502707272) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 16846348531) (lf 141302815031400) (lf 16846348531) (lf 16846348531))) (node (node (lf 34636696870935) (lf 3539327) (lf 7453250300183650320406) (lf 34636696870935)) (node (lf 12819226783) (lf 6862945487022662680606) (lf 12819226783) (lf 12819226783)) (node (lf 52232909840411) (lf 141297311612950) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445854497302812360920) (lf 9530572814) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11879653513) (lf 6641512492847125954576) (lf 9224416956638909235226) (lf 11879653513)) (node (lf 110514274869385) (lf 9372026945722454507560) (lf 110514274869385) (lf 110514274869385)) (node (lf 14967038111) (lf 747675612126429198) (lf 14967038111) (lf 14967038111)) (node (lf 17114816703) (lf 1125993374458789930) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 113810124955787) (lf 3326259) (lf 111062083518506) (lf 113810124955787)) (node (lf 168229171789875) (lf 7527082313574408159256) (lf 135253084520498) (lf 168229171789875)) (node (lf 7583965257) (lf 7896161326730020814902) (lf 7583965257) (lf 7583965257)) (node (lf 13429734148749316948012) (lf 1098969579348983846) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1253401) (lf 3178857) (lf 7305658328797149446158) (lf 1253401)) (node (lf 138001394393243) (lf 7379508363183486566428) (lf 138001394393243) (lf 138001394393243)) (node (lf 119311441748167) (lf 9298140910026889052236) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664576213) (lf 1157552660871446598) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 122608365592727) (lf 900827138327379996) (lf 1044942875756658710) (lf 122608365592727)) (node (lf 96718788214909369626001440) (lf 7896026205547059920926) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356811) (lf 134151224230004) (lf 138003676356811) (lf 138003676356811)) (node (lf 13946297033705294348346) (lf 747675612596191246) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 129204361732267) (lf 9371648630159615164432) (lf 945847186716246054) (lf 129204361732267)) (node (lf 1486246156383649867) (lf 9371909854331165917228) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 106390194915959185433296928) (lf 1125988427059118094) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3285391) (lf 1044943974328762438) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 11208302727) (lf 3375385) (lf 111060204470286) (lf 11208302727)) (node (lf 15906250925) (lf 7822320286348798918672) (lf 7748542329347709157414) (lf 15906250925)) (node (lf 12249124504285802504266) (lf 7527091336166825705524) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16242262210) (lf 1157559254720086038) (lf 16242262210) (lf 16242262210))) (node (node (lf 7674638256168252850312) (lf 3424585) (lf 15839297644) (lf 7674638256168252850312)) (node (lf 101717107859607) (lf 9298077831044803428376) (lf 1062960575888064586) (lf 101717107859607)) (node (lf 133605092925651) (lf 9298077849736501100602) (lf 133605092925651) (lf 133605092925651)) (node (lf 17114734767) (lf 1098971778372239402) (lf 17114734767) (lf 17114734767))) (node (node (lf 102814874558611) (lf 3277175) (lf 8707773007988211138574) (lf 102814874558611)) (node (lf 12685107381) (lf 8043618171436002656284) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061472918) (lf 9371927891819419615318) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1684415537855774774) (lf 1157560357721391178) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1368103) (lf 1144021519950659638) (lf 7748380193164053757978) (lf 1368103)) (node (lf 1728707) (lf 8855419026968287068190) (lf 1728707) (lf 1728707)) (node (lf 6241755165) (lf 1605665) (lf 6241755165) (lf 6241755165)) (node (lf 68727732019261) (lf 84671522553882) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 110512261177481) (lf 3522847) (lf 134150485868566) (lf 110512261177481)) (node (lf 105015105904783) (lf 7822122132363240767512) (lf 891806189405749290) (lf 105015105904783)) (node (lf 1695823) (lf 9298077846437966217268) (lf 1695823) (lf 1695823)) (node (lf 131957033337000) (lf 1157533966220705818) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 1243039680132513816) (lf 3490127) (lf 137452510462026) (lf 1243039680132513816)) (node (lf 3825639449) (lf 6346391615862070296604) (lf 9002920943954426413126) (lf 3825639449)) (node (lf 12544308438262711230546) (lf 9298140900131284402234) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 13577380161132188794928) (lf 135250735710258) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1286173) (lf 3391869) (lf 747680004871340054) (lf 1286173)) (node (lf 4228309023) (lf 9371900838335818137628) (lf 4228309023) (lf 4228309023)) (node (lf 14564384921) (lf 9372081032898448162936) (lf 14564384921) (lf 14564384921)) (node (lf 66528440393833) (lf 1126027460996972648) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 57727649128487) (lf 1144031966183538774) (lf 1125984577425653786) (lf 57727649128487)) (node (lf 118211393151111) (lf 7527172394363048755240) (lf 118211393151111) (lf 118211393151111)) (node (lf 6376054863) (lf 16375513121) (lf 6376054863) (lf 6376054863)) (node (lf 9445872513900345000124) (lf 1098969577671262246) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 43432789811215) (lf 3440941) (lf 13154697254) (lf 43432789811215)) (node (lf 11879702701) (lf 8043492068447412797464) (lf 9224281857446180896810) (lf 11879702701)) (node (lf 122609439694991) (lf 8043618185729653817398) (lf 122609439694991) (lf 122609439694991)) (node (lf 1925291) (lf 891803996489564198) (lf 1925291) (lf 1925291))) (node (node (lf 100615985488019) (lf 3408225) (lf 675618012786769934) (lf 100615985488019)) (node (lf 33539064487979) (lf 8043537106642709839900) (lf 33539064487979) (lf 33539064487979)) (node (lf 48934106488855) (lf 9298140907827865796680) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 134153573245044) (lf 2007157) (lf 2007157))) (node (node (lf 52231030431771) (lf 878288798956634136) (lf 9224137731262988501014) (lf 52231030431771)) (node (lf 516157) (lf 8043555122140730982430) (lf 516157) (lf 516157)) (node (lf 67626072694811) (lf 10805641266) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445854496202495295672) (lf 11409621034) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 15637749897) (lf 7822104113566684741648) (lf 765703199473877030) (lf 15637749897)) (node (lf 128106595147913) (lf 9297942734051098345516) (lf 128106595147913) (lf 128106595147913)) (node (lf 778333) (lf 891801246435426318) (lf 778333) (lf 778333)) (node (lf 9445881521099733975230) (lf 115457848393778) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 113811198697607) (lf 3391803) (lf 134151828045866) (lf 113811198697607)) (node (lf 64325524299827) (lf 9297969744653746339864) (lf 1044943972181000242) (lf 64325524299827)) (node (lf 14027448521) (lf 9298122883533751631926) (lf 14027448521) (lf 14027448521)) (node (lf 139104127639757) (lf 1125991174495322145) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 828750302635278472) (lf 3178861) (lf 7453250295785603809294) (lf 828750302635278472)) (node (lf 138001260044443) (lf 8043591149838238384156) (lf 138001260044443) (lf 138001260044443)) (node (lf 119311441649815) (lf 9372062994310682837068) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028021) (lf 1098987171535028294) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8191210140627843104910) (lf 1135014318951071772) (lf 1126007669049475094) (lf 8191210140627843104910)) (node (lf 1564833) (lf 7527109338470707314718) (lf 1564833) (lf 1564833)) (node (lf 120410684874907) (lf 137449759113338) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204713140411) (lf 891790800672309262) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 837765199746654346) (lf 6862900443329807499280) (lf 1125991174495420454) (lf 837765199746654346)) (node (lf 129206509478091) (lf 9150666019036560490540) (lf 129206509478091) (lf 129206509478091)) (node (lf 2105567) (lf 747680010172940310) (lf 2105567) (lf 2105567)) (node (lf 3449251) (lf 945866981549686858) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 13355835527) (lf 3490073) (lf 134149948997646) (lf 13355835527)) (node (lf 26941189349415) (lf 9372026932528314974224) (lf 9076707902657212792870) (lf 26941189349415)) (node (lf 130306155323595) (lf 9371765743541136310324) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129453998121) (lf 1125988427595989014) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14161240211) (lf 3195211) (lf 111063962566726) (lf 14161240211)) (node (lf 135802505322647) (lf 9298113859841822457880) (lf 1044950575425060946) (lf 135802505322647)) (node (lf 133604958691475) (lf 9371873833230728282170) (lf 133604958691475) (lf 133604958691475)) (node (lf 15772278959) (lf 1125993376136511530) (lf 15772278959) (lf 15772278959))) (node (node (lf 120409073885339) (lf 3408249) (lf 8560235084195285319694) (lf 120409073885339)) (node (lf 12685058221) (lf 9371783744745506291740) (lf 12685058221) (lf 12685058221)) (node (lf 5973401673) (lf 9298276023513268551766) (lf 5973401673) (lf 5973401673)) (node (lf 140204444672183) (lf 1157552661676752978) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 161631833489447) (lf 1135017070347386952) (lf 9076545766473557393434) (lf 161631833489447)) (node (lf 116561655931074) (lf 9298239963929923944478) (lf 116561655931074) (lf 116561655931074)) (node (lf 16980353243) (lf 13288874054) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658419804) (lf 1044919785072951322) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 900812294115631238) (lf 3260711) (lf 93468823470106) (lf 900812294115631238)) (node (lf 12819226791) (lf 9297861658262689251352) (lf 891820489767960618) (lf 12819226791)) (node (lf 43435743043599) (lf 9298113875234985246772) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255283307) (lf 1157552657918656538) (lf 8255283307) (lf 8255283307))) (node (node (lf 47832447000599) (lf 3277139) (lf 135254024044626) (lf 47832447000599)) (node (lf 8120639513) (lf 6862900449926877265948) (lf 9076743951245441122378) (lf 8120639513)) (node (lf 134704470319301) (lf 9372026955618059157562) (lf 134704470319301) (lf 134704470319301)) (node (lf 16175177937) (lf 108864805806150) (lf 16175177937) (lf 16175177937))) (node (node (lf 10478164998020239958042) (lf 3506557) (lf 7748380190965030502422) (lf 10478164998020239958042)) (node (lf 8523341855) (lf 8855419025868775440412) (lf 8523341855) (lf 8523341855)) (node (lf 16711885001) (lf 141302814277665) (lf 16711885001) (lf 16711885001)) (node (lf 66528440295481) (lf 1108015261510713452) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12416524455) (lf 1135039060579942512) (lf 1126007669317910554) (lf 12416524455)) (node (lf 963880284776317062) (lf 9371864816135868874792) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6375989279) (lf 16510099574) (lf 6375989279) (lf 6375989279)) (node (lf 69827243728959) (lf 107763549143082) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 87420906365067) (lf 3457327) (lf 127554489745446) (lf 87420906365067)) (node (lf 11879686313) (lf 9371657641756916432920) (lf 9224471008630530801706) (lf 11879686313)) (node (lf 13893165199) (lf 8855337975369133785142) (lf 13893165199) (lf 13893165199)) (node (lf 1941613) (lf 1157536166049300518) (lf 1941613) (lf 1941613))) (node (node (lf 118209782210711) (lf 3514795) (lf 9076473702282449567758) (lf 118209782210711)) (node (lf 67624193450011) (lf 9297933718055750565916) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426781003847) (lf 9298276015816687157320) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329169461) (lf 137452107808801) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86441664369572614550798358) (lf 900827138058944536) (lf 945838390623223830) (lf 86441664369572614550798358)) (node (lf 1056831) (lf 8043564129339985739806) (lf 1056831) (lf 1056831)) (node (lf 138003542139091) (lf 108862456791110) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827377979451) (lf 13557104714) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 32438747504683) (lf 9297843639466133225488) (lf 8560054953404329705510) (lf 32438747504683)) (node (lf 119310502109321) (lf 8043618180232095678508) (lf 119310502109321) (lf 119310502109321)) (node (lf 761945) (lf 1157552657113350158) (lf 761945) (lf 761945)) (node (lf 1056889) (lf 137448081276978) (lf 1056889) (lf 1056889)))) (node (node (node (lf 7600842263877932630150) (lf 3375425) (lf 13288128562) (lf 7600842263877932630150)) (node (lf 16443220149) (lf 7896026202248525037592) (lf 1126008766681628722) (lf 16443220149)) (node (lf 16174948557) (lf 9150666024534118629430) (lf 16174948557) (lf 16174948557)) (node (lf 139104396091565) (lf 141298653085738) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 972878685320454280) (lf 3408241) (lf 909805195020877838) (lf 972878685320454280)) (node (lf 9224227824150619963546) (lf 7379517370382741323804) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122609976631447) (lf 9150666037728258162766) (lf 122609976631447) (lf 122609976631447)) (node (lf 1135043461982863540) (lf 1126008766681628705) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 270365) (lf 900827138461597726) (lf 9224263832052555104278) (lf 270365)) (node (lf 1548449) (lf 8043618172535514284062) (lf 1548449) (lf 1548449)) (node (lf 8191345281055680184474) (lf 10805755926) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 138005018534075) (lf 1107963582786486286) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1053944579064422538) (lf 7822131135164449013776) (lf 1044942876830400550) (lf 1053944579064422538)) (node (lf 129206375243915) (lf 9371765740242601426990) (lf 129206375243915) (lf 129206375243915)) (node (lf 2105565) (lf 141297310908438) (lf 2105565) (lf 2105565)) (node (lf 3383707) (lf 1107996568135319626) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 1597575) (lf 3457297) (lf 82472901722126) (lf 1597575)) (node (lf 11068532865974057410602) (lf 7895981161854204739600) (lf 7453376409769309945894) (lf 11068532865974057410602)) (node (lf 8043708269824413548682) (lf 9298077843139431333934) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105553) (lf 945844442500841494) (lf 2105553) (lf 2105553))) (node (node (lf 1225023081257508878) (lf 3522881) (lf 16375513138) (lf 1225023081257508878)) (node (lf 34638307680295) (lf 9371783742546483036184) (lf 1098993765584617522) (lf 34638307680295)) (node (lf 1728595) (lf 9372080996614564446262) (lf 1728595) (lf 1728595)) (node (lf 1080994218401956012) (lf 909820594022334506) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 50031738740763) (lf 3539313) (lf 945863683417456654) (lf 50031738740763)) (node (lf 4094124061) (lf 9150404801462079504412) (lf 4094124061) (lf 4094124061)) (node (lf 122609976533143) (lf 9150548947436481200212) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827109511255) (lf 1044946175029739594) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1319065) (lf 1144021518340046878) (lf 9076861016248450646038) (lf 1319065)) (node (lf 1450145) (lf 8043681222930297585694) (lf 1450145) (lf 1450145)) (node (lf 6241869901) (lf 11141390374) (lf 6241869901) (lf 6241869901)) (node (lf 9298289549712696230074) (lf 82472499298326) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 92918464454791) (lf 3326235) (lf 93468555034646) (lf 92918464454791)) (node (lf 97318524510351) (lf 6420169582758764707864) (lf 9076743931454231822374) (lf 97318524510351)) (node (lf 130306960629957) (lf 7896107282434980642868) (lf 130306960629957) (lf 130306960629957)) (node (lf 1621361843598065704) (lf 1157516374034399258) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 434201) (lf 3391821) (lf 135253218738246) (lf 434201)) (node (lf 1107986675685179542) (lf 9298140881439586730008) (lf 1108013064836268136) (lf 1107986675685179542)) (node (lf 8929188018558074372242) (lf 8043744288718243676218) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139654084542638) (lf 111061479538738) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 120409073901723) (lf 3539321) (lf 693636809342795798) (lf 120409073901723)) (node (lf 16980091037) (lf 8043699236229295472668) (lf 16980091037) (lf 16980091037)) (node (lf 5973385241) (lf 9372026973210245202010) (lf 5973385241) (lf 5973385241)) (node (lf 140204310192311) (lf 1157559258746617938) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100617059360903) (lf 1144026468625399884) (lf 107762474696730) (lf 100617059360903)) (node (lf 1468220762757857351) (lf 7600878305864728363048) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16980353229) (lf 14094180434) (lf 16980353229) (lf 16980353229)) (node (lf 139105067245805) (lf 91268592320550) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13624270987) (lf 3506473) (lf 115459056353306) (lf 13624270987)) (node (lf 3288719377) (lf 6641539518842936737816) (lf 1107993271882137642) (lf 3288719377)) (node (lf 14027448523) (lf 8855419039062914973748) (lf 14027448523) (lf 14027448523)) (node (lf 7181262891) (lf 765703206922960934) (lf 7181262891) (lf 7181262891))) (node (node (lf 1252047979033116695) (lf 3408215) (lf 134156257230956) (lf 1252047979033116695)) (node (lf 12416622761) (lf 7895918118056491204636) (lf 12416622761) (lf 12416622761)) (node (lf 1098999269854716114) (lf 9150503904843137646664) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16577896691) (lf 115461874925601) (lf 16577896691) (lf 16577896691))) (node (node (lf 120958896832669) (lf 3441023) (lf 9224119716864478986262) (lf 120958896832669)) (node (lf 12819292335) (lf 9372026939125384740892) (lf 12819292335) (lf 12819292335)) (node (lf 67626206978075) (lf 88520216608782) (lf 67626206978075) (lf 67626206978075)) (node (lf 136905775554793) (lf 1157560360539963508) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101716168335497) (lf 5829855753602429288464) (lf 8707809043382299934746) (lf 101716168335497)) (node (lf 114912455614661) (lf 9150548923247225389096) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967070879) (lf 1157509776159227918) (lf 14967070879) (lf 14967070879)) (node (lf 17114816759) (lf 1062942979675488298) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 113810124972175) (lf 3227955) (lf 11408916522) (lf 113810124972175)) (node (lf 16174686353) (lf 7600842268271616311320) (lf 127556503011378) (lf 16174686353)) (node (lf 5436448841) (lf 7896134305132256542774) (lf 5436448841) (lf 5436448841)) (node (lf 68726792233005) (lf 1062940778772611105) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7896026202252887867526) (lf 3260771) (lf 9002704740385986658318) (lf 7896026202252887867526)) (node (lf 94905178124558541550600218) (lf 9371729701549977747484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 65426780905495) (lf 8855401037858544992332) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028083) (lf 945864784204152902) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 122606218076303) (lf 878288799225069596) (lf 891820488425783318) (lf 122606218076303)) (node (lf 466977) (lf 8043591150937750011934) (lf 466977) (lf 466977)) (node (lf 122610245066955) (lf 141301338144850) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827243630651) (lf 16509894774) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1342130966965370923) (lf 7379400270195359711248) (lf 107763280003110) (lf 1342130966965370923)) (node (lf 8560262142083443753096) (lf 8855401020266358947884) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 729121) (lf 1107974028549603342) (lf 729121) (lf 729121)) (node (lf 2105585) (lf 135253084668022) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 106662426919046) (lf 3211543) (lf 9529868302) (lf 106662426919046)) (node (lf 12684992683) (lf 9150404794865009737744) (lf 9002902911963730853926) (lf 12684992683)) (node (lf 1679437) (lf 9372026949020989390894) (lf 1679437) (lf 1679437)) (node (lf 1990891) (lf 1062938032812687382) (lf 1990891) (lf 1990891))) (node (node (lf 97316511015049) (lf 3260743) (lf 13557596234) (lf 97316511015049)) (node (lf 65424633258007) (lf 7822338305145354944536) (lf 1098987173883838534) (lf 65424633258007)) (node (lf 185823505580115) (lf 8043699252721969889338) (lf 185823505580115) (lf 185823505580115)) (node (lf 16175161551) (lf 1157552658992398378) (lf 16175161551) (lf 16175161551))) (node (node (lf 87421711769739) (lf 3342709) (lf 1126007668512604174) (lf 87421711769739)) (node (lf 4094009373) (lf 7600896313666168111132) (lf 4094009373) (lf 4094009373)) (node (lf 8191327264458147414166) (lf 9372081013107238862932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1684415537923154006) (lf 1098989370558283850) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1409192) (lf 918841538447507508) (lf 747682203894595610) (lf 1409192)) (node (lf 1614019) (lf 7896161313535881281566) (lf 1614019) (lf 1614019)) (node (lf 8389369941) (lf 17248370730) (lf 8389369941) (lf 8389369941)) (node (lf 68727732084829) (lf 1125982379342512150) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 110512261111943) (lf 3359007) (lf 111060741341206) (lf 110512261111943)) (node (lf 105015105904807) (lf 7379400274593406222360) (lf 9224471006431507546150) (lf 105015105904807)) (node (lf 1062970472298815690) (lf 7822338320538517733428) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 136904835670185) (lf 891797393312587802) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 696349) (lf 3359055) (lf 129755928952906) (lf 696349)) (node (lf 3825655833) (lf 9372062965723380514840) (lf 1126035159927177334) (lf 3825655833)) (node (lf 64327403610195) (lf 9371909862027747311674) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129722695729) (lf 141302814277682) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 8043618172539944263818) (lf 3277179) (lf 9076491721079005593622) (lf 8043618172539944263818)) (node (lf 4228341791) (lf 7896161312436369653788) (lf 4228341791) (lf 4228341791)) (node (lf 14564384981) (lf 9298276037806919712880) (lf 14564384981) (lf 14564384981)) (node (lf 1144050661371592886) (lf 1157554862176436328) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 100066833784966) (lf 1135023667417153620) (lf 1062934181702942746) (lf 100066833784966)) (node (lf 118211393167559) (lf 9371765736944066543656) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087631) (lf 17248878696) (lf 6376087631) (lf 6376087631)) (node (lf 139105067180221) (lf 945847190340386854) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 909820593553129611) (lf 3260715) (lf 137449289236506) (lf 909820593553129611)) (node (lf 3288670225) (lf 7600770210677578252312) (lf 8707773023381373927466) (lf 3288670225)) (node (lf 13893198023) (lf 9372080995515052818484) (lf 13893198023) (lf 13893198023)) (node (lf 15906726059) (lf 107763279904801) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985504407) (lf 3490139) (lf 137455329034356) (lf 100615985504407)) (node (lf 16711622825) (lf 9297870667660967264284) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 9150512912042392404040) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 129755526733932) (lf 16577880275) (lf 16577880275))) (node (node (lf 52228882915351) (lf 878285499884830736) (lf 8560054944608236683286) (lf 52228882915351)) (node (lf 17114325167) (lf 8043537107742221467678) (lf 17114325167) (lf 17114325167)) (node (lf 67626341195803) (lf 141297580048410) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445854497302812360888) (lf 10067443734) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15637815465) (lf 6862873421732043227152) (lf 9224434971037418749978) (lf 15637815465)) (node (lf 128107132035271) (lf 9372062974519473537064) (lf 128107132035271) (lf 128107132035271)) (node (lf 17114587343) (lf 1157516373229092878) (lf 17114587343) (lf 17114587343)) (node (lf 17114783967) (lf 13154451506) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 113811198697611) (lf 3424565) (lf 115460130095146) (lf 113811198697611)) (node (lf 168229171806259) (lf 7822230218754297856024) (lf 137452107808818) (lf 168229171806259)) (node (lf 5436416017) (lf 9371900852629469298742) (lf 5436416017) (lf 5436416017)) (node (lf 13429788191944845393964) (lf 1157559255793827878) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10330573028833030774806) (lf 3211625) (lf 7453232281387094294542) (lf 10330573028833030774806)) (node (lf 105015911211163) (lf 7527082315773431414812) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804250415315) (lf 9150666036628746534988) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664576181) (lf 1062958370958917665) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7010483411371519295630) (lf 918841536836894748) (lf 1062957274266173462) (lf 7010483411371519295630)) (node (lf 1564861) (lf 8043600158137004769310) (lf 1564861) (lf 1564861)) (node (lf 122610245001371) (lf 141303619846260) (lf 122610245001371) (lf 122610245001371)) (node (lf 13946306040904549089338) (lf 765690011105705998) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 129205167038635) (lf 6346391609265000529936) (lf 1062940778772709414) (lf 129205167038635)) (node (lf 1486246157188956235) (lf 8855419034664868462636) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1827037) (lf 1157509776696098838) (lf 1827037) (lf 1827037)) (node (lf 3318163) (lf 1062958372838277190) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 13355786375) (lf 3408153) (lf 115458251046926) (lf 13355786375)) (node (lf 15906349229) (lf 9150485859658302554128) (lf 8560199068592405823526) (lf 15906349229)) (node (lf 12249124504285802504266) (lf 7822239241346715402292) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1908841) (lf 1107974029086474262) (lf 1908841) (lf 1908841))) (node (node (lf 936845490254913672) (lf 3457353) (lf 16376168564) (lf 936845490254913672)) (node (lf 135802102669479) (lf 9371864807339775852568) (lf 1098989372907094090) (lf 135802102669479)) (node (lf 118211795902611) (lf 9371864826031473524794) (lf 118211795902611) (lf 118211795902611)) (node (lf 16174932143) (lf 1157559256062263338) (lf 16174932143) (lf 16174932143))) (node (node (lf 120407060603027) (lf 3309943) (lf 9002920913168100835342) (lf 120407060603027)) (node (lf 12685107373) (lf 8855274910680699322396) (lf 12685107373) (lf 12685107373)) (node (lf 9076798001593970114710) (lf 9150666042126304673878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204444672243) (lf 1126010965704917025) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 30239724216359) (lf 981891933633462330) (lf 8560036932408750424090) (lf 30239724216359)) (node (lf 117111747322053) (lf 9150566932148176764958) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369885) (lf 1605793) (lf 8389369885) (lf 8389369885)) (node (lf 68727731888189) (lf 107762475401242) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 110512261243017) (lf 3162407) (lf 135249997512726) (lf 110512261243017)) (node (lf 12819226795) (lf 7895909108658213191704) (lf 909820588183666730) (lf 12819226795)) (node (lf 44535523139655) (lf 9371864822732938641460) (lf 44535523139655) (lf 44535523139655)) (node (lf 136355079848104) (lf 909815645750247450) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 1237015) (lf 3162451) (lf 127557442535506) (lf 1237015)) (node (lf 8120639541) (lf 6420178592157042720796) (lf 9076707920249398837318) (lf 8120639541)) (node (lf 119311307530437) (lf 9371927876426256826426) (lf 119311307530437) (lf 119311307530437)) (node (lf 13577380161131920359472) (lf 141303753916466) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 4093878299) (lf 3416479) (lf 882796796496363542) (lf 4093878299)) (node (lf 8523341879) (lf 8043744272225569259548) (lf 8523341879) (lf 8523341879)) (node (lf 14564368585) (lf 1319041) (lf 14564368585) (lf 14564368585)) (node (lf 66528440393817) (lf 1157562558757945448) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10920940896786848227366) (lf 1135026965952036954) (lf 891820488694218778) (lf 10920940896786848227366)) (node (lf 963883583378350274) (lf 7600959370658021179432) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8523604055) (lf 16375881844) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513899808129212) (lf 1107976776926019622) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 43433863553039) (lf 3457325) (lf 108862791794726) (lf 43433863553039)) (node (lf 11879702697) (lf 8855148807692109463576) (lf 9224416965435002257450) (lf 11879702697)) (node (lf 13893197967) (lf 9150422830154240180278) (lf 13893197967) (lf 13893197967)) (node (lf 16846250187) (lf 891803994342080550) (lf 16846250187) (lf 16846250187))) (node (node (lf 118208171532435) (lf 3440993) (lf 882787999866339342) (lf 118208171532435)) (node (lf 67624059232283) (lf 9371702679952213475356) (lf 67624059232283) (lf 67624059232283)) (node (lf 52232641470535) (lf 9371927884122838220872) (lf 52232641470535) (lf 52232641470535)) (node (lf 68727597867093) (lf 141303620337780) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 34636696838159) (lf 878296495538143256) (lf 107762206261270) (lf 34636696838159)) (node (lf 516153) (lf 9371720695450234617886) (lf 516153) (lf 516153)) (node (lf 67626072629275) (lf 17248092210) (lf 67626072629275) (lf 67626072629275)) (node (lf 2056315) (lf 1114162) (lf 2056315) (lf 2056315))) (node (node (lf 128105521160329) (lf 7895891089861657165840) (lf 882798996593393702) (lf 128105521160329)) (node (lf 128107132035269) (lf 9371729710346070769708) (lf 128107132035269) (lf 128107132035269)) (node (lf 778329) (lf 1157533965415399438) (lf 778329) (lf 778329)) (node (lf 2105473) (lf 129751499767858) (lf 2105473) (lf 2105473)))) (node (node (node (lf 113811198828687) (lf 3506491) (lf 135251339690026) (lf 113811198828687)) (node (lf 7852171315) (lf 9371756720948718764056) (lf 1062958370958917682) (lf 7852171315)) (node (lf 16174948559) (lf 8855419040162426601526) (lf 16174948559) (lf 16174948559)) (node (lf 139104127639725) (lf 1125991177113255974) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 972865490711134344) (lf 3244397) (lf 9224137726864941989902) (lf 972865490711134344)) (node (lf 855787295844155546) (lf 9297969746852769595420) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 135804250415255) (lf 9372081008709192351820) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641074869) (lf 1157559257941311558) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8191210140627843072142) (lf 1144021518205829148) (lf 7453376400973216923670) (lf 8191210140627843072142)) (node (lf 2105535) (lf 7600896314765679738910) (lf 2105535) (lf 2105535)) (node (lf 138003407855771) (lf 141304022499450) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067032763) (lf 945833996200853518) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1053944579064430763) (lf 7379409277394614468624) (lf 891820489499525158) (lf 1053944579064430763)) (node (lf 113813212455051) (lf 9372026947921477763116) (lf 113813212455051) (lf 113813212455051)) (node (lf 1826977) (lf 1157516373765963798) (lf 1826977) (lf 1826977)) (node (lf 3482023) (lf 1044946173352017994) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 11208417415) (lf 3522841) (lf 135249460641806) (lf 11208417415)) (node (lf 34637770743847) (lf 9372080975723843518480) (lf 9224281855247157641254) (lf 34637770743847)) (node (lf 121509793849541) (lf 7822257255745224917044) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500509225) (lf 1157562553255018518) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 115459056910483) (lf 3244363) (lf 115462009143366) (lf 115459056910483)) (node (lf 135801968320663) (lf 9371900836136794882072) (lf 1098993770953605202) (lf 135801968320663)) (node (lf 133605361377491) (lf 7896161328929044070458) (lf 133605361377491) (lf 133605361377491)) (node (lf 17114456239) (lf 1157562554597195818) (lf 17114456239) (lf 17114456239))) (node (node (lf 102815008776339) (lf 3424633) (lf 9002956941965119864846) (lf 102815008776339)) (node (lf 12685058205) (lf 7822320292945868685340) (lf 12685058205) (lf 12685058205)) (node (lf 8120901719) (lf 9372062999808240975958) (lf 8120901719) (lf 8120901719)) (node (lf 136905775308983) (lf 1062964968028782625) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 161631833538599) (lf 1144024269602144328) (lf 9224119719063502241818) (lf 161631833538599)) (node (lf 116561924366530) (lf 9372026940224896368670) (lf 116561924366530) (lf 116561924366530)) (node (lf 14832853149) (lf 17248600134) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419772) (lf 1098962980601495578) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 900812294652502150) (lf 3309863) (lf 10335174682) (lf 900812294652502150)) (node (lf 11745419407) (lf 9371648634557661675544) (lf 909834888277475370) (lf 11745419407)) (node (lf 52232104534031) (lf 9371900851529957670964) (lf 52232104534031) (lf 52232104534031)) (node (lf 7315742795) (lf 1157554856941944858) (lf 7315742795) (lf 7315742795))) (node (node (lf 47832447049751) (lf 3293523) (lf 137453047332946) (lf 47832447049751)) (node (lf 12416639157) (lf 7379409283991684235292) (lf 9224434997425697816650) (lf 12416639157)) (node (lf 134704738771141) (lf 9298276008120105762874) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175177905) (lf 108864805544006) (lf 16175177905) (lf 16175177905))) (node (node (lf 103364831715482) (lf 3539325) (lf 8560036930209727168534) (lf 103364831715482)) (node (lf 12819325111) (lf 9150566931048665137180) (lf 12819325111) (lf 12819325111)) (node (lf 14564270233) (lf 134151224172660) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955258445950943288) (lf 1157560360003092588) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11342766217) (lf 1144046259834699888) (lf 8560181047596826542106) (lf 11342766217)) (node (lf 963883583311200390) (lf 8855364989270316662824) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8523603999) (lf 17248993398) (lf 8523603999) (lf 8523603999)) (node (lf 14093889002893577470014) (lf 891806193835098154) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 96216999387275) (lf 3506479) (lf 129753513033766) (lf 96216999387275)) (node (lf 11879686289) (lf 9371702677753190219800) (lf 9224480015829785559082) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 9150485880549023481910) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930667) (lf 945847192018108454) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 118209782145159) (lf 3539297) (lf 9224047654872394416142) (lf 118209782145159)) (node (lf 32439015923739) (lf 9371720694350722990108) (lf 32439015923739) (lf 32439015923739)) (node (lf 47834326425623) (lf 9372062992111659581512) (lf 47834326425623) (lf 47834326425623)) (node (lf 1675407239156768852) (lf 141304022990970) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 86441664369572614550798350) (lf 918841536568459288) (lf 1062931982679687190) (lf 86441664369572614550798350)) (node (lf 499769) (lf 6715425577628246376478) (lf 499769) (lf 499769)) (node (lf 121510733439131) (lf 141300532838470) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732002907) (lf 14093975634) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1342104577880981547) (lf 9371630615761105649680) (lf 8707628905994274553894) (lf 1342104577880981547)) (node (lf 128106595131529) (lf 9297996777246626889772) (lf 128106595131529) (lf 128106595131529)) (node (lf 761937) (lf 1062927584633036814) (lf 761937) (lf 761937)) (node (lf 1056881) (lf 108864805601350) (lf 1056881) (lf 1056881)))) (node (node (node (lf 7600842271574581174410) (lf 3408193) (lf 13556596786) (lf 7600842271574581174410)) (node (lf 134153036562613) (lf 9150404799263056248856) (lf 945866977925742642) (lf 134153036562613)) (node (lf 14027432081) (lf 9298239977124063477814) (lf 14027432081) (lf 14027432081)) (node (lf 132507057627309) (lf 107763549347882) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1269787) (lf 3441009) (lf 1062927584633176078) (lf 1269787)) (node (lf 1126003273486385306) (lf 7527091322972686172188) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 135804116164807) (lf 9372026966613175435342) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117027414004367540) (lf 1157562556476244038) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 270361) (lf 918841536971112478) (lf 7748542320551616135190) (lf 270361)) (node (lf 2105533) (lf 8855274911780210950174) (lf 2105533) (lf 2105533)) (node (lf 9224371956933029675162) (lf 17248206870) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9372081034555501134042) (lf 1125977981296001038) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1417261) (lf 7895918111459421437968) (lf 1062957275339915302) (lf 1417261)) (node (lf 129207314800843) (lf 7822257252446690033710) (lf 129207314800843) (lf 129207314800843)) (node (lf 1810593) (lf 107762206908438) (lf 1810593) (lf 1810593)) (node (lf 3244303) (lf 1126010966644834378) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 1204363) (lf 3490065) (lf 84671925010446) (lf 1204363)) (node (lf 1351139265865973805) (lf 7379508356586416799760) (lf 7748524314949199642662) (lf 1351139265865973805)) (node (lf 8634004080183119200394) (lf 9371864819434403758126) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1712289) (lf 1157540563022135318) (lf 1712289) (lf 1712289))) (node (node (lf 10035389090458612408334) (lf 3547567) (lf 16509747250) (lf 10035389090458612408334)) (node (lf 65425170161715) (lf 7822320290746845429784) (lf 1126015363751493682) (lf 65425170161715)) (node (lf 50033618231379) (lf 7822320309438543102010) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135037413930401964) (lf 1157536166317735978) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1270064576834273307) (lf 3178869) (lf 1044942875219787790) (lf 1270064576834273307)) (node (lf 8389107771) (lf 9371765730346996776988) (lf 8389107771) (lf 8389107771)) (node (lf 135804653068439) (lf 9371909876321398472788) (lf 135804653068439) (lf 135804653068439)) (node (lf 69827109511223) (lf 1062960569982205985) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1319057) (lf 954870334661230632) (lf 9076897045045469675542) (lf 1319057)) (node (lf 2105521) (lf 9150485867354883948574) (lf 2105521) (lf 2105521)) (node (lf 8389369947) (lf 11141128230) (lf 8389369947) (lf 8389369947)) (node (lf 9372076526007534436538) (lf 107762206965782) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 110510650499207) (lf 3391773) (lf 10066739222) (lf 110510650499207)) (node (lf 11879702699) (lf 6641530511643681980440) (lf 9224317884044176670758) (lf 11879702699)) (node (lf 8707854109071898132676) (lf 8043681235024925491252) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803273) (lf 1157518573057687578) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 696345) (lf 3457357) (lf 137452242026566) (lf 696345)) (node (lf 9076653869361651826838) (lf 9371927857734559154200) (lf 1099008064604766316) (lf 9076653869361651826838)) (node (lf 8929206032956583854226) (lf 8855401027962940342330) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139653681889454) (lf 141300800766002) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 6862900449933387776138) (lf 3187075) (lf 882790199426498582) (lf 6862900449933387776138)) (node (lf 1564735) (lf 9298077833243826683932) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 9298276025712291807322) (lf 8120901705) (lf 8120901705)) (node (lf 1144050661371822294) (lf 1157560358258262098) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 819750800968704134) (lf 981897981551394894) (lf 891797393312727066) (lf 819750800968704134)) (node (lf 179225630408775) (lf 7896026211044618059816) (lf 179225630408775) (lf 179225630408775)) (node (lf 14832738461) (lf 17248698450) (lf 14832738461) (lf 14832738461)) (node (lf 139105067245789) (lf 107763280707622) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11476885643) (lf 3522857) (lf 129752707727386) (lf 11476885643)) (node (lf 7583703087) (lf 6862900447727854010392) (lf 1126007670391652394) (lf 7583703087)) (node (lf 114912858300559) (lf 9371927873127721943092) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941739) (lf 1157518573862993958) (lf 1941739) (lf 1941739))) (node (node (lf 87421443301523) (lf 3424599) (lf 135255768875116) (lf 87421443301523)) (node (lf 12416622745) (lf 8043492070646436053020) (lf 12416622745) (lf 12416622745)) (node (lf 1098997070630109380) (lf 9298077857433082495048) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846332147) (lf 115461875572818) (lf 16846332147) (lf 16846332147))) (node (node (lf 1302559) (lf 3473791) (lf 882798995519651862) (lf 1302559)) (node (lf 12819292319) (lf 9372062967922403770396) (lf 12819292319) (lf 12819292319)) (node (lf 52232909905995) (lf 141296774742030) (lf 52232909905995) (lf 52232909905995)) (node (lf 136905775554777) (lf 1157562559563251828) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 128105521160359) (lf 6346364587667236257808) (lf 9002956948562189631514) (lf 128105521160359)) (node (lf 119310502125765) (lf 9371909852132142661672) (lf 119310502125765) (lf 119310502125765)) (node (lf 14967038159) (lf 747675606019481614) (lf 14967038159) (lf 14967038159)) (node (lf 140204578889919) (lf 1098971776694517802) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 113811198713999) (lf 3277107) (lf 13154730026) (lf 113811198713999)) (node (lf 32439284441139) (lf 6715425574329711493144) (lf 129755526299698) (lf 32439284441139)) (node (lf 7583965261) (lf 8855364996966898057270) (lf 7583965261) (lf 7583965261)) (node (lf 13429788193594314408012) (lf 1062940780182470694) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 7896026205551489900678) (lf 3309923) (lf 9224065669270903930894) (lf 7896026205551489900678)) (node (lf 103916399583387) (lf 6715425576528734748700) (lf 103916399583387) (lf 103916399583387)) (node (lf 103366625961301253300994070) (lf 9371909871923351961676) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905641320661) (lf 1157540566243360838) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 105014031999119) (lf 878300893853155356) (lf 909834886935298070) (lf 105014031999119)) (node (lf 401441) (lf 6863008537417445982238) (lf 401441) (lf 401441)) (node (lf 138003676356819) (lf 141302814539880) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827243499579) (lf 16778330234) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102816082665643) (lf 7822122127965194256400) (lf 891803990382493734) (lf 102816082665643)) (node (lf 1663051) (lf 9150548925446248644652) (lf 1663051) (lf 1663051)) (node (lf 1056849) (lf 1157560353694859278) (lf 1056849) (lf 1056849)) (node (lf 3219847) (lf 137452107923578) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 9597689991) (lf 3277079) (lf 13154500622) (lf 9597689991)) (node (lf 15906218155) (lf 9371765723749927010320) (lf 9076689888258703278118) (lf 15906218155)) (node (lf 59928820162635) (lf 9372080992216517935150) (lf 59928820162635) (lf 59928820162635)) (node (lf 1925315) (lf 1157554856673509398) (lf 1925315) (lf 1925315))) (node (node (lf 936836693155233928) (lf 3293511) (lf 14094467154) (lf 936836693155233928)) (node (lf 65424633159703) (lf 7896125281440327368728) (lf 945866985576218698) (lf 65424633159703)) (node (lf 185823505596499) (lf 8855355991966666555450) (lf 185823505596499) (lf 185823505596499)) (node (lf 16175161519) (lf 1062942981353209898) (lf 16175161519) (lf 16175161519))) (node (node (lf 102815008792731) (lf 3211639) (lf 9002902898769591320590) (lf 102815008792731)) (node (lf 8389107757) (lf 7822257242551085383708) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571222) (lf 8855419057754612645974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1684415537923153974) (lf 1157559258209747018) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1474728) (lf 1144021519816441908) (lf 882796796764799002) (lf 1474728)) (node (lf 1630403) (lf 8043735266125826129950) (lf 1630403) (lf 1630403)) (node (lf 6241820701) (lf 1318962) (lf 6241820701) (lf 6241820701)) (node (lf 68727732084797) (lf 747682209665957914) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 92919001391241) (lf 3408159) (lf 115458787917846) (lf 92919001391241)) (node (lf 96218744414351) (lf 7526974227183351070744) (lf 9224480013630762303526) (lf 96218744414351)) (node (lf 1062970472097464516) (lf 7896125296833490157620) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136355549880520) (lf 891801247240732698) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 5704687645) (lf 3440975) (lf 134153975529546) (lf 5704687645)) (node (lf 8120639543) (lf 9372080980121890029592) (lf 8560199086184591867974) (lf 8120639543)) (node (lf 64327672045651) (lf 8855419042361449857082) (lf 64327672045651) (lf 64327672045651)) (node (lf 13577380161132188991568) (lf 141303082745906) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 8043618171440365453450) (lf 3309947) (lf 9224065673668950442006) (lf 8043618171440365453450)) (node (lf 8523341883) (lf 8043735265026314502172) (lf 8523341883) (lf 8523341883)) (node (lf 14564384969) (lf 9372063014101892137072) (lf 14564384969) (lf 14564384969)) (node (lf 1144050111280234678) (lf 1157559260223012968) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 100067236438150) (lf 1144030866671910996) (lf 1098962979258777626) (lf 100067236438150)) (node (lf 113812943986823) (lf 8043618178033072422952) (lf 113812943986823) (lf 113812943986823)) (node (lf 8523604059) (lf 15838576673) (lf 8523604059) (lf 8523604059)) (node (lf 139104664395965) (lf 1044926382142717990) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1171471) (lf 3309867) (lf 93469628776486) (lf 1171471)) (node (lf 7583703081) (lf 7822131139562495524888) (lf 9002920928561263624234) (lf 7583703081)) (node (lf 113813078204559) (lf 7822257256844736544822) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056427) (lf 107763280650278) (lf 2056427) (lf 2056427))) (node (node (lf 118208171548823) (lf 3318163) (lf 137455463252086) (lf 118208171548823)) (node (lf 16711622809) (lf 9371657643955939688476) (lf 16711622809) (lf 16711622809)) (node (lf 65426915254355) (lf 8855401035659521736776) (lf 65426915254355) (lf 65426915254355)) (node (lf 16846315731) (lf 141303083466860) (lf 16846315731) (lf 16846315731))) (node (node (lf 34636696870927) (lf 878288798419763216) (lf 9002776802378071228438) (lf 34636696870927)) (node (lf 17114325151) (lf 6862963501421172195358) (lf 17114325151) (lf 17114325151)) (node (lf 67626072694859) (lf 141298385354790) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854497302812229816) (lf 10335879194) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12416524425) (lf 7526956208386795044880) (lf 9224470999834437779482) (lf 12416524425)) (node (lf 128107668906183) (lf 9372080988917983051816) (lf 128107668906183) (lf 128107668906183)) (node (lf 14966972575) (lf 765700456868823054) (lf 14966972575) (lf 14966972575)) (node (lf 17114783935) (lf 108860778528818) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 96217938911367) (lf 3359031) (lf 127554758180906) (lf 96217938911367)) (node (lf 1482805) (lf 7896017195049270280216) (lf 909835981346619442) (lf 1482805)) (node (lf 7583965201) (lf 8855401025763917086774) (lf 7583965201) (lf 7583965201)) (node (lf 139104396091627) (lf 1107976778603741222) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 101715094462601) (lf 3309929) (lf 8707610878401625505806) (lf 101715094462601)) (node (lf 138001528610987) (lf 7822230220953321111580) (lf 138001528610987) (lf 138001528610987)) (node (lf 119311441748119) (lf 9372026965513663807564) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706483601589) (lf 1062958374515998790) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8191075032088930599054) (lf 963877533110681628) (lf 1098986071285202966) (lf 8191075032088930599054)) (node (lf 1564857) (lf 9150404802561591132190) (lf 1564857) (lf 1564857)) (node (lf 138003676356763) (lf 135250735857782) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204713140467) (lf 78074452787214) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 102816082649227) (lf 6420178585559972954128) (lf 1098969576328544294) (lf 102816082649227)) (node (lf 1486246157188972619) (lf 9298140892434703007788) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1827033) (lf 747680004065992726) (lf 1827033) (lf 1827033)) (node (lf 3350935) (lf 1098987169857306694) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 10134610055) (lf 3424537) (lf 127552879132686) (lf 10134610055)) (node (lf 1062952877965025450) (lf 9371864802941729341456) (lf 8707773021182350671910) (lf 1062952877965025450)) (node (lf 1495254456089575501) (lf 7896026217641687826484) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 66528037642313) (lf 1157560354231730198) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403111059) (lf 3490121) (lf 16510386294) (lf 10403111059)) (node (lf 105015642742935) (lf 7896161310237346398232) (lf 1107996572161851466) (lf 105015642742935)) (node (lf 133605361361107) (lf 7822347331036307374138) (lf 133605361361107) (lf 133605361361107)) (node (lf 17114685647) (lf 1107978977626996778) (lf 17114685647) (lf 17114685647))) (node (node (lf 102814874558603) (lf 3342711) (lf 9076707889463073259534) (lf 102814874558603)) (node (lf 12685107357) (lf 9150422815860589019164) (lf 12685107357) (lf 12685107357)) (node (lf 1777753) (lf 9298239994716249522262) (lf 1777753) (lf 1777753)) (node (lf 136905775538359) (lf 1126010968322555978) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1324087980348211239) (lf 954873085252239432) (lf 8707610884998695272474) (lf 1324087980348211239)) (node (lf 954875284611965122) (lf 9298140884738121613342) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832853205) (lf 2105540) (lf 14832853205) (lf 14832853205)) (node (lf 68727329366109) (lf 891797397742075930) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 756688309946753158) (lf 3211559) (lf 137449020801046) (lf 756688309946753158)) (node (lf 11745452175) (lf 8043483061248158040088) (lf 1062942977795964970) (lf 11745452175)) (node (lf 44535523139599) (lf 7822347327737772490804) (lf 44535523139599) (lf 44535523139599)) (node (lf 1117024664621220008) (lf 1157536165243994138) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 30238650343447) (lf 3195219) (lf 129756465823826) (lf 30238650343447)) (node (lf 3825541145) (lf 6641539521041959993372) (lf 9224281872839343685702) (lf 3825541145)) (node (lf 121510330785989) (lf 9150666026733141884986) (lf 121510330785989) (lf 121510330785989)) (node (lf 111225898279994892218925104) (lf 141304022384690) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6241361947) (lf 3441021) (lf 7305658333195195957270) (lf 6241361947)) (node (lf 4228243487) (lf 8855401011470265925660) (lf 4228243487) (lf 4228243487)) (node (lf 16711885013) (lf 88520216551438) (lf 16711885013) (lf 16711885013)) (node (lf 66528440393785) (lf 1099008062255956076) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1333122668064800809) (lf 1144034165206794330) (lf 909834887203733530) (lf 1333122668064800809)) (node (lf 7896134315035445444742) (lf 7896107275837910876200) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6376054815) (lf 16375619700) (lf 6376054815) (lf 6376054815)) (node (lf 9445872510601273245884) (lf 1125991175435534374) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 43433863667727) (lf 3506477) (lf 111061815083046) (lf 43433863667727)) (node (lf 11879702673) (lf 9150296712871999160344) (lf 9076861027243566923818) (lf 11879702673)) (node (lf 14966972615) (lf 9297996782744185028662) (lf 14966972615) (lf 14966972615)) (node (lf 16846250155) (lf 1157533967026012198) (lf 16846250155) (lf 16846250155))) (node (node (lf 118209782145171) (lf 3473761) (lf 7453160223793056235534) (lf 118209782145171)) (node (lf 34638576115755) (lf 6862963500321660567580) (lf 34638576115755) (lf 34638576115755)) (node (lf 65427317907539) (lf 9298239987019668127816) (lf 65427317907539) (lf 65427317907539)) (node (lf 68727597867061) (lf 135253084872822) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 52228882882575) (lf 878297595049787416) (lf 891795194289471510) (lf 52228882882575)) (node (lf 516145) (lf 6862972508620426952734) (lf 516145) (lf 516145)) (node (lf 104576584825608357357961242) (lf 13154656392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827377979499) (lf 1605768) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 8560118009301034123400) (lf 8043465042451602014224) (lf 7305676356389798494246) (lf 8560118009301034123400)) (node (lf 114912455598217) (lf 7896026213243641315372) (lf 114912455598217) (lf 114912455598217)) (node (lf 778321) (lf 909815644944941070) (lf 778321) (lf 778321)) (node (lf 1056895) (lf 134149546344498) (lf 1056895) (lf 1056895)))) (node (node (node (lf 6420178585566483398790) (lf 3522875) (lf 137450362978346) (lf 6420178585566483398790)) (node (lf 11363716799950966136882) (lf 7527091320773662916632) (lf 1098987168514752562) (lf 11363716799950966136882)) (node (lf 14027448465) (lf 9150566945342316298294) (lf 14027448465) (lf 14027448465)) (node (lf 130307900154029) (lf 1157562554328760358) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 972878685320454294) (lf 3285391) (lf 107761669390350) (lf 972878685320454294)) (node (lf 1126004373065261226) (lf 9371756723147742019612) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 122609976631495) (lf 9150548944137946316878) (lf 122609976631495) (lf 122609976631495)) (node (lf 139104664330421) (lf 1107994370789785670) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1318945) (lf 878296495940796446) (lf 8560181045397803286550) (lf 1318945)) (node (lf 1548473) (lf 7822257243650597011486) (lf 1548473) (lf 1548473)) (node (lf 138003407790235) (lf 10805690382) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578857179) (lf 1044913188003184654) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1053937981860438154) (lf 7526983229984559317008) (lf 909834888009039910) (lf 1053937981860438154)) (node (lf 129207314784459) (lf 9372062976718496792620) (lf 129207314784459) (lf 129207314784459)) (node (lf 1810649) (lf 765700457405693974) (lf 1810649) (lf 1810649)) (node (lf 3514795) (lf 1062960571861532746) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 13355901063) (lf 3244315) (lf 137448483930126) (lf 13355901063)) (node (lf 25841409253391) (lf 5829873772398985314328) (lf 8560235097389424853030) (lf 25841409253391)) (node (lf 130305886871749) (lf 8043618184630142189620) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621361844068098120) (lf 747682203089248282) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 237593) (lf 3260747) (lf 127556637229126) (lf 237593)) (node (lf 855785096552431766) (lf 8043744270026546003992) (lf 1108000970208362578) (lf 855785096552431766)) (node (lf 133605361344659) (lf 8043735281518988918842) (lf 133605361344659) (lf 133605361344659)) (node (lf 139654084772046) (lf 13154656306) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 120407194820755) (lf 3449251) (lf 9224434964440348983310) (lf 120407194820755)) (node (lf 16980091061) (lf 8043681221830785957916) (lf 16980091061) (lf 16980091061)) (node (lf 5973401625) (lf 9372081014206750490710) (lf 5973401625) (lf 5973401625)) (node (lf 140204310421719) (lf 1157554860700041298) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100617059377319) (lf 954875284275494988) (lf 882798995788087322) (lf 100617059377319)) (node (lf 1630279) (lf 9372062969021915398174) (lf 1630279) (lf 1630279)) (node (lf 14832804045) (lf 13557309514) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672658288700) (lf 1107970179856252954) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 900812294652559497) (lf 3326247) (lf 13154598938) (lf 900812294652559497)) (node (lf 12819226767) (lf 6198817661073102192664) (lf 945863685296504874) (lf 12819226767)) (node (lf 100948774286038799349235726) (lf 8043744285419708792884) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742763) (lf 1098966830100152346) (lf 7315742763) (lf 7315742763))) (node (node (lf 1252030385236410391) (lf 3342675) (lf 129757942218856) (lf 1252030385236410391)) (node (lf 12416639145) (lf 7526983236581629083676) (lf 9224471026222716846154) (lf 12416639145)) (node (lf 134705007206597) (lf 9372062984415078187066) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175145169) (lf 141300533329990) (lf 16175145169) (lf 16175145169))) (node (node (lf 120957017759898) (lf 3359103) (lf 8707610882799672016918) (lf 120957017759898)) (node (lf 12819325103) (lf 9298140883638609985564) (lf 12819325103) (lf 12819325103)) (node (lf 16711884953) (lf 137449759055994) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955258445950812216) (lf 1126029660020228204) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15637749927) (lf 1135043458626453624) (lf 9002902905366661087258) (lf 15637749927)) (node (lf 1646665) (lf 9150512894450206359592) (lf 1646665) (lf 1646665)) (node (lf 14967070935) (lf 16778535034) (lf 14967070935) (lf 14967070935)) (node (lf 115457138711704186634616894) (lf 909820592344612906) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 113809185431691) (lf 3522863) (lf 134151559610406) (lf 113809185431691)) (node (lf 16174686381) (lf 7895981166252251250712) (lf 108864805060658) (lf 16174686381)) (node (lf 5436465229) (lf 9371846809433940754486) (lf 5436465229) (lf 5436465229)) (node (lf 68727060930637) (lf 1157540564095877158) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6715326495144419672198) (lf 3162467) (lf 693632411296284686) (lf 6715326495144419672198)) (node (lf 67623924949035) (lf 6715398554930970476572) (lf 67623924949035) (lf 67623924949035)) (node (lf 65426781003799) (lf 9372081006510169096264) (lf 65426781003799) (lf 65426781003799)) (node (lf 1675407239156768820) (lf 909835981346619425) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 86441664369572614550765582) (lf 954870333587488792) (lf 1098960780235522070) (lf 86441664369572614550765582)) (node (lf 499761) (lf 6862999530218191224862) (lf 499761) (lf 499761)) (node (lf 138003542139083) (lf 111061480046666) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732002875) (lf 15570370664) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 10994736881380318609451) (lf 5829873768000938803216) (lf 9002776811174164250662) (lf 10994736881380318609451)) (node (lf 8560262142083443769540) (lf 9371783753541599313964) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 761889) (lf 1062938032275816462) (lf 761889) (lf 761889)) (node (lf 2105599) (lf 111063828856906) (lf 2105599) (lf 2105599)))) (node (node (node (lf 7600842271574581174406) (lf 3440961) (lf 14093533234) (lf 7600842271574581174406)) (node (lf 1499191) (lf 9371765728147973521432) (lf 1062960569982206002) (lf 1499191)) (node (lf 16174948553) (lf 9372026953419035902006) (lf 16174948553) (lf 16174948553)) (node (lf 139104127393965) (lf 141300398899242) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 32437673631771) (lf 3457393) (lf 1125977980355887118) (lf 32437673631771)) (node (lf 1126004372998013082) (lf 7822239228152575868956) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 118211661586583) (lf 9372062995410194464846) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513849524) (lf 945866977925742625) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 270353) (lf 954870333990141982) (lf 9076707893861119770646) (lf 270353)) (node (lf 1515697) (lf 9150422816960100646942) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029609626) (lf 10805788698) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9372081034555501134010) (lf 693636815114158102) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 59926672416811) (lf 8043492064049366286352) (lf 1098986072358944806) (lf 59926672416811)) (node (lf 120410416439435) (lf 8043618181331607306286) (lf 120410416439435) (lf 120410416439435)) (node (lf 1777873) (lf 891801246972297238) (lf 1777873) (lf 1777873)) (node (lf 3375377) (lf 1126015364691345490) (lf 3375377) (lf 3375377)))))))
set_option maxRecDepth 524288 in
private def p40745 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17cc3ef93dca8330dd42f981728227045c089800ca82f17ac3df93c911a150560c18142a827060c2d18144a82324fc4a08930a81f060c18b833d071550361a2931aa81701540298a42a8131b1c309540784a6085aa02c39507c1500e44483a8825b14d4262412b825a001c0955401871a11cc2e093f527c218241f8853507391b0e3f2847f0d854ffe6ca8d9707154ff62f985f507154fee36582a2a7f30e542cf8428a7ef1f9436153f58b2e16641ce53f38d964e2a9f8c3f108b94fbe32986a0a7db29340288a64a7d721f41b552cd8c164b340f053e98c1a1c9a9f0c47327c218229f3c4a3094a1b3c2bf53e5871a0e6a9e5d3cb06d54f8e3628728a7c30f1c22e53df871e0ebc00653dd88ba194435053db863a05129ecc64d08594f5e16f826ca7ab1fe446e531b833e0a7a406d31b10194f4e3f9891ca7a317ac413893511a54f3e0c185a7028523663fb88d90bd522a62f588d10ff624fc9c44207861e081a42bc5ef08b9081e2c88665040e105c42b88db11514f36155870b06d64e249e5c87b2793250449f53c787e215ea9e2c92910194f0e0eb802107c54f0629d8750903f244440f53bf85c248c29dec5f707c94eee3248686a77318b43a953b794b21b5c52b53b58caa109a436c91f10d94ece3658612a763195c30940f3830a03ca0b6c18102d94ebe3248612a75b10ec1d353ab9cf639e41c553a98f961a82723ce451c8e0e2a9d3c33d05e94e96010800ca68f4d1c40653a391ee21329d0c64503c14e7e32281e2a5e34bc40f140f9830a03e29cec38d0c254e6e9a288b8a72301649c8888aa73319643095397871a0e4484653958ca6184a9c9c05910724e4648887fc8f870e4432c840a89b31f5c2da87c289a3136426885eaa71f1f14397538d8ca2184a9c5c64f0c250ed61c783b4a7131f5c3e15387926a209a9c2c7dd0d6a4e0e1b588ff12022202407c80f0fd620ec0cd538191724dfe488892aa6fb0e341e483b49187000400483bc917b250446147ed891a22f437187ed121523ce49388f2a5db087c97681e0a6f74c940cc537991c2182a9bbc83b26eb23dc4074c058fc22f446024c078fca1f843ef8c0f181a197c60353738aa64d323b4c60507120e1c048475d8fc21f7c3ae875f0eca1da469553178d9a4c5a3aec7e10fbe4dcc65a875d19814dce3b1875719654d7e9af83a6a6e3233c447536f843e07929acc00d001e075a428c7e50fc64d623f7c7ef10a14db6322936b87de4bc40f25369a5d20e9a9b0c7ef107d4c4e41f83ab113b1fbc44847e78c9e064c3f287e30fc21f7c2fd85f3113a1b2c3be877f262e1a7c39387290a820b442bd8433099a09fc226931304da4c844318ee70fce22241d553139d564d2c751530f89fe007c074489d8c9e1f943ef889d0d3d4c36987819c913b36440c9837507060a8432787e50fc21f7c1be843326261e0c3be82d105ea184436386cf0d4208640f3868326c24c347938e411df23cf42268f130aa218f41f7889d0fd221949b2c26b04de0642986c28b261a4c1a9b0d36505164c1c98d9360a6cb18042fd9365074e0efc9948ed8a6cb223c3f6883d267e06629b1c7e50fc618bc31883bf03620e9c0cc935f911e233c41e5313886636440c9837507060a842a0935f072215c41ff844d07e24c4c9b18f2726ca1f9c44483a726cf0efc1cc8ed8a6cb22dc24684ab073a3b629b1c64f0fca1f843ef828b26c21f9c431826d04d20b443bf86c70d4208640ce883d0fda223c1d584db04ea3c929b0c7e50fc620dc444819b07560e9c0d884db077e4d6c31b8f1aa627193c7738ef91c660a2c9b087e10fbe0b4416e877f1d061b1c0fd8ef504324c4c0ce87eb10754d86983886510d21fa43f6881f117a041c056848ca6bf193c2fd85f326bb4d5c2bd535b8fca1f8c30d861d18f54d6630d861d1a294d5e1c993558d9e184a9a9c09900194d46327934f8fca1f7c34f534d89b64d2e1d5848f269322249a3c929116d4d16488889ca687131463653238fca1f84991534187060df413e532b8fca1f84995533f8362063299ec4cd091d4cee355861ea673004400653378dae1b5499ac26b263e1232999c8cf11794cbe997860aa663182c246932f91ca4cb647b88baa657083c3415329898a0e6a993c3c90c5d4c4e3f187e110ce22ec134931309194c96305883712522382991c41f0d014c86247826d263f22f44678868a63b0a2c984531b9252218a98cc28b25fb182c97e826ca62f1f8c3ef838306ea1c9c3948501053d4c5624c800ca6271b6436d8c80a623066c987c8370fce218c136530d833a4b1c431530b84d2218c3f3883703354c261448e16a60f0a2c136530591ca182a981d2fd0c154b2e965889ca60309d497fc60b04d64bf647292fb91ee219a97cc02701254bde96781e2a5eb1914979c40d25dd33fe3848cfe98174bac1f74bd18fca1f846058bd0a5e3213c450c8cf11414bbe97583eca5db21243f3883703314bae96b889ca5d34b7444d52e78fc61f7c27e872698171f943f086630cca302a5e8cbd30cbe2f42972c01700194b8e007800ca5c3182c1d592df91c24b764948888a5b7182c96681e4a5b3244442552d78fd24b56471860aa5a71f9c41b819ca5a313fc25452cf8c164b3642592cb9222238a964c849258f24a441b52c58fca1f7c11886a0a58711ac127861b0d69) (ReplayFast.packedGroup 6 0x4b7c3054a178fc61f8430085fb0df61c0436484c28fd750d43f187df19e61f9467785fb07120e1c1c1837d0fd6185430b861919922eec50b8217031230d40a28b29258a339c0eb52c5806a028454a4ce78ca64b1264ac6050c020e1c1c1802d2785320e01081d6942f1f7c3f28cef286a1f8450b8cf4980f18141c48387006602525f1c7e50fc618c23f5cdad0fc61f9431887df0fd630d4a1a87e119ea1f946778189142f320c5f148e58fca1f8c0df86308fd736b4a1a87e30fbe33cc3f08cf50fca0e0c1ba826f0dae1fac79c86fb1d5e1b143188f3d037e22eea298e688fd71f8c3ef87e119ea09bc6d694350fca33bc3028389070e0e0c1be83750cc219745f1821728a21bec36286c90c6218bc0e981bf012a0a8450b85e102fe0944305826f0fc21f8c38084ab0fbe1f946778cf50cc22f8c1858cf30c0217cc47287eb117651341338c9503ce301ca0d8ce70916142c1e48ec8a89b12ac75a944d1d55514e150828b0bc151463f187df19e61f8467a86d71b715136384848a91bf237c30552cb8c164b2c1f5543b813613129acc7e50fc61f8437d860d0d0135b63fa88fe9ad314ac62c4c838cc236c263fc7e50fc618c401a862e98c7074c31b4c5f8e8622561e18921120222525ecc893123e23f25d6c01900192c1e1c3838326b129fe0db87f9108d283e0e9818c8bc31f943f185e10c5e1f7c3f28c7f0fc6320c2f08c5f0c2e36b23f9c09726711ac604b800c8bc31f7c3588c630fbe1f9463f87e1190a197c2f08db08d631f7c3f28c7f0fc6320c3588619175a178430285fb08620e543f94843809200323f9c7e10fbe32143f18c8318da1b542f087e518fe36c46dc86610e0206245ec46b18bc21f7c3f28c7f0fc2321430285fb0d62197c63188430fe62c1c21848438fbe1f8c641860107120e0c15d945128751fce3ef87e3190631b43f08c850daa1f9463f86b10cc22f643f98d671ada1c040c486308fe71f7c3f18c8318da148c3f08c850daa1f543a189210fea210c3f28c7f0d62197c631866117b2178430285fb141e10c41ee8f2f036e1c040c48bac8d6317843ef87e319061f9463f87e1190a1f546b48a0f0d6223f43f9891d28a229fc63686d50a461d0a53fc7df0fc6320c2f08d6928a21f9463f8a0f0d6223f43f98841289a14ac53f8035036e2eb2a28c2b905762eb401a8a7ea89b17846b48f2d07ba1f7c3f28c7f141e1ac447e87f3123a1f8c64187d50c0217ec3a186d309951ac63ef87e518fe1f543584a0f849e09445d68033141d2c1e2f087df0fca31fc3f08c85072a318c32f8d6907ba3cb22f0c6470fbe1f8c64187e50fc218042fd86810bc22c1c291852718da317c1ca84c2a8971554781534384a211bc35b4bfb86161e8a583c5e10fbe17ec1c4837d26862fec0a28b0697f72fec32d87df0fc6320c3f28c7f0fc232143ea860107120e0c2ca83110f463164499836305720aec3f88bad14fe23ec07d86b7006a11ac62f53438fbe1f8c64187e1190a18042fd86d30daa4d0a62cc3110b2a1d0c3d18c1b9236264e49a89328bc3306c3ef87e518fe264c5d6824f0fc6320c15c8bfb0cb61f5462c87430bc21adca22c8fd0fe621040db4c1b8fc21f7c3f18c83190a0e0c1be86d30dae09f460d543b81f629fa62cc7df0fca31fc12787e319060ae45fd89210fea210c0db49938fca1f8432386830fbe1f8c6418c8513260df41ba8c590c261b3c0c48c1b0dae50c4a22944aa863191c9954c598d92514a5fdc6470fbe1f8c64187e518fe1f8430c8bad289a2fec36494530d052feea2687df0fca31fc3f18c830c2e317c30c8bad0c2a191c3f08c8513261814300838707061a0c0c48c1b0dae2fec0eb83e32656008430981af28761b3c62c4bfb8fbe1f8c64187e1190a1f9463f8619175a191c341818918361b5ca26861718be00b499581bd1cda2feca188c59a88a3162a26c7df0fca31fc3f18c830c2e317c32387e1289a1a0c3409451072a1f843ef8c850fc6320c63686d51b7151463ef87e518fe1f8c6418619175a0624a2854558ff22072a28c7df0fc6320c3f08c8518361b5c76a544d8fca191c3f0868328a25132a29c7e30fc2062437d544d8c0217ec26187df0fc6320c3f28c7f0c322eb43f0944ca8a31f943f086470d021a0c3ef8c7f0fc6320c30b8c5f0c322eb4a27c395289b0624380544b85ee3162a24c103288f1d8472154459e8e3a5416f8eb0a88718041c4838301ee004407d54418bf60e241be8144a87f011c0064bfb8fbe264c736943d17f6026c0064bfb9cda1f7c1c38375008e010474a8de30482087c5fd543d86fa0dd43f382f8a8771f7c3f28c7f0fc232141be83750c1a1b3c17b81e70d062f643308f38a8631b3ca18543985be4c82a1bc041026150d63f287e10c8e1a029f4c7e50fc61f7c9f4869ea8674c940ce54318fc21f7c3be85750fcd227641f889d075150be1c383750042006c120542d85be3abaa15c289261950961c38375003a005c12048e389fe0ef2425c01f07791fa60f0884b0fd2238ca1254298136509e020800ca84b191430552cd83fa4b32a11c7e50fc2193434054218fbe17343044121868204840b9541f8c521d4a56dd41f060e0c0c56d541f95ae0c3c58c541d8fb614742d585eaa83714743ed82af06621c241b5874127a621fa1dec38f0779501623c9404a7bb)) (q (ReplayFast.packedGroup 6 0x18142fd8bca981f01142fd860517962fd63f287e10d052a2e2918a8b17ea30341fa83fb269d30363f287e118131fac3448bc097eb18142fd804d13d62f2e21687eb178351346d849eb8fca1f8432686828feb031c3f087df169227ac56e8adb04a219845e089390fea21541014bc18fc21f7c5a487d50bf617cc3d1879d0b0e1d542bf8b4097634e0c35b4a8b951607a49f74b9d818e1f8c3ef8cbf0c322ec25ccc10301fe2e625a2c6050bf6083ca30842d0fd62d149f188ba968b17ec1be83890286031c3f087df0cbe3604a398b4901fe3302572c38f0fca1f8c31883b907922b560c48a169517148c3f287e1070e0df402682170c961a041fa934e90fb1f7c43e8ae494bb0b8c0f1487d8fc21f7c6078c092892300a291c87d0a4650d46d8452386fa17ec1c48049008e0514302887d071e031c3f287e30fc21f7c30085f306ea10b4214949b0a464fe4323868314ba1bec36386c50c5e0eec2bc82f70a1e04ac0678dad1516185c6258b4701422ab2545c7df16422a2c0508c2a94bb1bbc1c786770c25148e2fd8605085a10a41be8389028a1b4c1c787e30fc21f7c30083830e02517c1cd818907960f2407d8ad50a46342c0518aac8a470e241c1860101f62d1406387e10fbe1f5454e8a5d155e148c15c861918b12d1606387df28f6028c5e04ad5818e1f8c3ef8b4728f62b52063c7e50fbe17ec1c4837d018e05145a24aab8c921e0a063c7df0fca031c04f8aaa943718042f983b90a19031e06380b528fd24ce60d873e8fe3003c3f8482780960032063c7e50fbe1f8469887e31a5e0e0c1be9481018d1fc6021800c818f031c3f88933104e1f843ef87e51a620c442ca87d50f3e1d543f087df0fca34c4188859502f60df41ba813b01fa0be4a488d90937b0e1c1c1837d06ea4ffa43ec65b0c0a17ec1c3837d008e012410b842d289a1faa063c7df0fca05ec3f18d2f102a031c555852b057603b2063c60107120e0c07b87df0fc61f94697860507120e1c0638a1b012a528401780312915031e3ef87e30fca34bc6848d1917ea31246be887d0572031c5e5487d8fbe1f945fa8c491a12346443e817b0fc21f7c3f28d3106221f5448d8d7d06d6234c063944307120e0c30080fb01061f7c3f187e51a5e14744de87d506fa00ec5ce800d293e09f4369873e973b1f7c3f187e51a5e14743f08d310b2a05ec3ea86050be632ec5ce85b7066e17ac606846908c61fac67e8dc500da0fd41e5845c99771f943ef85f3071203342f08329066232ec60680690241031e1c483830c0203eca2187df0fc61f94697851d11a620043f08d310b2a05ec4de87d5006a336423685eb283a02242db8d25009e2e74063941902460032684c7df0fca21f43f08d31062205ec3f18d2f0faa033c0688b9d0bc20abc199836b0fbe1f945fa8c490fc634bc3008389070603ec6848d7d143600bca50948b8c6e36b26bec7e50fbe0934124948b179534263f287df006200d450d824d17952fd641787df0fca05ec3f18d2f0c0a0e241c380a115562fd42ea851d1a3251fc06780d1173a1784199815f009e024450d87df0fca1f8c6978bf50a4e336428e8d1901422aac15a887d0fc234c4188817b0faa35f406780d1173a1784199836b049a2f2c01a8d4297eb1f7c3f287e31a5e028455582b50fc234c436b826f123620040bd89bd0faa18041c483830e7e1d0c05780fb288603dc684949f001a528450d94a317ea022aa51c7e50fbe11a423687eb19b20e546e24bf58fca1f7c1c38375049a09241228bcb17ea303401a81e919b211b4a358085009e0902a50c02f00622ee2a4fc7df0fc61f9469780cb0192346438485e0a88f0404a23549d89fa0a8a9f1c7e30fbe4f8aa4dc7e30fc212eca4cc6c90df1525e06b800c90ff0dac076887f102f247c40b549581a60032a49c87f06d552461708cbaa7df1f943ef93eea91f1f943ef860527ba1a92a46c7e50fc618baa45c18917e952263f287df070e0dd40d08241290f194c34f5485902e247c401548380a6351a437c94110dd520636986d704fa3122a3fc3890706180407b53d1a7a204ea6e2c7e50fbe18142fd8389070e0df421483f9008a01241fa8d250122050ca0c8cfd14362d145ce805302023712a3ec8db10353b2676c84db1d912eb60228bac9c271f943ef823d0d412fee36b8bfa99df3ac4736838306ea384c14f8ceea8bf1f943f187e10df218343414bb98fca1f7c5dc861728bd2ee63f287df17723362a3dc6191acd51e641688d0a8ef17ac40b891f11a951d63fa8804905b250441654738fca1f843ef8ba10cbe2e72a38c71328df218c487c929121d51b617092fca8d706f40c754698fc61f843ef86c50e4e1ca437d84cd04fe09bca33c48b263e09a2a32ce0f1d5e0e0c1ba82a31e7a0a342f054638c0217cc2879457261151863f187df07060dd414f82a10d8a142439354578fca1f8c3ef9456a8a33bc478f84db1e7951363f287e10fbe5134a288d3091773abc79e838306ea22eaa2fc61d17952ee630c8bb8a8bb2ab43848aa2a8b7337ca2cc6171acd515ea29865f1a5e1c2468c54538fc61f843ef8d330e12347aa28c66317f151363f287df28994c2675a93091ce1513632f866517e9506e23786b4a7870a7439652c5803a0032679c3dd073133be14485e099931fe44044bbb80220a7a1d1c3a31653) (q (ReplayFast.packedGroup 6 0x20642f584e301d91fde063846f04a205ec41444d18fc21f7c3f18d330e7a2abc29583cb293605ec36980c70faa18042f98f1b0e86028c48e89231a1a247c46d839511aa206c67a80ed08ce164c05a84d10a1a347a39ec3cb293605ec36987e10fbe1f8c69980c70faa00c401a8a1d179e094423786191e363bac3fb873d1053247448f880301151fde3f087df0c0217cc38184db0a16347a291c46b0c2e149c62f443f854620a464243f38fca1f8c30285f308ba0ebc31741eb887e148c1c786b103d50c3e27f80e083d717ec30281eb0fee30341c7830f0bc20e0c1ba887d05461b1430987e30fbe1c9c3f086f9072a286c1f98647085922b61c783cb07311fde0f587e50fc2526c43e8c08861f07ac13f93e3061e526c43e87eb289a1fdc43ec6050bf610a4218864b17e91fde3f287e10d125192187c27f27c60e241c1860101ee0df42fd814503d61b4c06387e30fbe17cc287830f105222b433087f7168e21f459c48ad8fc61f7c5fb8beb10fb1c2443e47f784fe4f8c30085f30a1e1b4c0f5837d0bf60e240a2838301ee0c3c414843f01fa1fda414c7e10fbe514c43e8d1e8fef05f43ea859506221fda187c0c70fc61f843ef87d514c228f45568aaf15462a2c1878595055e198428e89330f4507ae3ef838907060e3c291843f06fa0e1c0f58601001a025c07b85fb028a22b445d8a3d02f61f845578595062203f410b865b0da61f543fbc7a312761fdc414813a915b10fc291838f03d6003404d80970fc61f841c183751bf6381c56e837d070e37ec10b86010be609fc9f1850f263a37d40d6818926b222b450b48bb81d60df41c381eb071e148c21f800d012e026c2fd8389028a085c32d86d3018e1f8c3f087df0faa18042f98ad50bc24f8c05d850f1a3e347459c88bb014218646218189178d2b563f187e10c0217ec1c1837505461b1437d86f9031212ac2618ad51aca51a46aa4add8bc20a8c362946909561be24f5c8db105122ee15d8d688ff71b1430941eb887e148c1c787e50fc6181430085fb0be60e241c1820f03d651842f093e31176003404b809b0ff603dc984850f0fd610c4456818915162b5431889ea95ab0f2c01e49eb93d602ec6a54a8b8fc61f7ca2e49eb818e1f8c3ef8d1d28f62f1a456c38f0fc61f84380839507751fee04b809b28c507ae291843f041e0e3c3f187e10ff61fac0068097013622b436286fb0c2606240f581aa915b031c3f087df0c0217cc1c4838306ea143ca3280f70546197c2f094531a3e2abc43ec0bb1c2d1fee107838f0fc61f8430286010bf617cc1c18375086210b4a4d8659001a184c04b86c50a1e0a8c1dd944f035910fe1be8375087e0be421f838f06fa0dd436387fb10fa0bd23fdc6c7071e0df41ba8c0d0ff60bd243ec6050bf61fec4f5939908591fee0f68612887f148c21f887d0c1a07e410787fa90672a2c5a08b1b020a2b3a3fdc523087e20cc3fd887d0c1a22b430285fb085a11343e14a8b97322e0c0808cb4915b17ec1be83890286031c3f287e10fbe1fac3408a8b1b62197c4568d809517031c3f087df16922d0458d87610cbe3d0243ec43f0bf61814542864d0cb210b43f58bc10bf6181421f8a850cb2193421687eb0fc61f8437d88330ff6148c1c780c70fbe07ac0c4800d035621f45a29461013a17849f180d51176515c32f8d811e922a2c6954a85871e184a456cd2b0206330243ec5f307120dd443e8171168920ce3f087df0d8e195c3bf47fb8bf617cc291857d0d920e3c3f187e1106510fe2fd8523071e1f8c3f085f3087e1fec2be86c910674c5437c47fb887e17ec291838f0fc61f843ef85f30d8e1dfc32a86f9262a15ea21fc43f0fc21f7c3638780887f17ec1be838902861f7c41987f5196a10fca0c8b830202360221fc7df0fea32d42fd837d0712050c41985230c0217cc1c18375087e390c3fd8e370a9e38e443e80f702e237b45428b83016e02e42f0949d19591fee1c787e30fc218142fd844f080a102c306864b07721be42a4c395086110fe02787df0fc233041888595196a1b4c1cf80c70faa17cc1c4837502022e0c0b8887d15163cac3cf85510a9224c478c87fb089e22b464d8461087d2a2e2a98da690fb0e3c04c86c925a11fd65aa87f505c20b8c73d48338fc21f7c5a48b4116361d845aa87f59d3a0b7475b45238da61f7c2fd8389070e0df41ba852302862a2c02280430fea085c17a8c0f155620cc5728c4b10fa01a456a8b4116362b3c0828b5495ab0df41c3821706ea0bd46078aab0fbe2fc465a8b8315ba0404a4d8e3b15aa2e72625c7e50fbe312610c86a490670df4021837505ea01146078aab009e1f843ef806b00da21f44198b49159e2d0458d8761020a390a555c7e10fbe2aaa607c7e10fbe17ec2f9857f0af61924367877e90670df41ba82f50cb61f843ef883315562fc2419c17b0fc21f7c3ea8cc1196a2e0c2ca83110f4616c419b8101127a05743fcc7f910652fc63ef8b9916ab389c72182df1c512b763ef8cb51706040471b8e390a9e390a3faca8b008a010c2fd837d0712148c0a186d3071e1f943f187e10fbe18142f98375181e183437c8c1b0d12192421493f90afe0beca4d83b900be01ac036887d0fea2b746d08d8d1b02369c0ed855119692b763f087df17f22d545f8944717bd1fd63ef8add0fea076c58d4c1b808a) (ReplayFast.packedGroup 6 0x5063ef87e1005a34343f18d3303d6201c797402d908e050406b8023009e07ac3f087df0fc634cc4e080c70c0a18042fd86170c32337c5e783e3072a00b4019824b19ea003450e846702fe0224404888711ba131424a84991a3e34ac2c2941c8283035c01187e10fbe1f8c69980c70712181430085fb06fa01040a18b49103a185c30c8cdf179e0f8c01a8aaf014602846868c4d072a062460640d7818e1f843ef87e31a66050466f86170046006c0f589c10c0217ec40e839b001a50ec06387e10fbe1f8c6998cdf0c2e008c00d89c107060df41ba8155103650f417c8e630cae08bc1dd8613035e035c9fd481b82aa38ec40e8ead00461f843ef8cc105c23cd43f386571cc61cf611781fa82ab38ec75687e10fbe0df41ba881a8283008c00d87e10fbe27041c3837d06ea0f2c0a0800d0082010c02282f519821fd40aa8217183505566078aaa828307ac3f087df071218042fd838306fa050404b809b01ee09f42628155155d05060f587e10fbe0e2430085fb07060df407d81410e79207675680230fc21f7c1be83750082010c40e481b9d1a0bd440d484783d63cbc3f087df07060df413e8ead04ea313240ec2f51c763a3440dc2dd1981020e3f287e3264d00a66f18ddb0e66379a011c7e10fbe0e243028387103600a40f58d4300460f2c40e8db880471f843ef8d43018e020c01187e31a66337c01d861703a636b240ec7e10fbe1f8c69981eb0c0217ec2658d0d100f0e0c1be86d902ad201636692e6805307ac3f087df071218042fd838306fa00a407d81450e7b2abc5a480a102af09f462641559a1a04e60548c4c80531f843ef87e31a66031c01486170c32337c5e7824b006a00cc5578a1d02fa0aec295846f0116201c404880511b6221c480888311ba206407687e10fbe17cc1ba8389016a05d45d087d50bf60df46bc814502aa055c5a4836b027217aa014c0290fbe1f8439e81d3179d1cf60d88be2805300a412580c70fc21f7c3ea83890c0a0e1c39e86b508de206e0488a1c8e7b00a412587e10fbe1f8c69988ff120a240444388470e7a2abc01a8bcf05730ae40db473d9032248469d8eeb0fc21f7c3f18d330faa18042f982bb0a561d04076870309ca02d439e424b818e1f843ef824f04a22f3c0198a1c80531f843ef87e31a66031c3ea8cdf08d6149c0148aaf0786225c46d89030d6a4b0c1288bcf005e2872014c029018e1f843ef8cdf08d61f8c6998527016a05f415d80ed103a221c44c83c280531f843ef8cdf071217cc1ba8175174251fc5578029112a382a014c7e50fc6318a011c7e10fbe1f8c69980c70faa0e2430085f306ea092c66f846b0c2e149c40d8015002205d45d0887d1dd6382c44a8aaf004600a450e8bcf04a20ae435a88ff1202248448e8740912b1f843ef87e31a66149c063861708d61f5430085f3057602e468f85130e0622543a0491d8e06139439e481b903621f6125948c90371f7c3f080c70fc634cca2d824b8fca181443e8433075e092c45d93dc849721f41d780c70fbe1f841258a1d08de09440bf87e31a661f541c486010be60dd4008802d005605d45e78aaf1742186415c852b0d6a23fc480892110321d040768703103522ee10c87e50fc6181430083e30c6206846ae93631a9d21f63ef87e510fa22eca43942491771f7c3f286a490fb1f843ef8d0110fa092c50e83890be60dd40ba9483174121f606384610fbe1f841258a1d04a205fc3f18d330faa0e242f98375002200b40ba8bcf1742186402986b51053022448184d191b6201a125c3890c0a0e1c97c408784a211bc04341eb818e1f7c3f0824b09a2287412887d50fc634cc3699443155e0aec0f586150a561d0c48e891f11fa506a268c3890c0a0e1c04a800f0121092e0f587e30fca092c268882910fa301c318487d83a600da414c1eb18fe092a40dc0b90e7b144c68f424b8fc21f7c3f18d3307120e0c30080fb155e14ac15d86d303d618543ea87431246236c40d817d049602d407645239a1a028c0a28b48849713443f087df0fc634cc36983890706180407d8aaf057607ac30a87d50a561d0c48e891f11fa1cf41e48be30a460eb468080c708c2285c0f586150fc21f7c3ea818917f2092c35a45238fbe1f841c483830c0203ec55787e30a451cf626887e10fbe0e241c1860101f62abc30283e129361cf23fbc7e30fbe1c9a39ec6010be614343f187df0a4710fc271c6c50e4d10fe3f087df07060dd421f44d18fc607ac3f2862e83d70e242fd837d028a1f843ef87e31a66031c0f584d109c6337c64a947b179d13463f087df0fc634cc0f59443155e0aec5a486d3018e1f5400a84d10a46337a268c6050c0213441ef44e38fbe1f84a218aaf0fc634cc15d86d3018e1f5429141eb89c61814300873d03d60f7a39ec7df0fc2138c3f18d33018e337c30b8eca89c71f7c3f08b4902f61b4c3f18d33018e1f542718cdf08d6185c293873d0a460f0c1b182b90576224c5e78aaf123e00bc401808b14391cf606387e10fbe1f8ca2c8d3289c71f7c3f08b490c0a180426881eb07c513463f087df0fc634cc26882b905762f3c01a8aae89a30f2ca4d86d30fc21f7c3f18d33018e1f5430085f30e7a2abc29584d10c322f3c0198a1d04a211bc3fb873f0e06142c68f84e319ea0e540518d0c89c705ec2c9808b10122014443890111ba)))) (q (q (ReplayFast.packedGroup 6 0x12c3f38b6f00220e4499c80cb006d2dbe6b28d4d18c635d25b5c7e30fbe1ca4393827f099a2f3a5a3c6050fbe1f94329869f0be61a8411b845d0866339c3f187e10c020e0c1ba82a10286395c7388e63168e2dac36786c70a16397c6778e6d269a1ccc2a08d1518e2346c3c181e70d062f9c3308b8296d7389472587e30fc21f7c1be837505f239dc17093731cbe1b247368733197e315465e870b0eb232a424e8cb0968f0e4430941438fbe1f9432986a104321f9c0a18ef91dfa3a8c62b8e328287339c3ef87e50ca61a7c21986a1043208dc5b586050be61174a1e87e70722050c7a48c4b1a660e9c1df936711fe1da46b8875d00222c16684803a8287339c3ef87e50ca61a843f3823706ea0e0c1508389283217ec1be8d3b028650f43f387e30fc22d1c2f0870518aa2dbc6408b050eb603fc7214b47a87a1f8c3ef828b0e161c247148b47197e03fc5cf4d338ca6339c69988889a771f7c3f286530d42086434f843319ce2f3c1d5828b11123adc699c92911c2182c31d932b17052daea1e87e7175234cc69d8ef91dfa3a8c71982e116d534ee1ba838305422ea42f0943d0fce1f8c3f08c4b16d61c142728c810eb63872699cd331b9a395c6fa8e25075605249c84d33979e37547198e0102924e4c0ce4d0d833220f441f88cf10f2223c4748d0d1a623bf46558ef09a6313941d54d0d9c1e32ac70e4cff8eba182a5dbcbb71771318e2a9848e98a3318c73b4b6b86ea0e0c15087e30c0217cc5d485130bc231443828c5494172dac0298a0a99f700540064ccd8fc61f7c6668cff0bc13336382870b18d1332e009800c955f4cfc5578f3c941b2dbc0298a0c970f1ccc3884a15970e014c50a4bb58fca2ed4666861d0c32332a666c7e50fc633ec30d8ccc976f34345db4d2f899a09fc3964d258ae6102a68fc6050bf64cac2184d1d8fc21f7c2b8877c9a330eac388888d122723dc4894d13995639a2496c8f7125934363858ba299f315dc3f34c5b98b633e2685c72d04fe4c325dac7e50fc62ed25e1cbc31d312e9e3f287e3174d34260d8937a99a33bf46688f4899df33bc7384d01a67e2abca284cfda672075a67bc37d06ea1f9c17d4cf5a59e4dba677ce5709b6397a5e1ce8b09b63a0a5dbc7e317862eda66fc3ab25ba212266ec78b0045336672b828f1c01334626d8f2a978b39dc1478e1c97871f8c5e1885117892ede5e18cd10c322eda667cccf289638e2667c5530a9e38da63cc5fb0be615fc04d857896ab2d545a487e10bc22d543ad8c7899831f943f080c71a461d6c6574cbb8a82123a656c75f0c1532ae31d860a99374d7c0ce4bc78fc21f7c5e38b49195a1d646554c958c8215541f74bc78fc21f7c5e38ca4990b1db4495d2d7125531be7518efd28da38ca632cee71dfa38cc5fcc55317f1318e75b82891c39312e7a48e711d6a312c7204c578516312e170930c9837306c62b8ef89837312c60d4c5f843250ca62ec2192619316e632870719ed31663f287e31a2a1c1c6374c579dce137c7004c4b89b613947034bc38fca2f0a624c43318912ea65d48df526120a347254b998fca1f8c3f08b9898373c9c26e8e16979b4dc41d54bc3978621446674bb98fc61f7c0638bb9179a186c66e4c0f8eda4e042474c09812e4b923b2c27f25f91d7e3af87650045301e26d8bf9a65e123a5fbc92928052e8e3f287e317464d6c62d861918b92fd632192da97534c24145828f1bf52e8e3f287e317522eac30b8ba2977f4c940cd4ba798de2e9c30c8c70977b1d6c3ac936a976b2ef45df861717692f363f187df17722f325f8c4e5051a31925f7c01702c202025f1c43307dd2f3e989819c978b185c5e24bcb85163aaa5e4cf451e4e526c76c4bc79a221d6c6894bc1851650ca5d0c8e90c152e7626683aa973334b45e4861d19ad2e0e7348f3d05163aba5aac7e10bc2314c3ac8c5696931d9c3b08022968b4b343414b418c8a4b2a59cc75917b92c6e6c085551b812b963408add881a4b2a56acbdb0eb62fba557c63b26f52ab6029805516b52aae2aa8a8b8c824bba530c60b143b4b7c1d348138fae204c4a0893f0f811bae375861294371f74127861b0d6d285e30185f727b5270612e809092674b240ef491d864a1ed247fc47127e1227623c85990c111ad63ee86b4912b1204048487d848e1aca423c6f70b421eca414c7e105921bcc3a741458306051240ec1e7280d206e12e821690130c443d0480781a20b0406b47f78bda17c421645238a5e171c23986088933191c353443f802e01da125c17908be015c0f5c5eb28f2057a0abc1050ec2099c8d941558fb2163436d87a281af14cc07b40238fc21f7ca208023169100b6365877e8047008c0f587e10fbe18042fd838306fa132c68680af02ad008e011804f0fc21f7c06387e50fc61f541c486050bf60e1c1be802d0c2a035c0208043008a050c5a4817b02aa025450e825108de092c32d88292685092e30285fb070e0df410b8bca82ab0f7463140d7804607ac3f087df13820e0c1be80d7001a003c00c801704fa33bc62682751aa9050644e819a81af00b43f087df071218042fd838306fa035c1ee80fb155e148c0f586010bf6131424d849501321fdc21f40d7a91a00b60f587e10fbe1f8c69980c70c0a18041c1837d01ae00b468681410c2e186466f8bcf07c600d455780a902ad) (q (ReplayFast.packedGroup 6 0x3d207bc18501ed10161c8840488130e442044cf98c964c8a3dbc7e10f6d1d4e3f187528ea31f8c3a8474f8fc61d3a3a6c7e30e991d2e3f1874a82df06040b74173830205ca3e9c7df0fa51ed63f087b48f671f843d947b18fc21ec2679c38d19e5201e0c288068f87012c3e14cef80b23a0a420c91f10813376136886703c533363c48784997b1aa421986a2910b0dac2f593d5110931be389848f0f7215046374cad8aa20fba4a0c3bf074d24fe3dc85410a8e1e1c3e082d1127e078c4a0820110f721ec1b54cab86d6221c4424ca984da0794433d3a310cd326e22d8c7f80360ef263bc1db033931be32787830f1219a4632c6a90d41316e04b8161286d315e32086430c7649325f7c04117dd312e023812697971b2430946b1808e1ac25d5cf1309b63c0a5b5c54107dd1cf6021873c96ab13749704a1d81320a8a474c5411815238666687e30fbe316a45dd2e907dd223e00e80e89113037c39180e0907f1f9c179802d8fc21f7c016414380860202065c63103a6353a02ccce700b24c5c0a180ca8ffb1f843ef85770d961df2065c6050fbe1f94329869f0be61a8411b845d0096339c1c88059019620dc04b8b548ebb4b7443141438196339c02c8837012e18143ef87e50ca61a7c2f986a1046e1174025839102864ce46ae41438ca618143ef87e50d3e17cc350823708ba032c45d8dc10fbe1f94329869f08661a8410c8059046e050c49488e1116e218c41f87fd0c1601643ef87e50ca61a8411b869f0fc617cc31d875f0eba150447f94231e3e09b4697848e8ffb1f943f085f30ffa1a0430588ff0eb920fe02c87df0fca194c34f84330d4208640a1892911c2218c3f187e105a2079c34187fd107e066441e88cf111e0eac2668d0a907f06c40c5826f04d520de3f187df0c0217cc1c18375053e143439647fd99563aba0a1c7e30fbe222441b83ab1a5e067202cc0cb0c0a1f7c3f286530d3e17cc350823708ba012c1c8843319ce1f8c0a18dcd1cae20fc5b5809b0ae618bc30983bf074e222c48887fd00b21b3c4748e7680b308640f38131028e0162474c7e50fc618bc47483bf14392dae67381431cae1f7c3f286530d4208dc06586050d3e17cc22e839108661f8472f8cef075622244948863116e123c245854109562dac179878296d7392c3f187e11cee2d24135826f0e022abe3688612907f1f7c3f286530d4208dc67381431cae39c406586050d3e17cc22e804b08661f847318e4b107e026c2b98b6b155e39dc367877c96d70e446988df516ab4ce46a74aaf911224a447088e903ce33fa474c7e50fc21a0c689483f9ce2395c3f087df0c0217cc2858e5f19de0eac444892910c622dc247848b0a8220fc13582d116921e0c73b483f89561f8c3f0826f0e0239b439983898db6346a0a1c0cb0c0a1f7c3f286530d3e17cc350823708ba086421988bb02864d8c1c441438ca618143ef87e50d3e17cc350823708ba032c45d821902860e2677c8efd1d460a2c0ce883f106e21e449488e910c632b4983414386fa17ec1c486050fbe1f94329869f0be61a8411b845d0096032c45d81430ae6026c0f38145025d0e2630287df0fca194c34f85f30d4208dc22e804b0722032c45d81430ae6026c30986c919ce0dd41c182a1043210cc3f0868307123adc7a48f351e8e0a2c3998c9b26b62daa1c4c6530fca1f8434187df0d4208646738389155e0dd41c182a10fc61f845aa85e10e0a31dc3ac8c8096d71f8c1c38383175633f46864b5597060a2c3858cdd1d6122ee3f087df05e633e43c141438196339c3ef87e50ca61a7c21986a10432050c04b85f3046e181422e804b07222dac45d838916aa2f2c99c8d709797136c5e54b558fbe1f9432986a103ce339c1ba83830542181434f85f3046e11741c8821908662d5464d88ff077e0e647644b6b9e92334469d48bb8ca61f943f086830fbe1a8410c8d0107131f7c3f286530d42086434f8433179e34cc1d541439752306c5e740cb8c0a1f7c3f286530d3e17cc350823708ba012c1c882190866339c3f187e10bf60df41ba80cb02864c5c3fd88bb1c96389472f8e6d16d61b2c17c8e770afa0e225b5c7e30fbe0e0c1ba87290e4e0a7c06e949691771f8c3f085fb0be61f9ca1e857d26c63bf47518e331dea3b9c1c4c2e10aa632c499b8cb28287032c1c487df0fca194c35082372832181434f85f308ba012c1c882190866339c3f1860107060dd415081431b9a395c712862f077e0e9c44589110ffa01640a48df51176003404c850b01ce31fc07d48bb802222ea5a3c2e12601032e30287df0fca194c34f85f30d4208dc22e804b19ce1f8c3f08b47262e032c7258e5f16d61b2c39487270efa1dfc13f84cd173f15045b7c2d126412dae98b8e4b1cbe389473183910fc61f8430286010bf617cc1be837505f239dc2be82e10aa610246608cb11966185c99b8c891cda0f7c1ca86c50df1032e6738b47262e1f8c3ef85fb0be61f9ca1e857d01963bf43ae8c651a5e31ba065c7df0fca194c350823719ce2d1c98b86050d3e17cc22e821908661f8c5b586c501961334396827f19360efc02583910be617ec3f3857d0812347c1c885fb0c024ca2065c7df0fca194c34f84330d4208645a386050be608dc22e8ce7262e1da43f18601179e0eac13f8889111e1cb449488cf0a1a22dc41e81990362) (ReplayFast.packedGroup 6 0x237c46e860b266622849bc88e709b6137c6b48cff0aa244846bc91909ad3136c6b491910aa235f26b4c4df0c9e0e3c6bc8df31bd924fe21b860b266635a45fd848b127e12c48cc493f8c164ccc21b8d6917f64de4473890f0916123c2a385431bde46442558e231c3e193c98292fb25aa23ac96c88a125ba1b1c6fa83eb086a37ec49f87310e721cec37c86fd0bd61e24137866d04d208041438caa927f1d54388870d050e0a0c49f4dfb8d5a07fc3354df587d234ec8c74def8956388c70f864f0eaa0e3ca0491990e6612b4388870d231e0a1c1cd87c1077e252499d88d89ad3193c46f88dd25aa4b6430588a110464de447384db099e137c26b8def071e35e4a049121228215443998d6907d937be8c88e550aa20b741f683ef02120794208824b866e092a6bcc4cd0c9e0e3c00f940907760ef41df843307de0fac2a884871aea4662494c8d9129110de21b8d79125237bc8f3860b26664de496e848b09560ea41df93e523c937ce3998d689bdf35e421b89290c9e182c99988a126f2243c473838f281237bc1f5843323de1ccc6f383bf077200547d24def881a122c255839d23c937b6a0491ee92534c1497d92d511d6182c99988a126f2243c47392dd0eaa122c24784ab0a82151c2a18ded1c0e0fac4948733095a1c44386828d050e1f5c3e091371bde252421a88d89253182c450937925ba4ccc247848b0956239c48792d511d64c1497d85411bda381c1f584330a86151c3278e29086a24a48a0828d1bf524a698292fb25aa4b643638dc50c164ccc247854125aa23ac9bc890f05a20b4c16b89290f0a1e1c14682830f121ee46f98def1be938a689b920d051a1b1c13682d11251381e20683e9073a47d469891349bdb12ac327838f281237b41f584331bf60a348a087331bce44d4700c3bf073537ee327826d0e260b443dc87830d3e1e2435486669bdb10341ce913523fe0a345c34437886e41426c0cbef18b6086416881e4886f193c6bc930525f64b5496c860b26664de496e8d811bda10dc6e24dcb995612b42f54dc790b6220221bc60b11420fac999848f0a82237c46e92d511d64de448782d105a60b5c62d84370e661c4438682670f721b7c3c48782886f123c2a185470a8210dc21d84351b96371c87886c71bf510de24785430a8e150472a8e51241a43ac36384371bf71e143c389290f121ee41418df58cce1c343568739110937b624783e9075641526c0c60b2666122c255864f11424de448788e7071e007ca048d8107d610cc1dc83bf1bce1ccc82f4de78e1a378e30f87b90d521a7a6c0c40d073a414a6bcc4df09b6237c46e860b11424de44738d8123ce35e48994dd58e6612c43704d81a60a4bec96a92d91b02371613581e31b7309bc6c8c1fd0321360632784df09b6237c46e860b11424de448788e705a2364489b838f281245043998d811ad3103489a839d073212ac1df8d689b23136c46f88dd0c1622849bc88e71af241526c0ccff0a82121c36e86e10f12099c3c187b90e1d35f61f6848d081a12ac1ce91f49af3193c266838f003e50241de83bb08660efc1f783eb090e417c6bac7331ad31b7432f861e9acb10cc1f54d4da666122a6a1d32f17f530260208c089a770e94699c3eb077e34be20683989a4b182c9998d1f8962122a406c0b1014e09a440680c29a2b0f2c00a803898b321ac4514be38a822f8a5fdc551091d2f0e21d83aa926b1acc6b688d492531c4c24787b90a821e1a493c3352799247e15f940c92230e4c9f34909a8164fb241bd317106d241e02c8e7e9203012469248f780b22f0a43ec7dd10f923d662c80c690131f6440448db8fb62fea467c7e3283d233615f931a910f1f8c9dc47438fb61d0a3a0c7db0e8104ee0bd813a8f7f1f5c3df47c18fae1f023dec7d70f7902160bf80848e7f1f6c39f479d8fb21e72045c17f01151abe3ee86ae8d6f1f7435b40ed82fa03b23cfc7d90f3d1e8e3ec87a28f371f643cd47a18fb21e82359c7dd0d6521de443887690bf221c42f4859910e2162415c887105522ce46d88cc912f236c459487991b6225a418c8db106121ae43c886a904b21e44124823919e208a408c8cf102122c648088b0914f2404453485b9202216a42ac90110a9231e48f88c69183247c4604893923e224a438c91f10e1232e49a88ca914b24d44524873926a21ca476c8f71211208647b8820901723dc40548eb922223d2473c92911d92376493890691af249c475460b91ce182a2f5c8dd0bd5235646b85ea91a723542f548d191a617aa441c8d10bd50dae441836a910322041b5415982f205620adc17902b505760bc815c811305fc044415f82f2057a41fc657107d1ff632a87fc943711ac50d48ff8b8223fa423c7e1108d344e3f193c0923b1f8448e49c1830e270244ac1871129035e0c280d6903b0c5440e415586160552043c17f010d34363ee934291c7007c4714d0b871a4fd2680c535280904860c08120812b061c04a408f830e023a049c18701250e661c683988123061c048413f830604fa09ec1830279101e1c8840682eb06040ba4171830205c21cec38d073912961c984a489470e4c25144a18726128267fc64507d933f63ee92c2872f0e341cb43bb871e0eea1dbc38f076d0ee61c783b8894f0e4c25344a9872612a2201c3910805102e1c8840a81f7061407d40f5830a))) (q (ReplayFast.packedGroup 6 0x193c7218d75202d51ee903864f23ea0e342338c0923ce51ec9065473a8e647d2a40c1d128ff09e40c7547ba5a244daa3cc47d138151ce2068cf31f51519675f884f10d237b2968c4df25a1518e1df84cd07754f169e288a2a8c31334389545f871e0032a2ec73318c9516e36783932715516610c81e4a8af11249d143198f0e1df418c87b6a8a70c7c3db544f85861d3aa26c449079a0ee2a25c3bd077610cc1df83eb0cc6187aa24c43b1a6531960d581af036209fc632544783c63ab6433826a855312842668eac854b0aa41b782a49a6734cc1d3544385ba4c1a72bd2c71cae0672a20c2d12631395e10c8e56a87b0a3497e543b899a0ea2a1ac4bb27c9395610c8e54a86712dc1ce5423859a1d3aa0fc40d073907560ea874ea83b11fc29a83de8acf156c2b38608a83712dc2534d2f87920ee496a84331a5d50661e48398a81b23cc46f4d2fa68a34baa05d1f9043e4412a02c4bb0739500e36784a89bf737ec24753fb8c9e50225e6c43b17994fe60e3829303594fd613782689ca300843998e50a7e30fbc9cd848ca7db0dc41bf822b03860a8c0d453e78c9e119a9f1ccbb0f014f761ee93e4a7b71f2422e53d5895612329e6c28f01894f163f781e0a7830f2c9f253b9857622129d1c3c507711e0e1e483b88f031e0c30687808ac713cc62d85630c1134be69783eaa73f11c41cc5393851e067263bc28b18ed4e46418836aa7071a9c29787c90a1d4e069bc860b25aa243c99992d911d631bc168939e98ef4de497e92c718ed395e96e890f1cae0eaa48acd4d12294dbe9e98944a2cb087c0ce4be3a36a44048b28c5b17c62fba9b1c443116223529afc3c907754d665948e8326874f9425592eaa6772ca41d45337875647d2961d2c30c154cae9f283990a5a167c30452c391424ccc1f5840d25860e5a994c7870f0a04bc3ef81830b521822991c3bf09564f9298ec7110c3a066a98dc21f03c14c5e20683e9073a12ac2445309877e4a36961839a9d7f4ccc450855119fe38de246873b881a12ac1ce473983fa4cfc97c45479c6e4b5496c860b266622849bc890f11ce4b743278ebf1cce08640f085470c9e4c243998e67047a08ec79a87390e764a32984c7111aca4b3e13f81b103594a369468bc322111cee0fe9229032209ec9ff473983fa0f9c9674547a5aa4b643279379121e399c10c81e503c2182c45088e71ca21f6c39987390e76151c49f90948a8f24fc10081ff03fa06340d892f907da0fac2a3854308660ee41df8623210a36cc35582d711094be6206866307320efc3114db98aa246d26b4c4db0c9e4c1497d88df11ba4b5447592d90c1622849bc88e7237e1ccc6ba83ed07d6121c21986e11b7235a26bac40d073a0e6425583bf1ae946fe8df8ded24ed3afe97c84db11be237475f92e926114c560de818aa6134a34399925f09624c22974c4db0c9e237c46e92d511d64b6430588a126f2239c97483ed07d6121c2198d6903fa0644851826f26271ccc370530984ea1b82974c40d073a0e6425583bf1aea428a7eed17724993afe327922908ce3cd475f8ebb25d23f7297cc4cd0c9e237c46e860b11424de4473893f07760ef41df843307de0fac2438d751c864252975cd4d0c154ba6a3581bd04f606ac0d6834507154b9e1cc839d077e4b8625592df87524b5e9a4848aa5a30a346f752cfa5a24b0e255848a9deb4b5498292d925f637b271bcef5259e38da945c2bf054538de77a864f07ce4de43058e3725ba243c99981fd1cce122c11e84ab25a24b0c1d5928aa5874b0c94552d1871a0e741cd818d08f206f41f185f708594b3e26d909ea58710ec883517785d645da926c6c70c9e1e1c3c287cb0f520e2a914c2790376063a8f7c43325953bd677a893f1a4a43028f6c2690152122a8ccc27504d145de178838aa1df1dbc3094f458f921a7a48dc91b13261e7a79ac22b1e5f06e40d54f278dc223744304f1b90d609a277cc34702e93bd626683bb21220f2c7af4ec9887634c2756d3e51d070efc1d446ad8d5a221273bc26f0df9359638686210f721aa43318d650d3d399e0d781ab04fe1c4c3dc86a70d42399623a8e4a9caf10cc3898e558f721a9a728c71104fe06b40d886250c420efc3318d650771392e13193f698cb1c3c31087b918c9390e23383cb1ec538ee01083bc9c6f4de430592d5121e4ccc96c88eb03c60784168821918de38a613f81ae9c47136c26f91769c3f2fec1f784cd08660ef2703c55107720eec21984cd07de4e6c5fd4e018aa22fec6fdd39b19fd37d611e81aa997b07841f5866b043232f26f9c3230f6d37be258827528cd1e9e36387a70f0935a60f0866b04321aa43514d4385ba3372233c38d281110de82d843708ce35a46a191969bdb0b746e24d699ad247b26c0c7331afb4de448787109ad34cbc2458d6925d633fc2a083eb08664de496a9305278a239c48792d925f635f4905843b21de360489f828d04d2379e05480c29afb12ac327838f127e48a43998de71c0247f26b4c40d26f2182c96e93330916123c25583e9096248a449f920b074a0efc1cb91fc927f193c1c7940888cf193c7328e67099a136c26784df09ae482c89f838f003e50241de83bb245210cc1df873326f2182c47388a10c4a187c1f783eb08ce093c2a18934886f416c21b893f0c164ccc6b48bfb231935e618a82169ad3) (q (ReplayFast.packedGroup 6 0x87473391f8843b087441d443583fe087421a92d525b207840fe818d037e074c7d6443583fe087421a8437213a182c9b892d5268a512446f88dd26f2243c47381fd031a196c69d81b10c9e119c27381bd216a4be41f584330d4608f47ba44e783fa06340d8921f2446517439983eb1aca0e843124437a5aa237c46e9379121e239c9a281fd031a24fc2738255086e42d485c8e510e661334a2544399b4e36941c54437a8ba342221ac21d0fd10b5e327823b27510806399862483ff087465e8563043a10dc20784db073e193c96a860b260a4b649b8933325f607840f281fd03fe08040c681bf03a607440e69337086610e421a934f05a2136c5fd819104de38c47d2848b05ae09a4141848f0a86393c7268dcb23fd38c632786c728120024005848f0a821e1c92687c90c0e180c9948e209c5b0a2c0cb4e23851609a26dcc7330dbd158e2b18d69843a32f269dd0e504c60e64697c47b27ed342696c934503c20fac0fe843303220ee416283cb03ad32f6684883ba59a06322b1c65b03b210dc65e856320a606fc0c7818d0636501a2b1c64f08ce20ec0df8563035932f64629053107734bc82a4563831e063415e8547863609f221bc65b0a8e10da10ec563043a20ea63bc53901ed20ee10c883a98df09bc0c74be38516510c16e886319ba4b1c0fe933f033520ee41d907f11d74c1497d9379258e0b4e145819b03620b4a41dc8c520b1147696a860b268a4dc4a2444cf83a6063a208c9131075103e26d935885a74fd40c7421d8432158c462864f0a3a182c9bc93712666243c10e82d309b62fec5e1840f1aea395c1d58c77077e0a3c21986a70f721c34398863503a6469487b8bef1f09103e305933309b62fec8c7860b26e2136c5e19379121e193c10c83ab08661a9c3dc871321d22fbc8f2828d22690b4e28e8563043a4b549a2860b26660864169840f1d3e1044820855117f60fb426784d71c4510466dc83ee881f2314a3990eb19fe51ec2a8919085a7087410c88c5043e47d210ec60b26664dc496a88eb268a4b643278219071a087426d8d3b08664c5c3518cbd03fa0634315928c843b182c75f864f08ce4b5496c934511d64c1497d9379121e4ccc40893710432231482a821d043e086c5f18e311c5a469c8df828b25fa09a416881db05a609c46378cbd06d6133c26b8411081e23625f1c38d17c6390c604843307d610341ce8cf30956122c26f8f8897c735a487c910f051637ba2b1c51d0ac62f8c8474e67837a3f82632c6a90c452f8e5f1838d0a3a158c10c92d526f24c1496c88e7121e4bec63292d5260a4bec96c8e67260a4bec822944320fd319632794091d06319439991c71bda4a12741d1c31bda4a0a733d1931bda47aa5f1c51d0ac6193c10c865b26f2243c84e8be309ca399c82c828f1cad34ce0fe818c97c74de448788e70c164dc496a9345043242d45f19059043e34cc219901517de40ba5f1c64f071a3194a0487332171158e2b1865b0a8e10dc10f82190c164ccc7418be31d522fec81f4ea9a5aa4d1426d84cf09ae41042a883ed07de388e208840f1d723af49b14be38c1620449b8804117c63a7c1d58c77086602045f781471c46455274fcbe318ee497a5f1c0fd25aa4d1426f84db17c6510492f4e838ac6196c2a38437043e086474190f718ef0a2c63b93809d07087c26d91008ac7196c2a38563086d38067008bfb081a22dc1cc92dd1d05390e1c68041181202040a38e232056136c98483a89c47137c9e64d7589b60ea26b4c4db2021158e1c6864f0432196c1f385631ad210cc35190e507360e642cf847b085935a63058ebf26664b549a283eb081a0e742558d750916193c1c6940909b635a48de4d758c9e0e34a048c0909164ba471145638432196c1f3856307321034a4145638c9e439435186a108e64f6a28ec51d0ac634bc10c930525f635d410f8703220a498c9c19443237135d646291f88ac7158c28e48cb88ea0ee22b1c219118a34bc829821f118a0e3c32786131a5e414ca26860b26f24ccc487864f0e06232c1de86a7269e0ee4266852f0f721f243bc8bfb0a1e1c4c1458e9f21ee158c8d248cb88b6403a462c1bf03551476721851c917b4f2c3e0451d8432196c381864f127e139c0c9821f0a3a5234a05451d91be23749bc88e70cb6521c206839921ca1a8c22d911b1aea4472273c93f26f2243c473864f253a24fc98292fb11be23749bc890f11ce4b549a292d90c9e0e7c32d87550e06521c2068411081e0e6487286a30d4210cc3dc87cb07de51740d581af1cce06ec13f85ab05461c3c05a87db0a3a139c46288bd1196220c2ab8ded1d5151769118d75243d4a768fc929b28ba4a72871c2c503ad390e32d8547086e087c10c8e430cb61c0c871948b291b193c22d83b9077a1a8c353852f0d8611fc3e483e504c609942878037019e01faa45d0e11c3f154496a860b268a4ccc70f50e3927e193ca43865b081a0e6487286a308b6182c9bc88df1d7e239c46e90e2a1cb1b0c131825f0319438e8718d7521c9390e10f8e4304321c0c80793838c9e116c5f783b927060ef2721c21f0432193c72194878cb64b5496c934511d60fac65e843303fa0ee4351818d04c61b0aa41c64f043e4b5496c934511d632f480681db2631390e206839d0956182c9bc88df2666239c46e848b099a0ef422d840d0732) (ReplayFast.packedGroup 6 0x2aa60bd830d27a128663ea8179067622a24ddc7e50fc217ec3aa85f30af2348c2c28ccf01fa031c2d787e31a5a1f543008ed90f761c1c3828c7d1a2e143c05a80d101b62aa45cd817d02b61fe42f540298fc21f8c3f289bf1a5a26ec1df8c790c7632fc01486130d92237c4798667081a0e643b4ced90e663b52014c60d0ca61f843f289bf0eaa0df41ba802905ee32e2014c7e10fca26fc4dd86130eaa185463c83bf17321f8c6968cbf0c7617ec2f9837516924de446f8d2311ce23cc2bf86670cd210340fe8ea7281a00541dd83b9262e13fc22d869b0df205d43b48c0500522e6c0288a18a81b07f420683bf0c2a0e1c1c181d700421ce41dc8e7f0d36076c6024ea7877e2e6475387391ab13a9e7538f25801e1fa2753c7e10fc61f9469680c7070e0dd4a478241033e31f43838dbc9b2f523c22e9488997f1f843f28755077e1f8c3ef86cd0e4e32fc65c8b491a464c5c9f289bc997f201402c947a98f326fc1df8ae50fca1f84784864118f22e640d88cbf1a462d2465c875506fa0dd46cb82f6997f1f843f187e5137e31e469680c70eaa2b942fd85f30af232fc79e87330e0a3ce468b86c9262e1be265fc5fb0be615e41df8ae50fc61f7c3668727262e4f947674c7995ca3c2432089bf018e1d6c3ac8c911d2231e430e8d9698f301645728f090c821d543f287e30bf617cc1c183751a4232dc5d0857918f215fc092886b100a3cf4757883b1c1e339c00f84ff054203a2648c75b0c821f943ef9329174210cc3f79458937f3a9c1df861b137e3c945728c911d2232fc206940c9a530efc572940c997f190430588a117421fbca4e4c918c2e19843c5865f197e1d6c3ac94970eaa0df41ba82f70eaa2b943f186050bf617cc6488d29084e526c2bc4cbf8eaa2b9430285fb0be60df41ba87eb084e525ca4d82f70af232faa4bd3691d293c96792865f0c82194c8f7934e9e4b19046cbcae527de339c10c937b1cd126fe75386410c2e186c3aa83bf15ca1f8c3f086050bf617cc4df8d9703fa525c3318cf1084e4f94255949f0af2349c2a78ba1260a4b543f788ed268a527436e8e8b1e4a194c30986ef0321527e25586050bf62b943f087e319e2109c320949b1742237c96a88dd0fde4d1436e949d1d2a4fbc673821926f639b2a4ec6410fca1f7c1f58cff08662d24a2cd4590d49525e5728db0a81b0e647674d9795ca36c43208d970cdb50343364d97881a0e646cb53698c822e8496a87ef268a4da4624c7e50fbe078462483eea92310cc352548d91ba237a753cec315ca3c241df86050bf63a9c32f948d085a1faa753cae51e1218ec30b8755077e1f8c3f085fb0be62e8498288df10d623b447993e509561b74787949b0af2349c5a48399081a19b40fe819104de09ac753548d95ca3c2431d87590f163c3ca4d8f03260a4cb49ea93e4a9170b7c0f2536b8c8a1f843ef877d0efe1504168936aa90f4cb4246543187261b3430954278032509a98bc5fb0be612442bc52cd9e5651a475b4e7b8fc61f8436286f909563a2ca348e7a95cb50c45724c6f97522e8a572cc6f15ca4c5c6c64ae598de2b9496653c58c8a4f12966d2cd04321f943f094311d3a191496a92d903c207f4344840d259610cc3f287df25394c5e96682190c8a4c5a67cc6cf07264eba637ccf91b412d160d88c6e95cb2b9432192cd04321f943f0864716894f169e283eaa9071ccc78753dfa7be4d3a572d43115c934a63f187e11a4e1d6c6584cbf8fc61f7c6948b49197d51ee1be837505ed2b963f287df0c8e1a7c2198cf91d0e19043f287e115c951ce3648cd58c8e184a669c7e10fbe322466a875b19a52eae5d58ee2a6b34d643595463a5ae0eaa3fec7e50fbe0e1c1ba824108aa1a7a016c37d06ea00b43fe82f499f333e46cb470d8e661c3268ec6cf1a3951763f287df089a1a7aa25c92d1099510600a83baa8731934309542981a605c265accb5265232caa05c01b0fd14fd64c988d0a7034e0438953db85be4bf29e6c54f28714f2ea318624a753153c24753838e1e4e064899304a6d32d240f148f9a60609a2391c72326d121f602382f303f51e5613e818e848f091c43e88f9120624149e48cab11b21e543e0536987060dd41515365a6f2239c3125363a6d20faa9accd6d128d4d562a0933785a21e0297cc1bd25f1105e4528416a6531d6460553178fca1f843248b44a6131924a0452f9802606aa974c2df19b92c1e0018019160d4b363f287df0c8e1a8294ec6470d3d4a363258406a50b0b0c3a852838002024404782610079471e18b9414a387165c2bf51bf808a00328dec321042d447601081aea2370d2c0b9510f806a0b2c07d51018a6a14b41da50eb878e4f927c4c6cf0aea026c2534f858e66188275fc08100f23af612b80949d731cc43884e29843238a2754c3e50be2143a3b2c21903b61d9274fc75d04d13a0e0df88c51ccf06b40c782bd1caf0d141514e51831a063c0fe826f288d382e2f783e29c13382c704838a9c9f14cc07d4e4d93264faa65ec21f1979390e13792fe8ecb1d940d74e31a5aa4b640f181fd260a4bec9b24dcb899a12ac2524da78aea026ca014d6983fa4cfa6b2c18b1a130de41bf827c83ff516c0ff483b851a09b23f4c3932851158e327935489cf0c4c13e443782e2020221ac31b04a60e2a10ec1bd031907fe6b4843503fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4c77189bb00b23a1c5728f090c7e3b8c3f187e10c0a17ec1d481e503c22eac3ad86632936109c6784a61818e187c4ddc70507511ac63f287df10a1188608b84331dc600a43f287df0c421ac4428c60d0d3d1ac63f187df28761c9a310c0591d0e2b94784863f1651045e014811687471c141d1411780b23a1c5728f090c7e2984771402995ca1f943ef86050be60efc08b802900b226ec32786a10d3e0864219845d1c26019c03986211e123a1c72d863f160a3582310cae50fc618042f9838306ea1ac436786cb0c42142ca2882a1170631c2358d36b273a241a310c63d00b218042f9838707060df41ba86cf0d964de45a1850b258e23dc9d58e991c8e214471640298d6200a431088051e922b947a0811707060dd46028bf311c60a9c5e28bec980b0efc01083b917e700a435883bf08662b947a08f190c7a4b2c20683991db920fe01083ba8c4300a43588f2b15ca3d0478c863d022e0efc96a9379260a4b649a288e7265a20fc13f8bf318a2008488e81ad0772086467381b108663a7431083eb0cc607825f9c01f0776133424584ab27ca3b7241fceb7260a4cb45d0886b26f2243c134883f1c3a007c1dd84cd0a121c447a4483f84de1f8c3f0883f1e8e1c0437d84ab0d8a122c26f8f48907f09d475b46b1877e1f943ef864f0d421ac4a1783bb099a4d3c2198219176a20fc5f98e871d1618f41df92c31cfd2fce31f8b4315523c0a358cb9b0d962ed441f838f022e0efc1c1837519ce0a845f68ba9003e1ac43f38e251cbe396c31e8e0697db2b943f287e30fc218142fd8c8118f6197c2168c60976b1b3c5cdc38f2715286630a8669176920fe1df8ae51e1220fc01083b90866339c7488a19173308645a1c6450fc21f7c5d0860b0fde22840f2935507dd2cde1468d7c95531f843ef8ba1260a1fbc99681e526aa123a50ccae51e1220fc01083bf19ce3a4432283bb099a1f843ef81af04fe3abc50c8f1f25fa4c14168932d27c528661c18375100a13fc151483f871e045c1df8ae50fc61f843ef838306ea39a43f3882d2762195c41f82f3008e1b1c367887d1d5e3cf45c182a10f0207e479c8f1f04324d6c6408ba30a8238b40c4883d18324ccc36d848c905b1f943ef864f105a1a7a4dfc33b0f8120b63f287df070e0dd422d864f04821a82244c7030f7d045e24485410fc21f7c08b89bb0d9620b2333c0130ccd26ee01483bf15ca18142fd8edd137310b41cc4769a9364b3208bc617018e00a41df8ae50ed23d0476e8f49022e4f94399870509564c147a3932d2936122c79547698912150430b80c700521f943f087df0f020b444dc860d0c221b1c3b4811713763c4c9b3869f081a47ba4ddc7330e0e4bf475849b98fc212242a087df105b193c3be4667837a00f2244c02915ca12247848f410ed2199c02c838f2761199e1df8ae50fca1f7c74886450cce182c45083ef08660ee4a1786a48ed32b9436386cb1e721ccc79e466795ca016474892f51a51122630b8029077e0e1c1c1837d06ea045c24488df11e6199c206839927fd19a61c383830cd112260148117077e1224206866507321da476187bb9742182c3f788a118911da60148edd120e0e3c73f93b10d8e1b2c3b441178c7a18fc78c8e8700b2339c1c78e5b276220fc363811689134bbc2444669877200546414527a93609f2244c0291e32185c1df8ae50c0a17ec293842727ca12ac2448f0f29364c14a438f02891312ac3f187df0da61ccc36b8f130d961c9c26686691e064cbc24446698fca0e0c1be849104fa3112293c3bf07323b0a08bd4831e2500a61df8ae50fca1f8c3f086050bf617cc3aa89bf018e31e431d80290eb21e2c08b85270cd2109c67485790f764bbca4c8f0e8f771f9430285fb15ca109c2f98ce90af2031c3f187df092e4c5c3938ce50e0a4bbc7894669a7ca1eec3349305265a12aca4d882d099a12249778f02905b031c3f287e30fbe343c38284e3091a2f223ddc7550bf617cc2bc949b0cd34bbc787452795ca1f943f186050bf610b4676411798f200a43c589bf018e1d643ad8755077e1f943f1840d0cca045c6908cb717e60e642fd85f30af21f8c3f289b906fa0dd4293861303da0bda293c6c91da9045e0148c790cca26fc06387590eaa1f942fd85f306fa0dd408b80fd0afe33045f682fb03ce4fba08bc3bf137e10340148c79073218ec06381170b72031c9948ec2822f31e41df840d00520e647158d390a4e11943c887d511a2045c9c38755137e31e406380290eb21e443c986690f1617ec2f98579018e1f943f187e10fbe3b5436486f902764c5c3938b370e0a3b62334c7e502762cea08bcc7900521e4429387d508ca220c41688d9081a1e2c4df80c70eb21d541df87e50c0217ec2f98669022e15e46608399021e3b645c987bb0e0a056c68780b50a1d045e014840d137e031c3ac83bf0fca18042f9838306ea0e4c04d89bb022e043c08d8b930676056c1cc80b51db21c1c3828c751a1e0a9c9d285129377103463c80290f1626fc06387590eb61d541df87e50fc61f8466083991db21c14653849d262e1be476a46699246252406387030e7e0d549c4402998f218ec4df80c70eaa0efc3f287e30fc21f542fd85f31a5a149c01485791a462d242d78ccf11be32e407e88f30cce19a420684650b0a0e644dd870315522d0c0878a191735) (ReplayFast.packedGroup 6 0xe1c1c18375003e005400d81750126075c03983af0762065c6a3838306ea064c62882a70a4e17845d3452787060dd40c982a70a4e17866a5828f1ae1149e3f287e30a4e319c5d2861918d1149e2f087e3141a1c1474c82478ca64d3a0cbc38306ea064c62882a70be605d43f1838706fa376c7048f3111c20a3c2f08a0b0e0a2832039c0151ace064c00f807318a20ecc1c38383002a075c00d80050fca1f7c1ba819717461c8c30986a50ca609020cbc7e50fc61f7c13f88510e5101ce1c38383032600540eb801f00c236841ba82a718de2b941c3838306fa0dd47468f2d1c123cc431e828f180901c67318bb71ce101860ec838706fa2b9410b806100e20084039818c81f318c4039c1a1291d01c60ec8061070e0dd412087e50fbe0e0c0c68c6103b201841c383750482523a030c0611b42191400280010fca1f8c3ef86010be6006400d8017001e06340d88b0700e218bc1df80730a261434366872904fe2812039cc511ae24cec1c1837518a20a9c47a8ae50fc23bc466c866118e501c600b801b003213346288c1b0c0a003c30087e50fc60014000818d160e18bc1f0949b26820642030cda10c8a001400087e50fc61814300838306fa06340c881b118be006400d8017001e2c1c31783e100c20864039806f03c24d3c424860d258e01c426693e90a4d01c6300838301f21f8c3ef85f300e21ca42898b5117d62f9c52f8bd7016e1c1c70b407184fe065c6a740618c0a317c007801b0c021f943f1800500020634583862f07c20efc1c1801701f2045c00c81b103221f7c5de86a10d4a1834327807100c2091c394872704fe1334502cd4f0fab05046ae42478c0217cc1c1837d06ea144c15382470a4f149c60d42478fca1f8c3f087df0faa2d445028beb17d22f9c5f28a5f17ae05e419d85bd08de094429582bb270a02dc12387931c392ef66d087df17aa1f845e9864515ca1f9435086a50c9e10cc9e28bbd17a23d0262fc18d03b21f943ef83870706317c010942f18c300540eb83f30d49317e6d0864503b21f943f187df0c0a17cc1c3838306fa0dd408b845d291e4d3c10c8241034250940d2860d03c218c470487291092376c7758f3125ba3b225cdc6cb173521f632b887c98a31f8c3ef838306ea0a7c3964c4985be33d2622c5090541308602393de980b1f943ef865318be1a825f9ccb301fe2cfa495c78b12561daa5f6c2df19512f8616f92da978f13fc2544bc58cc62b525d9c04303ed2eae2a8848c97334f4c4694b39804206b2582c75515ca1f841c3837d06ea1024024804b05f6085c56a8b49167126ee024857308111eee5bc8b670176291a358c04b03f1188602581fa89c7198c3308c92884f1e644424117884e1ac408b80590052138c2198d9d0c7a4d8c3f287df1b1a18846e0864f17321a82310cd8d0c7a1882271c63d00b21f943ef86a50d3e086432784e31b823634310d37926d2239c39c44e38c7a01646c68dc125aa4bbc96c8b4903c9109e08b86b109c600a476a86050bf62b9421386010c2a0f7c02c8621137639fc31e87e10fbe4b543dd92d90a82078c1688b490f023b724ddc7e50fc22c12310c7e50fc61f846618cc7198a26ec36b861917c2188461046b195ca138c79c811700b23a4432280291d5e2e84358886b099a01645728e910fc61f843ef827504d209ac13f82d105be0b743968f411c7a51442ba87808d6301645728e910c8a4cec77844e3822e016457286b11de23a445d5949b17662f1457287e30fbe13342719450978b2b94a4d8f1f0fc61f84973840d072a37ec37c854f0d8e3d025d9cae50d622eaca4d811700b23a4432293e509562b947578ae51e3e51a430594511a992eae5728ecf0d63016401486b11cfe33bc02c87e30fc2526c7458bab17661be447b92e09767016473d4bab80b218042fd85f306fa0dd436286c70a1623dc74e857905ee2f1a3b4c8e726f11ac6014861515ca1f943f086050c0217ec35887692936109c1ef89bb160b198c3328cd693771f943f08cc30cc2331a3b4c7e30fc200a408b86b113761be4255863d0fbe1da439384cd16522c14a3483a91dcd2c161d48ea28ed3045c35889bb0fc61f843b486f894c3136c9754769937612ac31e80590fca1f7c2fd85f306fa0dd43b484330d4a4d3c10c864f0af20bdc96a860b25b24d1499981e514c22d24a4e8663198129867958cd109151da63f287df14c2193c3b4936a94c317cc300850b0c7a01643f287e106fa0dd417b92d525964d14331866507de345c65c8b4919a126ee31e87e50fc21f7c30085f30c1a1b1436386c90a164b5496c93450d3e1a84219821925960fbc0f286630cca2d246688d168d63045c31e87e50fbe1ac430692d525b207843b4c2190d411ac608b86b10726526c309864f26d23b72358c7e30fc21be425581170c7a00a43f287df25aa4de49b492d9268a4b740f081e31892086416885410d4a1e042198efd074a3b743b48cd08c4306245d94117805201647438ae51e1218fc08b84330c423c4c9bc930511ce23b49a7864f1e321ac4787878b0e661b7c5a286248fd706c40c746b180523b8c3108f1315ca3c2402c8e870c7e4de496e88e7022e10cc35887e50fbe1a94530934f0c9e3c6410c92d525b21f8c3f085fb0be61be44dd80230cbe19843f581df1d860e541688b49293615e466949bb8432)) (q (ReplayFast.packedGroup 6 0x3a2c9a5805906ea20140118e990d9a3a2c306802928ba33bc3f287df0d421ff426684dd00e237e2011c029100a18349a7805906ea51746778dc1018e2d24219870300463a2c47b934a80472014306802928ba0dd4677934f00b2077c6e080c70ebe2d2421987e30fc21b2474a87f50f164de42b9802325ba349c38283aa86eb031c6e082df0ebe00a4402860d00b21f943ef86a10ffa086496a92d903c207f410e8d5483bf3704063805915ca50b474840c79b82126c31d805906fa0dd496a92d905ee370424d863b070e031c01488050c1a1f943ef86a104324d3ca2e87e119721d6465783f1191e19940ef89b9120d126e402860d0fca1f7c350821900b23704572849a870f201430680590fca1f7c35082191b822b941c3849b97ea3a421c3c029100a183402c87e50fbe1a843fe838703fa126c10e8d58893700a4402860d00b21f943ef86a10ffa23949a7945d0722181430085fb031a08740c881a107c60e649f283f50dde003424d84c4870f016457287e1070e0df41ba88f5042e0bdc5ee48f591ea370431d8029100a18343f287df0d420864a2e875913724b5496c81df120d26e601488050c1a01643f287df0d421ff4472945d1b82181430085fb13720e641ce8b0507c6125c0de818f0dde13124dcc029100a18349a7845528ba01646e08ae50fc20e1c1be837511fe085c17b8ad491eb01643ef8ae5070e0df41ba80230cc2085c17b8bde91c3523436f488b8a821f0a428c4ab266120de5f98b96905b040458c480580521f9e1c8938c8fab35a40ef47239802300c3ac8bfe8cd34ccc48545e185be4bfa02cc0290cb2517402c44e389624cc21f9c5bd0676505a1d9cab9017228a21d7c27f099a37ba1c1c6cf2761020e36593b080e74f243e0402980e60e3c57286050c0217ec216802901064ec436386cf098a0e744de41ff964a2e2407f8c8c805300a40414061813615d40944029805201cc0308da11b1a045c5cd8dbc822f18f40ff40f995662d4c0818b4e8107020c6e0402995ca020c7a0807300522ed478f402995ca020c7a08073005224fc79c402995ca03e479e80831e8201cc0308da10052133426f83bd0776383c21983bf022e2394796873319ce3a443228b4326f2086447381ab0362189208bc06100e613341dd8ae501063d0473487e7012e20b43278c2080532b9475780f900522e0c6f7402995ca03e479e80611b42239479680290e66045c9bc864519ce3a4208bc8e7121e1894967871081f3020c5728f41173601ca041c07301f2020c4de40f99b4219040398ae501f2045c40283831d22339c9f78e6904324de45c192d2870701cc08b8805090a0e0c5e4838301f2045c6d08641075e3a54a4d8e7e875f01cc1c78ce727de194c10c86130d9239b45e08eb0870703e40398117100a36b40148da10c821e2c1c18e990e664de498288e711da18945a28db887071e2c08b8dad1b4219040148073100a36843f287df07060dd467386530d3e10cc15083af2596103476c88ad1ae10ebe01187e30fc21ccc6408cdb0e160eb468d41179b4219041d78117070e0e0c1be837508710ebe6d0838707060df41ba854f087103e66d080f91692190496a92d903c603e457286050bf610b41c381d906fa085c60681d906fa2b9430285fb085a2d243aa83750eb20bdc57287e50fc232e42718db081f326f407c875500e601846d08641075e4b549a283ef08660ef498b941e822f3684039806125aa182c9a2933307de10cc99e83bc81f307646d08ae5070e0df41d7840d042e0ecc16880f9022e303207cc64101f10ece1c383af081a07641be8ae5042e1f846608c0d178a045a1d7ca8b1b41045e6d08ae5285a190496a8c9126fe1daa07cd2d501974dfc96c81e30cca1daa039c1171b5a01cc3f287e30fbe18c40d880f90432032c219869f0c724dea123c2e303c903e63f287df2922032e06580f91b81032e6d0807301f2091c06587e50fc618bc1df83af0bf617cc2bf83b31116191402c8cf70fc21f7c1f982e30aaa32d21f9c3a71c650ece6d080f9048e032c3f287e30c5e0efc1d78645268a2c6c1f743af80b22b946778e911d3a389c1d3863d0aaa22ea123c073032601643f287df0c0a17cc1c3837508ba09043524197860e221207cc0f90c0a17cc22e935081f301cc3f380cb022e36b2065c073032601843f287e30c0a1804318862f03a606c41df83e1071a30243f4883718362ea43ea4073822e01cc73180cb022e3b2a065c05915ca0e1c1be80cb042e0872065cae50c0a18042fd83e3137101ce47287e30fca032a038c7e30fbe4f0a030c7e50fc60e1c1c1837d06ea0184039807100b2045c7238e8d003203e2038c07300c20e1c1c1837d06ea008400f8e4700e231441d9824680e301cc010801b1b9a18141c38015012617cc1ba801f02ea1f943f18383054e39c403883b3076218bc3348e63005228645dc8ba30e0e2852038c07300420e0c1ba801f054e01841be83871c8e1f943f181970c6201c41d78246832f00841c1801b002a1f943ef838703ae0fcc2f040738fca1f8c3ef80730c6218bc0cb801b075e1786a4486a4832f1f943f180730c5e0efc31881b10326018402c8cef032e005c6fc8527106e3a62293c4e5051e05020cbc7e30fca01cc31886050be6365a039c06100e6016408b8e8c80e7064c03086050be6) (q (ReplayFast.packedGroup 6 0x396e12e80949c8312f425f80c69c7b107c2044e0f8ca6383a71cc3bb08e60ef2719c9c108ee120c3524e2b8d9619243c34e27881211c42054e258c921b1c3d287849c3b16642164e178796510270ac5d10fa5384e2cc93e508f231ea63ac391013624042b9860d0951306e0018126846708cc112807087ff193460d43198caa0c621fec3fd07e20ffc63a4e0f846e07ea50ac4710d9e10d43679403142a129a704c4b527c9381e328840a9bf31ff42e084089beb1b1c9d84ddb803601e26e6c3c90c6531161c0818106e6061400f80df188a03826e0c7c50d3d36f60c0818504fe0a240718dc29b6308c43514dad802a0ef26d0c0df01c6007c2854d9d802e01e26cbc4db09ba38526c6c4dd051237ba6b8c4dd05124c826b4c1870302006c22780789acf0efc01c430f8302061404c830e9ac31e2c3364d5d99fe1914978415d8b7a0cec0ae4d5986221e7a6aac187030a06c401f8d409a9f10cc03c4d4d858206b2033c47700cd352e16282bd035901fe306831b063e1a1a03ec07d000201fa62dc04102c2316c04b8d47824e34e62ce81449a5b0f4c00a83b89a5300dc01e84811381349e15e818e9a4700f401b852f0902031a690c25108de1ad228ac2bb0a5603b4a4280888a2314542f785109a3b0e341c786070c060f7a68dc52f0a15345e1c6838f0be217bc1ef4d0f857e09540cf81d699ef17440ba4cf58aa61232678c5350a5a0eea677c215042601c244ec89d0779211e18f884699db0114227840687370e3c1d68c790732167c1cd4ce9877a1a8c352864f1009232e36188cb27ed339e0108bdf077a14bc1f24ce5803237d266dc65108aa101a66cc01d052e06ba66bc4dd0915334e0de8013118a063c10e8cd1835a0d1415e80228ccf004c33382c7031d199e01b88950ccd333e1f283ba998f0d3c2e88172998b166c3da4cc388f24ef42184cb9841232e2660c1f903f60834104822d00e107a60df8001031a07a44624cbf837e0b240c74cb9841a06fc0f381a9067a063c15e8070996f11d434a81f70412083c9fb4cb5841e1a12033c25700ce0242653c659069a0d0c3104c938a7614dc1cd4c918cb20d1419e8620991f1e043c386c70f6d300e025865917d606440c681f90626300a646c5cd19070d243e94c818096196463a842e98fb1a7c353825927ed31ee2df80c70a5e14b41cd4c7986ea171c1cd852d018d31d61ce8409073214d42e0859708e6031a639c659085e1f0c638c3b9077a2e9e2df8ba698df11f404a4c69841e1a1a633c5cb223531863c586e298bf153c9f84c51a7ea1e7a610c54f0919306e0008c0183f207dc0c6819117d60c4c6004c0d83a600540c6803b289a116c4e04c058ca607da601c6590d6207dc600c33f04aa01c25fac5a702892fae0c882c503192fa60e7818c97cf1234334931297cb073c0c74bdf80420ee25eec1bd17a92f5e00c823d035d2f560c68bd38636063a5e8c50901c92f260df818c885f012c203442b885e17e42154bc5805e03ea5e0c7290e5e14c43a941c5802607140d348ef91de18925a9c53d221d1cf6021822f0032194c5a9873c977b0c8c0384bb98ae2500a5dbc1fb062a07da5dac23103ed2ece32981f89753194c3534ba78a5e0df25d2c3ef2736123a5a8c02116a12e8e94287170c252e6e10882e903f12e262cc842896a306ac5a881fa970710741e380c696a706ac5a8c1f7067a0afc58d4b4f83f62c6c0fb40db868e036c5a4c5cb02e92d0e2e785d10d4d1ac632c86b09637096c18a8070960f3524582c187030a004c0de803695cb061c0c0822f00ed2b5626e934a95530bdc0934a8b8d061a1418f85a50f6523be9b888ee94bf08c40fd8001035d28662e5816e942b14b42e380c6941b190c9ed4a058f8a1c9a4dec6a10d4e39940d549b98ae21022092c3410b8a04940b8408f812a023c12b8bb2920f513c38b93ae91ef14c43a848f58132140436684a4910f0b3444348e5819a03da15ac2b50dae1cfa402c5c91009227603f807b0b96036c1a3804102e120161a487250fa51ff620f928c8feb0c8c33f87b48fcb14fc16780fa8fc7099404a47e18a7e14cc39647df8a5e14f4072475f8a7e03da376c68f0c2518263da864f28121eda302c01f0a120ef2300c53f0ea517ee376831f0c26193c3da40e787b218d2071c0e30006039a2f9c5710d9e102400384a68acf1ae435144358b32167c2534023804610d2291c0231fb9126e011924c8717008c99543898046159a1c3c02322ed0df6011889c86eb008c29142ff8046500217ec023281d077e01193e0818f008c304407180460e2a02cc2fd06da0bfa016c31d04f900a610581f68047008c9a884330be600a432a8d1d0c020164016945d0a16031c40286c715ca1f843ef81df1de23abca288f3907564d2c4468541266e01c20efc0591b1a18fc02c80c70052008c32a802d25aa4b643f287df0d4208649a8843328ba36343f081e505a21e042a081df1d464d3475a41df8052008c3f087df0caa1f94350821900b2031c01692d525b236340f282d10f0215dca2e82dd1552390426d8e32818f008c02c80290caa34746c68ae50fca1f843ef8f1f1d5618fc96a92d90d4208640f282d105ba1e042bb8e3880e31f8c3f092fb265a09ac24586d90711008e0148dc1100a183402c945d269e10cc0638b4906ea33bc0118e990d9a) (ReplayFast.packedGroup 6 0x1eee29582bb0fb2060c1c0817706f632ac49287430da61b5c13e8af28f2f0aec295854d0fb2060c0c389e902ee181c1c293f7167609442378cab06d613449c2893d03060e1430393f716761e2404281810bfa185c58f87970f3a1e8439986d50b223cec59781ff0d960e549da87848f2f060c1c2860727ee2cec30b8b1f030e27a4237852b0fb2060456381770cbe07fc3cb85eb02a2021a3cbc1830c0e17f42c68549165d15363ec8183030e27a40c08ac7010a17d40bb8607070a0dcc79f854d0fa620cc2de87970c2a4fdc59d825111791e5e0c08183158e16f43ec818713d205dc3dd8b3b04a211bc6558885124a1e5c3a147bb8302060c56385bd0fb2061c4f481770f8225144a4894b27a632ac3a182450f2e2b8c46c869508c62caa2a6c7d90306061c4f48085030205dc381854d0c2a1d0448c8925279232ac122825115c62cec34987bd1065153638180851e7e1f640c1818713d205dc303838527ee3ccc59d82510c3219846558ad315b2249415a818915e50b6e18387d90f1206040c18ac7065a061c4f48723010a180c1c081770c0e0e1416d8781106615349fb87510ea62cec38186d304a21ef44a1894b132632ac3cf82b30b1a2bcc39fc6f5165d1536042818303022b1c6b98187030a153439f862d006d1cfe0c381850071153600780111bd6052470d4545807e35ca16dc7890c0617d41c0837305b61f4c3a7864f0d8e1e1216dc18103062b1c3918085030a1c6c38c8b0301c602dc3e28e1a810b17d40c0818306e606143aa80850fa60b6c38a871b0e32038c2a2854d05c61c8c3dd80ff12e22cd458180bd0e7d1eee0c0818501c6260c5b68b9101761cfe9ca8df68a9b06040c280e30bfa0dec3aa87b5030e05dc0c18607070a2dec5088cb316262a0c6528c530fb2165418880bd0a3e16dc15683331c1a1e2c708874527ee32bc128846f110915163aa85f506e61f4c38185fd06f61ed40c08177030a15142a9854d06b60e8c41687d90e7e040443787bb16f2147c46984e9918e13a239fc18103062aec57c8b11016e0ab428f84e911925154076435b8302060c39f42db810a17f41bd87550f6a06040c182db06b61cfe08281030ec22b321adc7550bea0dcc3e98703030e060c74e835b0e7e21bc08089e308de118c58a869116191cfe1d1852b057617f41bd87550f6a20b43ec854d0a8a061c0bb81830c0e0e1428c88d90c2a248c9fb873f0f1e221456f810113c6094458a4adf830e06044f9825116f90d6e2fe837b0eaa1ed441683a30bea0dcc3e9870315be0d6a74ec18103062dfc0808b16905b06040c1882c95bf061c0c1886f02020cdc4f18ae108de1a4c58a486f830e06044f9846f08c62df43488b74874706040c1818514560404523435b86ae0d541ad854d0a8a06040bb81830c0e0e14295851911b21854491890327ee1cfc3c586b316fa040458a42db8eaa17d41b980850fa61c0c2fe837b0f6a061c0c081770c0e0e140c283a327ee3a3c16d8b7b142232cc5418cb1195e1f6418882bb0a560944237886f199232ac0a7808685b7061c0c0817705aa0b6c39180ff172a2e5c4ff8adf17253a3e0c38177030606145898b3f167a27a451b8b3b05aa0b6c56fc7d9057614ac128846f195621be49289050e7e1e2c35943a38eaa17d41b980850fa61c0c2fe837b0f6a06040c1861507460b8416a82db1d1e21bc490cb3d01fe2e52437c7230e06061c0bb81830fb60aec295874112322484492886f1ada32ac74e85191d4603fc2dd85b7029a27a45958b350522091434e872515bd3a8e0c3818113fe34841228b930d262d6a74ec18703023a7407f89ff1a42118c5c9869117153a760c3818313d234842318b3b0d222caa747c2e30bfa0dec3aa87b50302060c3ab8971167e1e343c88f371d1e2e6632987fa8eaf03fc2ca8b968e4706040c1818514a603fc51b45198fb60aec2958b990e810e8e0c3818102ee060c0c28b7b142232cc5898a8319621f642ca82bb0a561d0449089231ada34846578691193216ec23188d8810b17f41bd87550f6a061c0c081770306181c1c2818510661f5c7488e8d16f628446598b13150616f42ca83a304a209341228caf175e1c8c9fb86290c561a546588c89193214ac236805311aa51d404243a383062c4c2fe837b0eaa1ed46598595062206045bd85bd06760614541818714221f5c0bb8607070a14641b58cab129624949c487031d3a32bc9fb8615074632c43138c8908da14a444243a383062c4c2fe837b0eaa1ed465985950eae06045bd85bd030a2a0c0c38a110fae05dc382852b194a23643a1846d08c61e2c64483a319320eb47774e9d82ee32ac48281851506061c5088603070211bc69088850c2a14ac3a88cb08a3306045bd85bd06760614541818714221f5c301838102ee0adc15682bb05662ebc6298cb1183e3a64657846f1d3a1d4472f87030e3a327c9c48ca50a3224a274ec6150c5a1ad464489030a52236274cc607070a18a49fb4e95811251d4440415f816e0ab49c8815e9d2306040c187670eb620da746c18103061d64416c82d1701347e26d8d1e8f4f16643d34ccf9c72333a745c17b02fe05e44ef803115793a1e2df850c9cff0b1c73dc53901f539c611781aa9cdb0444734c59d282939969fd87d29cc7172c0b84093807a024a217c659085d397e16486f50ea5)))) (q (q (ReplayFast.packedGroup 6 0x6da19bc18103062aec1bd85fd1ab22e043db83058de2028c5bb414f830e060c09b810113c60cdc58a846f04a2060418288330fae053c2d883a3010a180c1c0817706f617f43e08947129235b435a8615084e1ed4416858711b214ac74e83550ea5109e1bd85fd0c9e323a1aac6d31286264c4a481770306161c3cf88d90616149457486f5161d0cde0c08183060a20cc3eb814f030e04dc08089690b620e8c0428607070a06149fb86150eae1f044168781128a25244a585871e7e4f4c19b8e9d1d32189c2a24337830e060c4f18177057614ac3a188d90f32118c6558b0d048a1a545704305829e061c0c181370202278c4b485b1010a180c1c0818102ee0c1458a86930d221a2c3ab8ae1161a01f419b882d048a01442318ddf1bd61f643e293fb1bca1d3c6f08e9d0e6a1cdc2134305830604dc08089690746021430185f5070206041b98185060a0d5474e8925155a2be407180b71c361f143cb4355830e060c08089e315c2014423782510fba16c41d181770a560b6c0c1837b0bfa161c58c87b50ee20cda182c14f026e061c0c1810113c611bc3ee89690b620e8c0bb86990d3a2c340298337060a3a744928aad15f22c4405b851f03d50c162958304866f060c4b4837b0bfa161c2c18b19161e0cce37587b6860b061c0c189e308de09443ee817705b717ac6648088829f061c0c181370202278c4b483a303020d5c19d814f02960cdc199883315c22be43498925162a3a742378514826f06040c182db16f604dc657830506760cdc419869317fd0c160c182db162606045bd8995026e32bc3ab8bf3062216540c28a83060a32c429582bb06aa061c508808502ee221441985bd0f8225244a588d91956118c1228c990d2a2ffa442c187142206045bd81770d261a445ff8c99048a16ec2318884923316f44df48c992361d0a3abc37b0bfa182209bc18505b62a0c1828cb10a560aec1aa81831626061c508818116f605dc1bd85fd02a62fcc3da87b7026e04d40434137932a06045bd8183067615344194087810e11bc12881371109021e128808682a7094415d83110eae021e0a9815106d6134404347578622165423782510a560aec44285eb029e3324043430586aa0b6c4ca81851506060c5898187142206045bd80850c060e040bb837b0bfa246418282b7055a0acc5d78c53183e3a644928caf106611bc2de87570f6e1d3c4438bf30e0632242ca852907e51d5e0c28a8303062c4c0c08b7b02ee1b4c37a86f3193e2fcc2c7852518a10d5616d899503022dec042818306f617f43eb87d91a7e20cc4648bf2860b0b6c58f8919060a06145418183162606045bd80850c060e040bb93eb2926264c4208757175e028c64f83550ea618540db475785b62c7c48c8305010a1d5a58fc99503022dec0c1833b066620cc4928c529233060c16d8b1303022dec1bd85fd06120c4460f8b1f17e51d5e0c28a8303062c4c0c38a1103022dec301817706d64fac4c985d51912221c1aa85e38146327a2eac4d10f750d5636986f117e616543cf4305830e28441268251175e3a6465742db810a061c0c0817703061c8c16d80ff060a260c4ff83550baa178c2ed85250a3e14a42958b8f17222e145ca8757155a20cc48c8b3d195609341288b4d0f7a2e4a59ec60303020adc1598b4d16ca1bd444349198c060e040c0894b127a1efc381874f0da61bc448c4aad8c0617d41c083730e321e5e732874e8eaf06044c1818306520cbc5b6892510650d560c082db01fe061c4ff8983060a1c8c042817703060d545a6824d056e1d5c419879717261f742378aad06522db44928b950c32022c401884105712ab615b824d12530dac463c4d101151e5e0c3818113fe05dc3488693171601f45ad8463155a0cac69b8e948eaf1c8c15b8187030203fc4ff824d060a05dc3eb832f19560dac4a584d10116175c3e0435583020b6c07f818713fe260c391808502ee060c1bd85fd0f2e231c1aa82ad05760acc5b68b9516ca3a645c9846f124a20cc49487030e3a2e442da87bf129223643ab8b1f8de61eda494c18101fe061c4ff83050c060e044148751289e1d5c5cb86150da61e7c49c8d6d1a41249630185f506e61c6c732944e918f0b6c07f8181130602140c188c706560ca419782d916b62db4419819f0d262e4c4928b970d3a24a41c08373054124a63e28f3f1d36197432f87c325de3c5a492c37b0bfa1ed4464c7b70ee25022463c2db01fe1e5c0c3818113fe02140bb818306f617f4463824504a22d6c5c9868f0f7a1a543498b85171620cc647846d0b721ed43e087571251231e16d80ff0f2e061c0c089ff060a0214301817719560dac49e84d10f762e144648b65118e2e5444386d30de61d5c48cc79f172d231e16d80ff030223245b28723030e27fc0bb8797060a0dac26887bb170a1ef45c98cab127a0dec2fe88c70f6e1bdc0518b8e91930b6c0508722918f0b6c18280ff010a06040c18757172e20243cf86d70cc22d940c480f88f7b181c1c2862b27ed1eee236808a8f2f06043ee87db17263a645ca42db8bfa0dec0c182db167e1ed43db87970ee2060c4b894088f2f060c16d8b3f0bfa0dec3da87b70d8e193c3c3454d8bea0dcc3b887fb1cc90b6e0c08183158e0cb40c389e90e461e2418382db167a0aec295854d0f021e5c30a87bb048a094457186931675) (q (ReplayFast.packedGroup 6 0x4d40c38a11030a2a0c0c08b7b132a021432d81770306389447d88330fae178c6578251010e32ac2ed8525127a327c3d186f11965178e04289951235054e0c28a8305760acc4228c1f02a61bd42f14153830a2a0c15d8845055a1ef415b8baf06c62654042860307020dec2fe88cf120e32bc3d98153106d2cf6369813682a71f640c38a11030a2a0c0c08b7b084e021432d8603070205dc0a9846f108a1d4c30a8b3b9a1a231e4638902826f061454181370142307a09ac135084d2c463d1846927e92b86128846f17612af60c1818713d22c4c21380850492094456c867b124126fe33c8e8c8f3711a446888a508290c160c08427126a01cc0808305074501ce21389350746021471286d30cb606040c1896911f620cc03986f10de62c3c0548ae880e706040c18abb067616c44168e8d0b0e01cc3cd4935810a389436984270cb606040c18103020a259447d88330ece16bc1978935159a0c1c3ce807380e624c249ac181030a060c50f86f10de62b0c0548ab6925306040c18427010a38944b888fb10661c8c74886f10de62cbc0548af2924306040c18b3b01fe2e4a48dc8d50c060e043a886b9010923ee2fa83730fa6235632387fa908b109c4228cb0906f109c0c08183106d2326301838106f617f405180a104fa131460e488581fe2bca422c181030624823dec4270302060c6298b6702022be23ddc8df11ba1b8a3dbc4db25cd1e5e32490ee8ee31a743c047578c921ae430986b50ede1a0239bc0431c1d1b56326820f03e91ad632386b90d411a6636684fd0951198622a8e068c33094435946098cde184a2fdc25108de24d22a2c52b2771021604284278302060c0958d7e86671d1431742b98a9e4bba15ac4db28c5053e31d8d60826f0e041bd827c810b180c1c08187030205dc0c1837b0bfa06140428137029e04140818a1f13be0ae456487dd04a211bc2a282b51066109c19787b50f822b344a189472792161c18389931ada220c3cf86b50a561b4c30a875315950ad62a28183026e053c08281870302040c4ef82b9159211bc3ee896502ee0dec2fe8549056a348448188d90b0e160c5668ac30f6a1edc3b886ea856b04dc0a78105020615242a28183030e06044ef82b9159211bc3ee80850c060e040bb837b0bfa185419987030f8a1ed479f8acd0b0e0c1c33088d111a603e44c993d30f3e1b4c3a98acb0c320ad45588189156d0cce0c1818112ca17d41bd85fd06e61f4c32785fb0b0e160c5668333158517ee2a48183030e06044ef846f04a21f740bb854d91aa152ea3a808a8a93060c0c08965030a287c28f852b158a2ab45654545830604dc0a78103020a06044b2837b0bfa15141838301159a2adc2fd87b68a8b053c09b8105020606040c185af106616b4560869d156a0cac0c28a1f12ca16ac5628aad15960aec0c389df05722b2423782510fba05dc49442b9826e053c08181050302060c15c85af0b5a20cc19bc69115810ae609b814f020a040c2a283370302060c4b28607070a4fdc3ab8acd0b0e1f6430a817711b2234c422889305720f0c55e43558da606040c186030bfa1b542658ac2857306040c18607070a4fdc30a818713be0d543de8acb1562093415c4545830206140c18a1f0a5214ac55e835515950cde0a78181026e0414081818312ca1d5c56683070fb2061c4ef8185143e02140bb85d708c611b45608abd0d221a541aa8833156a2b2c1978245057622f20a7c137010a061c0c0817703060dec2fe83a3029e25e455d89f30a9a0cdc74e82bb0a8a175c237846316fa2dd434886950c1220cc5ab882d0672091418888bc8a8b04dc1d183371d3a14ac2a681810306053c55d8589030e27cc04281770a8a20cc2d788d90bd625243e083570a9115162a6813707460cdc74e852b0302060c0a78abb0b1205dc2a285eb1992061c4f9869916ea152c3498b57048a0154044454b8302053c2a6813707460cdc74e852b03062aec2c481770a8a17ac0c3854b13e51a662a6813707460cdc74e852b0302060c0a78abb0b1205dc2a285eb030e27cc348854b95be1526664808a8a8b04dc19b8e9d0302053c4bc85f506e616ac2a585ad16f22dd43488b7d0a8a1a5c34c85490fa61b5e38f86128a931f142a4469983020eb42268b710c2e3c122a4c6030bea0dec2fe850b0a261b3c04c87850666129a2a2c14f030204dc2d68b750d2218540a7818116fa04dc1d183371d3a14ac15d8183157616240c389f312f202143ab8d21105a23ec18889931192202436a86d70cbe19845bb8b5f16e6151407c43378a9a06040a78979026e060c2a48699066e16ac2d78b79155a20ca2a6c181029e25e4042818306f617f43eb87d91a7e20cc5c0854d0f6d1a660c0814f03062aec09b83a30c0614942948b7716e21a6472f873581422d7a34cc35515be06045be8549030e27cc30a808b09a2240c35a43558c0e0e141aa45498302061c4f98607070a11bc2368b7d16e20d5631393f6866f04dc0c08183029e2aec2c4818713e605dc303838511b217ac49d884519920cdc5be93f71d32189c5a58b71049a1eea19bc1370302060c0a78abb0b12061c4f983a3010a180c1c0837b0c0e17f412883370da61edc3a9882d0c2a202432f866116e603e41aa8b770f7615245b845458c0e17f42188189072a18ca1aac1810db62d7c0c48b4b056e) (ReplayFast.packedGroup 6 0x1442138073020206040818b7f12f21624042865b03061b4c71288fb060a20cc41685af1d1a0c443d18931279205341ab87c0829b1b4c039842700a2040c080818116fe0c1441683110b12021432d87a31276021c0c08979030e27cc30183810baa2dc43168150810f01442138073020206040818b7f030a291c5a5808701462ddc37a8734810f109c028807302060604080818713e609345bf80850cb6180c1c08753010e022c0c0818713e60e043018753010e18540c28a47049a200c268889312061adc5be862716e214a41e1408788de11b45be862716e101ce0288427010a0534039808702be0e8c0c3818313c62b4412682b70702180c3a986150cb61ae40a98b1482bf0e04301805100e61d4c30a8427010a06040c181051562057c35c8ac882bf06040c28183084e01440828a1f030e277c12682b7010a196c0a9d4451a19021e2138051029a0e0430180730ea61854042865b010e057c0c3818313c6054c58a415f8702180c02880730ea6185421380850cb6061c0c08183020a277c564815384a211bc59d414d8302060c74e81051595021e02886030702060c0438b1700e6233a043c051084e180c1c08181030604145658935119d014621380850c060e040c38183010e25c458989e900a209341288ad31242053442288cf0c52054646a8750829b021c0288183030e27a41268ad3048a2b8c1b18181158e061451b83730a56053407680b5016e2334581414d810e014455e88370306061c4f4824915b202142138b1304a2248433e8b250b2211a41af836903022b1c32d8177102a205c4c988d30f4216ec0a98b2a826b05240a8947701d901460c08183010e2b1c0c28a37030e27a4589842702be05340a4805100a62b8c595869d06d60d741808af3026a211429580ed0306021c0a68181158e061c4f4805115c6014c595869d1626109c41982d502a20cb4409436b8302060c213808702be0534563818713d20144571805316561a7441987d705aa05440a48b13065a061451b8603070205dc1b58845091221eca4993c9102e1efc07687030a4a1d3c3788b2e85ab060c0438181158e0534213814902be2c4c1968185146e25c4042817706f617f43aa82d50f6623ec41987d7125221141b5c52b057621fa0ffc81701d905360af81ff0306021c589842703022b1c1968185146e061c4f48971010a05dc1bd85fd029a1d5416a87b311f620cc3eb89290e7d05360af81ff0306021c5898181158e0cb40c389e9010a180c1c08177011213440a68515108a1d3c24488291c4a2bcc69f830106d514560c18187010e27a40ff8181158e061451b838106e6145405a80b705462c0a0a6c183030e021c4f481ff01121ffc9e484d116260604563832d030a28dc21387030bb6211428a80b7017205345818b350f7e1c9441945db82be060c0438b1303022b1c1968971010a05dc24485db06d60c0c1808ad915e619d42f381348bb7060c0438971084e02140c087d7123634fa244c1850306021c51b8971055a0acc5818af3124a04d20afc1ff0306021c589842703022b1c196818713d2176c2e9872302be20cc3de80890ffe1e749e484888f3b176c3918183010e2c4c41b83070fb20604563832d030a28dc042865b0c060e040bb880109a2264c1b5879d05761b4c3a788448f7b021c0c18181158e061c4f4805316560144571842702be20cc2ed872303fe2c4c042865b0d2a24649ac892082bf060c0c08087158e061c4f487bd1656057c028869d15c5057e0438183106e176c0c085d316260c1c3ec81ff158e0cb40c28a37030e27a44b8817702bd1ef60c18087106e176c0c085d316260c1c3ec81ff158e0cb40c28a37030e27a44b8817700a6057e0af8b03124a1cfe42282bb1d291c8e41b81810306021c563818713d22c4c4b88427010a17d41b9875505c61d6c3c6815310662cac3e980530c8e1fec6f08e93046e01f22edc183010e2c4c41b83070fb207fc0c08ac7065a061451b818713d225c421381770bb61d6c41981531656014c2dd815f0a8a2c0c492884482a71d542fa83730302060c2138837010e2c4c3ad88330fa61c0c4b881530d2e3a3c2f3c7150c25176e0c1808716260c1c3ec81ff03022b1c1968185146e25c421380850cb6180c1c081770f4224c449d893d279232ac15682bb05662c0c4228af3124a20cc2de87bf11b21c0c292873f0e9d07fe0c1808716260604563832d030a28dc0c389e912e2109c042865b0c0605dc2f385dd08d211bc23181ff12422cac33e86710cf220dc56d81530f4224f465582b7055a0aec5698b03108a18a45d14153884e06040c1875b026f1a444194087884e021c04f8722826b0214301837b0bfa20a43798e2b0f65021e21380850702061c0c0817703060dcc0c2899516f62a0c508813502a6176c42287db0a5604dc71288fb10660cec2de8087195e191c5708c990d2a2ffc3fd824500a222040af885b0f7a088c0c982a095c305dc213818116f6061c50881851506176c42287db0a56054c09a8183010a04dc4ca8e2511f620cc19d8087195e16f459e865b08c6014c74a824917b619ec41b859511b224ec3d1491b8f2e20ca483c6cb275d178e2ca87a28bb7054c59e8135030e28440c28427010a196c301838102ee2c7c2ed8d3d0ea618545708caf119e189c01f8d6a8bb7109c58f8153167a))) (q (ReplayFast.packedGroup 6 0x1a4456486970c26021e3ee8181030601540398acd0b0e15240c28a1f030e277c2fa817706e61de43e986c50e3e1c845628ab901c616ac05d8e110bf61e2c70d407386f617f43b987b480ab06040c1818713be01542378463066e2b2202ac181030625940398acd0b0e1f6432d8549030e277c2fa817706e6191c02a8691159217ec2d58ac5010e1f4c3bc8612810f06040c18965010b191c36b40558302060c4b28073159a161c3ec865b0a92061c4ef8177158216b402a814c80e71dcc0444055830606045608647030a287c0c389df12ca17d40bb83730d262ad403e824500aa34dc30987790fa6022447d8deb0e421c545668de10f1e1e3455c8acb06621512028c1810306021432d842700a2021c0818105026a20cc07c80730ba6175c2d68ac1026e2b3418387a1127235b40c181870302277c3488619159104de0c08183084e04d44198051010e0414081808512ca1e5c044c37b0bfa022207cc1810306040c082896506f617f43aa835b011323ec3d940738302060c2138135106601cc0288087020606140828a1f0a56061c4ef87db010a196c0bb813706a60cac55a814b01122b343d0893b11b211bc3498ac88113021403987db084e01440438103020a06040c28183143e14ac09b8353026a20cc0a5808910b20b641ab818713be196c0bb820502a603e20a5c181030625941bd85fd0b0e16142c18acd157e2b0c33987970dd61eca09bc1810306109c0398051010e040c0c28105143e14ac0c389df0fb6021432d8137120a052c07c8303049202242ee85870b0a2b3455f86790d662b22044c93d0cb606040bb81830bd61e840448acc8297060c0c3818113be05dc0a585eb08d211bc55f867d1591052e0c0818302bd04de039842700a2021c0818181030a060c0828a1f0576061c4ef87db010a05dc0a580f9026e057e2c38585159a19fc55f4137884e060c0c08051010e04140bb80730fb6040c0c389df030a287c15d814b01f214ac042865b026e2b340a9c67b029b17ec564414b86060924655413780e6109c0288087020606040c28183020a287c15d852b030e277c3ed80850cb605dc18387a1195624ec128824911b22b2407c84690cfa2afa09ac073084e01440438103030206140c18105143e0aec295818713be1f6c042865b02ee1d9c2d7832f026a2b342c383070f4224ec49e88d9195611a42378249157e2b2433e80f8826b021c19780510b5e1d9c0398427020606040c28183020a287c15d818713be1f6c0428177026a161455f86790cfe2b2407c8251060622f209ac085084e01440438103020a022419785af0ece01cc0c081850306287c15d852b0fb60e040bb8373110617ac9e494550f7e1c0c3838ab901da02d415140898306061c0c089df08d211bc55f86791591021e02881810306109c04280871c4a0224080897911f620cc2d7818713e6162403983a30a561f6c32d8177026a1e6c2aa8dbe826b01442138089020206040c18085010e38944bc88fb106616bc2c48073074614ac3ed8b73026a19c40508b5f0146184c3778b76826b06040c389f302ee2df456f846f0a9902260c08183084e02140438e2512d223ec4198051157616c40c389e30da601cc1d182bb0a561f6c32d8177011204dc58a813506be092456b867d0cf62c2c588882c826b060c0bb83a3030e278c0c08abb0b6204dc58a833b026a11a40a989bf161504de128846f026902260c18427010e01441d185870b0620b458786f7014a2ba2043c085084e01440a580870202060c2c28b0b0b062c3c0c389e3026e2c54237825100e60e8c15d852b0cb602240a480ed0a962062044c1870306278c23782510c0617f404484d11206343430b84cb072a2c220a5c1870306014421380870202278c09b8b1508de09442d8807307460aec29587db02ee04d209bc18300a2109c04381010b6201cc1d1852b0fb602140bb82b7026e2b440a585eb11b2332449d815f029a2b5a0afc2b70306196c33d882d11b60624574414d830e060c4f182490115052e0288427010e04040c1818713c601cc1d182bb0fb602140c0846908c62c2c586867d15ae1a441248833067605340a94137810a109c0288101056e061c0c189e30b6201cc1d182bb0a561f6c0c0817702be11a42318b0b161a19e4416814b0eb204da0a5c1010306061c4f18177074616c415b815f08d22c2c33c882d0cfa2b6c126865b02a61e840a581ff126d0ade0c185870b0a20b433c8b0a82bf093409ac13505b5054e0c3818313c6196c0bb85dd08d22c2c33e867915b620b4655893d0f41021e0c0818713e6109c0428183010e2b7c124824501f22d5c33e8b7308d21a4c0a9408780a206040c18abb0b12061c4f98073084e0e8c15d87db010a196c0bb8087106605340a9846908de118c5b98b7d16ea19f433c869501f220b45ab830d0f420ce47264153884e01440c08183106605342d78abb0b1201cc1d1852b0fb6021432d817706f617f446c893b101220b43d986490f0e1b3c464414d86f617f43aa87b31d19021e028818103062aec2c48073084e0e8c29587db010e06040c389f302ee21bc2a6408783020144042865b0bae16b45ba869116fa06040c389f3118e1862039c051084e021432d86030702061c0c080730202040c4f98b7f010e05344438753119e2dc430a8b7d15be34342ea8902829b) (q (ReplayFast.packedGroup 6 0x2c145d446018462194c30047f98ff2252a359d163012e46ca1b5c36b089e1acc6764bed84da2f6e10c82d106612f1e67a8b8591722e1445f4bc38e8a1c9a5d8c65703f52ebe10f8bec8ce315541f643d387a619c25d4cbdd25f206f410e81ad031e094c1a28d4b00e12e7622d8d2c97370b7c8ce4b97918a06fc0c78cd103192e5613a8c60972711e467347eb8fd6066a5c8cd4b00452e2e9928b8a971f116c11e8ce917ad2cae13d819081ab03545954b8b851223e45a2819a96eb1bfc37c82c911ed050e0a1813716ea18142e7911a8f3719443cd4b85a5b221ac6f64b8385c24c625bfd12d0512466a5bdc78916f52df675c86fc96f709bc37f4b7990c223749894b758c0a050c03a813696e7142464d40d5800603520a1c29d0a122dcc3a140d588b608dc64d80d502852dce0d68b5301c52dc618b813c96db09d447c4b4d85a24c02595cb4d16552d9e27e8c9a88b3116422580c696cb140c22c83bc93c7278c1364b5fa64a45925aec50316b7115c1de4b578aee10225a8c63f24692d360018737046e116c08e8142969707dc1688c5c922b137c1468915170d2cfe1a28240967b1ccc26f8b369677087c9864b1588162c54203476597421fbc48c876503c91cfe41e88690e7d2cd617092489657000c003845b0e6e326c11b80810682398a58fc12502852c5e0ba812a962b0fc45ef8ba71c752c4e27883ba9623456404c927c961b456404b91a896170b0c3a94ae195c2026c04c9124917710ec45d8bc296070bbc0fd4ae5815a041a571d147013248fa570d15b012e46aa56fd07f0132409a56dc43317392b6681e809b20fd2b5e3e2878695a7169c09f4ad1a35a025c8ae4ac7a2be025c8d74abd919a4d2466b4abb827a0c5c541c32103f124ae31d892a94bf00dc44a803c916722cc49d4a1584be4fda508c4b119ad281613f88c893d30b7c98049e38212208c434481984ea20624dfc21f285526e62bb840a927b18eca3646258e62189249acccd0dc524a692391bb05ba49b2493c219272524960d782bf035524863e989bc923b150499a491b837a339248cc2dd03c5241616f81e292070a540d74901912222fc3c748fb851a51c215bc2b70075239612b807091a713741d548cf869605c2466c4dd0751232611881ae81e703cc07b853d0075231e2f685f70a19222e03893fd0c061432443c5c1238522161df84cd107d220e27f83ba9103102c20385bf0b3215f243fc2c90ea51cf639e91190c8643ca43dc22b03511eee3c5863b0f7521be98f848a90b351bc5c34845853208ec0d74837867a01c2419c1af251606aa416c33d105904163998b36820720cc0828ab702062d92082c105110920ce5748c1f02022d7a416c33f223920a614688f890330b7413548158bda17bc26548138bf217fc26548098f8a1df2401cc1716ba02e453340bd817a2d8c05b8a6e90030b0407b40bd817a02ec52247f5894a1fd425447ff869605d23fac59709951f8e1188bb68fbb15441f647bda68e030a3cec23103551e6e226840b18e2101a3cbc5970b3e1022208c28f033610445c3478f87561e362198cbb08151dce2b88549142a102a3afc01507a60eea3a1c5090993007c1dd44c7899217dc263473f8e4609b239ec6410c8a43d239ac7350c8218ec8894735a23218f488f47258a9e19049984723833a0b4410c81fa8e3f09b43b686f784fe1ee439746f18866222a375c69d0e5d1b5e2be80508d6f0b842a993348d672e9c20546758c8a32f2065c63f019519ce3eb89268ce3303469643f382f20fca333c1bd0ccd197600d889c8c5b0e347094621871a31ea30cc38d18f1185e1e28b828c032d4488e449b80a2126a0a9c47102a517ee15f8d268be7107c6fc422d845a06aa047ce5b011d04d6379813481130b3404445eb8b2a35622f3c0191ce117763258e3c8bb7194c6d845d58c9e37022d8c3d91c110ffe10783fe8b5b02645e345678c8e159a2c3c2c111c9153639e8bd68a97195c5cd45498caa26e22a2c04315c914a632a85f28a4b1b2c9c745198d96281228ac65314bd13461188ba889130e4c480446f8b2a2022231c2cd119d093632c824c826f007409b442786422fd21d1c5371cbd0c3e00f830e86d701146b44369869e38521b1c34f19ed0d7e5828cd286b714ec4434357859e18021aac38d19250d4e24187e286730b3c3af43378b4a1fd2198c6590c410cae00e93f8861b16a448e430587224e62181cd7505b7136c96b42d98a82133425442d5841e064215bc2cb01ed094623b8090849b012c2044249883e22b2102c6b90c6107fe13d818a82bf19746dc415388e60e620a6c22b035d052e27283a8826f0a740d74135863e0b243d985f70ea5022e1298240811314dc467408784aa0d140cf824080e710641cc8473080d015602885f5030e06040bb81830c0e0e141b98185158e277c50f854900aa01cc566858701121f6456084630b5a17aca2a81351596022c3bc87d30e061464043861527ee2b22045c181030a060c50f854900aa01cc56687d90b0e061c4ef8ac108c605dc2d685eb28aa04d456582bb11b2248c303838501162b249fb868b0c2a4e741aa8742811706040c1854900e62b343ec818713be2b0423181770bd63324128808a826b15240c081850306287c4b28925155a2ae456282ad01f302ec07640898302060c563805112ca) (ReplayFast.packedGroup 6 0xc3432685e70cb605f4018817b02f2287c18b8d8902ee0bf441b82c3057e291452b8a3f1566083c5204ab382fa05ec0bc8a1f062e05fc4e289530bbe0d9c1b283610406214c42a8841127206dc46d861d14b229242d4802702265052186c17d006205ec0bc8a1f15060c5c6c48ab30b520c341799414956705f4018817b02f2287c541831715662fd45254ab380622a0c0bc817d02f6287c18b817f138a05dc5598a4104ba0bf441b8be4956700c40bc817d14b219946d74a8382fa05e401881771b1205ec50f817f138a2a0c3298ab308d507ce0f9825d064201c4559c2bd17c92a0e1a2833d0ca607ea018c0311b111d7e0d5829e8bcf097412b81f688d707ec0fc8257064201c2018c2c100620d1c2c380cd0bde05d423585e70c1e1fc22f3c29f0bce0a8a235c34702e205d40f7c11d0e6d00c640382c102f605e46c9853901ee004406488271e5600bc0188a8312ca2b147458ab10fe20034559865308d607bc2418ac90c361d7c79e8d990bda17e41d0845d1581120e2418eae8ebf1d7c6d44f3d82f205ec0bb8d9907422b0423b94210d413ba61d08ee8956705ec0bc8ac504ba09441db8ac107423662235c17b02f22b142f28ab303ea095c0338091158211f424183a1157e2b2430d866308d52a0e2d1813f028a011c18b800d0c1e2a0a795c17b02fe05e44a789df001a168c7954f3b82fe05e42ce89ff090e3b1279cc0c900193cde1c9809b001a129466580110d9a0a92799c807058204fc2fb859d01ee03242514ed19d8a12c47684f2d86f204f26c9cf2d1b253cc61048f2f83960632796c2c1071a4f941ce83bf006200d40158e8b01e6169c064800d1e57011c09f480f864201c412d880e9e3f096c8de4f19821e3c4e18b93a6901f097401b40bf901e02fa787c32102793c260be8179276e2912782c31d028912e625c8ea29e0705f40bd8a3714761d6451e4837857a20da77ec2dd1d5a2462778c0191de12a2e32386bd15153bc61148f2e9ddf243c96392dd09b60a2c98e8d7498a712c46294eeb84763362401c29d003a06b206ac04301aa003205ec0bd1005070e11581c303513b9e32b87869c2b08d470a4ee39dc63b9c2a8855325313b9e9508555251d3b8e8dd91b90a9e46da76ec01d01bd3b660258659198131a63268c689dab16641f8857e9d9f012c32c81f69d97007c3cd4a83808e2a0c0934ec9a3f212c48ff4ec39a1615f275cc2c701bd3ade288850f0a5e0ee275ac5f70a253aae0dc8eaa9d63173c032816e90bf217c4a54eaf84ca0242755c20903193a9e36480031d061292751c6c9094d09a6134886325ba052a12cc34504b201c274ec53b0e953a6e22b8f448d0b1ae4191c6850d020c8c2d087b29d2b1b2425d84a49013193c4044e918b2e14b42df80c69d1f06243194e839d064f92746c47f0d01389e713942108153a0e1ce8ba7094d2fb621381268b7720f44348bed0339092e2dd824a8ce716d4339422d802608b25ffc47317fd0fce3eb83f29cef190c9744ba980262ea23b9c6550ee5199e1bf86668c5b18b41ce45e78086179a52ec64314b9318631f8c60971f00645c74ccd87260e0a5b2c01b16c91f8e32987e2848f190c12345f38c9617ca4dcc049137121be024886e8a9b011c66645458a9a00642a2437d879e0df2413c391104d39c60108ba89ccb4fcc83a4e638512397e1078caf832232bc0c64e4da7e63d9271ec2e10c824bf270dccb70d41385611380709c270a245ed4e1184c6232a6b6c6c71ad9383e12d8323042d1d9616e87649c1b20144de4df98bde15ea481c31505e91df63d2877c8bcf006411785451206179a5edcba125fa4d845ed4ddf889a0ef25edcbdb033937061c88db18caa50226b6c38f275d35a602181f8969f00145cb45e78bce08bc3578b4e9ac319541c893b29ab3230c703436b808a113c00d836a975b0e445d64c7f889e31fa647c7a527750cae32a800b00060cac6474d3f8d7218ba69ecc9d165a03fc5c6432b972e06fc195837b031e502413e4d378f4a1a0a690c88d11224bec169d36105a51fae26d87ea96af102c3bb869e845b2f7458281bd043a082411649b98caa2d5a437c65513711fae437848b116e22fc963886b0fd6388a388c711077e1cc431a4bd98c860b7c7184933837e06b23f5c26f04ce1faa437c4db10de4c1a3eac93304de09ac4318865258e4b643ea81989267063c0c881b103fa24cc0cc46af853208e40d740bf82f205f405f446b88d60f045ec86ae845b08b403848cd877e2332686c4db09151bc6378848e99ef19443fd4ced93261e8a66bc6c50e8a1be25bdd2fb125a09ac5bd876a99a70cf417c4cd18c8e1a1a666c64d04220b9c0fc4cc98c8a19048a94b4b969607e265dc6b90c6532c65bc9198995f09bc0d8930a8e471c8c9834cab851a137ca334ca580164fea59dc2dd167532663d286fe992717d4301850f199d2cee1458b3a991f000c7414c898af601425dac647041e2ed263dc149021130063268c0098f3318462b925898c3190c32292bc903f207c0834c5d80164fca600c007041e300236bc3730bfa0dec17c86d68287000c04b814298a709d435b4c51951606425bfc28d16fd307e13f80e286d70ee41b583bc90b7251c42d8220983b46c404b9160982f1cc473b4c0d8caa102a5ffc5f90be211e42be840497e71cbc34b83bc9753)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e40bf894f03b23024049411982f205fc4f88a03129e03f42ef836113f61b6c08a89ff0ec20844459879e822b046408a800c8423177c2ec8761090e155a09fc34502f205fc4fe8177028a2fd469c825900e2168c2d489f713fe280412989fb0882280c32f822480db00ac40382c100ce00c40bf8179042205142fb80f7019204fc4fa803500d904fe0a285a317ea0efc1cb813e84230c8418b89ed03b627ca09fc17902fe27f40a28d390b4627ec2518f3a80db05e40bf880713fa253c160811301e627cc06481db061a27b408c832113fe05142d189fb0946121c6d1402b82f205fc40382c100ce0004008802b067203dc2fb8539142e05144fd8f37064a4f943808ed080cf0844007806d00ce126c1608179027a04fc19085f712ee3ce407b449b80ce05f40bc8f0f1481019e033831d0279019e033813e861b05fc0bc849a80cf17dc03382c100da0844007817f02f203dc064830d0937253c006430d83fa126a161c97f001909364bd800c80cf01b4108803102fa05fc0bc89c5148a02345b88a4703b6290c1a28067049a04fc2d185a7149e292c0bc817d064a296433281551272229c09f817902fa29342f485df0b3a294c1f48412849b05e40be8a4d02ee4f3c734941500e2292c2028a530b4616a416183e90e023c24785406d842200c40be817f02f20c3403689c500ba290c0ed8b71148d01b618681fd00da00bc126813c80db05fc0bc806d15a627da036c17902fe08441868031027a0c5c4f981db13de01b44fc8045100e04fc4fe85a30b3a27ec79989ff090e0fa477f430d82fe05e41868f0f13d90c36787817d02f22904017818c84230c34108454d92f2003224dc02f031511ae1cc83930985110625184a10d9a2872186c13d027e0de42fc809084230844160817f02f2201c09e813f13fa0de418b8325063a168c2ce89f3140627c44fd8f3313fe1b6c24387611e52126c790424d863a062a112c689090e3c72108c17d02fe05e44e28211064227042fc9414842305fc0bc817d138a00c40ec8a410422291c0ed8a43068a095c10e8240842300c40ec8f1283e7076c5214093810e062a018c17d02fe05e46c480310126012c023804303e608444e282251e5a0942112c17902fa05fc4e2848314aa00045268225250617e423e941514960c841928a410d12198c6ee8f0708760ee4776422582f205f40bf89c50906295401988951a520de45208e69282a294c2d385a914961a241f486631e0d08460f98d890126010c023834702e6080e2f6813e83e736240498043008e00c40be817b02fe05e450f89c3068e331c0b984830be2173c0f7c091023b095c3524093806236240be817b03e6254408e87f1023a080c0bd817d006207cc4a88093061a0d1c6c480db03de4ce40ba41ef82fa05ec2f685c50ba2173c0978a310f860bcc17387b51e0637a478a843b1b5a3bea08ec20301fa07cc18680311b120d841ac85d902fa05ec08e80d3023e28ac51b81ef06c628f43b382e510e6250c3e0420382f605f40bf803103e6270c049830d068e36242f4836706b2176410180d31d6205b40b88a31009e018c2e28a25146e1f0c3fb8221145e21741f488970881080e186817b02fa00c40f989511b1221540bd817d12a21fc20f9c30d1b1205dc101822503e6034c10841f3868e05b40b880630bda471c0f94211844a080c18680311b1205dc5b88210844b080c18680311b1205dc087810b04230d1c0f9825700c6024444a85f102ea0044006803d0c1e0afc2354203861a00c46c4817d02fe2534108820302161fc2101c03102fa05fc6c4830d129a0d1c10182250422003406981710b9e08dc03d42119b1200c41868347040608940be817f129a525410842258022003c108c16d021e2eca101c321061a0d1c01881771cda0844009800f002205f40bf89d7068e080c4ec82c3053d084601b82bf101d080e1a3836106b217640be817f01b605b41b189d501fa043c4ee89cd0ece1c1417285e70f7d024e1868347006236240bb864d012607ec0fc8253042201c416182bd057e080c112854d0499179e43b894a849b39b40be817f13ae27644e58427028a273c12685ed0b4616a40ba870113a601d436c89d107d23c2a2a6c031061a0d1c6c480930c9a07ec0fc821104a605dc03882bf0586080c1128011006d089603189c10bf20512101c253068e05f40bd817f1386018c4e088950be20894008817481273624326830d006205f40bd817f0406024c4e14203821e2aea049c30d068e3624049821103ce00c41b383590bb205f40bd8951144a080c42a804f001e0034069817105f217443aa8a3d10b61f02101c17b02fa0c341a38d89012600c44a8811d040508960bd817d14722884516861d01b6120c1288a350c6e28c41db8ee8840700343f88011138217c40ba40939b12193432d830d068e00c41b3836506c205f40bd817703ee08942f38063012625445118855023a153403882c3057e28e4510820310a621040db861d145a009c0064855868e05b400894948127018c1a3810f05fa05b40b982c3057e004406985f10126081468b800c8bcf196c01885df06ce0d840be817b02ee05fc4e189c7021e0c5c17e88370586272c4ec820310aa24e446d89db0b525052112c17d02f605fc12b82251386043c0b985ed238d0c360188d8902fa05fc0bc89c51506) (ReplayFast.packedGroup 6 0x33721e1c4cd075a0f0c14582891bca1d0c6e143e9877a13341e1828b051237943028dc287874f346f78deb127e37821e0c1870302116c6ed430d8bea0dec2fe837306190ede2fa8181030617f4094857903e64eba1d0c18103060dec1b9809b00c22aa21b3d3af042d0d96309837b070a192410b43619cb239742a88e2086b317d41bd85fd06e6025c18642258bea17f42bf8224864b17d40c081830bfa04a409382f30af10c3617a8c8884c3007430185f5030206141c7800b07263b74070829d0a150966008882684a7061c0c08d9c84a31b2c40441b7872206da112c05106f60dcc17b4211830e060400c823d00ed080e2a082d100a107ce2fa8181030617f42bd85790ef6049a0edc37b06e6076a0f7c2d111d201420edc09b093e0bd402841c1803e2f420dbc00f237d06d61e583c903ad04fe2cf84c48233063c0c881b9177904562e3850e82270d543a8410f829a06bc1a58070821b063c58d81908217011404040f78ea223dc29b84a481af1ec466284b90f69034e1ce83de819b098404a40bf83121bfa049c8d527ed02361a380e502dd01b618f87b280cf526413e405f8b6a1d6c3df94110f3d016e00880de80630e64261402b88e210a421585a50d05009e1c88842804b009c1608025068e033414f8027004a03341a3802b001e0b04018802f017d00c60138025019a0b04015800f037a03ca012c17b004a05e4013817f13be00bc558802b1d162594007804f0bd217941b383650bb2019c564808d115e00c4049870300b633940368ac100be003406482a480b70f0453f889880630b04018805b158a2b041d08442812705e40bd8025004e00ac0078e8b02fe277c4b285e90bca0d940498ac100be00341e180c910f2248c0694093811a22bc012817b02f2009c0158e8b009e17a42ec806d088502360bc817b004a009c015800f1d1605fc4ef802f1562019c56485e90bca0d949e9889301ae2b04049808d159e1c0c38d8acb0c3a1d0206bc84102f605e44b2817f13be0d9c1b2805f001a032402d81b501ae064c38182a480b7259430a861d00b5035e9e9817b02f217941b280d38e820ce4565409391264f4c012817b02f2009c0bf89df005e2ac40158e8b009e0b042f485e506ca0d642ec808d0e064e244a388b108860e8456280310e3a1d04565408d80da0f0430a861d159614fc942406d85820e8456280d101ad00ae013802502f605fc0bc802b13be3a2c017848315622b24033c61b00ce210447e8cfc80cf0d9c1b281b680b72b2c29f868d174500c630a861d15961c7447b402b804e0d1c066806d02e9009e012817d02f605e450f83470056009c0ba83630be2173c0bd817d02fe270c24181ee804f0094015817b02fa05e450f80db146a0d1c0bf89c312a20044069800d004e288c12e809104a222542f8847d14620edc5168173145e0e8402481231dbe0fa451b4027802205f40bd802512a205e450f80d3006200ac006817f1386016c24084830122095c51281db145604842e8802680b700440be817b004a25440bc8a1f01a600c4015800d02fe270c0ec803d04c2021c51281db145604842f88090805705ec0be802502fe270c0bc8a1f12a2003c02d94950bf605ec0be802502f2287c1a3817f1386018c007829f037a1d7a012c025068e00ac069810b01ed00ae0898025068e00c40ec817d02ee019c15e831d00e23c64087825d011a0454086802b0022024a08ac1730bda5052087c03103b2009478c8347063a05dc15e8071022605f40bf810f101e00dc12a8118821f004c5dd4067822a4c5401283470406019c087813d02c20a7a087c067027e04540898025006205f40bf8317021e253408c80690019043e09f8115022600940f9803080cf04fc08a8113004a0d1c01881d902fa05fc0338379062e2cfc08c80910be205cc08681c080cf0094101813f022a044c1a3803102fa05dc087813d00e20434015c02b00ce095c12a8036840704fc08a8113004a00c41bf8377057e297c101810f821e04f2101c03703e7018c02d817d038300ac033c067001904fe08a8113004a0d1c01881d902fa05fc0098011001e05d40b685f1021e0a7c1bf8b3f012204664e489c703b6273208ac113004a0d1c0bb85fb022a2eec40741158026203a089c025068e05dc16080cd053e004c089832100e20704129875e8227009408983470582033498a829e8227285c2c340f7840605c205fc0630ebd024e0ba85ed1e0901b606685ef1001019e4aa81db12ad00ae4ac800c804f173c352402582fe05e40be802b138a254c033803103b205dc2fd80f714820c8440d825d00e2196c17e8349148e296c012818f01262924013811514a61d9c0a28bf504fa168c1ce8e251db500960be8179005600c40ec85fb02fe271407b8a4104ba05dc19080710692296c17e8a4700da206c4a98067036200940de811514a61d9c05f8c091c6502fe13f82a51c5639cc05f8e1881ef05fc0bc817d005627144a980670062076469980250226291c0f980871812247a049c17902fa28fc0bf89c5077e024c01e8a55001e120a049c36706ca186ca228a1a80db0d14472402b805600bc0c7802b005e0b04033803103b20c747828a170bf203dc0bb818d10362704677833d18b500ae40382c100ce00c40bf817913fa00ac03689ef027e0c8418b8325063a27cc08c853901ee)) (q (ReplayFast.packedGroup 6 0xfa467384331ac6191466e82d100a215045d243e9a7ca0e741d683e8893700040298087118a2c143018607061e0f8c24d94351aad126e3018b050c0e0004462830f07c6355c9f28001030a060400380e10012180c2fe84cb09260e6424d86128aaf180c30383e31d764f9425d8b6d1de5021e0ed800700a6155c043818f07020dec13e83c30d8e1b241b245578302061476e8b0686cf0d9c02941db80a60e041b980b50546076c1b3cb051aa5076e0ed8053160a35ba0edc0b50012014c58281fd0c0617d414681db0a1e357c6a8864519ba0b4416f80511ae612749c541db80a62c140ed83671ab60a3458281fd223a38ec10c84331aa20ece3228cdd03c20b44427805111422daa1b3cb051abd076e05a86030bea061c0c08607073e11742898d4503b610ec788828d09ca282a0edc603016a17d41cf8513036b2fc46b7405383fa06d40298367076639647228e531c9237c432281db1cde0a342728cdd05a20b740288e210a82010445d8dc886cf014c004800700020e040c0837b070a0dcc0c280df01c20a84280888906ce0d921d9c053036a07f42fa860706e60ecc7018df71bfe19142ce808b08ba370c10f843b0aad0ece1c08373053e06d430185f50b52076c28981b500a60ecc003800103fa180c1c081870302181c1c281850ba2063c0d881d700720efc1ef8563017a01041868e950bb20a240cd883925b2177c29382751e85177e7408e2f0c8a24622eccea10a4e3aca0edc05300120dec1c293f306ca1b340ed45638ac60a241478eb28ac7066c41e93710ac6149c1d3843b1bc9158e74085631ba517460c481850002061c01b8d408b5306d42fa837b0c0e0e141b9859d011611742b382168b3b014c004837b070a0104112830d042e1b3c9d743b380a600040da8ea50766014c0c28001030e16a40c4859c8b53133c6af43b38b5206241d945a9830e06142cec0371abd0ece1448ee10302060c0c2818f0b0e13341d980ab0179161e1c08187070a06140d881d71ace05022b1c645093d155e0008187030206140f08a6516b2212496e83a707560efc05c80391a91127e98d92c922c9126e1bd83850cee085a1e1c00904a70dec1c281db99aa085a029c1870302014c0ed843f04a61a6c2198219002e0f0c0da838103060dec1c28373030a110c9ab8359061a037c0708127025209fc26682d10a824db47238bcf1d01076e0da8053078607f40ed8e450c8a110c327849b26ae0c3224dcdf11c920e041b9829f1ca639140c3818103060dec1c283a1111639742928e6f051a33741688051024e15040018d4f15a9110e11283a106c9076e0da83c303b63a046ff8645088638bc74081fd1d420a246a14443836a076c6ff838103060dec1c28373030a3a8414f83a10512222c77283650a4a3bdc26f844194f6027c58041db83b6000c002844106f60e1410b83a1076d11060ed8441000a17d42fe82250ac615ea220c0030302060c1bd83730885076e02983c3030e06040c1837b06e601dc03c821908661a6c0ed84410887014409482f4888317d42fe844126ba0892220c5410302060c09382d126da37dc1d082d10a823a246b88e7883b7014c0c3818100ee01e434d843304320f0c2fa838106f617f4005861303b6110402885410af250249f9827d031e06c40cc883d26e222841d583ef1b2e19147444441836a0e141c0837306f6014c0c3818100ee01e434d800b0c26076c4458433043207f4168829f06ca1494a04827d031e06c40cc883d10724dc496c83ab03ba365c74443c380a6061c0c083c3043201dc0078d5e8787014c0da8ee11cb2110474283c310924b1c0cc81b1030e06146af800f006d0f0e70181fd0886077416881870302060c03c8c1b0785110e0ee82d100a215040f086431e2e10cc1e1857515aa3c02220ce8503fa061c0c0843f04a608642198441109206040c181dd05a20f0c04b8126888306040c292dd258e0eac0ce84cd183d0f0e71a81dd05ba3a92029cd9f1b1606d42fa860708ba0dcc0458d77030e060c0c283c30876394c10f805313c2027c4e44053843e06040c181851212014c04f8ab4878719140fe8d851b364c6c10f884925ba4b1c1e1442b802200e21f4c67d0d450f0e0cc89411aa90f0604c835883df39f476b81171d9906d60da8225071e158c18641b586e607bc027808b071e07f42fa837b070a06d418782170c8e184c36686cf0fa60bdc35080510cfa125c1ce83c11c8a39247378e751be207ce1468e76836b0e3c1b293f306ca24fc1b981ef009e022c1c786030bea0dec30385fd070a07cc0008007188a085c28781b50eae4d7c21441b58bea180c622850f077606d41e08e491cde39747358df11cc23b2448a41b586f60e141c081b50f2907ce1c78365127e07cc0f786030bea0e041bd8385042e0edc00180970a1e09f41dd818f036a0f0676086751cf907ce1c083730542180c2fa837b0bfa0e147248e6f1cba39ac10b83b7012e143c6f884c5051a137c2588c6a83df07cc0f743658bea0dec2fe837305ee15e402841f3871e07f41bd8385061e0e840208dcf1b9237446e182170512191c73b86130d9e37aa0f7c1ef000e01046228dcf1bae37246e88dc30c8a2e2a0f7c38f03fa17d40c081830bfa0f046e78dd703de000c094857903e60d920f7c3c11bb237443228dc907d210cc1e18dbd03de) (q (ReplayFast.packedGroup 6 0x14425386cf05ed098620f839884a71b3c18242258a020a82101c14101320e4c96241db8c0e17f49ec81f6828305041c0837b070a0dcc21c4141840605040ed822504ea0fa2112c00504a5080e0ed82030016025c1294203875e05060a08db483df061c0c2842a83b705040ed839f0c0617d40c085fd030a142c1db80e304c2007413f859d000e025c262822508660c941958f431da6136c9f283bf074a223497d932d04da080c0f7432b88660c941ac919906f60dcc434933303de150402882f50cae08c49d887790d42231465b4325830e0614791919910c64b741d383bf0072358a112c1db073e0edc11281850302180c2fa850b01c6167404b83590656076c1cf81850302180c2fa850b01c616741db85fd012e0d6413083c10af64ec4028877909a108960ed839f076e00740a08603073e061c3038185044a0f7c01c8d56844b17f430184c5073e181c9f28b0507c507be247848d09b612c47a1414183b60e7c30185f5030206140a0809706c207bc00293f30302060c0a0809703de000409485f50bfa0d942bc80050cb21fea0f7c1410d8a025c0f7836507660c1419241ef8282025c0f782251ac507be0c08185012e037c07084cd04fe07bc2ab430d871a4fca129d3f306b105060a0838d061905061ac81db073e180c2fa8181030a094c0a083618b3a36820a0c359028200149f9414186b235840c0818506b2094c06f829d1aae17d42fe857b00a20b440c2818101c2133406f827f03b608940a0836126410ede30185f5070206041b981850a160a840714253801637046fa83c083b7094c0ed8097076e24fc1ac425383b6025c00583b7061a3aea0edc181030a076c2c384c30722126c0ed83b704a606040c2827f0ac6038426685571b620d622cec6030bea0e040c08373030a142c150801d01c1130e0ed859d04fe130a2cec181030a161e02d8d5a8987076c24d82530302061426184cd01c2158e0088d5a89873b842fa85fd0aae38bc2bd855116de014224dc1db0c0617d40c0818500020ecc070850b03df00249f941db876e094c0c08185071e007c62280df01c2076c13f84cd0936130ca2f83b31ada36c47608df503dd155e0c081830aad130e1c7818103060c342618557824e2e7c09444c3871e0c3430385fd076601241ce8d6d0859126e0c28181003e038426680df04fe0e3c1db82530c06060c2fe84ab0986122c45f886b04da0b44186812727ce0eca186c30d06b10f0e1e493e4876f0edc1e182531b6a0fa604b8181030612c41d78001024e04a4168891c875f06040c280df075e03821dbc37b070209f42fe8603098a094c0c18185076e38fc13a84b115de027c53643b784a60edc1e1c2751b690ede1bd838104fa17f430184c5030e06141db84b11da63bcc68a8d6a876f06040c18aef16c2040407f933484a7094c77243b386b2011c1b242539d8e06140c3825286cb0d640c0818306f60dcc1b282f70092049a186c4671bea195418643598bea1b5a129cd151ac508960088181030a016c070827f053a13342848e5d1dca05060c38185006e00e40d883bf028108460c38185006e00e41ee8586836b06040c2805b1a81021e0da808700a6180c1c081870302060c1bd85fd070a061422193f3071a002c002839303220634261830d0252049c13e877519ae075c68e8038836b021c02985f507020dec303838506e6110c9f9864f0f8a0e3c1c98261031a0844445845d0a4a247c353408780124fcc2fe837b04a633543da860700a608943098041031a064400380010bea06041c28373030a0d9417b8051010e09040da845d076603841ac43b387020dec2488067155a3a64352435987020dcc14f84a50e560e8c5078d40836b0e041b98c4509fa0a7c5f94087843a06fc04384fd1c76129434b83a30e4d021e30381bf0bfa10b430183e30732355a029c053010e0d640da8001088506d6043805306b206d40038442836b08941d9808706ca1b340da43b38bea06040c185fd0012002c1c9857902510d6658293f3071a355a129c6cd0d960d920edc021030206140a1850901c1021e02980870032076c12987e90449094e0ed86cf0726094a0edc053010e0c340208210836b0f0c006408780a6021c0da8261003a4d4c029801d04c20d6400641b5810e110c0298b0503fa180c2fa83810bfa0dcc15181b5004244740d68219037e193c49f93570a1e324c71d84c508660e7420681db07664f147528f111e024b4478643b39cf23a5c74492d11d25076e70193c51bed06d61b983810546021c22181fd0c0617d4303845d0a2606d410c864f26ae076c1d98dc31c0637dc702843b2742365c66f43b380a62c146a98053160a35bc582818703020a342728bf1141635120edc6030bea144c1b983810546061c0c08ea11ba63bdc7408ee11bfe3b9414684df14160eca0dac5f50c0e11741b983810546021c2218053160a0e140ed8003000a0d9c0da8ea11dee3a047708dff051a191432786a30aae4fdc1db830c836b35140da843b1abd0d9e0df81a8836b17d4303845d0c06144c0da41db86e60e0415181af00a506d61b983810546354c0da8d48810f014c0ed8b0700a62c141b380871abd0d9e0298b051aa1021e00081850302001c07084cd00a63b7413f8087118a0d9c58281fd0c0617d41bd86070bfa0e1424d83650a16085c6b68649098a) (ReplayFast.packedGroup 6 0x8467481ae8c5b00840d58b39031e0634310c34508810f0602383c08c3b1ae494e461b8ffa177410882608c3312d4063461788e60f8a303c001080e084420444178976105a301c8fb107518063b681e50f72086424c45fd8a7617d623980c68be7172434f45e98b8e172435345e7a26e450c26d913a88931124063408d811a05ca2f2c25f0d45177e212839c8bb3191498145d18b52422416e904c8b530b8c16f903c8a3f147c468459d9c7638e42e080c68b0f17042cb84b5075e031c108939e817b038407485390179158e00b816101c1155e00f88828a470a240ce93770189142e43188b723d913861db882689a71b2c3278ad687ab11c41ea83988997171c1cc8471054d130e25288870951126e36484bb00a111662a78c0a8887318462b8c790c7a494a028c4a500a23a0a220c051172110e60288e148233014408c442b80a2389a20bc0511d4d10460288ed88803014474843ff80a220da086c05102190ff60288eca821f0144087437d80a20df21f4c051169d0f860288b968783014430043b780a230021d9c05116290ebe0288458874b01443b943a180a21e6a1cdc0511c810e2e0288c7087130144660438780a233ba1c2c05107fd0e060288d2284670144119437b80a20ff21bac051174d0dce028862c86cb01441cd436180a232e21acc05116350cce02886208657014430c432580a2300a187c05119010c16028861685ff0144639402380a2008a17dc0510a450a9e028838a854301441c4429f80a20e1a112c05106e9084602882fe83bf01440ef40c780a2031a038c05100e1061e0288185080e102c1ca8e910769060e02881850f064df40008182830b0f1420c839883073a442054181883e0e720bbc0450cc105060c683990cfa18ca083c0450be5037602081651d7d030607080bd858203ea04fc3cb1105021e32283ee80c31b3c25040559042041a029c41f0c961a02028c0511a8236540c3818507ba074c01f40519b2a061c0c280511b3634546a0405182823504582805500a213746d286cd1b2a0e349ca80870c2501466a08b0500aa36141cf80511b2a0e340a08053070206040c1837b070a0dcc04f888b0d9a02f41088001001e35dc0a48d7f01ba01849ca8442817b35045828d85017a0502043c651010d027e6a08b051b0a050404f80bd8512363a04fcd41160a014c1c08373053e060c0c2844080ab36141cf814100a6180c2fa838103060dcc0c282a71b76144c272828f088101466ca8141030e061402a93e51b56350468a8b05044a00fc01c8d9b013e36140d884bb1b6a01446dd84e5082101460008d95071a06040c1837b06e61b3405e805102524fcc9ca82fa817b365425d84910179027e1b9838106f60e1421c814100a6180c2fa850d1b36137415040559b2a01540608395018234d46ca8141030e06040bb818306f617f40c28d411a2a366c26e84e109a613946d28dbb097636d41828dbf0f66027c4ef8abf159a11a42c8830e813f061c0c08177030a027c52589c514b211a42c9830f8f16105c4684305861a365205ecdb50282014c1c0818106f60dcc0c28d8f053e09f413a80bc8183050402983810302060c1b98d41160a36146c7829f05122ae40568b6880ab0a841df8d950282014c30185f5030e06040c181851a82345428685131b361b341d4888d26ea0314060827f013e02940538ab715860e8c24880550e510a860c08183030a2b1404f8a50844b061c0c280030071080e0d892ec83df011466d41e38c86078a0e4c64b0d0d037604d80dc836b08c4602414180a635ea06ec181030615cc024812880b7083c0c640539b1e181c30181b502820c3c02983df03de355a029c203028202641c9838103020dcc0c2830500b6038406f8501093a0a8400680dd1792014c200861281bb17d42fe8047104e15fa02dc305040605040c081850002016c071849d0726184c32886530885016e00e8141061e181c0da860300b60f8404c839307020dcc06e82a10d9a1fd43fd874506661a2c393405b828202641c0818703020dcc0c2801100b600dc07081c904490c16a2d8140840706d40a0809907260dec1b9805104060bd417c86cf094e195c30185fd2812132a101c1850302050404c8183025200040708047064a124c1c9805106f60dcc9c582f683b72fdc43141b5828202641c9838103020dcc0c281b503b6124424b80e301c2000400e82a1272a125c9ce85f5074207c432891c283e30e4c9f941db82820dec1b9805103b60bdc0f6c6cf0655076e028837b028202641c9837303b60e0c17c41db8302060c0ed41b5828202640c0818306f60dcc0da8051094e0c9436782f903b7011c09441b582820dec1b981b503b60bd47c482f683b706d40a0809911ea0e4c1c0818106f60dcc0c2820305420e7407180df093a00040ed93b105f1076e2b9939d03e207b40ed4203828202641c9837b06e60074666943f05f106d60a088f5013206040c18185036a0c1400e80e1199a12749ce8c4b04050c160a08099072617d41c08181030617f41b981850542038c06f849d0002049c9d883050afd06d60a0809911ea0e041b98359054206d21acc1410c0e02641c981810bfa061400e80e1093a4e741ac8203074201241ce8cd50859080e2fa85fd040610042bf4359828206140c08099003a038424e832b8c9e4e72192c37b06e6)))) (q (q (ReplayFast.packedGroup 6 0x56c03193890f66250c4c980ff02aa266c23289a281ff262c232898c80c70c9c197833b06b2153202fc005001600244cb899f135a26bc4d582c308ca1d641f9403184c64fdc0c8867d071a0e3c16681350a6e5074044875100620de42c085970746018c02f829b070d017e1668751019e1c7438186d30cb60ce407f8327067a04a43eb815b2712250c4a4899304ca259c4b9896f00be25a2132c5e31362266c4d189b508ca146c132415b8b5e16f44c14129931e25d4050896281ff0b341c340cf868e0e1a031c26327ee00140c882cd0a6e1d441d183790bda0e4c0058611071e191c39788c7019e2f1406f80ff0d4e018c4e040ff871e0e44032845c819f0e4c1bc838f059a14dc3a8861104c64fdc002819107461cbc46380b5001604d42cb82510cfa0e34a0e803100120e441c3830b03ae31a401c80cf025201641a886951dc60e4c1c689b5132a25c44db89a713060d143ad85b901fe056a1d1c2cd0f9e0e1a185c0051089017e185805e86f3098c0c893f70cfa14dc1c7838d283a11aa1a2c995065e26da018c3930b4600c2126c61117821d3209ac135032207ae12f867b27ed05661a38130826b0de418f82c9026a0e8c37984d906ae1d4c2fb85310a76514c33c867b031a009628b85ef0bee1c0c3aa83930c220e3c307839104c601c43e28525064e0d1419e894105360d1c353878703ae215c2bd8025009e03f40ac81eb136616dc4c241eb8bae174c1f985b513010566002800b00121ec412681eb13520b0c4d7815912bd0936002800b00122664126899d02b2256a0f5c58b071a11943d989b3130a258c05c8dfd03d51ece3eb88a88f6326844ae897d134a056605c87bf0ff20562337c45118f91826594814a8a7f1f5c45e44d985921bcc3a642cf8a7e0b3c3a8437986f24fcc33743798cde04d430486c506f219ec0c84291852213640548a2e85232c8457d8b09052228b226cc58b08ca0aac0548a3c85571f5c2da88a9065e0cd457c42918556136419a80bb04ce251443882908e8329b46168aef182a30f4611817d0b260cd4372c7d70b6a119445444d9866a1362304c6e50c120de69fb83790f611b9609a866f0e8e024c3a0825f031519be4e487510e9a17dc37286130cde4fdc1bc864f0f6527261bf82c9059a4fdc33d818a8f671ecc3da86e519a91efe19d87be8a1b17c42ff850c938f106406349c59d3a38243a5497b8d8e32623bec6c70c921df24bcc40308020ef2284c01f0a11141e25d8ea2820f041c022839b088e1ff20a6c14d035e352c331431386260084416814d0a0d25de27b8959896e031a4abd48d2625247e3c5891e92ab19446ef8001076a1a6c20345079a9601c227ac4f50a0e031a1eac3bb07720f5444b4115877604541dc40758b9e01d43ff4953813213bc07880e488b3190422c495180ca27024a7c0e50fca1caa312c6250e55112622b8448929b167c063494b858e0b2c0c749478c8210ec22c46d989b634641d594630db23a7a284c5091bbd25063e78299178124e649c8fbf0c7e3fda49cc6450c7a3f12491c1ad031e06ac0d2818c8d5f0064357491f82922e022f0c6430bc1247611d89bd069206ba134c28d04d1246632182df288d24260dd8295035123fe0e6818c91fb0a8c1b6827c91f7198c0c848e988762b741ce48578bfe215a472c147099a03a246dc4fd0952234625288b3877a38e42e0859719e2031a458c53d0a7217fc2fb93e5085100a63268028915f0cfc1ac451f82fa147a1ffc31307fd229e23493d0913b170423880c6913308240388343069a07ea3a7c53b0e9d225e2e382a68b0f0f2427e86cd07760ed400183c30b0e12a21f4c3e90c250afe19e8191031e0afc1ac4893a8ae031a445c27516f2388a444c36d06f209023aecd310eba20ea276c6cd094e12942ac84ed018d221e2b98419083a012425a80c7062e172c2e78c74862f04c4094831717e91986399936485ff113417f435388b619841a98ce891070af419886b11922008a310c03d18ee4f920d2c1a50c4121ce307887290f3011c43bc64d041e016c439c1f903ee217e0c88beb04aa198a42ec80f10960f1c28280c690b72fac42ac4391809214e20f91689093186c20f81ee90872f7c41f847106c901fe03f81909083157c3bb80c708fe1a7a41cccd9052e0d2c76e483780960e9236bc1290dae04ba417c6a30ebe1a7a413c64124b5036606c8130901f007c1dc4809a91a1b82403c80722fe13fc95a480789fa14048ba480184623834464479f8ae2129a3cdc8ff07391e0e35383bd0f7251823bac31319a51d0613184630c52024a30bc7c50c9e1a822f5c36d0289056e0ad882f1326131c36985ea8ab714bc1e58d1b0a2602642ad86cf28350eb629783ad0c2d088e9c4885f04451c1e2d783350e0e1efc9b787408ee71654188813a8ebf0d343e945a9a07616a48264757889a19440c284b7096a061c063800109ee377a313c33d06b10c5618a807105de085a2f1c3110bc511be0bd859527ea11ba2c4c6271a2509960bd858911b10476132811c87b30f649f2471b99ee1f4a382c5c502e5161638285851646160c59245858b0a162c59747058b1e164c2c48ce0855b02dc15680ec8db7049c09580490af11b5e1a081748d37167c346c479018d1a2e23e8e5a8ccb097c33e8bd3042d198e189833f00e1198622d889c8cbf) (q (ReplayFast.packedGroup 6 0x4f2412680a116660cbc3ad85b50f8102a60948b0f1946322c64e8ca1190e0c243eb85b50f4611944c9851e80cb04a4348869306d2320c0448579025601940548c8b193a32845bb8c9717fa02e43ec824a81530c04054886d126e1e8c05dc0a1166102a618082b304ee02841338afe80cb2a6c5278a8114f2055c54c4063815e1bfc1668359064e0d041a186c50ea217dc47b806300ca02a407f81290556028454e8a87152e1b9454640af8dce3352054cc3b185a2d846118c3d0b2216f423287b280c70b34313835906861c0c3a888f70bee14dc07f80630152028461c8c3d0e163052054ca9d152e1c2c53c406395fe2cb43858b328063017c369826327ee19f4323865b059a04d425586ff072e25ec36286c9059e1d4447b85f70bde00c407f80a90bee03fc1ac83430c4e018c0518265015e29d43858a66815f02bc031c413068a1c2c03140a9815202bc0bd84ab0252028c5358a7314d229bc3ec85e308ca24dc49d88d91182135c25940a9895604a420980bb19060d143eb85b501522bb457a8aeb144e2ba4232830719da147a054c0a90fae12ac0948a2f145a28ec515846502aa1d6c76d93f48177104c031870b068a1a441b480890af204ac07c80a9146e28ec50f81571455018e51480a915cd00c6166826327ee040c166805f026a098c9fb84ab0dfe1b143a885ef0bee23dc16786c912f6018c0678c8300620c84a0a4031826a098c9fb805f09561bfc36282cd11ee018c4bd87510bde17dc36482cf019e15f4313867d072e191c32d8031042a01c41a380bb022100c60bc83e703de10240008007011a00c2067c62704c64fdc33e8647019e15e40448691070e15e41f3865b06da0d1c0a284ab025200c608d834500624e244a18993114a04cc0548155147504ce576833b15d5046e0bd816e819f033c07f812a80c70b3402f813504c64fdc25586ff0d8a1d442f785f711ee0b3c364897b0cfa0e5c32380630fa61a441b4834306da02242bc80bb02360514095411b859a1d442fb85ef0af20b3ca0a811181f202a47718a3681f33b8c57940bb826604ac05780a31dc629c2044c403080e01242be40638bde17dc13193f70cfa12ac1cb86470cb6018c2be857901fa0f9c0f78049080e1a5404480bb025203e40bd81590236028c088411b82f6162c2348415115620ac3b980af05f904460bd858b13ba056c4ea40f986f205fc0be89c28177098c04840898642046c088835100e1018e32d817901f2022405d80630272091205dc15d017616bc0aa94112711057612280a902ba310a122caa302bb121c94f408982f203e4044815d154e02a4623415d8176055449893c9271202a40ae408982f2018c695405f84c64fdc01282cd026a0d5c3a6875301121c0c2fb853119aa1b2c36687150e2e03fc02f41798b0616342c58cea82bb16d454f40bb817629bc53884871d8a057205dc17d02f2175c2329389184a30446138945090e02ec27441798fae091445485af187d018e0bc806302fa02a43d984651851018e5508063154a121c762824482f316bc2da8d1081f303e461a80a9152903e607c8c3301522a4a07cc0f9186202a454840f98b5e1d649c48943128a264c40b87a102aa0d746178a6b01f2304a07fc321028901960bc817d149d017e13193f70cfa17dc2f7829b072e161403280ff06b20d04193805f05220aae5918b2d16661b9458e4291868a104c2da82452712251440b829108ca2bf451782ad157d0a4651680a915d503fe07f8ed1068a104c14882ab15da119457540ff81fe28cc5918b2d16662c740be86e480cb098c9fb806502070c9c1c340ff81fe0ca41978c6c81ff328c19a8c4e80cb05ec13193f70cfa17dc2f7829b0b0a03fc4e0804f18d20e1c11f849900ca0d4402c80fd020605be13280a3015e05765358a690dca29d2081c3a30e82040c0508a9c820716d49c48949106205740508a4e81ff19f42c280ff0cfa098c23585ef058603f401c8011001e05bc6348059015e040a235c64703ae20fc5eb8387047612640d7885700021022161c265015e0b0c0518a6a858705ec2358245188e313450485ab0fb20c44453429b84c64fdc33e83970c8e196c2be857903de01242038695042a0e1c4e08327028a04a407f8ed106f209940ac80af05360b0a0adc245015e11aa0acc15b02b111ae23282c284cb02bc1324379868a0de4209caf1015228d21bcc5b5048a4e244a1899306f205640aa8aec86f3119423489e4868b28f40548af681ff04a41a2837916462cb459980ff04890de60948379074730e40508a9686f30d143a080a1153a274c543846d04890d160bf817b13cd0cee232841285fb2bd4614829b18810b0e6158a0708d2091214dc465048a028c53a4265814629ba126c0a1165909162da87b282b70c440518a95151e29dc53189cf14d60914339415998662a4c0508b26825304a40ac858d0b1e2c9a0acc1291646165467141298b1616442c98b3081ff11942348a1280c72a4c2328a8880bf05e40be8ed1149d00c62da85bd14a22d8c0508ac4804b098c9fb8647059a04d41c886110726064433e80310dfe0d5c3a6875306b60e8c2fb85ef0a2e14c4126805f0af215ec01282eb0efd017e005800900be0c84a0a82fd02b201c202fc7030c221bfc1c9838d0cb61614067805f1da2018c4c780a912c5018e002800b0012) (ReplayFast.packedGroup 6 0x22c50a85a91ce21622045c19106960bfc22683b90ca2051468486c30d461a7c3e5877701160904201818d037a2e4a045c4410115130647f807085e3203c42585050d19061e22691010ca20e4400083a5030e1e5c9fd84c0810b113432885670c3a1ae412e80850ebe0d2c3b782f10d02000420d842107720f3e1e780c6810b113430e83910b5602146ef45ab889a187435c825d0ca20e440008e07080e33541be87151a7d0976226865104ba170c6ac41838792060c9f245a9a80e179410b41838ca211340c1459d837206ec03845958792040a083c045083e05442ee839d1a16041c26242bb8cc222146c040ed857603b22c9c6c70f521bea2c8d3e5027e0e62237c46f0d6646ac2a78b0c8a17008479a883f1c762d741c786c50ff6142c34b81570e4e09ec3a385fd199e1ebc25f86fe8b1f06340c781fd04de24620b4c04503de05dc22a859917de147c0b4857c8b1b0a2c2dd458b8c822e82014c02900e1162644486a28b0b133431242578a021fd202ec001007a00dc02e82571129160e321864120d5160626d8bf88adf201464683bc8ac7190c1458bae8ab7012404d83a48a9b136c480453989ba0312298c889280d148633f8e0e8a3f005c04042c5858a198a0e3c1c70e9218c4307860d0dda2422092c04b02ee07bc22a8737046e0494602868b00f9146e39993828a1744743758e3a88a7114c06344e98006001c1d044e18a16030a26cc65508cd135e1e384eb077512ce22880c6890f0f1c589448185963532237c46f250e155493e446f8aa2154c940446d90ce2062159c289056511ae2ac80c688d31bec37f85372509119639993cb170d118e36086308853000400380e4882b0d1ca1444138ba216a483282e120ed0fce14e888e87e306fc59c43df80420f5670b83cb28ae225c1dc434f87221c6a0bfc34f02fd0446329811080bf15d402f43a3889a25521cbc5ed0ab50de615e88fc86a7006c1a9435d841a22621adc4b111150ae632082b881bb17c406e40d5803603521acc6470d090d3e05a8b7e869b190462f42c3858606421a5c65515090d1604d8886868700842ce433f872233da19dc01112a500963148024866b1b145e143298d9e1e7a193c0970ac50c461c284e0813f005404f43098c9a32d2183c64f1d35040e22d810285fb166444e42f58a6a1a6a178c65116ad0b3e1c283b700190b0e1ce884719a10ace1469200855b000c00382ab919208c40da86530356249431381fa8537191490e42958c86522a148c5990b820fc42bc809b1da909de3e28bc084cf14bc24080c684bb171c2f9424d8962498a111c7c51d6d082e81a8289210d07de2f381f7241e137491241f789be1394903417fa2420a2c896417d87ae108c1cc413d867e222417a41298ade031a05fc7850b861dfa051d30912f605f418d86c70f4a1be4164864907220e3c1c680050726093405f8129027a028c266817f04b6097401d8f56832b17dc2ff842882ff0b24363807107fe0d0c3be872f0ea217dc6fc413d8c921e143bf85c30af617dc3e28750825305fc23c8e8c81471b1c3d2897b0df20b240be80090416093405183411205028e05f86c70f4a25ec37c82c902fa0934002831b0c921d540c48267027a1a04094825f00e20ffc33183270686028c3f282cf00761c0c241804f03ee26bc4c8897f1312261c2de81950486088a0fbc0ad12ca25ac4ba896d0a4211941f940a3800a002c36387a50df2037c0fb89a912de028c4b0426785920e4c1c6839104ca1df41a1838684cb16642bd85f1085102fe35c86c70f4a25ec37c82c902fa0e341c886490d0202fc1c3863308f210a42cc87a706861df2105c31b0c92082c03882ef0efe2ec41a68022849b1b1c3d286f912f60b240be831b0c920934340826504ce002c004838717ea0d0c1a7812684cf0e341c88b890ef909963d286490d8e1be44bd82c902fa0c6c12682650efe0bc41c342658c921a0423c85ff05920e1c16487c71d1e1d42126c6490f4a1b1c12f829f00e21f2c3bf424b84f601c2122c5990b7e031a0fbc393071e14442988e870e321df20bed3090f4a1b1c37c897b059206341c98009191e19243d286830d8e098c439827b00e21f2c3bf877d053e05f20bfc53b07bd05f617a817b067e12620bdc5990b824f1a0bcc4fd076905be2b480c682bb0f6c9f285390071056e1878419083a0ccc19587c282b3007c71c415785320a5403841558caa15c42014151883e098429a839c828b011400d83a082731b34254403f807e04ce1638c7682370bbc0384111846e010c0fb868b00f5040e00d83b881ff17c4328866e81f31a2c06684810731033e00e83e08177074c1ee814081730f243178537078502be0fc87810b4a37ca054c1770ef61cda050c3c907a901be03c88cf00f501961c986cd19a9018e003849a80bf0e4c02382f310fa0034098806f00630d2c5a440258322009413193f7059a017c018851702a2118a02fc2cd0b1223541ad403184c64fdc33e80250cb60b3409a805f0da600c405786ff12f61b14364875111ee17dc2f782cf01fe018c0948065187630b45368c2318722bbc3ec83110f4605f4232893b11b216d42d98c3d0d2230da032c26327ee19f4323865b00ca028454e8a9b150e28cc54b8a8d15021f5c3ad85b508ca11ba050c26327ee19f4094865b015202ec18087a31262))) (q (ReplayFast.packedGroup 6 0xc7c0c8418390b246620a2d05f028a41640c1863d0c8a4174827887905aa40e4137855109622f9a0c1d05120be0bfc0a2905920a2417c59e902311be237446b860b11422e844358733071a361c6c184ab095a12bc1ce93e5081a0efc3ee86610c3e40e40d8824f1812063c804826f07d623e436f826b08c210f41418287032d051682f905107ce060c83186410b161fbc0a281b10cc20efc9f284ab05ff09d44ab4145831e06340a281fd20ba083c482904e8307417c82883e70306063c13a81b105fe0dd64ab93230cc10bfe1f386410c7a1914831905d209e060c16a42a18976028a12ec4252865078e36780c7054213ec2544183a0be33e482e814584de415c32d863d11be23746dc93130f121e2c255906320a64f941ce84791c3a193c25890590d9e1e145a69050811712c413a87ec811338e41e783ba810b01242b0840a80cf19442268085003e203c28482ff0112019c17a82f080cf1134042884b09e614144078509011211fc06384cd07fa012400f82ff00ce022c3288421080625e42a0859b0302123c45c92d90d0e16bc0fe8145233e078c8dd4145a1320df48334085828a060c0c28375010a09062008372830709040c1906684830514033848501161134328804b0f86220404241458306019c274844d0ca2051402483b31c0e101c2a0856d0ac209041d283a1086211e41da84cd091e22fc43590670092414c12e9078874319440c1844d0092381c2b68561080e09048338049070a0e821d2c44d0092381c2b08651080e15b412083a1002a3e1a1d1ce712405060e0338651089a022c0c18e07009200046ef84cd06ea42641be903e86eb113470380011bbe0ee43288403083e11020c1c3a306ea021622686511bbe021400081830ffa101c122841d04810dd61d1854100ce1214045844d0ca2133444083f9074a22b481f837521310e961d18067090a022c2df8ec31ead0e8e2268651009215b42b083a1080e00541208f5687172a2c87143058e42320a120c44d030a060c18280c7076a13c420f824086fb154c1ba408580ce1214045844d0ca2377c1da8001002a2ffc70384070b3215f4218808502010dd632182e318c6303c45c87b925b21a9c10c824685eb18ac70842f1831a2f542d4425d851209b416886b106621ffc5f642458b8603fa120c08b089a1944044847b076104062f785bf07ca0ed2044c08b089a1944351869f04ba1d7a033c44d00ce02241208101030a06041ba824500020f1c1a58e068483113488082f50002381c2b2849107450406045844d0ca204042f88241077205e400083a5080d09062f8808b089a194423c847f080e1a8c34f88c309fa1d7a080c24505e2113447186510912449c045917309d2051425187c308063a8c27b84eb143201642d7824122de031c8b6878b0b4e16945c08b19020232ca1a5c56508d50916226865107720ed400084eb1c0e091420342f1889a238c2b28559018e0f447c34089889a194417884030116101c0008ddf0b7e02242cb839d211d0bc6033844d0ca20bc41a58ddf076a212c000847922d2381c0c183050b8631f21a5c2f100ce1134328834b22d206140c1844118fa1724153434b85e211342d5880e85e3019c226865b0842061c42584f305e1019e1a5806706fa107c847437d8696019c045844d0ca2051421784070806000402485411bbe16fc0448597030246e488292a1247e052432182e302122084411884d125e1802033c08b089a194403383b91bbe14bc27e84f70482100c2ac837d018d0906210838a80cf1624328844d011613a40a280010042381c20385650ab2106c27680c709d60ed429d85b30d4e1a7c35e867d0cf2019c1c2824080cf0db41b780668b671d7c3e986a306da0dbc33e867900cf019c0c84589889a194488082f50002381c20387970aca0e2e20d80c685eb113432883b91bbe13dc24882f508050d2e226865107160d2c0c283750002381c20385650ab20c1406384eb07690dd63ab844d0772377c220839c8697022c226865106ea101c20180010aca15641dc8ddf0a5e13f41a5837d88fe20ba1bac08b09d2113432883751bbe0ed400084791c0e15941be82f509da0ec62c48c7c86eb022c226865109fa13dc2758375077200047038245074b11ec417437589ee02d40a28651089a122450c808b09d20ec423c837505ea0bfc2188ea30b4a0e942d7c9290b5e0b8c16f91a48b5f4efc8cf43a5a132424c8078059207e247c84a438b889a0e941c58e0700020ee46ef85aba11e11060c183050b9203fa1c5c3a5011611343288599088215b41c5818503060c140638c7d076a13c42c4c75f0fa61a8c1b88d2e871711341d2838b002a3f82287c2df137d11061d28599011615f42f885c301fe060c21843a5a11e113432884030116101c0008ddf0b7e0124761418790a6460a045c44d01160004606855f0ad6007c27483a50ca2101c22080c7030e43ac04580151ead11062ff847b08f2175428783b4811719441c89409089a022c0c18d2d1ead0d2e06384310b7e100a09ec90f11ce1ccc6f1870c811711341dc8ddf0a5e0bfc4378651028a0d2c220840308f2022c210841f018e0f9418385e90b9219e43c08e710279022e22683b90ca20d2c220840308f2022c63e87c90609110622683b91bbe14bc328856b1081022e17f844d077219440a284791986) (q (ReplayFast.packedGroup 6 0xefc1e0871720050f061f386450e0e0f047e545e78bce0e8a34dc69b0141179e32085e70b5618b428183b303620efc7b287179ebe19847b145e79f6a0f9c1c7828d0bce3e3c04d8717001a028403181448e2f105c1f381450d37105c05c43a38d360e8c7f3469b9eae1a6c73892008d370a342f38015071e1a6c8c7809b001a011c50691d48d3700540de866725f2395c0d645e782920b842aa89e28b170a3415d43e5844a162a1c5cb6d21b103d627f801f16b603d201ac3e70c821cf439a8e6321fd00ae015808d0a7a016c01a83e48057011c65b802a861318f432092aa8057083c01583088603063c78f81908563083c1c282d507aa02841c5818c84430c0415882208aaf1914320924689af190492a416f871e4e5207ac8e30aae007c04c84ff013e135c0b7808d01ea1a6c07d42c18c7a190494440898bee17bc2758088817302e41e182c10d7e19c2160c0b90d7e0b02080c5e702011c56322864123c51c3632292368e17155464a82e1113e4bec496871e8e13191432092388c330f0430c45d38c8a3f2a1e0c021041e08c446483c10ba51c1e30c84428e0b21a442782df1b891bce38488e082ab12d40aa424f896a093a157c2af0e0d078e04c81e28ddb10641ce4671896a25da0cbc5a5032d0c5e2b983168b6b1b3446d41c9883e07222d1c39328e503b629580ec8a7f10741ce451b87262f2a25cc6491a6d115e3208670858b095416240af8cae02ba160d37d2832115c21e83c283bf0a3449e416f803e13fc04f84d702de0b042e781de84e7026c139432f818e026c2ae84a30b461b5a139c55d0971077ea1981de84e304f49bc42238036193c64d86a70bd2088a0d9c28b11f24bf46c0851b177e09cc138832f0b6a06cc29f448b89be02964069467091602943de444b88964e8a270c88d25ba4dd4270405f8136017a06ac38f01a91bae32285fd8aa217f2373cc091d6d1b961c78cd48d87010436142219b8e0882105c28b0415097612e82048dbf326c403917d16e64aea361c38d25c519569f98f7a8aeb4fcc7f8405f85e6011c1c9857500be369a2a4d3f31fb103661c687f280bf017c06c800c84bb1bd405141e38d9e05f412e8051096a078a112d36110d60892215c63d0bf9102e21c8b0300e1094600a8e1e826b09fc0ce82190c2e1a9c23a813508ba1704128422585161c8a092c6cf0ae219540038549081610ac20e84a1044a4f92088c125002e0442360d3f32095044622a811103dd1ad6025858d0d674ccc9b884db0f1d1a6e1b781728d1b4dc499983ce8d1715ac27345c9917e22441e7c3cf1a1910ae36784190b3e107c2b885c9000e10aa2e4c5710a0e2ee41e883198b920c62054c655072202a2342c3bf04011a062b587c28cff026441b40a98152184a33dc4b709cd19ce0218237180919be02192e48cc7060c6e5888a83c702640f1463789764f02319c2df141a18be71492da8c57512486f46298d721a0a313cbcd0c150e861d083b28c4b44b48948d8122550bd60108103171e0bd4672461980421864329879d119208c441f82f50ade1a8230cc6531001183e8e58733239d17f62fe93308c03153c39285fd89564bcc1ce45f5a58e4b743e2864f0336066413f82190a4a2b6c35345f387361be22f3c3b309fa1b3434c84a5096a470c2f2c5c308d503c61ee80f089874cb49ea8b7a820313f436686990986129445991c3002a040215cc2b90e761c922eac5d527b9178e1458b6c8173373499380b9284517761c694388baf191c9ce43d5802a0f520eaccbb03aa34fa1d9c3b305f9175625587248b5b007c27f85ad013223422e9c6d50eea06422e6c4b104ea32c22e3c379031d16f635a84f10acd16e606f8c6701c916de1c38c508a07210c1cc43bb879600541dd40f187d603c42c843bb8776515c28182a68b6734843f583cfa64635d20e3c6cd0726184c0df83e1038e063c5ea841704f90bf620b841b280a135c17e83bc876713f427b84eb09760f3c1d980c68b5700841f045a989fe326a2d3c63d2609166e2b5855f27ca0e961ed83a488571b3c218842d097612d432a842b0631165e238894c856f13fc04c84a2828b416c82b814520c100e615b80388b1317bc07d4561867a03a229dca150d4114d66a381308a1f0a2c5af45098b8a15fa279c2dd1735023604680e089e3173418244ed868e048c38244e9841e0b0a235c72716161cba160c4ff0132007c06040f581f603d4160846a89cf194420184b3888a12ca23fc47f04c112be170826a88a7192c1914447888e114a256c399073a2ea41f0853507c504062f8810088d7026498744618bda17bc262424f896e0d2c0638409049e001c25444418c1a1a8a060c0c101d105be04d843708f20e541e3816f094510f62cf8618886f16642cf84a2832f0cdc0cb87b487fb0ff49198b3523410ff621b83fd05c649ea21bd1a705be470221acd0908430c6c10b434f994e0d3a20dc4bb0d921282202c4a909461b2440a440183222fac27343178092026c18b43fd85c20b7492443eb802200f21ebc25f0c6d0f46296895884b7096c6bc43cd879a01141a580c7080a10d404d806e879f1b245ba85a528090ed62fc85ff098a0ece1e293e4874b0f5c0634155850e12dc0aa85f507310e861e4943480df01bc04a8ebd06e210da143c41d138d0a0e287923c849f16fc2e38402832f) (ReplayFast.packedGroup 6 0x1bc93580b90056019c03c807b28b601bc8f280c52502190c05340c5817200ac03c807b28b601bc8f28645014f0a3c64d84cd08b6006c05393051742191c9ba891326c203143899393028e1ee410c807d0d4a047446540a7851e4c145d0891326c2249c3c1407b80f2516c037923080f305bca2d807900f603d4053802b19361334033845b090a0e7c0ef86df231244b48c3864505c21554197892b190a08648c287b90931077e14581df141a46020efc645048503d6015801b0fd2516c0b7806701ea077c32286432581077e07a807b0512516c17e816e81eb01ec0b7802b19361334033845b01ea18e432281df05ba410a07ac16f00f6516c03c802b1936133407a406f8056326c27b84eb0206116c00d9457079619c4063806f000e01441ce860d084a0ec207ac289263228346be82dd0c1d01ee015801b0fd2516c03c816f0056326c2668103077e019c22d80b909e601ec8909139228245142aa892b0442191c89f407b80ce00ac64d801b00f6466c917921b0c864804a2b87050ce2228407a839c80f713cc033828d107617641414079a8b605bc0158c9b09ee1334033810308b602e400d838f0d9233542218271065a0104139826700f601e410c81470a462e849b087ef033a0a2c14a9188865b02e40b7945b00ce0e3c3648cd5088609c41d0832d260a4bec8b8828b28864f5c897432d80ce110c15842fda5fa283416e91d085630a242d792fc84e30e84015801b0fd244d490084f32879090e145931905ba1892110c067228644f489c91410c8a09c20b7c02b00361fa40b741df8512180c72a930c82df00ac64d84cd00ce02e4a2d816f0442077c8a5914f22a24534664828b1b01077e05c80670056326c26682a528b605bc11081031d3a13dc275801b0512090ca2b8671018e077c8d1925d056251b20efc02b1b12013c0ef82b18bbe110a121c2890486468c92e8e3d24a1090e6c484cd009e077c12184d72495090e14480591b12133402781df04861ccc2d78c548487209c9274221a3b2477c89891db23c21c54082416f8056362464d84cd00ce013c1c786c919aa110c0b78221224645445c1915284430a240ef91a324ba24f492b41df85124c646be8bbf0c1623e49bc87db10224b1c062819d065a090c110416fa3c644c48c591e103be47720acc289141903d62068456817300ac00d845b17ae0bd4a2d823d0ade1262053d40b0055024600d844a806b18bc97e402b80ce00ac01a80a7222e024415840a7805600d487d8703056203d486b828d0d36029c879816f017243b40ac8b8a82df1b3c0b740a7805600d487d82b101ea435c14682fd006a00ac88890fb056203d486b828d0e061b3c1d990ed054a32bc49f9115138a1ccc4458275014e306453e82c70a8d0ece01a802b222203d486b862d150a0ecc0d886390b164452158c0350056440a0acce5f0e690246a2d809081731a6c30c402b817200ac07a8035205902e601a802b28b6024405c83d51ff502e601583d5006a3f44015945b01220e8405c803502b2186415883d520ae2e2c27e8f6682b300ac1ea80351fa200aca2d83a107aa00d42b1828d02b10a0e8ec8a0d2439056697e88f908fa0b7c13a924e805700ac01a83d31fbd00ae01a8159050600ac01a929685071b342d6916682b300d41c7802b05064a5c0a4c6cd272900ae01a926128b6157425281490516194c28d80352532459c94a84ff0132007c47184c902b22d6c01592930c762db22aec035094a516c2ae45639f7e190c7fe455da4c24a642b1923c8293516c25280350506194c28d81488a7b42cc27ec63b21590526147926125224a6494a87330292410c023822516962e84107863b25250a0e01a84a528b649841419298894b00d423591f688fb2db495f446b97523d5a0a4c28b02920b84983931913c6218c3b1890f0e1d0e2e0928bb8865f190c5f042fd941a44620bcc86b10310406321863281b70a3c6c04035a8b600d204fc17501b60db40874035806a13f436683e7013e00541de838f0c2602442da84330c72026c84c90790e1640fa04fc3e7006a3d5c048c6cd09fa0e3c2c382fd012204040018487077a184c34b846a812313f436685ad013616d434c84a5000215742b484b5065e0f142248178806b00d4048838b013e403a1e0ccdd03fa32ba1c5c03507ce03d47b88091806a0f9c07a809120f20adc1c7801f013200341c580472132190484b8b83207d0e2e15b85572132312483342b79ce2414a048c38f006a007c04c800d09fe02442d5883f199e33c429e87df056e13b40704091871e00d400f8099001a3e9c7f28fe71f9a0a2c2b19067008e179c7ca4039977e2d1447c4035807200d486990dd21b619040488e7121a20a2c86a86370715024601c8f69006b02441ea803907823dbc01a8b8a8783024401c8f6b1ef6140c1df862d036216ac1d983c10c821c5a048c039012239c4874803517164032048cf71007311f400a8091007240a22f3c2e10aaa4c1c98689e310d2015c4508c9488fb02447a643a3851632ba048c5e7002a0e8c83c80398c6e0f2c9e088ad096a00e423e809128f2072c6b245e79eaa0e8e1d187070bce00541448719051232bc5c5863d2192083c2ab471987964f0445684b5007251e465747079ece0e8c2f3c64117150e8e1d183d50746179c1e0cfb70b5618b428183b30362))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec26e84d28a4b06440c7830104b604ba291c1d307ba003c310451991424ccc67f873b1841141e16f80f489ff136c70040f183a603c227ec45108721a9227bc3550ea513ce21c8653008e0bb642d81fb04120bb403842038322063c0fe8202876b00ac1da411580560452245c02b0f35049e04b812685ff17bc17f43e7851a122a0b7c3e702dd13ae1f38014896f12dc29f43ef922215ea06dc4e501b50cd6329851a8487136c1128242826b1f14327843b07ce0e7c1f788bb1136133496385190a4a0cd409a43098c820c2226bc27f0e7d134e99993710de20eaa16dc5ef08a20b6a07fc7cd01fd132621d8c0a894b1b341c99394892b1ccc6dc80b10db90d2e2d88419050e0d2c244c4510f85034e01580d286b3107c1ac44818516198a205c657081511f62ff885718f90ec632290b2848b19447038407048a10641d844658ac619042e941db89ca076c41d437da6e6136c219837c861310ec184445ba7ee176a1d2c68b07490c5e328809b009215cc24489bb08a20c5c20e86d70bd605d21d0c6590741034e0be80d287170e2c838863b20ed0e2e321863f21910c6617584d282ab12dc2b8838b0632055222cc4590c7a1c3222ccb5124fd034e1308151083e034c1a5867a889f011c06c444d9ec218ec7b3444b8092186a1acc35907391126844864320c90f4e02382aa84570f4c91c863b246d070e11585bd03850b6621d862705b2302a223d0b127e642ca1e9c6430c7e4a22158c067002909b6170855318c609b41588108830b112442e41818c9200840c2841f07a60602218c38d199510be20f89b8882b06c434243f384ea37521e9c44d12f10f3624d90728797191c2eb81618d4213c4351412782c2049a085c10b175902fe3ee85511c6d028e32486c701461e9405f839a8783137430592eb26e20f020bcc179117d0a6e2b5829a84a309ac99a88690956228412843c1895623349f240a589ba02921dcc4db09ba40d2085c019047a2f5c0bb84550ca2042c08f8b430829029e38480a724690ece98292fb05c209b437b8c84874313749828b55265a1e321b5c4e50e22052a042c0850862101a1abc5f90bfe131209cc09902710b3e04c82ce815f0a74057404587260264022434d89de031a056c69d015902be00e83f301ca120408740ad815e1b1c7734055913e02b402a432d8f4a0d5a184c34d095623a217fc6c50e8e17ca17ec6590d690b6e21787c30ada0a1a169c4950e55011602292e48273140409c42cf8d9a007414e8501129d0ade26e8d24856309fc472424f883e192c3678529049e17c40aa41c189b6107c0e0429b808a111c606428f80920362141c09b0ae6141a139c4b1172909c600381070c35099e20f9404838309841ce83bf09560b6c1d44029887200a20a1c143053a0702128d41f07d90936266843326f9090e45f93a884470004050401587aa005483c416f87aa05bc00ac3d5002a42320acc4b105fd00561ea8014817319d480f406f871e241a00ac2b700de0054111838f017242640ac8c09048505660ac902884870b7c3228459263219d421986052215035610f87d4802b01bc15b802b071e088c322801507a64a6c06a93f325490356145850f220e3024245916a802b088c03782b7071e4fcc00a8645071e19d45c5930526f24bec48992c711ce03548858c0922e103561c7828b1c4609bc0c781b11c5a086406a8c09127e119488440d58056035486a422380de0adc00a838f20ce011c43c800d012e424c31e813d971640a2037c06f207d04761c78b9880df0f54037908c82073c9c13540f585120f0206ac45b044501be1ea806f0172116c0818c9b01aa0efc2668bfb116e0f4c1c782510c7219142ab9241127e4fcc921813d248901be07a811d00de00541c78e1f04861904483926c848701bc935838f01ea047487b8e7123ca0f4c932855101fa00540158e1f0cea1904918926d059e37d4062926904de09345f340f5802a01bc08e80f524cd05be73891e4823b01bc015926280df39c405c811d00de0e3c483816f0443190484c416f84a202e2037c06f002a387c3228641044224fc2ab816f255908861e990970516397c920835b2485077e43582d282df0a2c72f406f8aa20f4c07e801500560e3c8fd92011c3e191432091d524060b3c6fa80c523fe09bc037411d8172047400a8e1f071e4fcc184411d817239c400a811d0612387a08ec0151c3e0f4c49f8015023a18f495192a906b64a9a08ed1fd01eb18f470f40cb80720a2c85d40c58322083c02640b98056423a037cec917cd00ae01585a900562d9c03740898c860a6a03dc58320ed01be01580d500dd01e614688f9182e2cda037c07900de00ac2ca8b9d1f9901e6015806f0b2a2e747f2806f00f200ac2ca807b0172116c64d84f728b602248a3844300361fa498c82df05ba44ba05cc07b0056326c27b806f0b2a116c03c945b0112110c015801b0fd20ac203dc02b00de2e7405c8fb5005601bc2ca80b900f644d2044c5670ebe187203dc06f00562e7403c80b900f6516c7d5802b0b2a006c22d87e90c8a0a34279883b195221a443282191142159c8c7920323fa1554065845680f700ac2ca906680f300ac00d8089089e0dac63f83b91a5a183427b83cc80df00ac00d807900f6516c3f4806f22a901ee015801b0fd201ea053c6450c864a0203dc07928b6) (q (ReplayFast.packedGroup 6 0x4f74a3c803e814b00442da4045817e0ac409380bf008a02e40aa81870c7e04e4052870303b62cec0e585b30b2a041c85b41cba142041c80840a582aa10bc05283e7216d04e60c3863f017e049c02280b902aa0e3406a80f5027205541c693f3218e0544424841f04c2041c1388001073a4b9c1d284cd077217b425f87ab011a07240778b53042a1e5209cc155071a21bc14784330271061e05f8127008a02e40aa81cb030e0a2c1d181fd19ba0b740edd0410b6641120c3c127071a011405f80b9030e072e0aa89b910de15dc14780490832107421981cb05160e8c0fe842719ba0b44095812f0b9e000c063895102b9072e1c680f50273035427093f3206903d69f990a481730114093838d017e02e40e5863f0c8a42b484d80f520860a2c1d185b305ba04e43ae81db05824c342728433077e06c410c8603073219943dc86a4839702e4022812711d60e340c3cef50d8102e60228127071a02fc05c863f0c8a42b405d909b01ea16cc85490ab0d9e026c24d8481215d04e685481e3205903d63aa844681732e2c05c40d5a7e642ea05cc127008a23ac186838d216240d433a851e814b0e3421789b9051e061c8bc93f30b664612043c17d04260a7c0514045824e02fc04380a5008a190c209838b214e413405d80d3083e041c16190bd0f6e407c0fe90cf043e0cfc0ee846d219901160938087014a02e420980d501ea1f5480f90370432011205cc2df0bb6208c283825d05be1f5410c80d50a0e080c0c2900702d24082022c04502d102960438127017e0124424811f07160a3c1c681cb0172029208fc049050502e616f850701aa1f5410c8049200a11540bb800f023e06da043c127017e0ec405c8087024e02fc20990b3209a03d4a328be3206e42f486780990272177c36688f5093607aa043c12707620b7c2ed93331046141c043820304bb3bd4810809909364c04824408785be021c8218185830a154c57242039dea411205cc38d0396080c12e80b9216509761c68f251812029685e80a5206d080e16f85db0a0e0354999820305be404c8028097010e405424d85ba8407176c9998507071a3c94604902d205e021e043854f016212320e5d0a705be141c06a902b1812404209ac65102ee03fca188ec2824f02fc15881270c8a18e4845825d0bd642449cb908d27e6425c09a903f1676510c807886302ee3bbc2b8908e826b156c024854d211d049e77a85eb207e049ca2d908e824f17ac12e908b04be049c81480a585120292093c0bf0bd60974845864f0326080c137812703fa0624a2382d118b6403c24f850f04fe0cb484b41278022025c013908d17d206341d1812704fa072c84b8135201d097e13b825f027904d617d85410269080e0c78be50406072c807829f18b509de5ea81b106ee09bc18d827b26160e8c13f8277212d097e0c88203201e010417585f2824f01045f4818d0322072c14f8c5b063a049a12ed08b017e074c5ea84cf141e17ac32785e50bbe4fec12e80050842206ca0382f104be118c01d86a108661cc41df87b9074e223484b891308ed0cb60c686cb27e61f1429880050efe1ca41968d288c0b09742f245f38642049a2f5c0bf0bd6426432182df01aa403c00787e91dea40fa2f5d08f2132190c16f80d50faa403c10c8507205205a484680870a9e02c4998411f823e02022f3c0112009177e2ef85e583a6283c2678bd5086a09f416482048bbf074c507874517aa118c1028216817f3d547a980bf28b602fc7ab8f5d0bbe3d642f280671eb517961c6864528ca3d3c2f28f4d07ce39322f2c38d181219d47a545df871a16cc72640bf817e3d4a141c8490506149604d8524817f3d5c05f8f670c860b7c2838f4d0132126c9808f62817f3d5c1c68f671eba190c16f85070bb603543ea8f4d11424ccc7a58219181205a47a780bf1eb5176e321870482ab049424d81548653421483f9083210e136c31f8d2482ab1b3c127812502aa0ca22ecd06920da16cc83a45d3a14642e42d990ca8a4b12dc02485730a4a10d47828401025d16f631d948d04e516ee980901a88a7107c0a8835904c20e741f1847f08a516d604b80268b63109425f839c89c30a2426e84e111a516b68239031181240622d4c1971a021be22cad01d0b66405228fcc09203912662f7852f0afe106a23bc28b0e1d0ec632183b088eb1944a184037831a2f5440d803683d707ac8e1445f85ba3e82176d0990c76424a173c04708720bb2160c2892621023e119807102ce023a14ac047041a0b9c5d9421b858249fc31d928083d717bc2df85e4811f010c28f843f08ee023a012c3870c8e1b143e784990d4211d40f580250df5081e5c59024830b190c5e340878a9e0b7c135944710d2219445092d926fe061404382950ed6117c10d82068b170b8c2aa8d5c8b0f00547e8458399761d3c102457b971640aa13bc6cb04ed14c60c7818d084214c412f86168adf0a2c3f584db03be12ac48b8b7c8ad7193c3e5876f070e1a0a2a6c1df0a990a6e2f7829a8a530a2429445678c7a103a260c3870981158e21c86a68abb115c62c84ae8aaf155c31e8641257111ee29783e2839b08240e68d6488bb1a84353847b08b914ee32c84390a763b3a243c48716ba224a2abd2b10c764ada2a3cb650036121c04880c68a7f32f487c41858a9e33fa00fc01f28ae061467890ea8a53) (ReplayFast.packedGroup 6 0x193402d840103ea06c410c937b0c8242142e98083219903661c690b9218a18f428e83c10bfa406c8198c09209102ce05880d9032604ec13a80b30cb6083c32682d510f2016c5f58d0904fa0c7c34186b921c600541c683a301ea082a059c13b016200e406c81d9027a02cc85084eb1ec102ce31e8b8b016504f684e84eb1eb904ee06c80ed9eaa005483d40d9807202c40c980d9041e19341c282d500b610045f5821b03ea34240d8827d04320c7c0cc8683107a20d435484830d724dc446b90e302ba16441df93ad0c46405a06cc0d9007202c4076813b0b6604f209dc1d9027a431c6c680b281db03641c680390162076409e84b11b1a1c9405993f3219102ce258872504ea18f427185a716da4c042fe88090a86202c47682850dc61e64172887528fa27ac076813b016504f685b863d2602147416887372029036601c80d9027a02c4107805b080206c436a8219033220f4346907e827b41fc2b3908281b300e4843838d20fe12c439293f3211100e601c90af0162333401c908d0072036482181dd016204f410785dd0d9a0bc61d190b0827b42cc29e8b4681b302c443c80b103ba00e409e804710f23d6c29e80d9171640b201cc03903ba42541c980b105e20e0c86642f18056428c1c980b10c822e2c28e90332036026433742219eae424c848820f141d082e82090a72142157420684e880bf1294863403983ba00e4058805f04161b3c110863d0726095e849820f07460c32110c27511f20a2c144827f1eae40a484b80990676095a105c22104ea4c1497d9099095e40fa02fc39301620e0c0ee80390162017c107864d00b610040fa81b1043250c41d1937b0c82433a02fc2750056017c2ab930525f6410425790a680bf09d417893050a3a017c97d8043200e12bc80f405f84ea4c1428e8b8b25f60e4c02f820b013240842579036841700343f885e680bf3d3c2578f66807302c443c81dd007202c402f813d808e026c1c982ed1eae0034008813c807300e405886532862011c02f81dd219a0f9486540398162194ca1881dd0162011c43c805f04c20364105803905e3190431e90c884c33d9422685e283bb41e40ee9084843710046b441dda8b60772030c6cf00564f941ce80510fee11e470e8099085a3ad403041dd816200ac0ee820f10f221dc02d84e90802010c0d8840d0daa086410d926f24f62aac8d3421b833220f49b888a1211241f422b86410c550776015907b0162194ca18821b000e422484181dd09560e74206814f03fa10040fc41dda10642240ee8f548437086c305937104c212ac9f2839d077e11e41d4842d099a10da130c21b0162194ca1883931eaa1fc413081dd24fe147487e41dd8436237c46e87bb04de0772130d2810a3a43fa0eec4cf03b908ae36589348163011483280b1017e01141ea9078816302c4115804505e2029c83d839127e641e41309085210e41fc1df84b106050bc6058822b008a02fc83c813901a508ae022822b20f202c405f83d5014e0ca493a92710c7e0bc429f4329816202fc1ea80a707224fcc194422ba0f24214058815508ea08ac05f813911be23740eed087210642040ee9088860319547be42fb822e15220f1c2df01b7191471840b1860202c405cc04520f902c605884eb017d02c617d80b1017e011483d80db0172420206dc645210a182c9999079071a4fcc8438d1f20fe078c06d902681630bec05f8045014e42243228cbd201a3c9483c80b120790c369f9909685f70114832804520f2011422c80bf05f641f41c6908327e6421c65e8117001e403217dc2fb008a41e217dc2fb0603011483242fb817e005405381390886011465e8ba126f21fbc473900d1e4a4224840907d210640f4555873914b90a6e84a908b05363492178c1770a8221442cd42eb81e20b06291803e8537136c84b42839cfe03ec458839c82c70d5443f407782c601da13bc7252131097e1da83c9078650642c8859f06aa34fc216425b8322096c0c7425d86020c74101421f9a1615e2103c4610fee0e72101d41317ea0e720f5d0ad0f7642ca0eec78b0929076e7b387bb1ec1072e85387bb2141060e82687bb208d047e80b8957203902c696a8aab25b2103452e81fd058502ae03883871e5d029e02280bf20f204e4053844920f602ac65e900c815741fc83c81070782103c8139087051e04d2053c04520f2029c844907f0c0241f203dc29b030d011605f82b1008a02fc833813900f602c4055815501a60e2a055d067071a41b40e580ab071502c603d804520ce02c408f81550826081c9808099079902c60229067071a176483693f3008a02fc833807b20ee081c982828f25f64cb481d84af016233d2055d0771092107c024839d2076104c255855319ea1adc45c80ab103d01ee0229069017e419c09c838d03b641ac837807b0c7a4fcc83885d920ea078c150828b204a41cc272818283b70114833838d03b600e41458e6483b7076c0229069017e419c835907703ba40ec2098555263241d436682070a020eca0eecf250a3a402a0edc04520ce0e340e5804520ce0e3483585d920da41dc2a7842b09c641c446a907283974fcc2ec4187873a4f941ed8286827302ec0e98a0f099e0f749ee843508421bd41eb41278aa6130a079c1d3141e133c5ea803710360b1c07940b983a61814267403f83a6283c26783dd19e6))) (q (ReplayFast.packedGroup 6 0x10c05990a08087021c07380a301e221dc16a85b3008600e413d820f17d612141c68b99087203d480e86d501560c2417790ce81e300e443b804310f20e3481e900d0aa210ec9a688d5210d028e04380e70166420c2d9838d00722e648634087808a03b407380f1017e05f401c80ff008a12141c6906511aa421c26d8e01014e40f405180871e5e0a7a078c0450166420a073c0b301ce03c401c8135041e0edc24d83a3071a00e446a90ba826b00e419a90b681e3039c059803920fe420c1db849a81cf0114059838d0072419483d907f2106126ca0284bb05422b7c56c840d27ca422446a858b077e421c0fe933f0a4d032e339820d09e502ce05980cb213502ce07880e7019602cc31e85fd0af641042278f5881cf00e432d80b301e2032c1c6909d09361b24a0284bb013610349f2904108f210b42d286ff04de15746fa90a6819703c405980e701960e3401c90a90b662e6485840cb81ce03c4059838d00722e6406540ff839e51fa065c63d071a032c2d98b8b0bfa147481a904b1812165207acf5d0b663d92078c0ed01ce02cc83e863d20fe0e3401c840f1732421a073c0b30cb60e3401c849b280a12ec04c87f727ca11e470e842d083617dc5cc85128167011432d845901ce02cc0769065014e1d54207838d21124fcc84340e7808a41fc059c65b0072126c3648417280a12ec04c87f727ca11e470e842d083617dc2d285130df2335c398833907c600dc0d88045007212ec9f283bf0d9241ec84088ef055102c67988ecf0d622fa447d408583a6133c1ee82eb059218d2041c30f0332017e20c843d030d00e601c8067016200e418880832116020c851805f096202c401c808301ea121432c839120f609d40e593b3214a32ac81580f11eb1020e041909500be020c01c83910162196483c82fd010a02cc9d99096816709d4258818318a64262042c05f007203d4041907909620e440588659090a012c0af938d052a1b4417381d10e9218c431a86bf077e021496f84330d2213341d3872d26e2135a041c0f5010602c401c805f090a4214294903301e23d8a041c0f500be12c40588039072202cc13a82fd01fe431c04190c918a6039c0c140ff807202c425880b305fa36341c88659090a03fc9d9903501e23d9207fc4850b7a363481b80f11ecd02ce0588325041a07f4187840d039a121402583912106053c84480b306060efc9f28591081614dc0e8863481eb017c0588039009603d485190951092431484280b105fa432c6d98db721820e441878325081a07f407f93f3050e433428b863b11be182c5ed866d11e6134c14282810f221e4c33584d50d561ab207ac0b10072012c43b805f096202c401c839101ea04d4848909306b616f484b93f3213104d609a813b213e0d6c852413b9b1a0bf481a90c70b7a433c7b2807b80960c94104820d08160c3c20e801101de073c69483eb072a01ea09ac27509620e449f981cb1b1a04d4864903118a6411c05281da826b363418780ff050e0e449f983250b7a40dc09d813528f23d9c008815c827736342de9037014a3d9a07ac65900960e448409079210641ec1878325081a07f41068209029e42249f9840b210e1acc399890b1eaa1b841378be481ab0b2c0c5405f816200e4025887700be42e484280390162196484a90c502b60c3c0aa813d219a412431d82e1263250c4865405f816200e4025887700be03d484e907f01aa423c01c80b1064a08341c886592766073402590bb051616341129371122e102c0e8836b205e03c47ae40d5816200e406a832481cf0c94106830f0cb20b9c16d81d10e92039c14340f5816200e432c943128b603d409d82ed0bc6425a09dc34b061d017e02f90b5016200e4025813b0cb62124110413b816200e41299091061e0c9420681fd217e053c86140d583fa423c09d840d061d017e02f80d5211d057e02589b910de15dc17980ad10f9035601c80b1009621241c8907f04ea035425593e5077e07643aa93f302bd01ee03d811082bf19640258da3216e42ec0d982250e6623c4486815f0c3d076605881d90071035601c907f0722222c06a80b103b30c940fe830f081a012c424813ba16e053c85e405f80be12ac05880390276012c0ec887704a60bb45b68e13051640a447a909683b3066432c804b02aa21240c3943104c104ee02f84ab016200e483c8199030e04ea0ccc5650911017e01c80b101ea09d4445805f0622424c3dd82532131017e02588490cb20554a18805e827b026c2b983450945017e02f87bb219d03d60588039062203d209dc04b01ea21247e640f5a0f2420c187832502aa10340fe814f211102ce0419086807302cc84680b3212a02cc01c80d99eae00548454039816600e406c80b120f2196c8478877096200243928257213103661cf80b3007202c483c8275211e424c258863d0b4e4cc49808277053623b42a082d10cae08aa059c0b3215e036407a80b30162064c107864d05aa016c5f58d0904fa0c7c34186b921c6005484d40f581ea09d406c80b3071a00e405890a9213612c412f81eb21560d6c04190b081eb03b406cc0390166036401c838d0162083c326887900b610040fa9043036208640cc883d26e24ccc83e90a9079e314c22340d9a0fa0e3485490ad0b6616f422340b38166036485184eb1ec503660598039073e0e3405880d9041e) (q (ReplayFast.packedGroup 6 0x33e43c0814504c902ae029811b1e62049c02982e9023608240a8800905e60bbc1688107007218e47d58fa50c7a3ec406284c10d7a4fcc1378faf01561a0c7da826b1f661e2443088dd1b71054642a8052824f014c31c8eab024e05440b4c11b07110546029813d837608c469381a8824f014c000812703761e72093c05303d2000431c8eab0236049c0fa86d5041a247403841278462014a08dc2e902350486333822c820f014c2a280530ce6083c052c03920ba18f482b40298a9600a41b8840a80a700e4029406f814a3c9418b405380de014c7a9863f1ec1014e5d4805280df01bc029810b0fce019c083841f073a21240a8844b000212b42fc85f108fe1114273929d092e1ddc2be410788d6014a073c66704f9034e033845280df014c06980e70c8a18e45d484651f7233e47e080891f86041c7de8d6d00de3f1c7e484b1122a3e0c0569066820f191431c80891f8633e47e08121020d02261f486cb011104860908fc727ce3eea090c27f0b9a37bc7e484dd053a3e0a083c64519f23f045eb8f6d0876041c36386cb1f8e3f2425882b4823b17ec14b8386820f19142eb8fba81cf2ea449c40d380a62ea47ad40ad9dd618b400f81bb084a1eac1c3868681130fa40df86c7040a32fc2c14053a09e191431f805301123eac90b80ad01a61914044863f242e1b2c2eb91f681a718e4069846723ed034e90d92132432034c90a91f707aa47a49028d1f2436484c45a88dd07e5034e09391f6815b191431f921719f20222029d04f0c7e190c056805301a6039c0838fad0ab63e3a083c107231e04d48c941078ab610bc8fc40e7a442156c8cb40d39f6e489c91581352405014e056904f0c7e190c2428053240648ac8ce81070895014e82780ad0c7e014c7d38fb1085e3e3a029d04f0c7e019c0568053241647d4217919080a7413c056839101a64c240738053231d039e1c89309085e21bc05291ff0866479489a890705661b6490040ada09e02b4069c63f20b902b606980670722413c32180ad26120cfc9019211038248ba056c0d3209e02b48ff806723ea190c901839127e648048f281791a3d02b6033904f01ce02b490640e7883e034c07e8391209e190c0298fb70f6e0472029c41f090a190c31c8399073a0efc2558abd20c6107c0f783990c0e0e740a8861b04e20e449f983a5204617b42af87ab072e039c0e480530d221e0448181210ac102b620f80670722190c7d4921119e64fcc1ce9209241e479c25580ac81a7413c31f86430c7204f40b4851b01a648b412791fe81a7034c0b4d1fd02aa48aa069c6d302d23edc901835901a505a61279052827b18fc32191f9244e3eb491085d727ce107c3659223073a33cc8f592250956487c056c2dd015904ee13a84ae826b107c67980d2824f4f741ee8d3f0a6e075208ed3f31f6904469148387031a064413d859c820716c491486470a060084a2b83c71e6a031c5ad85e904760e1c595807081eb06fc0c7838d19aa05041028cbf0dd21d3a078c451009215b470340eda3e6474c123918c81cf131409f8d0b0805036640e885f0319032e2ed854f0a3102fe11b87370152044422a817702d2003c58f40b3a0f200e476491ff240247ec056c73304ea040a053c3310ee21f0a051c3310f86012c20f80ac80bf153c7f34045847e0d0421f4043a33e2b8c05192468073017c0218311008a010c02f8039017e092483c4039808a02cc8328039014e1b1c3f380428167017c021803904ce41e2051c2e1024d017e021806701ce010c06580b30146094c02f80ed0e060362076c0a30196010c1c8830c81cf032c84540d9a11e0bf484b40a38196017c021839105da028a065c043007202cc06586c7064a0834104830f083a1064025840b04f251fc16686fd097a0e6c25986808197010c059803901b20c94106830f083a106432c804b01ce520406540e7861e065c192820d083a1064025824508a212cc1cd834f06aa1c0413c853a81b300e419f80428167011402fc05f20f20f547aa405fa0f200e4021805f0cb20c94187820d0166520420c841d0096032e1ae86590ac61144259839b07b102e61198080816741e402f803900860c941878419142a3d54043c325041a0c3c20c8659009603fc1ae84fd0736061a02fd079008600e426c805f014e419202fc05f20f204e405f405f8072010c05f907901fe1b24a0284bb02aa017c0cb85650df2106c27c81128087010c04380151eb5021e021839f0166021c05c83850142036205cc043002a02fa059c0870086005401c8193017e02ae107805b10f20644871826304f60dc412a84b905f21b52043c03900860054043863d0c8224fc8004087808600540438039008a04745d081df1ec9021e021839f01d9010e04380432115021e021908d008602ac04380451cbe0a2c01c909711aa002443b40ab8156021c02190930c7a011432980391eae3cc407f80a30012184400580050166425c2b7824304f6102c84c40b380723d5c07f80451e622e843059379171620944359333205202cc2fa840b036208340ff40b3a132251c136900f019640fa055c0432126021c021908f072618f4051c04500722e644759096810f41e4021c08700860e3401c80a3041e41f446a82f08147010c05990ac810f02e4021c0b3010e010c05180ed05aa09bc43c864d071a00e4a04820a8147) (ReplayFast.packedGroup 6 0x2e8208fc65708cd04561b1813081e30e3c01c8cfb1f5902266678ea9022901b6120834280630044728402580da0624344400582da2ea47b98011004a03c40188ba9000a019409b8f75056e3da2002cba91ef600440128089000a06fc0788031037606c45d486471eee182c330811f26660efc3548d1f1ee216dc35086a31eea0e649f287d108e210f208fc0110ed23e12012c00502da2ea432385a3004a09bc13d80ab0b3a047c7b98f7b1eea3dbc7b88f69051a3c6c2e4411f86161fea012c031000a02245d480250222064416a8eeb03fa3d347be8f7b1ede07cc7b64025837e06ec0128190806300140dd823b070e06440088005037608ec1c3859d037e06c45d4864704de0c7c13d868301e21aa4018811f26f2239c8858f851eed047e07880111eca0dd47bb4031800a06ec11d83870c8e167418f86830d261aec13d868701120c74162819f037e2ea408f8f7100ca034c0b184250e5a00c427a809c8063025c018411f800a06ec11d83870c8e167418f86830d26067c13d81bf0d761a1c044831d058a2ea47b880d302c6109408f803109ea1cb2018c12f02c61094018872d066604aa097c19517121d4c018812a823f00140d081bb04760e1c323859d063e1a0c349819f04f606fc5e08611001a2ea43438231009a107c7b8405b8fc203ea002c01117aa2ea402d8803000a02240c681fd041e084c1c38157121206b417b80010006063c13782c9006214d47aa8f531dfa163c873403186c600c4396405b800a0224323805b07d2070c1028cbb197e1d3c1c381ff00e1016e002816d01122ea40a585d7031e0634088805b17aa248c137838701e2034c05582030002000c05382f70da204bc0bb811f09560e749f284a3084611ea08fc011023d05de24b849d1a160e749f283ef0846382a097c535025e15a43ff417397aa17ec03840059752191c775823b035206ac14c8349000a1a840c6818f19aa19f41bc86ef073a3dc20b6c14b0c5a06c40818503077e16ac3238a85004200ac04486d1090e10940b6839d02a20c8c4738c6482db2ea47bb415f8da2121c21282c3042a0e1c0ab810f105a1f3c11d8350803f0e3c00f842500fd0226a2d8ba901123dd20acc503082a18b20a8c01126f102260a58ba91ede2ea49f380f1071a1924044875506023ddc0a7c01102b1052e5d48f70827b004453041278022103a07ec01111bd011e008860a806b3dc401a80471edd00d601a9006808f026c01c90090726049c00e800d008e03f2093c011027a026c24d80f128b64de496e8f4d029612ac0938f7c82974f9402883bf0d9a052c7b2413d80564042093c2750f7503f607e812701e103f6a2d8f7d1eda00444f4403581fa403409080f102a2004407e900d006a04f43288121260a4bec07882e1095e24ac1378541081210346c8814e827b00440af900d28b6446417080fd024216ea01ac011000240340af945b0072402409e911905c200d497e8a0521e504f600880010072402480687650279057e80680fd02be15541708121125603c20afc0fd02a20484078415180724024a2d801126022db416882dd04fe145487a413d8096402a093c1210136049a090c03920121b24a2d802b0242001c00183e1027a403c25d940527ca11e41f185f706aa126442485a8827b00e45d49008824f126c7b84121a01a126c870849b28b6443400880392012126c1708f711c8651aa078cf7900722ea487840df97520b3a06ac18f032208542ce40c58b1205ca05bc94b01f501fe0558cd5042a01fa059c0df01d2393c16380d48157007479a8eeb00e20a4c775859d0359029615e8eb88147029407880a2814b012c11887e301520cc465382f880a708ec462891c802300e40298011014a190483140a5814a00e482b8053814a004402980ab070a15141188bb511920f4c36a8775018902ae31c8053002208c4055800103d2011c3ce891d119224942ce820d03ea1dd408640ab80a608c431c82ab036a007405480a706b902a60da823103f60d8470d84d0814f06ec91489090b8e06a2052c0a50072029c008905d0c76418a053c0530096004431c8eab014e06d411880a3066217c4228836108b5029e0258bb4814b0c4402940a3809606d4118833106c202ac653835d12121f4a008c127002101ee09e8eab0236104201fceab064a00fc18a8410807f06ec4914029837a0484116818f045e0af40e2401180520294029863900f60e44025825328124fcc39b803902be1ac41068331087208d4104806715763d440e78be50c26220c16380a714be00440b681f70a2202a41878419014600fc1bd8c7c8153131c7648a9718d62e3469e80b7224101ee01480530c7201ec033803907221d549f98253054a07dc28894090c263d443bc877b01623cc40f3811b01562f9430a808505920b1c2638ec91a0a2a5c6838c6b1a0614ac157407b81520b4401c83910cfe50246b08f5100f602c479880110166046c0e980ef1a5102ae0258e1b0d4d029e3bc87770ede029a052c053062200a6014812700a6029405581078072415a055c1cf00b6041a052c029024e00e40298fab0c7a3ec41078bea8053049c01c80530c7202ac0148fab0c7a3ec410786d5031a089c21c81d70f5a18a2014c0290149041e01c863d20b900a631c80390052083c36a88790012283c9f984391bea1eb463486830d26)))) (q (q (ReplayFast.packedGroup 6 0x5a60f28099012e41140b481e5012e410c04c803f0022002c26d817708de37ec206807e82ef025c065904c82d3079404b9043013200fc008816915a2471406591cc82d3079404b9043007e02640b491ab03c647220b4c1e5012e410c2b38010807f2ea401f810983ca025c7a7403f83ca317408481770306004401f800307c2001c7fd8ff5029e3fe491481cd1f7e3aac32b8168807f02641388003007e0f840e68fc91f86053c9f38fc68307079404c8f5c82ef07940bb81090132000c04b80071f320aac0e68fc082ef317400881e5012e05dc0f78f9e82ef004408481e500060f8404b8ca503de3e6c0a78f9c821300440f28099012e04245d48f9303de3f4a084c01103ca0264084927d1fa609c401480c9800606f410e8bdd006e501c06481a6821331740c5932d175232947ec8d1f1fad0046008807797523f32008c1090022079404b8077236a073491d40779ce204240f28097025e3e5403b906680230044084c0291ead004600881cd1752079404b8f9480ef1fbc435818280b704dc14e821900b6512c123405b8aa6318c0bb8109099a1ee40a3805b01c500460f2809715c6467c0c580770b5e491c0be81e124864914362801080ef000c1f0924118ba49140a78ca52485006e28183c500da18b4001825d019a006c095807700ea20ca100c25d040e2c5a0fbc27b0b2507c62e785cb1c7501b628183c5078e342c036415f8006002c66a892303763cd4015810302bd07960f28ba91e99079601c902283b70b840be4197a2b600ac8ab4125824a06ba0c3c1fd024905fe2a881f682f3019c82b416582de3e9a0accf651eaa08147a6412d83fa089a094c03923c9037601c80dd175202b47ab40dd815a414a00dc01b00560e3c06e86e7077904960c3821925b205b2090c27f036502b667c801fa7ce007c01c80ad003e00e4217838d27e6051208ac03920b1036e01c9054815b02147a8401f871a192448393e70bae007c06d80210a0618b405683c728ae3cd409681bb02520a7c2d081590f01036e5d480db1eb1043e93b927903ca49ca06dc38d120e007c9f38357021e10bc06d410f97520e3400c8ef1181208f4256883318de01da06dcba9071a241c0908004803f2ea41c6890727ce03d4217839d27ca108c0878097181202ac775801d003e00145ea80d507c606c413787df04fe045409080da822b0e340ef85751fd63f3c7f485cd1fdd043e1ce842508464f945d4838d120e03d409281bb03720a7c08783e30252031c18387c90cf21e02087c125037206ec14f8ba9073a108c06681b10bae0e34483842f0c9217bc875811502b2043c11e80771065043e87593e5077e0e742068ba9071a241c9f380f50c92001442b869f0cf21e042a0810f02f2226c47381df0aea3fac1008fee82b315ac3e586931065045600080030032068422e8777022904961ce842327ca2ea41c6890701ea175c43c842f19ca248c3168bd5031a1994000800307c60b5c2f7885702ea4a743bc8534821f3fe47e88ff3021e3e2a090c1210436049c7f9412184363fea087d2d11ec903f607e88d702b104161b68347021d01de020823900ed03b613e946a81b74ad4959822b255d018e272810480c302d401c905100aa00e482f839327e604bc0e6821b01b621ac80482d100c205fc8cc406180563e246d38165096a144a02cccbf0c6101560158417097601843aa833500c603b4a02840d024200e424d93e506e6026c2978059032e415c8e9918d05c6115c2aa8055193d0486a0280ed00c6133419a80610d9212ec20b802b09364f9404d852f27ca0efc2068039032e415c090918b23220ea49b885da8243155409040ed8ca2146a031c4bb08360e7409284bb073a106c2cc80610eaa3a5404d9435082e00ac24c80630072065c82b40639d2a026ca1a80610eaa12ec364839d0836166424c840d0a820cd420b802b00c6048401c819701da462a090c45703b6227a076ccff1142176a031ce95013650d4030875509760e7420d85990932105c015803900c6065c8c6406380c20cd474a8099013612ec1ce840d0072106c3aa85990afe1714a1a84990a820a4403184170056115c44f88a310421fbc0cb91d3226603b4171821918f602040904061893607c425d841700564f94a028061032f11e41f08ba907c5018625d93e50136065c03085f70931065e0f880610d9212ec20b8267096e146c9f2940508f20fdc250852f018e13e40cb83e116e907c601c806120c504961fb851a80c307c424d84bb024a0a8403041db85c2076a116d2dd02a104a6685812882cb026c2b48165286d010e10d900880230044021422b80220dd2113c01125ed089600884c884430044a32421b80221472109c0110c4d082e00882d8840b004441441ff802209420fdc011270107de0088c0683e7004430441ef802217f203cc01100f107ae008943c83d3004437941e780220aea0f2c01112ad07860088580820b004408241df802223a20eec0112685076e0088b7a83b3004470f41d7802232b20eac011170907360088ef4839700445b641c380222cf20e0c01109c506ce00888f88333004459b419580224baa0c9c01119b9062e0089304830f004496a4183802237b20bec011260105e600883ec82ef00443b6416d802207820b1c01125f9052e00881e48097004402583a0826300441e0412f8022) (q (ReplayFast.packedGroup 6 0x7e0148485007a004405a809d003e057a00dc0930036017e11d859c803700a42428093037606444578011016a0db41068215064211ac04e803d00da002c7388011016a006c09581f102e9002e23582ad007a017c005406180c200f473880071ebd018601e8039000e017c00a8fae80bf019c01e4045802200a426f803b032a12ac03c403d808a2ea401e8f58808f00ec0f58010808b036c01ec04500e6018401e404580c200a400884dd008a2ea40148fe309620652022cba9007600a400884dd008e0654408805f1fca0a346f3804480bf00a400884dd008e4ccc24786c500521f9c652805f1fbd01ce0309052800f025c00380770052121400880b50006021405d811f01e5001e0018077014200e40398029090a023c00380851f51001e0478077005212140428029090a01dc01c8073000e415c138808f20be020401d80111f6228443348272800f004401484dd00e600e4047905f010200ec9d488b511ba001c04c82731f61026604080770baa00a2003c08100ee00a42ea808100ee00e403980290076001c06588771f45025e01c80731ea1023e008803900e601dc05a948105823d42040c077007201cc0148485002202d47db84cf058209e4042407780e6015e01c9052807b00ec008828900ee06740cd804703620864008802909ba00ec1448003000e4dc440883a911a614e406183bf0866051c02b80eb010200f47b84077a58e0542039c00307c100ee001800700760aac0398077007200a4008813123cd01ce047803902f201cc047c2ad007501de01d80390006001c15591e4807700ec01c807723c901860088131005100ee0148061007600e48e992331ce23ee201dc03b20f6019c2c3403b811e025c5d48fce801700a4242800b27e600ea04bc029057207bc738800b00063f6c7c980ad05f63f52047c03923ce01ce01c816f1f4901860988010805300e401f802900e601840478097039a000c1f08ba9055a3f0a04bc1cd01362ea404c8011051a018c04b8ccd02c60b847b3409b81360efc00183e1055a2ea404981bb013e073436680971f761b4c27b82d327c9027e13f81cb0161026e04d86cd012606c404f80b197520ab40e68096813f072c0a8827f25ba239c2c283a8813700440f981cd175202661568fc8812f3f1c02a8fba811f00fc014806100e6023c049800307c2026c0de8f9b037a004404d8f9f00c63e7402a8f948127000c491408f807e0184047945b013605a2047c03f00c22ea4156807301363e44366809b0fce078c821408784de06ca030c073007e00a4047905300c2021c02a905f03b6418a030c0610d9e002c9ca904e80c3414c82b80610021023e7a88087039a414c041904e810f026c81c4073a0a2016e5d48f548053026c015805b23ce00a4919945b07fa3f3c096821c805300a47e7405b80e6016c5d481cd013600ac7cb407380b6026c01581cd2321016e015805b055a47d402a905f04ea00ac00580450292483a02dc02b23ae2ea40158fbc808b0814008403f805e045201dc03b02be0bd431681bb00da004405a8003013a097401f812b020a080201fc62d0372096c1ff8312807718b40dc81bb0a060f140368e7100060f8400880b50016024c04e82ad02062d7417a850b06ca027c12e865f01b204aa019c26f024100c60c481ad034a06aa017cba91eb9004601c802f0022079404c9058805f00e40178011007600547a8402f80b600e40178011209d00be01c80110076415c0848031005e402421d81d7113e4cb45d584ab03be414a017c1090072004401d90570aa200fc0f290530ce6082439b82d10ca6001c11b8bb70016184c43b809703fe09bc0c782bf005e01c417c81d10ef234ec350402f8ca6001c11b8bb70e6e000c1b7804502ce023c019802f0172132c071403b802200e401d805b209d00ee01c8011017e061482980b1041a3cc40f280ef00e2324400388770006056c187947902ba0a1c0b580e300e6063c01d827d07ba43940434073800e196403980b110ee079404c81d316a62854043859081df000c07781cf14bd0616008817780723d4205fc1e5013202fa084c0390022079404b903880b700440f28097007240e40e6803f80720044828403181b6004601882ad007e41a40f28031007e025c8208011007e016c01881e5039a49d4064c215015500460f28031007e026484e8031055a00fc83480c903ca02640088271043a00c401f81091f9e088484d40c9843a00c402d803f1fd9016e0f28031055a00fc32d80c91eb100fe156801107be3d4c08481cd1ea900c615681e5013200fc008803104e20324084403f807e079404c8011006209c40bb82ad0192060c32882e101323d747a985db03aa0df4411805b1ec9060e1bf8377042e2faa0bbc2ad03ca0264008803104e203247aa403f855a079404c8011006209c401f80c91ecd00c61568ba91ea600fc0f2809702ee00c40b4cba91f4100c60b481e5012e02640bb904300220b7c0658031037a3e620b4c1e5012e00fc04c8177208605a4008846f23662b8460e81c1061210ac56390df15a21abc088417797523d540f2803f00220b740bb85db104606140f2809905ba004401f8177006206f40f18ff282ef02640bb8ba91ffd05de16e8221006206f47fe416982d2073401f816902ee4a040f08b1082ef004427f81e5013207340558bdd1fa5) (ReplayFast.packedGroup 6 0x14c490402d9752004468781a100590046008818e805b15cc2b2810b22361f9c24b8ba9072600340168075006e3f32015cba9004a3d4c7aa80af02023ff2011c1af002e183422084f11379004600b802b00222f5ca2d8ba900461834014801d1dd624cc0d780311a9606b404e836900a216d402c80fb0096124c2358d3b017e4f9202cc017005611f2028c0c5011100a601b805a804702845d4801117ae09bc1c986130fce11ac02884ab00b2018c1b38bc904761a3c014802280c700dc0158fd100c6043a02ccba91eaa0284137801128b62ea43f3846b019e00740d681b1004a3d4c057809e8023028415e827d06360de400e801728b62ea4008860d00b20f840c68d3b1a1e058202cc0110c1a2ea4a2d80a106f2007400b80cf1246343c4de8305100a170c04040118142516c5d482bd04fa0c6c1bc8d0904fe09bc00b80cf031a343c02c803d008a133440284fb0162204c9fb86a50866004401580a28163005c69d83d10d4a11cc2654059872602841bc801d001a1f9c5d4945b08d601446858e7f092200ec02c83270a11028e0d9925e80e3167443d807080ef033403e407580564f941ce86ed07f202f41f14063802e086c00f405980ee00f42768428802f005c02c806301463d5c67c80748147005c0324075837a163c84c406380b2005c67c80250072018c8314059a0f2005e03a8059002e0b3c03fc0371ea901665d48074802f3d5402a8075006e005c02c405f8a6602da02cccf900aa033c069801d008600ac1c98647015601fc775837717aa108c21280d50506017c68780a300762d0c1b4843d08ba1fa402c40a3900a13ec15383ad0d4d017e214805f0699027e7fd8ff904563fd203ac03902ee02ec02a81350c8e50c40a2406f806e3f4200bc39300da51ac5ee80e7037a005a032c02520cd018e5ec91d4802f005c0c68bd5031e04740d380b900d2027a01bc0a3175200da030c013037a399c97c40378146018c03280b1006e01bc7b28f63051a072a01bc0550d9248a40308f57004a06f4009945b28d608745ee8037026601d404540b181462ea4a2d80251ea602bc23a8f5a815f078c7b3406581460d7c0608f5680c7019405180b100de00942d1945b1752030c0578f5f00c63d8a061c0a317523d92057c1bf031e09bc1af8269077e05047f380af1f75030601281bf038e2f240c780f527da1082058c0a3175202c205fc3e30be211cc41740bd8a5e011a05cc229047201c2059c013016300ac7ac40a380720094051904e815b073481c40a3814619440569063286201bc506828d20c102b63289356815300ac06d40a3804a028c052c039209d028e01c905703c6516c831406f9e9a02a40528ba90072028c083806f039a4482054c039175244d2052c02500722ea489840a3815a028c01c8f80814702b401c91350152028c10d81cd014a4022056c0ad015102be0df858e815b2ea4a2d81e31f1902a60129024814b023c89040a3805600948a481e328b645ea050c0a100aa11aa050c03900aa414a012c0390011004611683aa8013002401280110376063c15e8514804b0024012801305a200440dd818f04de04bc435826b1ea9004601280010012194c0da835d002102661ff82be811700c4380402580123aac3298231119200940c883ff03e900960048231124a3aac106820f004a01c202fc4fb0095010e1c6800c806b17c49fb40258012194c029401f806a43f2004c08b003e418c32b93e71bea3e9c0048f3101fe046c205820d03f1007e8298f51004a010c00f9057071a017c1849008804b009482c408b804a4164829808b003e415c0f790388117417c021801f20ae12c4829838d10f2417409e906101164fcc831408b8a9e1e2c045905081070ae48314043a0a641541ea8f50804b00ac82a801f20ae020c804802520be1b2404c4025803e415c04190090ca6010c012812f044a084ca18886b240247940e5827504d61d840f440838726017c7a84025a0c61b3c04c401f804a0284041801f20a5028600f8f50804b009400f90588007000ca13409f8006029204ec0030165026e00180f08133000c1054097800602ba049c0030861023e00186c2811b000c0464089800616e2042c00301810206001840480f7000c41c407980061b6a03bc00301790146001805080eb000c06b4073800606da036c0031995018600180f6804f000c013405f80061fc202cc0031221012e00180e4808f000c25140458006129a01ec003095100ee00180e0805b000c074400d80060032012c01f004900a60dd8058803f01ec00f402580ce41540258003204609647a8401f8ca2028a00dc36f0209004632980a8801717fc17f40038072000c01e8179007a000c01c8165007a002c1dd800302ed002e0058003007200f41588fb4801700e40018061007600a400881c320be0a3426f8199008e07ec02281b30316065439886c704de4cb425587010322123c19b8767073a480a003c0870321000e01e8029090a000c2358011016a002c003883306da447419e834700da0274101812a800f00f47388f57000e00f417a803d0052121400880b5013a0ab403680070126006c16280670476167413d8200800f004405a803d000e00a42428e71003e000c00580890bfe339c03a86950bee024c00d82c50376027406e805f005a0094148812a80bf024c00d827b00bd))) (q (ReplayFast.packedGroup 6 0x8740c8826f071a4fec00a80351fa217847fe4015801a06340018bc91a760064003819104f616747758bd7043a005c00a8f7b1ede0f9c7b44019800200340c68007032209ec2ce823b1dd6004400186c50f9e1cbc352850d118e0caa00bc001001a08747ae40158022086c0144013803202e40d74011800e00340c8827b2452000c00b911c801b00d400680290006061c88e400d806a000c0068ba903fa049400e8f4c801b04c4000802e80172d4c73d93e4800f000c0038093037a01040224007800200d40018007001600a488e821907e20e347ae8f631eaa3d7c0e182751eca004c16f93f31ecd002e000801b000f0004012803500063d347ae801d019e001c0218f5f03063d8c0058f65100604dc0238f5504321674197812f0fde05b40fe809d00d201440138123063202bc7fe400b824e03f4014400781920644003831f0155001e0128beb003a000c04e819100860724141804b0b962f5c02680dd0586109421180c70a5e0a9a001c38d001a2ea402d8007000609fc01a81cd03963e72003c00d000e1abc1c68ef102e6067c5d4829d0bf6000c08580190d8a00ec0888191023203e400586ff097e151c0088171018e054c03e4007801a00641f08015000e008c0048035000e0a5c006838d002a00641f08031000609fc01081bd0372167401d81f7032200ac0fe8192804309fc0294007801a0e34001827f004200245d48001000e3dfc7cc83e71f3d001e01a82dd032607f4003402b805a00d2010ce711eaa140c00a800d012239c431685fb05460d1c72b8077078e0ebc2d8827f0041005601a800d00320e34001810b002a00ac0148e71006601240e68f7e809300a48ac912503b2065a019c503001a00641f08e710c5a067c7788091012a19741d6804300d60f1c042402b801a0e7c004827f02c600d4015838d001a000c00c80150216013c16e9043024209bc0c88f7f023a00d42e885ad022e412a015c27f010e51aa00ac38d001a000c085827f005651ac043801480570094000803300560e3400685fb016a0a8c1a4833d068e395c001801906f2063c0c880f900fa054c25685210cee05ec3c08aae806700342fd80b51cae39c41a9402d85be117a015c0250bf602d4151837106da085c1bc8190803704c47ae400d806600ac0818025006600ac02b8055003618b40dc800d1ce2034c026802d00920a640ab831d01a9012600080570da21b92015c0330c5a067c02a801b0055008601280210c5a06e40244057804a00340c080dd00990156019802107c2008c7388f63006600841f0829d0c5a06c4738827f1eca079c7af404990660db410b8006805b0004006802d009204ac10f85bf0b8238ea015c02500420f8431681b91196140c006802d00ce197c0268211005500ce5d48f5504fe00cc029c087031d00ce01981bd005200041ce84ab07320efc7ae87b7157a3d9414e8f4c8067067c0298033032201549f3867d079501560d18053037e067c02180331a76015c00893e7004a00040d18043032201340dc821706da06fc69d8521084e02640cf821f025605d414e803108d2022c30684bd0b2e1a8a029c27f010e063c0c8946b057e06fc0d1804300a6109c02c93e516a611e41f185f70bde14bc02a40598002068c021842703760d5c230813f0b3e39ec296805580aa04740468049085901560d18043033e06fc77c80551a7610b402bc3f507f61a8a02ac0250002107c02680dd00f1014e000839d06ae12b2023c36d00f6017c04b404597ba03b2020c94b00ba071201ec46b00ad0056012801500da0024026403ba452092a006c38f0042003201bc035007202b48284035804a02945d48f528063044c1aa92290e95008e316850316a606ec1e28021004601ec089859d04f6064408c808b073607c4282803a805b18b40dd81b9004220b404c814d021900ae12e812a803700840f8801b02e900a67ac803917524152004c02b007200a401690571f4a04a400491d3011e1bac8c6402d805a246c7e7402d805241f4015891b00323f640bf8f930082010c7e6402b800200e47e98001123647aa014c03900e6042c7d240238e86200c5a98142803f019c49f90570196418a00bc23b00e1004e756814a802317c43fb84ac8003000401c9053002200e4000801320ae402410d80010151004e02a8017004a149402a800100720554831905f0026007c000803902fa414200fc2df05c64632009c039004a00048274011807200048298011006e00041c98c0920720004008805520be04bc435813b03da418a008d0510003000406f8028800300040df80108003516c5d4807f01562f5400084ef06ee007407d802b00fe000427d801301560ddc775801d0b6a014c0cf8088800301fc00e80ab06ee000401e80471246007c0cf8e7b0095007e3068f35002e007a009c07f003a3cd40008017047a004c01e860d003f008c01a8030802708f45eb880500fe13ec672801d00620004306804501623d5a000c0170a8200040168019003a004c01b806f00b2089400f4059816600b601580018aca1564000802d002606f41c081ad01a20182016c00109220dcc7e68037003a3f9c080806480031594328810b002e2ea43f38497005a00c4000801d006e029c029837100b21104697840680b3122c7e640538ca200c400e80170fa60a8c35386a1035211147254031802e) (q (ReplayFast.packedGroup 3 0x1e01e8005001200a400380010006026c01a83c9081a000c0838b41049a0772004c03d000a00a411180078072000c0a24005807a00140038127006a000c004803923e2001c804821b020e0734098919b051e450a004c025006a001c01c839f00060e34004808f00e6003c08381390442032c8cd919520c6045c8cb9309029e417a003c00100060452002c03d0002000c01c8fad024e3ed2001c00500060cfc00340058016003410e819104de0562001c007002200a4006819104f6000c914838d002a005c009800503be1bbc66a4017801a08747ad400b801a0634003819104f6167410e9229001601ea00ac007001a) (ReplayFast.packedGroup 2 0x401e8003000e041c01c838d000a4fcc0414001800200fa003c067000200f400380290072000c82c8131006e0a3c8114007807200f40018f50800b00140148067007a001401483d50072000c0038fa5006a00a400480030072007a004c001000600e41ea8fac800f00f40018005005200e400394190289)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40745 : (runProg 6 (evenMask 217) (s40745,get4 s40745 0) p40745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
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
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h57 h70 h74 h82 h89 h114 h115 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u10 (R u2 (R u1 Z37 1) 2) 10)
  have u6 := (R u10 (R u2 (R u1 Z40 1) 2) 10)
  have u18 := (R u10 (R u2 (R u1 Z43 1) 2) 10)
  have u34 := (R u10 (R u2 (R u1 Z44 1) 2) 10)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s40745 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3393,(R Z6877 u4 4),(R u65 Z24 65)⟩,⟨Z1104,Z4780,(R Z7595 u34 34),Z1104⟩,⟨Z1917,Z5540,Z1917,Z1917⟩,⟨(R u112 Z2482 112),Z6260,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z352,Z3617,(R (R (R Z6986 u6 6) u70 70) u89 89),Z352⟩,⟨Z1362,Z5005,(R Z7711 u89 89),Z1362⟩,⟨(R u112 Z2074 112),Z5705,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2781 u114 114),Z6458,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z622,Z3830,(R Z7128 u34 34),Z622⟩,⟨(R u32 Z1520 32),Z5132,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2231,Z5837,Z2231,Z2231⟩,⟨(R Z2998 u114 114),Z6602,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4232,Z7376,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1653 96),Z5266,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2348,(R (R Z6044 u6 6) u70 70),Z2348,Z2348⟩,⟨Z3154,(R Z6766 u4 4),Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3446,(R (R Z6917 u6 6) u70 70),(R u65 Z130 65)⟩,⟨(R Z1172 u55 55),Z4905,Z7613,(R Z1172 u55 55)⟩,⟨Z1958,Z5608,Z1958,Z1958⟩,⟨(R (R Z2650 u50 50) u51 51),Z6298,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u10 Z471 10),Z3668,(R (R Z7004 u6 6) u70 70),(R u10 Z471 10)⟩,⟨(R Z1408 u89 89),Z5045,(R Z7753 u34 34),(R Z1408 u89 89)⟩,⟨Z2130,Z5736,Z2130,Z2130⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z6498 u89 89),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z658,Z3862,Z7294,Z658⟩,⟨(R u96 Z1559 96),Z5156,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2253 48),Z5863,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3038,Z6641,Z3038,Z3038⟩⟩,⟨⟨Z968,Z4600,Z7425,Z968⟩,⟨Z1770,Z5312,Z1770,Z1770⟩,⟨(R u112 Z2386 112),(R (R Z6072 u6 6) u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3182,(R Z6792 u4 4),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3510,(R (R Z6937 u6 6) u70 70),(R u65 Z231 65)⟩,⟨Z1195,Z4922,(R Z7646 u34 34),Z1195⟩,⟨(R Z2001 u55 55),Z5641,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u49 Z2698 49),Z6344,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3710,(R (R Z7024 u6 6) u70 70),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5065,Z7817,(R u96 Z1445 96)⟩,⟨Z2183,Z5752,Z2183,Z2183⟩,⟨(R u119 Z2873 119),(R Z6538 u34 34),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R Z720 u74 74),Z3881,Z7329,(R Z720 u74 74)⟩,⟨(R u96 Z1601 96),Z5186,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2295,(R (R (R Z5954 u4 4) u6 6) u70 70),Z2295,Z2295⟩,⟨Z3077,Z6688,Z3077,Z3077⟩⟩,⟨⟨Z1021,Z4732,Z7460,Z1021⟩,⟨(R Z1843 u4 4),Z5402,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2429 112),(R (R Z6100 u6 6) u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R Z3235 u55 55),(R Z6822 u4 4),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z333,Z3553,(R (R Z6969 u6 6) u70 70),Z333⟩,⟨(R u96 Z1244 96),Z4965,(R (R Z7689 u34 34) u89 89),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),Z5677,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2749,Z6426,Z2749,Z2749⟩⟩,⟨⟨Z560,Z3767,(R Z7072 u34 34),Z560⟩,⟨Z1485,Z5104,Z1485,Z1485⟩,⟨Z2207,Z5797,Z2207,Z2207⟩,⟨(R (R Z2970 u50 50) u57 57),Z6570,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z761,Z4100,(R Z7351 u89 89),Z761⟩,⟨(R u32 Z1634 32),Z5240,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2330,(R Z6000 u4 4),Z2330,Z2330⟩,⟨Z3115,(R (R (R Z6726 u4 4) u6 6) u70 70),Z3115,Z3115⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4754,Z7576,(R (R Z1065 u5 5) u17 17)⟩,⟨Z1866,Z5464,Z1866,Z1866⟩,⟨(R u48 Z2465 48),Z6158,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6841 u4 4) u34 34),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3399,(R (R Z6888 u6 6) u70 70),(R u65 Z30 65)⟩,⟨(R u82 Z1122 82),Z4837,Z7599,(R u82 Z1122 82)⟩,⟨Z1922,Z5580,Z1922,Z1922⟩,⟨(R u112 Z2487 112),Z6270,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z378 u4 4),Z3644,(R (R (R Z6991 u6 6) u70 70) u89 89),(R Z378 u4 4)⟩,⟨Z1374,Z5019,(R Z7726 u89 89),Z1374⟩,⟨(R (R Z2105 u9 9) u33 33),Z5712,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2786 u114 114),Z6466,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3847,(R Z7134 u34 34),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),Z5138,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2235,Z5849,Z2235,Z2235⟩,⟨Z3009,Z6612,Z3009,Z3009⟩⟩,⟨⟨(R u82 Z920 82),Z4396,Z7397,(R u82 Z920 82)⟩,⟨(R u96 Z1657 96),Z5280,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2352 48),(R (R Z6053 u6 6) u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3158,(R Z6770 u4 4),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z175,Z3456,(R (R (R Z6922 u6 6) u34 34) u70 70),Z175⟩,⟨Z1180,Z4909,Z7624,Z1180⟩,⟨(R Z1972 u70 70),Z5615,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2672,(R Z6308 u89 89),Z2672,Z2672⟩⟩,⟨⟨(R u10 Z475 10),Z3677,(R (R Z7009 u6 6) u70 70),(R u10 Z475 10)⟩,⟨(R Z1412 u89 89),Z5052,(R Z7761 u34 34),(R Z1412 u89 89)⟩,⟨Z2135,Z5740,Z2135,Z2135⟩,⟨Z2840,(R Z6505 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z666,Z3868,Z7301,Z666⟩,⟨(R u32 Z1573 32),Z5164,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2260 48),Z5867,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3047 u115 115),Z6649,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4652,(R Z7436 u89 89),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5359,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2390 112),(R (R Z6077 u6 6) u70 70),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3191,(R Z6809 u4 4),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3519,(R (R Z6943 u6 6) u70 70),(R u65 Z238 65)⟩,⟨(R u32 Z1215 32),Z4927,Z7659,(R u32 Z1215 32)⟩,⟨(R u119 Z2009 119),Z5649,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u113 Z2712 113),(R Z6406 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z541,Z3724,(R (R Z7030 u6 6) u70 70),Z541⟩,⟨(R u96 Z1452 96),Z5069,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2187 u74 74),Z5760,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u113 Z2927 113),(R Z6544 u34 34),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z735,Z3885,Z7334,Z735⟩,⟨(R u96 Z1605 96),Z5192,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2308,(R Z5966 u4 4),Z2308,Z2308⟩,⟨Z3087,Z6712,Z3087,Z3087⟩⟩,⟨⟨Z1025,Z4737,Z7473,Z1025⟩,⟨Z1847,Z5413,Z1847,Z1847⟩,⟨(R u112 Z2433 112),Z6118,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u119 Z3251 119),(R Z6827 u4 4),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z340,Z3560,(R (R Z6973 u6 6) u70 70),Z340⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4981,(R (R Z7694 u34 34) u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z5684,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2756 u50 50),Z6432,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z564,Z3774,(R Z7097 u34 34),Z564⟩,⟨Z1501,Z5116,Z1501,Z1501⟩,⟨Z2212,Z5807,Z2212,Z2212⟩,⟨Z2976,Z6577,Z2976,Z2976⟩⟩,⟨⟨Z768,Z4148,(R Z7355 u34 34),Z768⟩,⟨(R u32 Z1640 32),Z5251,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2334,(R Z6012 u4 4),Z2334,Z2334⟩,⟨Z3125,(R Z6732 u4 4),Z3125,Z3125⟩⟩,⟨⟨Z1071,Z4763,(R Z7580 u89 89),Z1071⟩,⟨Z1873,Z5497,Z1873,Z1873⟩,⟨(R u48 Z2469 48),Z6165,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3322,(R Z6849 u4 4),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3428,(R (R Z6892 u6 6) u70 70),(R u65 Z116 65)⟩,⟨Z1130,Z4854,Z7604,Z1130⟩,⟨Z1932,Z5588,Z1932,Z1932⟩,⟨(R u113 Z2518 113),Z6282,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z403 u70 70),Z3651,(R (R (R Z6995 u6 6) u34 34) u70 70),(R Z403 u70 70)⟩,⟨Z1383,Z5024,(R Z7742 u34 34),Z1383⟩,⟨Z2110,Z5722,Z2110,Z2110⟩,⟨(R u119 Z2821 119),Z6476,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z648,Z3854,Z7146,Z648⟩,⟨(R u32 Z1535 32),Z5142,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2239,Z5855,Z2239,Z2239⟩,⟨(R (R Z3023 u51 51) u57 57),Z6622,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4488,Z7414,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5298,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2362 48),(R (R (R Z6060 u6 6) u70 70) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3166,(R Z6781 u4 4),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z185,Z3465,(R (R Z6927 u6 6) u70 70),Z185⟩,⟨(R u119 Z1187 119),Z4913,(R (R Z7633 u34 34) u89 89),(R u119 Z1187 119)⟩,⟨(R Z1976 u70 70),Z5620,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R Z2676 u114 114) u115 115),Z6315,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨(R u10 (R u2 Z479 2) 10),Z3684,(R (R Z7014 u6 6) u70 70),(R u10 (R u2 Z479 2) 10)⟩,⟨(R u32 Z1424 32),Z5057,Z7771,(R u32 Z1424 32)⟩,⟨(R u10 Z2146 10),Z5744,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R Z2862 u55 55),(R Z6524 u89 89),(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z670,Z3873,Z7320,Z670⟩,⟨(R u32 Z1577 32),Z5176,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2274 112),Z5871,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3052,Z6668,Z3052,Z3052⟩⟩,⟨⟨Z989,Z4688,(R Z7442 u89 89),Z989⟩,⟨Z1800,Z5372,Z1800,Z1800⟩,⟨(R u48 Z2405 48),(R (R Z6084 u6 6) u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3206,(R Z6813 u4 4),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z308,Z3525,(R (R (R Z6960 u6 6) u70 70) u89 89),Z308⟩,⟨(R u32 Z1221 32),Z4931,Z7665,(R u32 Z1221 32)⟩,⟨(R u119 Z2017 119),Z5657,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6413,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z548,Z3758,Z7055,Z548⟩,⟨Z1466,Z5077,Z1466,Z1466⟩,⟨Z2193,Z5776,Z2193,Z2193⟩,⟨(R Z2942 u89 89),(R Z6557 u34 34),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z739,Z4052,Z7341,Z739⟩,⟨Z1624,Z5216,Z1624,Z1624⟩,⟨Z2313,(R Z5982 u4 4),Z2313,Z2313⟩,⟨Z3103,(R (R (R Z6718 u4 4) u6 6) u70 70),Z3103,Z3103⟩⟩,⟨⟨(R u82 Z1030 82),Z4743,Z7488,(R u82 Z1030 82)⟩,⟨Z1853,Z5427,Z1853,Z1853⟩,⟨(R u112 Z2437 112),(R Z6126 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u119 Z3257 119),(R (R Z6831 u4 4) u89 89),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩⟩,⟨⟨⟨Z344,Z3575,(R (R Z6977 u6 6) u70 70),Z344⟩,⟨Z1311,Z4986,(R Z7698 u89 89),Z1311⟩,⟨(R u112 Z2058 112),Z5695,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2763,Z6444,Z2763,Z2763⟩⟩,⟨⟨Z600,Z3800,Z7104,Z600⟩,⟨Z1508,Z5121,Z1508,Z1508⟩,⟨Z2223,Z5814,Z2223,Z2223⟩,⟨Z2984,Z6584,Z2984,Z2984⟩⟩,⟨⟨Z773,Z4172,(R Z7360 u34 34),Z773⟩,⟨(R u96 Z1645 96),Z5258,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2338,(R Z6024 u4 4),Z2338,Z2338⟩,⟨Z3133,(R (R Z6738 u4 4) u34 34),Z3133,Z3133⟩⟩,⟨⟨Z1083,Z4771,(R Z7586 u89 89),Z1083⟩,⟨Z1899,Z5502,Z1899,Z1899⟩,⟨(R u112 Z2474 112),Z6242,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3331,(R Z6854 u4 4),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3436,(R (R Z6896 u6 6) u70 70),(R u65 Z126 65)⟩,⟨Z1148,Z4899,Z7609,Z1148⟩,⟨Z1951,Z5595,Z1951,Z1951⟩,⟨Z2646,Z6289,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z447 65),Z3660,(R (R (R Z7000 u6 6) u34 34) u70 70),(R u65 Z447 65)⟩,⟨Z1404,Z5037,(R Z7747 u34 34),Z1404⟩,⟨Z2116,Z5727,Z2116,Z2116⟩,⟨(R u119 Z2828 119),Z6488,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z653,Z3858,Z7151,Z653⟩,⟨(R u96 Z1549 96),Z5146,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2243 48),Z5859,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3031,Z6628,Z3031,Z3031⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4568,Z7420,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5306,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2376 112),(R (R Z6065 u6 6) u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3176,(R Z6786 u4 4),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3501,(R (R Z6933 u6 6) u70 70),(R Z189 u66 66)⟩,⟨Z1191,Z4918,(R Z7642 u89 89),Z1191⟩,⟨Z1988,Z5632,Z1988,Z1988⟩,⟨Z2681,Z6324,Z2681,Z2681⟩⟩,⟨⟨Z519,Z3701,(R (R Z7019 u6 6) u70 70),Z519⟩,⟨(R u32 Z1431 32),Z5061,Z7790,(R u32 Z1431 32)⟩,⟨Z2168,Z5748,Z2168,Z2168⟩,⟨(R u119 Z2867 119),(R Z6533 u34 34),(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R u10 Z690 10),Z3877,Z7324,(R u10 Z690 10)⟩,⟨(R u32 Z1581 32),Z5182,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2281 112),(R Z5914 u34 34),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3060,Z6680,Z3060,Z3060⟩⟩,⟨⟨(R u82 Z1016 82),Z4712,(R Z7446 u34 34),(R u82 Z1016 82)⟩,⟨(R Z1814 u115 115),Z5381,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u48 Z2409 48),(R (R Z6092 u6 6) u70 70),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3211,(R (R Z6818 u4 4) u89 89),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3534,(R (R Z6964 u6 6) u70 70),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1236 96),Z4935,Z7681,(R u96 Z1236 96)⟩,⟨Z2021,Z5662,Z2021,Z2021⟩,⟨(R u113 Z2726 113),Z6418,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z556,Z3762,Z7065,Z556⟩,⟨Z1480,Z5097,Z1480,Z1480⟩,⟨Z2202,Z5785,Z2202,Z2202⟩,⟨Z2962,(R Z6564 u34 34),Z2962,Z2962⟩⟩,⟨⟨Z746,Z4080,(R Z7345 u89 89),Z746⟩,⟨(R u32 Z1630 32),Z5227,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2326,(R (R Z5992 u4 4) u34 34),Z2326,Z2326⟩,⟨Z3108,(R (R (R Z6722 u4 4) u6 6) u70 70),Z3108,Z3108⟩⟩,⟨⟨Z1042,Z4748,Z7570,Z1042⟩,⟨Z1858,Z5453,Z1858,Z1858⟩,⟨(R u48 Z2460 48),Z6142,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6837 u4 4) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z348,Z3613,(R (R (R (R Z6982 u6 6) u34 34) u70 70) u89 89),Z348⟩,⟨(R u82 Z1348 82),Z4995,(R Z7703 u89 89),(R u82 Z1348 82)⟩,⟨(R u112 Z2067 112),Z5700,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2774,(R Z6450 u89 89),Z2774,Z2774⟩⟩,⟨⟨Z616,Z3826,(R Z7119 u89 89),Z616⟩,⟨(R Z1515 u89 89),Z5127,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2227,Z5827,Z2227,Z2227⟩,⟨(R Z2993 u114 114),Z6596,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4212,Z7365,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1649 96),Z5262,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2342,(R (R Z6032 u6 6) u70 70),Z2342,Z2342⟩,⟨Z3144,(R Z6745 u4 4),Z3144,Z3144⟩⟩,⟨⟨(R Z1093 u81 81),Z4776,(R Z7590 u34 34),(R Z1093 u81 81)⟩,⟨Z1906,Z5508,Z1906,Z1906⟩,⟨(R u112 Z2478 112),Z6248,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3339,(R Z6860 u4 4),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3394,(R Z6883 u4 4),(R u65 Z25 65)⟩,⟨(R Z1117 u18 18),Z4782,(R Z7596 u34 34),(R Z1117 u18 18)⟩,⟨Z1918,Z5541,Z1918,Z1918⟩,⟨(R u112 Z2483 112),Z6262,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z353,Z3618,(R (R (R Z6987 u6 6) u70 70) u89 89),Z353⟩,⟨Z1364,Z5007,(R Z7712 u89 89),Z1364⟩,⟨(R u112 Z2076 112),Z5706,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2782 u114 114),Z6460,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z628,Z3831,(R Z7129 u34 34),Z628⟩,⟨(R u32 Z1521 32),Z5133,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2232,Z5838,Z2232,Z2232⟩,⟨Z2999,Z6604,Z2999,Z2999⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4236,Z7378,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1654 96),Z5267,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2349 48),(R (R Z6049 u6 6) u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3155,(R Z6767 u4 4),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z172,Z3447,(R (R Z6919 u6 6) u70 70),Z172⟩,⟨(R Z1173 u55 55),Z4906,Z7615,(R Z1173 u55 55)⟩,⟨Z1962,Z5610,Z1962,Z1962⟩,⟨(R (R Z2651 u50 50) u51 51),Z6299,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u10 Z472 10),Z3670,(R (R Z7006 u6 6) u70 70),(R u10 Z472 10)⟩,⟨(R Z1409 u89 89),Z5046,(R Z7754 u34 34),(R Z1409 u89 89)⟩,⟨Z2131,Z5737,Z2131,Z2131⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z6500 u89 89),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z659,Z3863,Z7295,Z659⟩,⟨(R u96 Z1560 96),Z5158,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2254 48),Z5864,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3041,Z6642,Z3041,Z3041⟩⟩,⟨⟨Z970,Z4616,Z7432,Z970⟩,⟨(R (R Z1786 u33 33) u51 51),Z5353,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2387 112),(R (R Z6073 u6 6) u70 70),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3184,(R Z6806 u4 4),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3512,(R (R Z6938 u6 6) u70 70),(R u65 Z232 65)⟩,⟨(R u32 Z1206 32),Z4923,(R Z7649 u34 34),(R u32 Z1206 32)⟩,⟨(R Z2002 u55 55),Z5642,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u49 Z2699 49),Z6348,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3716,(R (R Z7026 u6 6) u70 70),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5066,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2184 u74 74),Z5757,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2892,(R Z6540 u34 34),Z2892,Z2892⟩⟩,⟨⟨(R Z721 u70 70),Z3882,Z7330,(R Z721 u70 70)⟩,⟨(R u96 Z1602 96),Z5188,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2300,(R (R (R Z5956 u4 4) u6 6) u70 70),Z2300,Z2300⟩,⟨Z3078,Z6702,Z3078,Z3078⟩⟩,⟨⟨Z1022,Z4733,Z7468,Z1022⟩,⟨(R (R Z1844 u4 4) u34 34),Z5404,(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨(R u112 Z2430 112),Z6106,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R Z3236 u55 55),(R Z6823 u4 4),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z334,Z3555,(R (R Z6970 u6 6) u70 70),Z334⟩,⟨(R u96 Z1245 96),Z4970,(R (R Z7690 u34 34) u89 89),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),Z5679,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2750,Z6428,Z2750,Z2750⟩⟩,⟨⟨Z561,Z3769,Z7076,Z561⟩,⟨Z1486,Z5110,Z1486,Z1486⟩,⟨Z2208,Z5800,Z2208,Z2208⟩,⟨(R (R Z2971 u50 50) u57 57),Z6572,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z764,Z4120,(R Z7352 u89 89),Z764⟩,⟨(R u32 Z1636 32),Z5241,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2331,(R Z6002 u4 4),Z2331,Z2331⟩,⟨Z3119,(R (R (R Z6728 u4 4) u6 6) u70 70),Z3119,Z3119⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4757,Z7577,(R (R Z1067 u5 5) u17 17)⟩,⟨Z1869,Z5480,Z1869,Z1869⟩,⟨(R u48 Z2466 48),Z6160,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6845 u4 4) u34 34),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3417,(R (R Z6889 u6 6) u70 70),(R u65 Z32 65)⟩,⟨Z1125,Z4843,Z7600,Z1125⟩,⟨Z1923,Z5582,Z1923,Z1923⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6272,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z3645,(R (R (R Z6992 u6 6) u34 34) u70 70),(R (R Z379 u4 4) u6 6)⟩,⟨Z1375,Z5020,(R Z7735 u34 34),Z1375⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5718,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2815 119),Z6468,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z645,Z3848,(R Z7135 u34 34),Z645⟩,⟨(R u32 Z1532 32),Z5139,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2236,Z5851,Z2236,Z2236⟩,⟨Z3018,Z6617,Z3018,Z3018⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4432,Z7411,(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u96 Z1658 96),Z5287,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2359 48),(R (R Z6054 u6 6) u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3163,(R Z6771 u4 4),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z176,Z3458,(R (R Z6923 u6 6) u70 70),Z176⟩,⟨(R u119 Z1181 119),Z4910,Z7626,(R u119 Z1181 119)⟩,⟨(R Z1973 u70 70),Z5616,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2673,(R Z6312 u34 34),Z2673,Z2673⟩⟩,⟨⟨(R u10 (R u2 Z476 2) 10),Z3679,(R (R Z7010 u6 6) u70 70),(R u10 (R u2 Z476 2) 10)⟩,⟨(R u32 Z1414 32),Z5053,(R Z7762 u34 34),(R u32 Z1414 32)⟩,⟨Z2136,Z5741,Z2136,Z2136⟩,⟨Z2852,(R Z6508 u89 89),Z2852,Z2852⟩⟩,⟨⟨Z667,Z3869,Z7304,Z667⟩,⟨(R u32 Z1574 32),Z5167,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2261 48),Z5868,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3049 u115 115),Z6652,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z4656,(R Z7437 u89 89),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5360,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2402 48),(R (R Z6078 u6 6) u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3192,(R Z6810 u4 4),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3521,(R (R Z6944 u6 6) u70 70),(R u65 Z239 65)⟩,⟨(R u32 Z1216 32),Z4928,Z7661,(R u32 Z1216 32)⟩,⟨Z2010,Z5651,Z2010,Z2010⟩,⟨(R u113 Z2713 113),(R Z6408 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z542,Z3735,(R (R Z7034 u6 6) u70 70),Z542⟩,⟨(R u96 Z1456 96),Z5070,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2188 u74 74),Z5764,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u113 Z2930 113),(R Z6548 u34 34),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z736,Z3886,Z7335,Z736⟩,⟨(R u96 Z1606 96),Z5197,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2310,(R Z5968 u4 4),Z2310,Z2310⟩,⟨Z3099,(R (R (R Z6713 u4 4) u6 6) u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u82 Z1027 82),Z4738,Z7478,(R u82 Z1027 82)⟩,⟨Z1848,Z5414,Z1848,Z1848⟩,⟨(R u112 Z2434 112),Z6119,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u119 Z3252 119),(R Z6828 u4 4),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z341,Z3561,(R (R Z6974 u6 6) u70 70),Z341⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4982,(R (R Z7695 u34 34) u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),Z5687,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2757 u50 50),Z6438,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z565,Z3793,Z7098,Z565⟩,⟨Z1502,Z5117,Z1502,Z1502⟩,⟨Z2217,Z5809,Z2217,Z2217⟩,⟨Z2978,Z6580,Z2978,Z2978⟩⟩,⟨⟨Z769,Z4152,(R Z7356 u34 34),Z769⟩,⟨(R u32 Z1642 32),Z5252,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2335,(R Z6018 u4 4),Z2335,Z2335⟩,⟨(R Z3130 u57 57),(R Z6735 u4 4),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z1072,Z4767,(R Z7581 u89 89),Z1072⟩,⟨(R (R Z1894 u5 5) u33 33),Z5498,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u48 Z2471 48),Z6166,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3324,(R Z6850 u4 4),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3432,(R (R Z6893 u6 6) u70 70),(R u65 Z117 65)⟩,⟨(R u82 Z1134 82),Z4861,Z7605,(R u82 Z1134 82)⟩,⟨(R Z1945 u34 34),Z5589,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z6284,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨Z404,Z3654,(R (R (R Z6996 u6 6) u34 34) u70 70),Z404⟩,⟨Z1394,Z5027,(R Z7743 u34 34),Z1394⟩,⟨Z2112,Z5723,Z2112,Z2112⟩,⟨(R u119 Z2822 119),Z6482,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z650,Z3855,Z7147,Z650⟩,⟨(R u96 Z1546 96),Z5143,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2240,Z5856,Z2240,Z2240⟩,⟨(R (R Z3025 u51 51) u57 57),Z6624,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z936,Z4512,Z7416,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5303,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2363 48),(R (R (R Z6061 u6 6) u34 34) u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3167,(R (R Z6782 u4 4) u89 89),Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z186,Z3467,(R (R Z6929 u6 6) u70 70),Z186⟩,⟨Z1188,Z4914,(R Z7634 u89 89),Z1188⟩,⟨Z1977,Z5623,Z1977,Z1977⟩,⟨(R (R Z2677 u114 114) u115 115),Z6316,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨(R u10 (R Z482 u9 9) 10),Z3686,(R (R Z7015 u6 6) u70 70),(R u10 (R Z482 u9 9) 10)⟩,⟨(R u32 Z1425 32),Z5058,Z7773,(R u32 Z1425 32)⟩,⟨(R Z2157 u34 34),Z5745,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R Z2864 u55 55),(R Z6526 u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z671,Z3874,(R Z7321 u89 89),Z671⟩,⟨(R u32 Z1578 32),Z5177,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2275 112),Z5872,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3054,Z6670,Z3054,Z3054⟩⟩,⟨⟨Z996,Z4692,(R Z7443 u89 89),Z996⟩,⟨Z1809,Z5373,Z1809,Z1809⟩,⟨(R u48 Z2406 48),(R (R Z6089 u6 6) u70 70),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3207,(R Z6815 u4 4),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z309,Z3530,(R (R (R Z6961 u6 6) u34 34) u70 70),Z309⟩,⟨(R u96 Z1229 96),Z4932,Z7666,(R u96 Z1229 96)⟩,⟨Z2018,Z5658,Z2018,Z2018⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6414,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z550,Z3759,(R Z7057 u89 89),Z550⟩,⟨Z1471,Z5083,Z1471,Z1471⟩,⟨Z2198,Z5781,Z2198,Z2198⟩,⟨Z2946,(R Z6558 u34 34),Z2946,Z2946⟩⟩,⟨⟨Z740,Z4056,Z7342,Z740⟩,⟨(R u32 Z1627 32),Z5217,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2314,(R (R Z5986 u4 4) u89 89),Z2314,Z2314⟩,⟨Z3104,(R (R (R Z6719 u4 4) u6 6) u70 70),Z3104,Z3104⟩⟩,⟨⟨(R u82 Z1031 82),Z4744,(R Z7567 u89 89),(R u82 Z1031 82)⟩,⟨Z1854,Z5429,Z1854,Z1854⟩,⟨(R u48 Z2456 48),Z6134,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3260,(R (R Z6832 u4 4) u89 89),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z345,Z3591,(R (R Z6979 u6 6) u70 70),Z345⟩,⟨Z1314,Z4989,(R Z7699 u89 89),Z1314⟩,⟨(R u112 Z2061 112),Z5696,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2768,Z6445,Z2768,Z2768⟩⟩,⟨⟨(R Z612 u74 74),Z3810,Z7110,(R Z612 u74 74)⟩,⟨Z1512,Z5122,Z1512,Z1512⟩,⟨Z2224,Z5815,Z2224,Z2224⟩,⟨Z2985,Z6590,Z2985,Z2985⟩⟩,⟨⟨Z774,Z4184,(R Z7361 u34 34),Z774⟩,⟨(R u96 Z1646 96),Z5259,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2339,(R Z6026 u4 4),Z2339,Z2339⟩,⟨Z3135,(R Z6739 u4 4),Z3135,Z3135⟩⟩,⟨⟨(R Z1089 u81 81),Z4773,(R Z7587 u89 89),(R Z1089 u81 81)⟩,⟨Z1900,Z5503,Z1900,Z1900⟩,⟨(R u112 Z2475 112),Z6243,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3333,(R Z6856 u4 4),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3437,(R (R Z6898 u6 6) u70 70),(R u65 Z127 65)⟩,⟨Z1149,Z4900,Z7610,Z1149⟩,⟨Z1953,Z5597,Z1953,Z1953⟩,⟨Z2647,Z6290,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z450 65),Z3663,(R (R Z7001 u6 6) u70 70),(R u65 Z450 65)⟩,⟨Z1405,Z5040,(R Z7748 u34 34),Z1405⟩,⟨Z2119,Z5731,Z2119,Z2119⟩,⟨(R u119 Z2829 119),Z6490,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z654,Z3859,Z7152,Z654⟩,⟨(R u96 Z1556 96),Z5147,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2247 48),Z5860,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3032,Z6632,Z3032,Z3032⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4584,Z7421,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5308,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2377 112),(R (R Z6066 u6 6) u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3179,(R Z6787 u4 4),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3503,(R (R Z6934 u6 6) u70 70),(R Z190 u66 66)⟩,⟨(R u119 Z1192 119),Z4919,(R Z7643 u34 34),(R u119 Z1192 119)⟩,⟨Z1990,Z5636,Z1990,Z1990⟩,⟨(R u49 Z2686 49),Z6328,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z522,Z3703,(R (R Z7020 u6 6) u70 70),Z522⟩,⟨(R u32 Z1432 32),Z5062,Z7801,(R u32 Z1432 32)⟩,⟨Z2170,Z5749,Z2170,Z2170⟩,⟨(R u119 Z2869 119),(R Z6534 u34 34),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R Z695 u6 6),Z3878,Z7325,(R Z695 u6 6)⟩,⟨(R u32 Z1582 32),Z5183,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2285 112),Z5930,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3061,Z6682,Z3061,Z3061⟩⟩,⟨⟨(R u82 Z1017 82),Z4716,(R Z7452 u34 34),(R u82 Z1017 82)⟩,⟨(R Z1815 u115 115),Z5389,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u48 Z2410 48),(R (R Z6094 u6 6) u70 70),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3224,(R (R Z6819 u4 4) u34 34),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z328,Z3540,(R (R Z6965 u6 6) u70 70),Z328⟩,⟨(R u96 Z1238 96),Z4936,Z7686,(R u96 Z1238 96)⟩,⟨(R u119 Z2022 119),Z5668,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2734,Z6420,Z2734,Z2734⟩⟩,⟨⟨Z557,Z3763,Z7066,Z557⟩,⟨Z1482,Z5100,Z1482,Z1482⟩,⟨Z2203,Z5786,Z2203,Z2203⟩,⟨Z2965,(R Z6565 u34 34),Z2965,Z2965⟩⟩,⟨⟨Z747,Z4084,(R Z7346 u89 89),Z747⟩,⟨(R u32 Z1631 32),Z5230,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2327,(R Z5994 u4 4),Z2327,Z2327⟩,⟨Z3109,(R (R (R Z6723 u4 4) u6 6) u70 70),Z3109,Z3109⟩⟩,⟨⟨Z1044,Z4749,Z7572,Z1044⟩,⟨Z1859,Z5459,Z1859,Z1859⟩,⟨(R u48 Z2461 48),Z6148,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6838 u4 4) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z349,Z3614,(R (R (R Z6983 u6 6) u70 70) u89 89),Z349⟩,⟨(R u82 Z1351 82),Z4996,(R Z7704 u89 89),(R u82 Z1351 82)⟩,⟨(R u112 Z2070 112),Z5702,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2775,(R Z6452 u89 89),Z2775,Z2775⟩⟩,⟨⟨(R Z617 u74 74),Z3827,(R Z7120 u89 89),(R Z617 u74 74)⟩,⟨Z1516,Z5128,Z1516,Z1516⟩,⟨Z2228,Z5832,Z2228,Z2228⟩,⟨(R Z2994 u114 114),Z6597,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4216,Z7369,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1650 96),Z5263,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2343,(R (R Z6038 u6 6) u70 70),Z2343,Z2343⟩,⟨Z3150,(R Z6746 u4 4),Z3150,Z3150⟩⟩,⟨⟨(R Z1094 u81 81),Z4777,(R Z7591 u34 34),(R Z1094 u81 81)⟩,⟨Z1907,Z5531,Z1907,Z1907⟩,⟨(R u112 Z2479 112),(R Z6252 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3341,(R Z6861 u4 4),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3395,(R (R Z6885 u6 6) u70 70),(R u65 Z27 65)⟩,⟨(R Z1119 u6 6),Z4807,Z7597,(R Z1119 u6 6)⟩,⟨Z1919,Z5557,Z1919,Z1919⟩,⟨(R u112 Z2484 112),Z6266,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R (R Z375 u4 4) u6 6),Z3619,(R (R (R Z6989 u6 6) u70 70) u89 89),(R (R Z375 u4 4) u6 6)⟩,⟨Z1371,Z5011,(R Z7715 u89 89),Z1371⟩,⟨Z2083,Z5707,Z2083,Z2083⟩,⟨(R Z2783 u114 114),Z6462,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z634,Z3832,(R Z7130 u34 34),Z634⟩,⟨(R u32 Z1522 32),Z5135,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2233,Z5840,Z2233,Z2233⟩,⟨Z3005,Z6606,Z3005,Z3005⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4252,Z7390,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1655 96),Z5272,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2350 48),(R (R Z6050 u6 6) u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3156,(R (R Z6768 u4 4) u89 89),Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z173,Z3449,(R (R Z6920 u6 6) u70 70),Z173⟩,⟨Z1177,Z4907,Z7616,Z1177⟩,⟨Z1967,Z5611,Z1967,Z1967⟩,⟨(R (R Z2652 u50 50) u51 51),Z6300,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u10 (R u2 Z473 2) 10),Z3672,(R (R Z7007 u6 6) u70 70),(R u10 (R u2 Z473 2) 10)⟩,⟨(R Z1410 u89 89),Z5049,(R Z7757 u34 34),(R Z1410 u89 89)⟩,⟨Z2133,Z5738,Z2133,Z2133⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z6502 u89 89),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z660,Z3864,(R Z7296 u89 89),Z660⟩,⟨(R u96 Z1561 96),Z5160,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2255 48),Z5865,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3044,Z6644,Z3044,Z3044⟩⟩,⟨⟨Z979,Z4620,(R (R Z7434 u34 34) u89 89),Z979⟩,⟨(R (R Z1787 u3 3) u33 33),Z5355,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2388 112),(R (R Z6074 u6 6) u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3189,(R (R Z6807 u4 4) u89 89),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3514,(R (R Z6939 u6 6) u70 70),(R u65 Z233 65)⟩,⟨(R u32 Z1209 32),Z4924,(R Z7650 u34 34),(R u32 Z1209 32)⟩,⟨(R u119 Z2006 119),Z5643,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u49 Z2700 49),Z6402,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3718,(R (R Z7028 u6 6) u70 70),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5067,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2185 u74 74),Z5758,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u113 Z2921 113),(R Z6541 u34 34),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z3883,Z7331,(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1603 96),Z5189,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2305,(R Z5958 u4 4),Z2305,Z2305⟩,⟨Z3080,Z6704,Z3080,Z3080⟩⟩,⟨⟨Z1023,Z4734,Z7469,Z1023⟩,⟨Z1845,Z5405,Z1845,Z1845⟩,⟨(R u112 Z2431 112),Z6112,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u119 Z3248 119),(R Z6824 u4 4),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z335,Z3557,(R (R (R Z6971 u6 6) u70 70) u89 89),Z335⟩,⟨(R u96 Z1247 96),Z4971,(R (R Z7691 u34 34) u89 89),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),Z5681,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2754,Z6429,Z2754,Z2754⟩⟩,⟨⟨Z562,Z3771,Z7079,Z562⟩,⟨Z1490,Z5114,Z1490,Z1490⟩,⟨Z2209,Z5803,Z2209,Z2209⟩,⟨Z2973,Z6574,Z2973,Z2973⟩⟩,⟨⟨Z765,Z4124,(R Z7353 u34 34),Z765⟩,⟨(R u32 Z1637 32),Z5242,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2332,(R Z6004 u4 4),Z2332,Z2332⟩,⟨Z3120,(R (R (R Z6729 u4 4) u6 6) u70 70),Z3120,Z3120⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4758,(R (R Z7578 u34 34) u89 89),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1870,Z5495,Z1870,Z1870⟩,⟨(R u48 Z2467 48),Z6162,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6846 u4 4) u34 34),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3424,(R (R (R Z6890 u6 6) u70 70) u89 89),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u82 Z1126 82),Z4846,Z7602,(R u82 Z1126 82)⟩,⟨Z1924,Z5583,Z1924,Z1924⟩,⟨(R u113 Z2515 113),Z6274,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z385,Z3647,(R (R (R Z6993 u6 6) u34 34) u70 70),Z385⟩,⟨Z1376,Z5022,(R Z7738 u34 34),Z1376⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5720,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2816 119),Z6472,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z646,Z3849,(R Z7136 u34 34),Z646⟩,⟨(R u32 Z1533 32),Z5140,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2237,Z5852,Z2237,Z2237⟩,⟨(R (R Z3020 u51 51) u57 57),Z6618,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4436,(R Z7412 u89 89),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5292,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2360 48),(R (R Z6056 u6 6) u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3164,(R Z6778 u4 4),Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z177,Z3460,(R (R Z6924 u6 6) u70 70),Z177⟩,⟨Z1185,Z4911,Z7631,Z1185⟩,⟨(R Z1974 u70 70),Z5618,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2674,Z6313,Z2674,Z2674⟩⟩,⟨⟨(R u10 (R u2 Z477 2) 10),Z3680,(R (R Z7011 u6 6) u70 70),(R u10 (R u2 Z477 2) 10)⟩,⟨(R u32 Z1419 32),Z5055,(R Z7768 u34 34),(R u32 Z1419 32)⟩,⟨Z2139,Z5742,Z2139,Z2139⟩,⟨Z2853,(R Z6512 u89 89),Z2853,Z2853⟩⟩,⟨⟨Z668,Z3870,Z7305,Z668⟩,⟨(R u32 Z1575 32),Z5172,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2269 112),Z5869,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3050 u115 115),Z6656,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z4668,(R Z7439 u89 89),(R (R Z986 u81 81) u115 115)⟩,⟨Z1796,Z5362,Z1796,Z1796⟩,⟨(R u48 Z2403 48),(R (R Z6080 u6 6) u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3193,(R Z6811 u4 4),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3522,(R (R Z6945 u6 6) u70 70),(R Z244 u70 70)⟩,⟨(R u32 Z1218 32),Z4929,Z7662,(R u32 Z1218 32)⟩,⟨(R u119 Z2015 119),Z5652,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u113 Z2714 113),(R Z6409 u34 34),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z544,Z3739,(R (R Z7035 u6 6) u70 70),Z544⟩,⟨(R u96 Z1457 96),Z5071,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2189,Z5765,Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R Z6550 u34 34),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z737,Z3976,Z7337,Z737⟩,⟨(R u96 Z1607 96),Z5203,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2311,(R Z5972 u4 4),Z2311,Z2311⟩,⟨Z3100,(R (R (R Z6715 u4 4) u6 6) u70 70),Z3100,Z3100⟩⟩,⟨⟨(R u82 Z1028 82),Z4740,Z7482,(R u82 Z1028 82)⟩,⟨Z1850,Z5416,Z1850,Z1850⟩,⟨(R u112 Z2435 112),Z6120,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u119 Z3254 119),(R (R (R Z6829 u4 4) u34 34) u89 89),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨Z342,Z3566,(R (R Z6975 u6 6) u70 70),Z342⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4984,(R (R Z7696 u34 34) u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z5692,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2759 u50 50),Z6440,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z590 u4 4),Z3794,Z7099,(R Z590 u4 4)⟩,⟨Z1506,Z5118,Z1506,Z1506⟩,⟨Z2218,Z5811,Z2218,Z2218⟩,⟨Z2979,Z6581,Z2979,Z2979⟩⟩,⟨⟨Z771,Z4156,(R Z7357 u34 34),Z771⟩,⟨(R u96 Z1643 96),Z5253,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2336,(R Z6020 u4 4),Z2336,Z2336⟩,⟨(R Z3131 u57 57),(R Z6736 u4 4),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z1077,Z4769,(R Z7583 u89 89),Z1077⟩,⟨(R (R Z1896 u5 5) u33 33),Z5499,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u112 Z2472 112),Z6236,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3326,(R Z6851 u4 4),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3433,(R (R Z6894 u6 6) u70 70),(R u65 Z118 65)⟩,⟨(R u82 Z1139 82),Z4865,Z7606,(R u82 Z1139 82)⟩,⟨(R Z1948 u6 6),Z5591,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2628,Z6286,Z2628,Z2628⟩⟩,⟨⟨(R Z405 u70 70),Z3656,(R (R (R Z6998 u6 6) u34 34) u70 70),(R Z405 u70 70)⟩,⟨Z1395,Z5028,(R Z7745 u34 34),Z1395⟩,⟨Z2113,Z5724,Z2113,Z2113⟩,⟨(R u119 Z2823 119),Z6484,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z651,Z3856,Z7149,Z651⟩,⟨(R u96 Z1547 96),Z5144,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2241,Z5857,Z2241,Z2241⟩,⟨Z3026,Z6625,Z3026,Z3026⟩⟩,⟨⟨Z941,Z4536,Z7417,Z941⟩,⟨Z1749,Z5304,Z1749,Z1749⟩,⟨(R u48 Z2364 48),(R (R (R Z6062 u6 6) u34 34) u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3168,(R (R Z6783 u4 4) u34 34),Z3168,Z3168⟩⟩⟩,⟨⟨⟨Z187,Z3498,(R (R Z6930 u6 6) u70 70),Z187⟩,⟨(R u119 Z1189 119),Z4915,(R Z7635 u89 89),(R u119 Z1189 119)⟩,⟨Z1978,Z5624,Z1978,Z1978⟩,⟨(R (R Z2678 u114 114) u115 115),Z6318,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z512,Z3697,(R (R Z7016 u6 6) u70 70),Z512⟩,⟨(R u32 Z1426 32),Z5059,Z7774,(R u32 Z1426 32)⟩,⟨Z2164,Z5746,Z2164,Z2164⟩,⟨(R Z2865 u55 55),(R Z6528 u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u10 Z677 10),Z3875,(R Z7322 u34 34),(R u10 Z677 10)⟩,⟨(R u32 Z1579 32),Z5178,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2279 112),(R (R Z5879 u6 6) u70 70),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3055,Z6672,Z3055,Z3055⟩⟩,⟨⟨(R Z1014 u4 4),Z4704,(R Z7444 u34 34),(R Z1014 u4 4)⟩,⟨(R Z1812 u115 115),Z5374,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2407 48),(R (R Z6090 u6 6) u70 70),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3208,(R Z6816 u4 4),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z310,Z3531,(R (R Z6962 u6 6) u70 70),Z310⟩,⟨(R u96 Z1232 96),Z4933,Z7677,(R u96 Z1232 96)⟩,⟨(R u119 Z2019 119),Z5660,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2724 113),Z6415,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z551,Z3760,(R Z7058 u34 34),Z551⟩,⟨Z1476,Z5087,Z1476,Z1476⟩,⟨Z2200,Z5782,Z2200,Z2200⟩,⟨Z2958,(R Z6560 u34 34),Z2958,Z2958⟩⟩,⟨⟨Z741,Z4064,(R (R Z7343 u34 34) u89 89),Z741⟩,⟨(R u32 Z1628 32),Z5221,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2315,(R (R Z5988 u4 4) u89 89),Z2315,Z2315⟩,⟨Z3105,(R (R (R (R Z6720 u4 4) u6 6) u70 70) u89 89),Z3105,Z3105⟩⟩,⟨⟨Z1035,Z4745,(R Z7568 u34 34),Z1035⟩,⟨Z1856,Z5430,Z1856,Z1856⟩,⟨(R u48 Z2457 48),Z6136,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3264,(R (R Z6834 u4 4) u89 89),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z346,Z3595,(R (R Z6980 u6 6) u70 70),Z346⟩,⟨(R u10 Z1317 10),Z4990,(R Z7700 u89 89),(R u10 Z1317 10)⟩,⟨(R u112 Z2064 112),Z5698,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2769,Z6446,Z2769,Z2769⟩⟩,⟨⟨(R Z613 u74 74),Z3813,Z7117,(R Z613 u74 74)⟩,⟨(R Z1513 u89 89),Z5125,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2225,Z5816,Z2225,Z2225⟩,⟨Z2988,Z6592,Z2988,Z2988⟩⟩,⟨⟨Z775,Z4188,Z7362,Z775⟩,⟨(R u96 Z1647 96),Z5260,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2340,(R Z6028 u4 4),Z2340,Z2340⟩,⟨Z3141,(R Z6741 u4 4),Z3141,Z3141⟩⟩,⟨⟨(R Z1090 u81 81),Z4774,(R Z7588 u34 34),(R Z1090 u81 81)⟩,⟨Z1901,Z5505,Z1901,Z1901⟩,⟨(R u112 Z2476 112),Z6244,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3335,(R Z6857 u4 4),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3439,(R (R Z6899 u6 6) u70 70),(R u65 Z128 65)⟩,⟨Z1159,Z4903,Z7611,Z1159⟩,⟨Z1955,Z5601,Z1955,Z1955⟩,⟨Z2648,Z6292,Z2648,Z2648⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3665,(R (R Z7002 u6 6) u70 70),(R (R Z455 u74 74) u89 89)⟩,⟨Z1406,Z5041,(R Z7751 u34 34),Z1406⟩,⟨Z2121,Z5732,Z2121,Z2121⟩,⟨(R u119 Z2833 119),Z6492,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z656,Z3860,Z7155,Z656⟩,⟨(R u96 Z1557 96),Z5150,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2248 48),Z5861,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3035,Z6633,Z3035,Z3035⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4588,Z7422,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5309,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2378 112),(R (R Z6068 u6 6) u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3180,(R Z6790 u4 4),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3505,(R (R (R Z6935 u6 6) u70 70) u89 89),(R Z191 u66 66)⟩,⟨(R u119 Z1193 119),Z4920,(R Z7644 u34 34),(R u119 Z1193 119)⟩,⟨Z1992,Z5637,Z1992,Z1992⟩,⟨(R u49 Z2687 49),Z6332,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z531,Z3704,(R (R Z7021 u6 6) u70 70),Z531⟩,⟨(R u96 Z1440 96),Z5063,Z7811,(R u96 Z1440 96)⟩,⟨Z2176,Z5750,Z2176,Z2176⟩,⟨(R u119 Z2870 119),(R Z6535 u34 34),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z3879,Z7326,(R (R Z718 u70 70) u74 74)⟩,⟨(R u96 Z1599 96),Z5184,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2286 112),Z5943,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3074,Z6684,Z3074,Z3074⟩⟩,⟨⟨(R u82 Z1018 82),Z4720,Z7455,(R u82 Z1018 82)⟩,⟨(R Z1817 u115 115),Z5393,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u48 Z2411 48),(R (R Z6096 u6 6) u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R Z3233 u55 55),(R Z6820 u4 4),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨Z329,Z3542,(R (R Z6966 u6 6) u70 70),Z329⟩,⟨(R u96 Z1241 96),Z4951,Z7687,(R u96 Z1241 96)⟩,⟨Z2025,Z5669,Z2025,Z2025⟩,⟨Z2736,Z6422,Z2736,Z2736⟩⟩,⟨⟨Z558,Z3764,Z7067,Z558⟩,⟨Z1483,Z5101,Z1483,Z1483⟩,⟨Z2204,Z5787,Z2204,Z2204⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6568 u34 34),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z748,Z4088,(R Z7348 u89 89),Z748⟩,⟨(R u32 Z1632 32),Z5235,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2328,(R Z5996 u4 4),Z2328,Z2328⟩,⟨Z3113,(R (R (R Z6724 u4 4) u6 6) u70 70),Z3113,Z3113⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4750,Z7573,(R (R Z1063 u5 5) u17 17)⟩,⟨Z1860,Z5462,Z1860,Z1860⟩,⟨(R u48 Z2462 48),Z6149,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6839 u4 4) u34 34),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z350,Z3615,(R (R (R Z6984 u6 6) u70 70) u89 89),Z350⟩,⟨(R (R Z1356 u74 74) u89 89),Z4999,(R Z7705 u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2071 112),Z5703,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2776,(R Z6454 u34 34),Z2776,Z2776⟩⟩,⟨⟨Z618,Z3828,(R Z7123 u89 89),Z618⟩,⟨(R Z1517 u89 89),Z5129,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2229,Z5834,Z2229,Z2229⟩,⟨(R Z2996 u114 114),Z6600,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4220,Z7370,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1651 96),Z5264,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2344,(R (R Z6040 u6 6) u70 70),Z2344,Z2344⟩,⟨Z3152,(R Z6747 u4 4),Z3152,Z3152⟩⟩,⟨⟨Z1095,Z4778,(R Z7592 u34 34),Z1095⟩,⟨Z1911,Z5535,Z1911,Z1911⟩,⟨(R u112 Z2480 112),(R Z6255 u34 34),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3385,(R Z6862 u4 4),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3397,(R (R Z6886 u6 6) u70 70),(R u65 Z28 65)⟩,⟨(R (R Z1121 u6 6) u18 18),Z4828,Z7598,(R (R Z1121 u6 6) u18 18)⟩,⟨Z1920,Z5558,Z1920,Z1920⟩,⟨(R u112 Z2485 112),Z6268,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z377 u6 6),Z3620,(R (R (R Z6990 u6 6) u70 70) u89 89),(R Z377 u6 6)⟩,⟨Z1373,Z5014,(R Z7717 u89 89),Z1373⟩,⟨Z2084,Z5710,Z2084,Z2084⟩,⟨(R Z2785 u114 114),Z6464,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3842,(R Z7131 u34 34),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z5137,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2234,Z5842,Z2234,Z2234⟩,⟨Z3006,Z6609,Z3006,Z3006⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4288,Z7395,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1656 96),Z5274,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2351 48),(R (R Z6051 u6 6) u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3157,(R (R Z6769 u4 4) u34 34),Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z174,Z3452,(R (R (R Z6921 u6 6) u70 70) u89 89),Z174⟩,⟨(R u119 Z1178 119),Z4908,Z7617,(R u119 Z1178 119)⟩,⟨Z1971,Z5612,Z1971,Z1971⟩,⟨Z2671,Z6304,Z2671,Z2671⟩⟩,⟨⟨(R u10 (R u2 Z474 2) 10),Z3675,(R (R Z7008 u6 6) u70 70),(R u10 (R u2 Z474 2) 10)⟩,⟨Z1411,Z5050,(R Z7760 u34 34),Z1411⟩,⟨Z2134,Z5739,Z2134,Z2134⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z6504 u89 89),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z665,Z3866,(R Z7297 u34 34),Z665⟩,⟨Z1572,Z5163,Z1572,Z1572⟩,⟨(R u48 Z2259 48),Z5866,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3046 u115 115),Z6648,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z983 u81 81),Z4632,(R Z7435 u89 89),(R Z983 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5357,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2389 112),(R (R Z6076 u6 6) u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3190,(R (R Z6808 u4 4) u34 34),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3515,(R (R Z6941 u6 6) u70 70),(R u65 Z237 65)⟩,⟨(R u32 Z1210 32),Z4926,(R Z7651 u34 34),(R u32 Z1210 32)⟩,⟨Z2007,Z5646,Z2007,Z2007⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6404,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z539,Z3719,(R (R Z7029 u6 6) u70 70),Z539⟩,⟨(R u96 Z1451 96),Z5068,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2186 u74 74),Z5759,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u113 Z2924 113),(R Z6542 u34 34),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z724,Z3884,(R Z7333 u34 34),Z724⟩,⟨(R u96 Z1604 96),Z5191,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2306,(R Z5960 u4 4),Z2306,Z2306⟩,⟨Z3081,Z6708,Z3081,Z3081⟩⟩,⟨⟨Z1024,Z4736,Z7471,Z1024⟩,⟨Z1846,Z5407,Z1846,Z1846⟩,⟨(R u112 Z2432 112),Z6117,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3250,(R Z6826 u4 4),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z336,Z3559,(R (R (R Z6972 u6 6) u34 34) u70 70),Z336⟩,⟨Z1255,Z4979,(R (R Z7692 u34 34) u89 89),Z1255⟩,⟨(R u48 Z2044 48),Z5683,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2755 u50 50),Z6431,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z563,Z3773,Z7081,Z563⟩,⟨Z1500,Z5115,Z1500,Z1500⟩,⟨Z2211,Z5806,Z2211,Z2211⟩,⟨Z2975,Z6576,Z2975,Z2975⟩⟩,⟨⟨Z767,Z4140,(R Z7354 u34 34),Z767⟩,⟨(R u32 Z1639 32),Z5247,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2333,(R Z6008 u4 4),Z2333,Z2333⟩,⟨Z3121,(R (R (R Z6730 u4 4) u6 6) u70 70),Z3121,Z3121⟩⟩,⟨⟨Z1070,Z4761,(R Z7579 u89 89),Z1070⟩,⟨Z1871,Z5496,Z1871,Z1871⟩,⟨(R u48 Z2468 48),Z6164,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3320,(R (R Z6847 u4 4) u34 34),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3427,(R (R (R Z6891 u6 6) u34 34) u70 70),(R u65 Z115 65)⟩,⟨(R u82 Z1128 82),Z4848,Z7603,(R u82 Z1128 82)⟩,⟨Z1927,Z5586,Z1927,Z1927⟩,⟨(R u113 Z2516 113),Z6276,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z401 u70 70),Z3649,(R (R (R Z6994 u6 6) u34 34) u70 70),(R Z401 u70 70)⟩,⟨Z1380,Z5023,(R Z7741 u34 34),Z1380⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5721,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2817 119),Z6474,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z647,Z3852,Z7142,Z647⟩,⟨(R u32 Z1534 32),Z5141,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2238,Z5853,Z2238,Z2238⟩,⟨(R (R Z3021 u51 51) u57 57),Z6620,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4468,(R Z7413 u34 34),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5293,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2361 48),(R (R (R Z6058 u6 6) u70 70) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3165,(R Z6780 u4 4),Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z184,Z3462,(R (R Z6925 u6 6) u70 70),Z184⟩,⟨Z1186,Z4912,Z7632,Z1186⟩,⟨(R Z1975 u70 70),Z5619,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R (R Z2675 u114 114) u115 115),Z6314,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨(R u10 Z478 10),Z3683,(R (R Z7013 u6 6) u70 70),(R u10 Z478 10)⟩,⟨(R u32 Z1420 32),Z5056,Z7770,(R u32 Z1420 32)⟩,⟨Z2142,Z5743,Z2142,Z2142⟩,⟨(R Z2861 u55 55),(R Z6516 u89 89),(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z669,Z3871,Z7306,Z669⟩,⟨(R u32 Z1576 32),Z5173,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2273 112),Z5870,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3051 u115 115),Z6664,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z4672,(R Z7441 u89 89),(R (R Z988 u81 81) u115 115)⟩,⟨Z1798,Z5368,Z1798,Z1798⟩,⟨(R u48 Z2404 48),(R (R Z6081 u6 6) u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3203,(R Z6812 u4 4),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z300,Z3524,(R (R Z6959 u6 6) u70 70),Z300⟩,⟨(R u32 Z1219 32),Z4930,Z7664,(R u32 Z1219 32)⟩,⟨Z2016,Z5656,Z2016,Z2016⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z6411 u34 34),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z545,Z3756,(R (R Z7036 u6 6) u70 70),Z545⟩,⟨(R u96 Z1458 96),Z5072,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2192,Z5775,Z2192,Z2192⟩,⟨(R u113 Z2936 113),(R Z6552 u34 34),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z738,Z3984,Z7340,Z738⟩,⟨(R u96 Z1608 96),Z5211,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2312,(R Z5980 u4 4),Z2312,Z2312⟩,⟨Z3101,(R (R (R Z6716 u4 4) u6 6) u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u82 Z1029 82),Z4742,Z7487,(R u82 Z1029 82)⟩,⟨Z1852,Z5417,Z1852,Z1852⟩,⟨(R u112 Z2436 112),Z6122,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u119 Z3255 119),(R (R Z6830 u4 4) u89 89),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z343,Z3572,(R (R Z6976 u6 6) u70 70),Z343⟩,⟨Z1307,Z4985,(R Z7697 u89 89),Z1307⟩,⟨(R u48 Z2050 48),Z5694,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2762,Z6442,Z2762,Z2762⟩⟩,⟨⟨Z599,Z3799,Z7102,Z599⟩,⟨Z1507,Z5120,Z1507,Z1507⟩,⟨Z2219,Z5813,Z2219,Z2219⟩,⟨Z2982,Z6582,Z2982,Z2982⟩⟩,⟨⟨Z772,Z4168,(R Z7359 u34 34),Z772⟩,⟨(R u96 Z1644 96),Z5255,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2337,(R Z6022 u4 4),Z2337,Z2337⟩,⟨Z3132,(R (R Z6737 u4 4) u89 89),Z3132,Z3132⟩⟩,⟨⟨Z1082,Z4770,(R Z7585 u89 89),Z1082⟩,⟨(R (R Z1897 u5 5) u33 33),Z5501,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u112 Z2473 112),Z6241,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3328,(R Z6853 u4 4),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3434,(R (R Z6895 u6 6) u70 70),(R u65 Z125 65)⟩,⟨(R Z1145 u70 70),Z4875,Z7607,(R Z1145 u70 70)⟩,⟨(R (R Z1950 u6 6) u34 34),Z5592,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,⟨Z2645,Z6288,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z443 65),Z3658,(R (R (R Z6999 u6 6) u34 34) u70 70),(R u65 Z443 65)⟩,⟨Z1403,Z5036,(R Z7746 u34 34),Z1403⟩,⟨Z2115,Z5725,Z2115,Z2115⟩,⟨(R u119 Z2827 119),Z6486,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z652,Z3857,Z7150,Z652⟩,⟨(R u96 Z1548 96),Z5145,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2242,Z5858,Z2242,Z2242⟩,⟨Z3029,Z6626,Z3029,Z3029⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4564,Z7418,(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1759 u114 114),Z5305,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2375 112),(R (R (R Z6064 u6 6) u34 34) u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3175,(R Z6784 u4 4),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3500,(R (R Z6931 u6 6) u70 70),(R Z188 u66 66)⟩,⟨(R u119 Z1190 119),Z4916,(R Z7638 u89 89),(R u119 Z1190 119)⟩,⟨Z1981,Z5625,Z1981,Z1981⟩,⟨(R Z2680 u114 114),Z6320,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z518,Z3699,(R (R Z7017 u6 6) u70 70),Z518⟩,⟨(R u32 Z1430 32),Z5060,Z7775,(R u32 Z1430 32)⟩,⟨Z2167,Z5747,Z2167,Z2167⟩,⟨Z2866,(R Z6532 u89 89),Z2866,Z2866⟩⟩,⟨⟨(R u10 Z678 10),Z3876,Z7323,(R u10 Z678 10)⟩,⟨(R u32 Z1580 32),Z5179,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2280 112),Z5883,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3056,Z6678,Z3056,Z3056⟩⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z4708,(R Z7445 u34 34),(R (R Z1015 u4 4) u18 18)⟩,⟨Z1813,Z5376,Z1813,Z1813⟩,⟨(R u48 Z2408 48),(R (R Z6091 u6 6) u70 70),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3210,(R Z6817 u4 4),Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z320,Z3533,(R (R Z6963 u6 6) u70 70),Z320⟩,⟨(R u96 Z1235 96),Z4934,Z7680,(R u96 Z1235 96)⟩,⟨(R u119 Z2020 119),Z5661,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2725 113),Z6416,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z554,Z3761,Z7060,Z554⟩,⟨Z1477,Z5091,Z1477,Z1477⟩,⟨Z2201,Z5784,Z2201,Z2201⟩,⟨Z2959,(R Z6562 u34 34),Z2959,Z2959⟩⟩,⟨⟨Z742,Z4068,(R Z7344 u89 89),Z742⟩,⟨(R u32 Z1629 32),Z5224,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2318,(R (R Z5990 u4 4) u34 34),Z2318,Z2318⟩,⟨Z3107,(R (R (R (R Z6721 u4 4) u6 6) u34 34) u70 70),Z3107,Z3107⟩⟩,⟨⟨Z1040,Z4746,Z7569,Z1040⟩,⟨Z1857,Z5448,Z1857,Z1857⟩,⟨(R u48 Z2458 48),Z6138,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6836 u4 4) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z347,Z3596,(R (R Z6981 u6 6) u70 70),Z347⟩,⟨(R Z1329 u18 18),Z4993,(R Z7702 u89 89),(R Z1329 u18 18)⟩,⟨(R u112 Z2065 112),Z5699,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2770,Z6448,Z2770,Z2770⟩⟩,⟨⟨(R Z614 u74 74),Z3823,(R (R Z7118 u34 34) u89 89),(R Z614 u74 74)⟩,⟨(R Z1514 u89 89),Z5126,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2226,Z5825,Z2226,Z2226⟩,⟨Z2991,Z6594,Z2991,Z2991⟩⟩,⟨⟨Z777,Z4196,Z7364,Z777⟩,⟨(R u96 Z1648 96),Z5261,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2341,(R (R Z6030 u6 6) u70 70),Z2341,Z2341⟩,⟨Z3143,(R Z6742 u4 4),Z3143,Z3143⟩⟩,⟨⟨(R Z1091 u81 81),Z4775,(R Z7589 u34 34),(R Z1091 u81 81)⟩,⟨Z1905,Z5507,Z1905,Z1905⟩,⟨(R u112 Z2477 112),Z6246,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3337,(R Z6858 u4 4),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3445,(R (R Z6900 u6 6) u70 70),(R u65 Z129 65)⟩,⟨Z1160,Z4904,Z7612,Z1160⟩,⟨Z1956,Z5603,Z1956,Z1956⟩,⟨(R (R Z2649 u50 50) u51 51),Z6297,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u10 (R u2 Z470 2) 10),Z3666,(R (R Z7003 u6 6) u70 70),(R u10 (R u2 Z470 2) 10)⟩,⟨(R Z1407 u89 89),Z5042,(R Z7752 u34 34),(R Z1407 u89 89)⟩,⟨Z2128,Z5733,Z2128,Z2128⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z6494 u34 34) u89 89),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z657,Z3861,Z7166,Z657⟩,⟨(R u96 Z1558 96),Z5152,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2249 48),Z5862,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3037,Z6636,Z3037,Z3037⟩⟩,⟨⟨Z967,Z4596,(R Z7424 u34 34),Z967⟩,⟨Z1765,Z5311,Z1765,Z1765⟩,⟨(R u112 Z2385 112),(R (R Z6070 u6 6) u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3181,(R Z6791 u4 4),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3506,(R (R (R Z6936 u6 6) u34 34) u70 70),(R Z193 u66 66)⟩,⟨(R u119 Z1194 119),Z4921,(R Z7645 u34 34),(R u119 Z1194 119)⟩,⟨Z1999,Z5638,Z1999,Z1999⟩,⟨(R u49 Z2688 49),Z6338,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3706,(R (R Z7022 u6 6) u70 70),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5064,Z7816,(R u96 Z1444 96)⟩,⟨Z2179,Z5751,Z2179,Z2179⟩,⟨(R u119 Z2872 119),(R Z6536 u34 34),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z3880,Z7327,(R (R Z719 u70 70) u74 74)⟩,⟨(R u96 Z1600 96),Z5185,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2287 112),Z5951,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3075,Z6686,Z3075,Z3075⟩⟩,⟨⟨(R u82 Z1019 82),Z4724,Z7458,(R u82 Z1019 82)⟩,⟨Z1818,Z5394,Z1818,Z1818⟩,⟨(R u112 Z2428 112),(R (R Z6098 u6 6) u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3234,(R Z6821 u4 4),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z330,Z3543,(R (R Z6968 u6 6) u70 70),Z330⟩,⟨(R u96 Z1242 96),Z4960,(R (R Z7688 u34 34) u89 89),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),Z5671,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2748,Z6424,Z2748,Z2748⟩⟩,⟨⟨Z559,Z3765,(R Z7071 u89 89),Z559⟩,⟨Z1484,Z5103,Z1484,Z1484⟩,⟨Z2205,Z5788,Z2205,Z2205⟩,⟨(R (R Z2968 u50 50) u57 57),Z6569,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z749,Z4096,(R Z7350 u89 89),Z749⟩,⟨(R u32 Z1633 32),Z5236,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2329,(R Z5998 u4 4),Z2329,Z2329⟩,⟨Z3114,(R (R (R Z6725 u4 4) u6 6) u70 70),Z3114,Z3114⟩⟩,⟨⟨(R Z1064 u17 17),Z4751,Z7575,(R Z1064 u17 17)⟩,⟨Z1865,Z5463,Z1865,Z1865⟩,⟨(R u48 Z2464 48),Z6150,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6840 u4 4) u34 34),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z351,Z3616,(R (R (R Z6985 u6 6) u70 70) u89 89),Z351⟩,⟨Z1360,Z5001,(R Z7707 u89 89),Z1360⟩,⟨(R u112 Z2073 112),Z5704,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2780,(R Z6456 u34 34),Z2780,Z2780⟩⟩,⟨⟨Z621,Z3829,(R Z7127 u89 89),Z621⟩,⟨(R Z1518 u89 89),Z5131,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2230,Z5836,Z2230,Z2230⟩,⟨(R Z2997 u114 114),Z6601,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4228,Z7375,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1652 96),Z5265,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2345,(R (R Z6042 u6 6) u70 70),Z2345,Z2345⟩,⟨Z3153,(R Z6764 u4 4),Z3153,Z3153⟩⟩,⟨⟨Z1099,Z4779,(R Z7594 u34 34),Z1099⟩,⟨Z1912,Z5537,Z1912,Z1912⟩,⟨(R u112 Z2481 112),Z6258,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3392,(R Z6868 u4 4),Z3392,Z3392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40745 ok40745)
